# Clock Synchronization Is Almost Impossible with Bounded Memory

Lean 4 (`v4.36.0`) formalization of Bernadette Charron-Bost and Louis Penet de Monterno,
*Clock Synchronization Is Almost Impossible with Bounded Memory* (`arXiv:2411.10289`).

## Source & Attribution

- **Title**: *Clock Synchronization Is Almost Impossible with Bounded Memory*
- **Author(s)**: Bernadette Charron-Bost, Louis Penet de Monterno
- **Copyright**: Copyright © 2024 Bernadette Charron-Bost, Louis Penet de Monterno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10289 (`arXiv:2411.10289`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Overview

All definitions, lemmas, and theorems live under `namespace Papers.arxiv_2411_10289` and are
exported from `Papers/arxiv_2411_10289.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2411_10289/Defs.lean` | Distributed round-based algorithms `Algorithm`, non-empty message multisets `NonemptyMultiset`, static/dynamic directed graphs on Mathlib `Digraph`, finite dynamic diameter, synchronous and diffusive start schedules, executions `exec` / `staticExec`, mod-$P$ synchronization `SynchronizedFrom` / `AchievesSync`, and solvability predicates for $\mathcal{C}^*$, $\mathcal{C}^*_{\mathrm{sym}}$, $\mathcal{C}^*_{\le n}$, $\mathcal{C}_{\mathrm{diff}}$, $\mathcal{C}$, $\mathcal{C}_{\mathrm{diff},\le n}$, $\mathcal{C}_{\le n}$. |
| `Papers/arxiv_2411_10289/SelfStabilizing.lean` | Section 3: Theorem 1 (`no_self_stabilizing_static_sync`), Theorem 2 (`no_self_stabilizing_static_sym_sync`), Theorem 3 runtime bound (`self_stabilizing_sync_time_ge`, `self_stabilizing_worst_case_time_ge`), repaired state bound (`self_stabilizing_card_sq_ge`, `self_stabilizing_enatCard_sq_ge`), and explicit counterexamples at $n = 2, 3$ (`twoStateSyncAlg`, `threeStateSyncAlg`). |
| `Papers/arxiv_2411_10289/DynamicImpossibility.lean` | Section 4: Lemma 5 (`first_order_recurrence_periodic`), adversarial $2|\mathcal{Q}|^!$-node dynamic graph construction and Lemma 6 (`adversarial_exec_states`), Theorem 4 (`no_dynamic_diffusive_sync`, `no_dynamic_sync`), and quantitative corollary `lcmUpto_card_gt_half` ($n < 2|\mathcal{Q}|^!$). |
| `Papers/arxiv_2411_10289/ChebyshevBound.lean` | Section 5: Equation (6) (`log_lcmUpto_le`, `psi_le_111_mul`), witness `primeCounting_113_gt_chebyshev_111`, Theorem 7 (`dynamic_diffusive_sync_card_lower_bound`, `dynamic_diffusive_sync_card_lower_bound_int`, `dynamic_diffusive_sync_enatCard_lower_bound`, `dynamic_sync_card_lower_bound`, `dynamic_sync_enatCard_lower_bound`), and non-degenerate 4-state witness `fourStateDynSyncAlg`. |

### Claim-to-Declaration Map

All compiled theorems and lemmas in `main.tex` are mapped below
(under `namespace Papers.arxiv_2411_10289`):

| Paper item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Theorem 1 (`thm:no_self_stab`, `main.tex:376-380`) | `no_self_stabilizing_static_sync` | Proved verbatim |
| Theorem 2 (`thm:lowerbounds`, `main.tex:507-511`) | `no_self_stabilizing_static_sym_sync` | Proved verbatim |
| Theorem 3 — runtime (`thm:lowerboundSS`, `main.tex:562-567`) | `self_stabilizing_sync_time_ge`, `self_stabilizing_worst_case_time_ge` | Proved verbatim ($\ge n - 2$ rounds) |
| Theorem 3 — state bound (`thm:lowerboundSS`, `main.tex:564-565`) | `not_self_stabilizing_card_ge_n_add_one_at_two`, `not_self_stabilizing_card_ge_n_add_one_at_three`, `not_forall_self_stabilizing_card_ge_n_add_one`, `self_stabilizing_card_sq_ge`, `self_stabilizing_enatCard_sq_ge` | Literal $|\mathcal{Q}| \ge n + 1$ refuted at $n = 2, 3$; sharp repair $|\mathcal{Q}|^2 \ge n + 1$ proved (see Formalization Notes) |
| Theorem 4 (`thm:no_dynamic_algo`, `main.tex:692-695`) | `no_dynamic_diffusive_sync`, `no_dynamic_sync`, `lcmUpto_card_gt_half` | Proved verbatim |
| Lemma 5 (`lem:ultimperiod`, `main.tex:712-715`) | `first_order_recurrence_periodic` | Proved verbatim |
| Lemma 6 (`lem:states`, `main.tex:997-1006`) | `adversarial_exec_states` | Proved verbatim |
| Equation (6) (`eq:1.11`, `main.tex:1159`) | `log_lcmUpto_le`, `psi_le_111_mul` | Proved unconditionally via Hanson–Stirling and kernel check |
| Theorem 7 (`thm:lb`, `main.tex:1143-1147`) | `dynamic_diffusive_sync_card_lower_bound`, `dynamic_diffusive_sync_card_lower_bound_int`, `dynamic_diffusive_sync_enatCard_lower_bound`, `dynamic_sync_card_lower_bound`, `dynamic_sync_enatCard_lower_bound` | Proved verbatim |

## Formalization Notes

1. **Theorem 3 state-count bound (`thm:lowerboundSS`, `main.tex:562-601`, `arXiv:2411.10289`)**:
   - The runtime lower bound of Theorem 3 — that every self-stabilizing synchronization algorithm
     in $\mathcal{C}^*_{\le n}$ requires at least $n - 2$ rounds in the worst case — holds
     verbatim and is formalized as `self_stabilizing_sync_time_ge` and
     `self_stabilizing_worst_case_time_ge`.
   - The accompanying state-count lower bound $|\mathcal{Q}| \ge n + 1$ (`main.tex:564-565`) does
     not hold as stated. In `main.tex:577-578`, the proof assumes $|\mathcal{Q}| \le n$ and
     infers that the period $L$ of the recurrence $q^{r+2} = \tau(q^{r+1}, \{\sigma(q^{r+1}),
     \sigma(q^r)\})$ satisfies $L \le n$; however, $(q^r)_{r \ge 0}$ is a second-order
     recurrence in $\mathcal{Q}$, whose period is bounded by $|\mathcal{Q}|^2$ rather than
     $|\mathcal{Q}|$.
   - We provide explicit, compiling counterexamples under all standing and local hypotheses of
     Theorem 3 (for $P = 2$):
     - At $n = 2$: the 2-state self-stabilizing algorithm `twoStateSyncAlg` (`Fin 2`,
       $|\mathcal{Q}| = 2 < 2 + 1$) solves $\mathcal{C}^*_{\le 2}$
       (`twoStateSyncAlg_solvesStaticSyncLe_two`, refutation
       `not_self_stabilizing_card_ge_n_add_one_at_two`).
     - At $n = 3$: the 3-state self-stabilizing algorithm `threeStateSyncAlg` (`Fin 3`,
       $|\mathcal{Q}| = 3 < 3 + 1$) solves $\mathcal{C}^*_{\le 3}$
       (`threeStateSyncAlg_solvesStaticSyncLe_three`, refutation
       `not_self_stabilizing_card_ge_n_add_one_at_three`).
     - The universal claim is refuted in `not_forall_self_stabilizing_card_ge_n_add_one`.
   - Applying the paper's exact directed-ring argument with the valid second-order period bound
     $L \le |\mathcal{Q}|^2$ yields the repaired lower bound $|\mathcal{Q}|^2 \ge n + 1$
     (`self_stabilizing_card_sq_ge` and `self_stabilizing_enatCard_sq_ge`), which is consistent
     with both counterexamples ($2^2 = 4 \ge 3$ and $3^2 = 9 \ge 4$). No other theorem in the
     paper depends on Theorem 3.

2. **Intermediate prime-counting estimate in the proof of Theorem 7 (`main.tex:1173-1174`, `arXiv:2411.10289`)**:
   - To derive Equation (6) ($\log k^! \le 1.11 \, k$, `main.tex:1159`), the proof cites the
     intermediate bound $\pi(k) \le 1.11 \, k / \log k$ (`main.tex:1174`). That intermediate
     bound fails at $k = 113$, where $\pi(113) = 30 > 1.11 \cdot 113 / \log 113 \approx 26.53$;
     this is witnessed in `primeCounting_113_gt_chebyshev_111`.
   - Equation (6) ($\log k^! = \psi(k) \le 1.11 \, k$) and Theorem 7 (`thm:lb`) both hold
     unconditionally for all $k \in \mathbb{N}$ and all $n \ge 1, P > 1$. Our formalization
     proves Equation (6) directly (`log_lcmUpto_le`, `psi_le_111_mul`) using Hanson's
     Sylvester-sequence factorial divisibility combined with Mathlib's Stirling bounds for
     $k \ge 1000$ and direct kernel verification of $k^! \le 3^k$ for $k \le 1000$, and then
     derives Theorem 7 verbatim (`dynamic_diffusive_sync_card_lower_bound`,
     `dynamic_diffusive_sync_card_lower_bound_int`, `dynamic_diffusive_sync_enatCard_lower_bound`).
