# Finite Time Privacy Preserving Quantized Average Consensus with Transmission Stopping (`arXiv:2207.08244v1`)

## Source & Attribution

- **Title**: *Finite Time Privacy Preserving Quantized Average Consensus with Transmission Stopping*
- **Author(s)**: Apostolos I. Rikos, Christoforos N. Hadjicostis, Karl H. Johansson
- **Copyright**: Copyright © 2022 Apostolos I. Rikos, Christoforos N. Hadjicostis, Karl H. Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08244 (`arXiv:2207.08244v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This directory formalizes `arXiv:2207.08244v1` (`main.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using the shared `Digraph` carriers from `Mathlib.Combinatorics.Digraph.Basic` and `PaperLib.Combinatorics.Digraph.{Basic,Connectivity,Isoperimetry}`.

All well-posed definitions, Algorithm 1 / Algorithm 1.A, Definition 1, Figure 1 non-vacuity, invariants, Lemma 1, qualitative finite-time convergence and transmission stopping in Theorem 1, repaired Lemma 2, and the repaired stabilization denominator identity (Eq. (2)) are formalized and proved. However, two headline quantitative/topological claims in `arXiv:2207.08244v1`—the explicit polynomial step bound $1 + \mathcal{D}_{\max}^+ + n^2 + (n - 1)m^2$ in Theorem 1 and the topological sufficiency condition in Proposition 1—are mathematically false on valid problem instances and are formally disproved by machine-checked counterexamples rather than proved. Discrepancies and counterexamples are documented in [Formalization Notes](#formalization-notes).

## Refuted Key Results

- **Theorem 1 polynomial convergence-time bound (`main.tex:663-667`, `arXiv:2207.08244v1`)**:
  The claimed polynomial iteration upper bound $1 + \mathcal{D}_{\max}^+ + n^2 + (n - 1)m^2$ is refuted under standard Lean axioms by `Papers.arxiv_2207_08244.theorem1_poly_bound_counterexample` (a 35-node, 51-arc loopless strongly connected digraph with valid private substates and $\mathcal{D}_{\max}^+ = 2$, where the claimed bound equals $89{,}662$ while consensus is not reached at any $k \le 89{,}662$, proved to fail through $k = 98{,}325$ before eventual consensus at $98{,}377$ steps). See [Formalization Notes](#formalization-notes).
  Downstream results not formalized (depend on refuted Theorem 1 polynomial step bound): None (qualitative finite-time quantized average consensus and transmission stopping in Theorem 1 do not depend on the polynomial bound and are proved unconditionally in `Papers.arxiv_2207_08244.algo_converges_and_stops` and `Papers.arxiv_2207_08244.algo_converges_and_stops_of_substates`).

- **Proposition 1 topological privacy condition (`main.tex:776-780`, `arXiv:2207.08244v1`)**:
  The claim that a node $v_j \in \mathcal{V}_p$ preserves privacy under Definition 1 whenever it has at least one in- or out-neighbor $v_\ell \in \mathcal{V}_p$ is refuted under standard Lean axioms by `Papers.arxiv_2207_08244.prop_one_counterexample_in_neighbor` (4-node cycle with nonempty $\mathcal{V}_n$, where node $1 \in \mathcal{V}_p$ has in-neighbor $0 \in \mathcal{V}_p$) and `Papers.arxiv_2207_08244.prop_one_counterexample_out_neighbor` (3-node cycle, where $0 \in \mathcal{V}_p$ has out-neighbor $1 \in \mathcal{V}_p$ and $1 \in \mathcal{V}_p$ has in-neighbor $0 \in \mathcal{V}_p$, yet neither preserves privacy). See [Formalization Notes](#formalization-notes).
  Downstream results not formalized (depend on refuted Proposition 1): None (no subsequent theorem or corollary in `arXiv:2207.08244v1` depends on Proposition 1; Section V contains empirical Monte-Carlo simulations and Section VI contains prose conclusions).

## Repaired Local Discrepancies

- **Stabilization denominator factor Eq. (2) (`main.tex:354-355`)**:
  Refuted literally (`Fin 2` counterexample `Papers.arxiv_2207_08244.eq_alpha_z_y_counterexample`, where $z_j^s = 6$ fails $z_j^s = 2/\alpha$ for $\alpha \in \mathbb{N}$) and repaired in `Papers.arxiv_2207_08244.eq_alpha_z_y_at_stabilization` ($c \cdot z_j^s = n(\mathcal{D}_{\max}^+ + 2)$ and $c \cdot y_j^s = (\mathcal{D}_{\max}^+ + 2)\sum_l y_l[0]$ for $c \ge 1$ active leading-mass nodes, implying Eq. (3)).
- **Lemma 2 (`main.tex:640-644`)**:
  Counterexample at $k_0 = 0$ (`Papers.arxiv_2207_08244.second_lemma_counterexample_at_zero`) showing `k₀ ≥ D.maxOutDegree + 1` is required so all substate injections have finished, together with exact bounds $k \ge k_0 + 1$ (no Event Trigger Condition 2) and $k \ge k_0 + |\mathcal{V}|$ (broadcast completion and full silence `IsSilent`) in `Papers.arxiv_2207_08244.second_lemma_repaired`.

## Module Map

- `Papers/arxiv_2207_08244.lean`: Top-level umbrella re-exporting all submodules below.
- `Papers/arxiv_2207_08244/Defs.lean`: Graph setup (`OutOrder`, `rrNext`, reusing `Digraph.maxOutDegree`), substate admissibility (`IsValidSubstates`, `IsValidPrivateSubstates`, `exists_validPrivateSubstates`), Algorithm 1 & 1.A (`AlgoState`, `algoStep`, `algoExec`), `IsLeadingMass`, `HasReachedConsensus`, `IsSilent`, `PreservesPrivacy`, and Figure 1 non-vacuity (`figOne_nonVacuous`).
- `Papers/arxiv_2207_08244/Invariants.lean`: Step invariants, mass conservation (`sum_yPost_eq`, `sum_zPost_eq`), broadcast frontier propagation (`broadcast_frontier_from_zero`), and Lemma 1 (`before_second_lemma_sharp`, `before_second_lemma`).
- `Papers/arxiv_2207_08244/LemmaTwo.lean`: `k₀ = 0` counterexample (`second_lemma_counterexample_at_zero`), sharp factor relation (`eq_alpha_z_y_relation_of_all_leading`), and repaired Lemma 2 (`second_lemma_repaired`).
- `Papers/arxiv_2207_08244/Convergence.lean`: Monotone leading-mass merging, finite-time consensus and transmission stopping (`algo_converges_and_stops_of_substates`, `algo_converges_and_stops`), stabilized factor identity (`eq_alpha_z_y_at_stabilization`), and `Fin 2` counterexample to Eq. (2) (`eq_alpha_z_y_counterexample`).
- `Papers/arxiv_2207_08244/PrivacyDisproof.lean`: Cycle-extraction lemmas and counterexamples refuting Proposition 1 (`prop_one_counterexample_in_neighbor`, `prop_one_counterexample_out_neighbor`).
- `Papers/arxiv_2207_08244/BoundTrace.lean`: 35-node binary-counter digraph (`counterDigraph`), valid private assignment (`counter_isValidAssignment`), computable trace evaluator (`fastExec`), and step-57 verification (`fastExec_57`, `fastExec_not_cons_le_57`).
- `Papers/arxiv_2207_08244/BoundSimulation.lean`: Simulation equivalence (`toAlgoState_fastExec`) linking `fastExec` to `algoExec` on `counterDigraph`.
- `Papers/arxiv_2207_08244/Disproofs.lean`: Binary-counter invariant (`CounterPhase`, `counterPhase_run`) and disproof of Theorem 1's polynomial step bound (`theorem1_poly_bound_counterexample`).

## Source Notes

- **Figures & Empirical/Prose Sections**: Figure 1 (`main.tex:317-324`) is formalized as `Papers.arxiv_2207_08244.figOne_nonVacuous`. Section V (`Simulation Results`, Figures 2–3, `main.tex:828-963`) reports numerical Monte-Carlo averages over 1,000 random digraphs and Section VI (`Conclusions`, `main.tex:965-985`) summarizes results in prose without formal theorems.

## Formalization Notes

This document records mathematical statement discrepancies and refuted claims identified during the Lean 4 formalization of Apostolos I. Rikos, Christoforos N. Hadjicostis, and Karl H. Johansson, *"Finite Time Privacy Preserving Quantized Average Consensus with Transmission Stopping"* (`arXiv:2207.08244v1`, `main.tex`). All counterexamples and repaired statements below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2207_08244`.

### 1. Stabilization Denominator Factor Eq. (2) (`main.tex:354-355`, `arXiv:2207.08244v1`) — Repaired

- **Source statement (Eq. (2))**: After finite-time stabilization $k \ge k_0$, the state variables of every node $v_j \in \mathcal{V}$ satisfy
  $$y_j^s[k] = \frac{\sum_{l=1}^n y_l[0]}{\alpha}, \qquad z_j^s[k] = \frac{n}{\alpha}$$
  for some $\alpha \in \mathbb{N}$ (implying in particular that $z_j^s[k]$ divides $n$ and $z_j^s[k] \le n$).
- **Discrepancy**: Each node $v_j$ decomposes its initial mass into $\mathcal{D}_{\max}^+ + 2$ integer-weight substates with $u_j^z[s] = 1$ for $0 \le s \le \mathcal{D}_{\max}^+ + 1$, so the total conserved $z$-mass in the network is $n(\mathcal{D}_{\max}^+ + 2)$ rather than $n$. When $c \ge 1$ nodes jointly hold equal leading masses at stabilization, each leading mass satisfies $c \cdot z_j^s[k] = n(\mathcal{D}_{\max}^+ + 2)$. Whenever $c < \mathcal{D}_{\max}^+ + 2$ (for instance $c = 1$), $z_j^s[k] > n$, so no $\alpha \in \mathbb{N}$ satisfies $z_j^s[k] = n / \alpha$.
- **Counterexample**: `Papers.arxiv_2207_08244.eq_alpha_z_y_counterexample` (`Convergence.lean`) exhibits a strongly connected 2-node digraph (`Fin 2`, $\mathcal{D}_{\max}^+ = 1$) with a valid privacy-preserving substate assignment where Algorithm 1 stabilizes for all $k \ge 6$ with $z_j^s[k] = 6$ for every $j \in \mathrm{Fin}\, 2$ ($c = 1$, $1 \cdot 6 = 2 \cdot (1 + 2)$), for which no $\alpha \in \mathbb{N}$ with $\alpha > 0$ gives $6 = 2 / \alpha$.
- **Repair**: `Papers.arxiv_2207_08244.eq_alpha_z_y_at_stabilization` (and `eq_alpha_z_y_at_stabilization_of_substates` in `Convergence.lean`) proves the exact conserved-factor identity $c \cdot z_j^s[k] = |\mathcal{V}| (\mathcal{D}_{\max}^+ + 2)$ and $c \cdot y_j^s[k] = (\mathcal{D}_{\max}^+ + 2) \sum_{l \in \mathcal{V}} y_l[0]$ for $c = |\{j \in \mathcal{V} \mid z_j[k] > 0\}| \ge 1$, which still implies the exact consensus ratio $q_j^s[k] = (\sum_l y_l[0]) / |\mathcal{V}|$ of Eq. (3).

### 2. Lemma 2 Injection Guard and Step Bounds (`main.tex:640-644`, `arXiv:2207.08244v1`) — Repaired

- **Source statement (Lemma 2)**: If, during time step $k_0$ of Algorithm 1, the mass variables of every node $v_j$ with nonzero mass fulfill Eq. (5) and Eq. (6) (all nonzero masses are leading masses), then Event Trigger Conditions 2 never hold again for $k \ge k_0$, and broadcasts proceed for at most $n - 1$ time steps before ceasing.
- **Discrepancy**:
  1. For $k_0 \le \mathcal{D}_{\max}^+$, nodes still have substate counter $s_j \le \mathcal{D}_{\max}^+ + 1$ and $u_j^z[s_j] = 1$, forcing $M\_tr_j = 1$ regardless of Event Trigger Conditions 3. Consequently, nonzero masses can transmit, merge, and trigger Event Trigger Conditions 2 at steps $k > k_0$ even when every nonzero mass at $k_0$ is already leading.
  2. Even when $k_0 \ge \mathcal{D}_{\max}^+ + 1$: if a leading mass was newly formed at step $k_0$ via reception and merging (`Event Trigger Conditions 2` holding at $k_0$ itself), then Event Trigger Conditions 2 fail from step $k_0 + 1$ onward (rather than at $k_0$), and broadcast propagation + silencing across a general strongly connected $n$-node digraph completes by $k \ge k_0 + n$ (at $k_0 + n - 1$, a node newly updating its state still executes `if S_br_j = 1` in Iteration Step 6).
- **Counterexample**: `Papers.arxiv_2207_08244.second_lemma_counterexample_at_zero` (`LemmaTwo.lean`) constructs a bidirectional 2-node cycle (`Fin 2`, $\mathcal{D}_{\max}^+ = 1$) with valid private assignment where all nonzero masses at $k_0 = 0$ are leading, yet Event Trigger Conditions 2 hold at $k = 1$ and the network is not silent at $k = 1 \ge n - 1$ (because mass transmission occurs).
- **Repair**: `Papers.arxiv_2207_08244.second_lemma_repaired` (`LemmaTwo.lean`) adds the sharp hypothesis $\mathcal{D}_{\max}^+ + 1 \le k_0$ and proves that for every $k \ge k_0$ no mass transmission (`mTrFlag`) occurs, Event Trigger Conditions 2 never hold for $k \ge k_0 + 1$, and consensus together with full transmission silence (`IsSilent`) holds for all $k \ge k_0 + |\mathcal{V}|$.

### 3. Theorem 1 Polynomial Convergence-Time Bound (`main.tex:663-667`, `arXiv:2207.08244v1`) — Polynomial Bound Refuted

- **Source statement (Theorem 1)**: On a strongly connected digraph with $n = |\mathcal{V}|$ nodes, $m = |\mathcal{E}|$ edges, and maximum out-degree $\mathcal{D}_{\max}^+$, Algorithm 1 reaches quantized average consensus after $k_0 \le 1 + \mathcal{D}_{\max}^+ + n^2 + (n - 1) m^2$ steps and ceases transmissions thereafter.
- **Discrepancy**: While qualitative finite-time convergence and transmission stopping do hold unconditionally (proved in `Papers.arxiv_2207_08244.algo_converges_and_stops`), the polynomial upper bound $1 + \mathcal{D}_{\max}^+ + n^2 + (n - 1) m^2$ is false. In Algorithm 1, round-robin outgoing edge pointers `rrPtr` advance at a node whenever a mass arrives and triggers `mTrFlag = 1`; moreover, a follower mass is delayed whenever a node encounters `Event Trigger Conditions 3`, which fails only for the leading mass, whereas round-robin cycling allows a single follower mass to trace an exponential sequence of cycle traversals simulating a binary counter before colliding with the leading mass.
- **Counterexample**: `Papers.arxiv_2207_08244.theorem1_poly_bound_counterexample` (`Disproofs.lean`, backed by `BoundTrace.lean` and `BoundSimulation.lean`) constructs a 35-node, 51-arc loopless strongly connected digraph ($\mathcal{D}_{\max}^+ = 2$, $\mathcal{V}_p = \{j \mid 2 \le j\}$, $\mathcal{V}_c = \{0\}$, $\mathcal{V}_n = \{1\}$) with a valid private assignment where:
  - $1 + \mathcal{D}_{\max}^+ + n^2 + (n - 1)m^2 = 1 + 2 + 35^2 + 34 \cdot 51^2 = 89{,}662$,
  - nodes $\{1, \dots, 15\}$ form a 15-bit round-robin binary counter cycling through $32{,}760$ increments from state `bits = 7` at step `57` through step `98,325` (`CounterPhase`) before the follower mass merges with the leading mass (reaching consensus and silence at step `98,377`), and
  - node $0$ does not hold the network average $1000 / 35$ at any step $k \le 89{,}662$ (specifically, $\neg\,\mathrm{HasReachedConsensus}$ for all $k \le 89{,}662$).

### 4. Proposition 1 Topological Condition for Privacy (`main.tex:776-780`, `arXiv:2207.08244v1`) — Refuted

- **Source statement (Proposition 1)**: On a strongly connected digraph with valid substate choices satisfying Eq. (4a)–(4e), curious nodes $v_c \in \mathcal{V}_c$ cannot identify $y_j[0]$ of $v_j \in \mathcal{V}_p$ (under Definition 1) as long as $v_j$ has at least one in- or out-neighbor $v_\ell \in \mathcal{V}_p$.
- **Discrepancy**: Having an in- or out-neighbor in $\mathcal{V}_p$ does not prevent curious nodes in $\mathcal{V}_c$ from uniquely determining $y_j[0]$ from observed messages and states along directed cycles, even when $\mathcal{V}_p$, $\mathcal{V}_c$, and $\mathcal{V}_n$ are all nonempty. Specifically, on a directed cycle where node $1 \in \mathcal{V}_p$ has in-neighbor $0 \in \mathcal{V}_p$ and out-neighbor $2 \in \mathcal{V}_c$, node $2$ directly receives $y_1^s[0] = u_1^y[0]$ at $k = 0$, the mass sent by $1$ at $k = 0$ (whose value determines $u_1^y[0] + u_1^y[1]$), and the mass/state arriving from $1$ at step $k = 2$ (whose value fixes $u_0^y[0] + u_0^y[1] + u_1^y[2]$), while $0$'s broadcast at $k = 0$ and mass transmission at $k = 0$ allow $2$ to isolate $u_1^y[0] + u_1^y[1] + u_1^y[2] = 3 y_1[0]$ and hence exact $y_1[0]$. On a 3-cycle `0 → 1 → 2 → 0` ($\mathcal{V}_p = \{0, 1\}$, $\mathcal{V}_c = \{2\}$), conservation of the eventual average fixes $y_0[0]$ as well, so neither node $0$ (which has out-neighbor $1 \in \mathcal{V}_p$) nor node $1$ (which has in-neighbor $0 \in \mathcal{V}_p$) preserves privacy.
- **Counterexamples**:
  - `Papers.arxiv_2207_08244.prop_one_counterexample_in_neighbor` (`PrivacyDisproof.lean`): 4-node directed cycle (`Fin 4`, $\mathcal{V}_p = \{0, 1\}$, $\mathcal{V}_c = \{2\}$, $\mathcal{V}_n = \{3\}$ all nonempty), node $1 \in \mathcal{V}_p$ has in-neighbor $0 \in \mathcal{V}_p$, yet $\neg\,\mathrm{PreservesPrivacy}\,\dots\,1$.
  - `Papers.arxiv_2207_08244.prop_one_counterexample_out_neighbor` (`PrivacyDisproof.lean`): 3-node directed cycle (`Fin 3`, $\mathcal{V}_p = \{0, 1\}$, $\mathcal{V}_c = \{2\}$), $0 \in \mathcal{V}_p$ has out-neighbor $1 \in \mathcal{V}_p$ and $1 \in \mathcal{V}_p$ has in-neighbor $0 \in \mathcal{V}_p$, yet $\neg\,\mathrm{PreservesPrivacy}\,\dots\,0$ and $\neg\,\mathrm{PreservesPrivacy}\,\dots\,1$.
