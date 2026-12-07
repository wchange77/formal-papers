# Formalization of *On Some Fundamental Problems for Multi-Agent Systems Over Multilayer Networks* (`arXiv:2503.12684`)

This directory contains a complete Lean 4 formalization of all definitions, lemmas, propositions,
theorems, and corollaries in *On Some Fundamental Problems for Multi-Agent Systems Over Multilayer
Networks* (`arXiv:2503.12684`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *On Some Fundamental Problems for Multi-Agent Systems Over Multilayer Networks*
- **Author(s)**: Daniel J. Rosenkrantz, Madhav V. Marathe, Zirou Qiu, S. S. Ravi, Richard E. Stearns
- **Copyright**: \copyrightyear{2025}
- **Source**: https://arxiv.org/abs/2503.12684 (`arXiv:2503.12684`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2503_12684.lean` — Root module re-exporting all seven submodules.
- `Papers/arxiv_2503_12684/Defs.lean` — Core definitions of multilayer synchronous dynamical systems
  (`MSyDS`), closed neighborhoods, symmetric and threshold local functions, `OR`/`AND`/`XOR`/`NOR`
  and symmetric master functions, negative thresholds, phase-space cycles, and system/node
  equivalence.
- `Papers/arxiv_2503_12684/PhaseSpace.lean` — Phase-space cycle constructions and proofs of
  **Theorems 3.1, 3.2, and 3.3**.
- `Papers/arxiv_2503_12684/Expressive.lean` — Expressive-power results: **Proposition 6.1**,
  **Theorem 6.2**, and **Proposition 7.1**.
- `Papers/arxiv_2503_12684/EquivalenceLemmas.lean` — Anchored-layer profile characterization for
  Theorem 5.1, plus **Lemma 5.2** and **Lemma 5.3**.
- `Papers/arxiv_2503_12684/EncodedMSyDS.lean` — Concrete finite representations (`ThresholdLayerSpec`,
  `ThresholdPairInstance`, `SymmetricLayerSpec`, `SymmetricPairInstance`), binary encodings via
  `enc_structure`, semantic bridges to `MSyDS`, and polynomial-time evaluation primitives in
  `CslibFrontier`'s multi-tape Turing machine complexity framework.
- `Papers/arxiv_2503_12684/Complexity.lean` — **Theorem 4.1**: `NP`-completeness of the threshold/`OR`
  MSyDS inequivalence problem, both in general and restricted to instances satisfying conditions
  (i)–(v).
- `Papers/arxiv_2503_12684/SpecialAlgorithms.lean` — Polynomial-time decision procedures in
  `Cslib.Complexity.P` for **Theorem 5.1**, **Theorem 5.4(a)–(b)**, and **Corollary 5.5** (`OR` and
  `AND` cases).

## Source-to-Lean Correspondence

| Paper Result (`arXiv:2503.12684`) | Lean Declaration (`namespace Papers.arxiv_2503_12684`) | Module |
| :--- | :--- | :--- |
| Section 2.1–2.2 (`pre.tex:16-288`): MSyDS, local/master functions, phase space, equivalence | `MSyDS`, `closedNbr`, `closedNbrCount`, `thresholdFn`, `IsSymmetricLocal`, `orMaster`, `andMaster`, `xorMaster`, `norMaster`, `IsSymmetricMaster`, `MSyDS.phaseSpace`, `MSyDS.Equivalent`, `MSyDS.NodeEquivalent`, `MSyDS.IsCycle` | `Defs.lean` |
| Theorem 3.1 (`thm:unary-cycles`, `phase.tex:16-24`) | `exists_twoLayer_unaryCycle` | `PhaseSpace.lean` |
| Theorem 3.2 (`thm:two_layers_exponential_cycles`, `phase.tex:53-81`) | `exists_twoLayer_exponential_cycle`, `twoLayerCounterSystem_isCycle`, `primorialUnion_hasCycle`, `primorialUnion_subexponential` | `PhaseSpace.lean` |
| Theorem 3.3 (`thm:exponential-cycles`, `phase.tex:87-92`) | `exists_singleCycle_twoPow` | `PhaseSpace.lean` |
| Theorem 4.1 (`thm:inequiv_NPcomplete`, `complexity.tex:9-17`) | `restrictedThresholdOrInequiv_npComplete`, `thresholdOrInequiv_npComplete`, `polyTimeReducible_threeSAT_restrictedThresholdOrInequiv` | `Complexity.lean` |
| Theorem 5.1 (`thm:fixed_number_layers`, `special.tex:60-65`) | `fixedLayerSymmetricEquiv_mem_P`, `nodeEquivalent_iff_forall_profile_eq` | `SpecialAlgorithms.lean`, `EquivalenceLemmas.lean` |
| Lemma 5.2 (`lem:max_threshold`, `special.tex:179-186`) | `inequivalent_iff_exists_witness_hammingWeight_le` | `EquivalenceLemmas.lean` |
| Lemma 5.3 (`lem:max_negative_threshold`, `special.tex:226-233`) | `inequivalent_iff_exists_witness_zeroWeight_le` | `EquivalenceLemmas.lean` |
| Theorem 5.4(a) (`thm:bounded_threshold`, `special.tex:241-245`) | `boundedThresholdOrEquiv_mem_P` | `SpecialAlgorithms.lean` |
| Theorem 5.4(b) (`thm:bounded_threshold`, `special.tex:247-251`) | `boundedNegThresholdAndEquiv_mem_P` | `SpecialAlgorithms.lean` |
| Corollary 5.5 (`thm:bounded_node_degree`, `special.tex:270-275`) | `boundedDegreeThresholdOrEquiv_mem_P`, `boundedDegreeThresholdAndEquiv_mem_P` | `SpecialAlgorithms.lean` |
| Proposition 6.1 (`pro:single_layer`, `expressive.tex:9-11`) | `exists_equivalent_singleLayer` | `Expressive.lean` |
| Theorem 6.2 (`thm:layer_hierarchy`, `expressive.tex:62-73`) | `layer_hierarchy` | `Expressive.lean` |
| Proposition 7.1 (`pro:msyds_for_syds`, `future.tex:22-28`) | `exists_equivalent_kLayer_of_singleLayer`, `exists_equivalent_kLayer_of_singleLayer_id` | `Expressive.lean` |

## Upstream Libraries Reused

- **Cslib / CslibFrontier**: `Cslib.Complexity.P`, `Cslib.Complexity.NP`,
  `Cslib.Complexity.NPComplete`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.ThreeSAT`,
  `Cslib.Complexity.threeSAT_npComplete`, `Cslib.Logic.PL.CNF`, `CNF.compact`, `List.listsUpTo`,
  `Turing.MultiTapeTM.ComputableInPolyTime`, `enc_structure`, and polynomial-time combinators
  (`encUnary`, `encBool`, `encBits`, `encPair`, `encList`, `decide_mem`, `countPWithInput`, etc.).
- **Mathlib**: `SimpleGraph`, `SimpleGraph.degree`, `SimpleGraph.neighborFinset`, `Fintype`,
  `Finset`, `Nat.nth Nat.Prime`, `Polynomial`.

## Formalization Notes

1. **Asymptotics of the primorial-union proof in Theorem 3.2 (`phase.tex:53-81`)**:
   In the proof of Theorem 3.2 (`phase.tex:58-81`), the disjoint union $\Sigma_q$ of the $q$
   two-layer systems $\mathcal{S}_{p_1 - 1}, \dots, \mathcal{S}_{p_q - 1}$ has
   $N_q = \sum_{j=1}^q (p_j - 1) = \Theta(q^2 \log q)$ nodes and a cycle of length
   $L_q = \prod_{j=1}^q p_j = e^{\Theta(q \log q)}$. Expressed as a function of $N_q$, this yields
   super-polynomial subexponential growth $L_q = e^{\Theta(\sqrt{N_q \log N_q})} = 2^{o(N_q)}$,
   rather than a strictly exponential lower bound $2^{\Omega(N_q)}$. We formalize:
   - the paper's primorial-union system itself (`Papers.arxiv_2503_12684.primorialUnion_hasCycle`),
   - a formal proof that its cycle length is subexponential in its node count
     (`Papers.arxiv_2503_12684.primorialUnion_subexponential`: for every integer $K \ge 1$, there
     exists $Q$ such that for all $q \ge Q$, $L_q^K < 2^{N_q}$), and
   - an alternative self-contained two-layer threshold/`XOR` ripple-carry counter construction
     (`Papers.arxiv_2503_12684.twoLayerCounterSystem_isCycle`,
     `Papers.arxiv_2503_12684.exists_twoLayer_exponential_cycle`) proving the statement of
     Theorem 3.2 unconditionally with a genuinely exponential cycle length
     $L = 4 \cdot 2^{\lfloor n/12 \rfloor} \ge 2^{\lfloor n/12 \rfloor}$ for all $n \ge 12$.

2. **Literal deduplication and variable compaction in Theorem 4.1 (`complexity.tex:28-61`)**:
   In `Cslib.Logic.PL.CNF`, clauses are represented as lists of literals (`Clause ℕ = List (ℕ × Bool)`)
   whose variable indices may be arbitrary natural numbers and may repeat within a clause. The
   reduction `threeSATToMSyDS` first applies `CNF.compact` to normalize variable indices into
   `0 .. vars.length - 1` (using `n = max 2 φ.vars.length` to match the paper's $n \ge 2$ step)
   and deduplicates complement-literal nodes per clause via `clauseComplementNodes` so that each
   clause star graph `G_3^j` has simple-graph degree matching its threshold. Non-3CNF formulas are
   mapped to the restricted equivalent instance for `[[]]`.

3. **Negative thresholds and unbounded thresholds in Lemma 5.3 & Corollary 5.5 (`special.tex:17-22, 226-275`)**:
   The negative threshold of a local function with degree $\delta$ and threshold $t$ is formalized
   via truncated natural subtraction `negativeThreshold δ t = δ + 2 - t`, which equals $\delta - t + 2$
   whenever $t \le \delta + 2$ and $0$ when $t > \delta + 2$ (a constant-0 local function that needs
   $0$ zeros to output $0$). For Corollary 5.5 (`OR` case), raw thresholds in an input instance on a
   graph of maximum degree $\Delta$ may exceed $\Delta + 2$; because every closed neighborhood has
   size at most $\Delta + 1$, replacing $t$ by $\min(t, \Delta + 2)$ preserves the threshold local
   function identically (`thresholdFn_eq_min_of_degree_le`), reducing directly to Theorem 5.4(a)
   with bound $\Delta + 2$.
