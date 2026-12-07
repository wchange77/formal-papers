# Sinkless Orientation Made Simple

Lean 4 formalization of *Sinkless Orientation Made Simple* (`arXiv:2108.02655`), proving an
exponential separation between the deterministic `LOCAL` and deterministic `SLOCAL` models for the
sinkless orientation problem:

- **Lower bound (Theorems 1 & 3):** every deterministic `LOCAL` (and supported `LOCAL`) algorithm
  solving sinkless orientation requires locality $\Omega(\log n)$.
- **Upper bound (Theorem 2):** there exists a deterministic single-step `SLOCAL` algorithm solving
  sinkless orientation with locality $O(\log \log n)$.

All compiled definitions, lemmas, and theorems from `main.tex` are
proved in `namespace Papers.arxiv_2108_02655` unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with two minor statement-level boundary refinements
documented together with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Sinkless Orientation Made Simple*
- **Author(s)**: Alkida Balliu, Janne H. Korhonen, Fabian Kuhn, Henrik Lievonen, Dennis Olivetti, Shreyas Pai, Ami Paz, Joel Rybicki, Stefan Schmid, Jan Studený, Jukka Suomela, Jara Uitto
- **Copyright**: \Copyright{Alkida Balliu, Janne H.\ Korhonen, Fabian Kuhn, Henrik Lievonen, Dennis Olivetti, Shreyas Pai, Ami Paz, Joel Rybicki, Stefan Schmid, Jan Studený, Jukka Suomela, and Jara Uitto}
- **Source**: https://arxiv.org/abs/2108.02655 (`arXiv:2108.02655`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2108_02655` | Public umbrella re-exporting all submodules |
| `Papers.arxiv_2108_02655.Defs` | Sinkless orientation, `LOCAL`, supported `LOCAL`, bipartite supported `LOCAL`, and `SLOCAL` models |
| `Papers.arxiv_2108_02655.GlobalOrient` | Section 1.1 global orientation, rooted BFS orientation, and cycle-directed orientation |
| `Papers.arxiv_2108_02655.HighGirth` | Self-contained existence of 5-regular bipartite graphs of arbitrarily high girth |
| `Papers.arxiv_2108_02655.LowerBound` | Lemma 1 (`round_elimination`), `K_{5,5}` boundary witness, Lemma 2, Theorem 3, and Theorem 1 |
| `Papers.arxiv_2108_02655.HighDegree` | Lemma 3: greedy high-degree sinkless orientation on multigraphs |
| `Papers.arxiv_2108_02655.SlocalComposition` | Lemma 5: single-step `SLOCAL` composition with locality $T_{\mathcal{A}} + 2 T_{\mathcal{B}}$ |
| `Papers.arxiv_2108_02655.Clustering` | Two-step `SLOCAL` clustering in $G^{2T}$ and Lemma 4 (low-degree clusters) |
| `Papers.arxiv_2108_02655.InterCluster` | Step 2: `SLOCAL` inter-cluster high-degree orientation on the virtual cluster multigraph |
| `Papers.arxiv_2108_02655.UpperBound` | Step 3 intra-cluster orientation, complete `SLOCAL` algorithm, Theorem 2, and `K_4`/`LOCAL` witnesses |

## Formalized Results

All identifiers below live in `namespace Papers.arxiv_2108_02655`.

| Paper item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Section 1.1 (`main.tex:75-76`) | `exists_global_sinkless_orientation`, `globalSinklessOrient_valid` | Every finite graph admits a sinkless orientation |
| Theorem 1 (``, `main.tex:123-125, 250-253`) | `local_lower_bound`, `local_lower_bound_explicit`, `globalLocalAlgorithm_solves` | Deterministic `LOCAL` locality is $\Omega(\log n)$ (explicitly $\ge \frac{1}{14}\log n$ for $n \ge 1024$; inhabited at locality $n$) |
| Theorem 2 (``, `main.tex:126-128, 368-372`) | `slocal_upper_bound`, `slocal_upper_bound_explicit`, `sinklessSlocalAlgorithm_solves` | Deterministic `SLOCAL` locality is $O(\log\log n)$ (explicitly $\le 144\log\log n$ for $n \ge 16$) |
| Lemma 1 (``, `main.tex:189-192`) | `round_elimination`, `lemma_re_literal_bound_counterexample` | Round elimination $T \to T - 1$ for $0 < T$ and $2T + 2 < g$ (see Formalization Notes) |
| Lemma 2 (``, `main.tex:224-226`) | `no_zero_locality_bipartite` | No locality-$0$ bipartite supported `LOCAL` algorithm exists on any 5-regular bipartite graph |
| Theorem 3 (``, `main.tex:236-238`) | `supported_local_lower_bound`, `supported_local_lower_bound_explicit` | Deterministic supported `LOCAL` locality is $\Omega(\log n)$ (uses `exists_fiveRegular_bipartite_le_egirth`) |
| Lemma 3 (Section 3.1, `main.tex:281-283`) | `greedyHighDegreeOrient_valid`, `greedyHighDegreeOrient_valid_degreeBound` | Greedy sequential algorithm solves high-degree sinkless orientation on multigraphs |
| Lemma 4 (Section 3.2, `main.tex:328-330`) | `low_degree_cluster_cycle_or_degree_le_two`, `low_degree_cluster_cycle_or_degree_one_or_two`, `isolated_low_degree_cluster_witness` | Every low-degree cluster contains a cycle or a vertex of degree $\le 2$ (degree $1$ or $2$ when minimum degree $\ge 1$) |
| Lemma 5 (``, `main.tex:350-366`) | `slocalCompose_locality`, `slocalCompose_equiv`, `slocalCompose_solves` | Two-step `SLOCAL` composition achieves locality $T_{\mathcal{A}} + 2 T_{\mathcal{B}}$ |

## Formalization Notes

1. **Girth threshold in Lemma 1 (``, `main.tex:189-192, 206`, `arXiv:2108.02655`):**
   Lemma 1 states $0 < T < g / 2$ and claims at `main.tex:206` that $B(v, T) \cap B(v', T) = B(u, T - 1)$
   for distinct neighbors $v, v'$ of $u$. Because a bipartite graph has even girth $g = 2k$, the value
   $T = k - 1$ satisfies $0 < T < g / 2$ yet $2T + 2 = g$, so two neighbors $v, v'$ of $u$ can share a
   common path of length $2T$ avoiding $u$ and their radius-$T$ balls can intersect outside $B(u, T - 1)$.
   Concretely, on $K_{5,5}$ (5-regular, bipartite, girth $g = 4$, $T = 1 < 4 / 2$), every active
   vertex's radius-$1$ ball sees the entire graph, yielding a locality-$1$ bipartite supported `LOCAL`
   algorithm while Lemma 2 rules out any locality-$0$ algorithm. This counterexample to the literal
   inequality $0 < T < g / 2$ is formalized in `Papers.arxiv_2108_02655.lemma_re_literal_bound_counterexample`
   (alongside `completeBipartiteFive_props` and `exists_bipartite_locality_one_completeBipartiteFive`).
   Tightening the girth condition to the sharp threshold $(2T + 2 : \mathbb{N}_\infty) < \mathrm{egirth}(G)$
   restores the disjointness property (`inter_ballEdges_subset_of_lt_egirth`) and yields `round_elimination`,
   from which Theorems 1 and 3 follow with no change to the $\Omega(\log n)$ bound.

2. **Isolated vertices in Lemma 4 (Section 3.2, `main.tex:328-330`, `arXiv:2108.02655`):**
   Lemma 4 states that a low-degree cluster $C_v$ contains either a cycle or a node of degree $1$ or $2$,
   whereas the Section 3 roadmap (`main.tex:263`) states "degree at most two" and the proof
   (`main.tex:332`) argues by contradiction from minimum degree $\ge 3$. On a graph with an isolated
   vertex (degree $0$), a singleton low-degree cluster contains neither a cycle nor a vertex of degree
   $1$ or $2$, witnessed by `Papers.arxiv_2108_02655.isolated_low_degree_cluster_witness`. We prove
   the sharp general-graph form (`G.degree w ≤ 2`, `low_degree_cluster_cycle_or_degree_le_two`),
   which suffices for Step 3 and Theorem 2 on all finite graphs, as well as the `1 ∨ 2` corollary
   (`low_degree_cluster_cycle_or_degree_one_or_two`) under the hypothesis `∀ w ∈ C, 1 ≤ G.degree w`.

3. **Two-step clustering in Section 3.2 (`main.tex:301-311`, `arXiv:2108.02655`):**
   The text defines clusters via a maximal independent set $I$ in $G^{2T+1}$ and describes a single-pass
   greedy `SLOCAL` sketch where each node joins the nearest already-selected center within distance
   $2T + 1$. Under an adversarial processing order, a single pass can assign a vertex to a farther
   center before a closer vertex later joins $I$, and a maximal independent set in $G^{2T+1}$ can
   yield cluster radius $2T + 1$ rather than $2T$. Separating Step 1 into two `SLOCAL` passes in
   $G^{2T}$ — first computing a maximal independent set $I$ in $G^{2T}$ (`misStep`, locality $2T$),
   then assigning each node to the nearest center in $I$ breaking ties by smallest vertex ID
   (`clusterStep`, locality $2T$), composed via Lemma 5 into `clusteringAlgorithm` (locality $6T$) —
   guarantees $B_G(c, T) \subseteq C_c$, cluster radius $\le 2T$, and connectedness of every induced
   cluster $G[C_c]$ while preserving $O(T) = O(\log\log n)$ total locality ($22 T(n) + 6$).

4. **Identifier ranges (`main.tex:102`):**
   Theorems 1 and 3 (`local_lower_bound`, `supported_local_lower_bound`) are proved for every
   identifier upper bound `idBound : ℕ → ℕ` with `∀ n, n ≤ idBound n` (covering any polynomial
   range $\{1, \dots, \mathrm{poly}(n)\}$), and Theorem 2 (`slocal_upper_bound`) holds for all
   injective `id : V → ℕ`.

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph`, `Digraph`, graph metric `edist`, `egirth`/`girth`, `IsAcyclic`/`IsTree`,
  `completeBipartiteGraph`, `Nat.log`/`Nat.clog`, `Real.log`, and `Asymptotics.IsBigO`.
- **PaperLib**: `PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic` (`Combinatorics.Multigraph`)
  for multigraph high-degree sinkless orientation (Lemma 3) and the virtual cluster multigraph
  (Section 3.2).
