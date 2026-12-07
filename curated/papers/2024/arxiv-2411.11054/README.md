# Connectivity Certificate against Bounded-Degree Faults (`arXiv:2411.11054`)

A complete Lean 4 formalization of Merav Parter and Elad Tzalik, *"Connectivity Certificate against
Bounded-Degree Faults: Simpler, Better and Supporting Vertex Faults"* (`arXiv:2411.11054`), proved
under standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *Connectivity Certificate against Bounded-Degree Faults: Simpler, Better and Supporting Vertex Faults*
- **Author(s)**: Merav Parter, Elad Tzalik
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.11054 (`arXiv:2411.11054`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a graph $G = (V, E)$ and fault-degree threshold $f$, a subgraph $H \subseteq G$ is an
$f$-Mixed-Faulty-Degree ($f$-MFD) connectivity certificate if for every mixed vertex/edge fault set
$F \subseteq V \cup E$ such that every surviving vertex is incident to at most $f$ faults in $F$,
the surviving graphs $H - F$ and $G - F$ have the same connected components. Restricting $F$ to
edges or vertices recovers $f$-EFD and $f$-VFD connectivity certificates.

This formalization verifies every compiled definition, algorithm, observation, lemma, proposition,
and theorem in `main.tex` on canonical `Mathlib` (`SimpleGraph`,
`Graph`), `TauCeti` (`Graph.Orientation`, `Graph.Walk`, `Graph.Reachable`), and `PaperLib`
(`SimpleGraph.hypercubeGraph`) carriers, all under `namespace Papers.arxiv_2411_11054`.

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2411_11054.*`) | Summary |
| :--- | :--- | :--- |
| Definition 1.1 (`main.tex:181-183`) | `IsEFDCertificate` | $f$-EFD connectivity certificate |
| Inline MFD degree (`main.tex:204-205`) | `MixedFault`, `damagedNeighbors`, `faultDegree`, `hasBoundedFaultDegree` | Mixed fault set and $\deg_G(F) \le f$ over $V \setminus F^V$ |
| Definition 1.2 (`def:MFD`, `main.tex:226-228`) | `IsMFDCertificate`, `IsVFDCertificate`, `same_connectedComponent_supps_iff` | $f$-MFD and $f$-VFD connectivity certificates and component equivalence |
| Theorem 1.3 (`thm:size-fMFD`, `main.tex:233-235`) | `exists_mfdCertificate_card_le_min_log_shift`, `exists_mfdCertificate_card_le_min_two_mul`, `exists_mfdCertificate_card_le_min_of_two_mul_le`, `exists_no_literal_size_fMFD_bound` | Sharp simple-graph $f$-MFD upper bounds and boundary note at $f = n - 1$ (see below) |
| Theorem 1.4 (`thm:lb-fMFD`, `main.tex:241-243`) | `hypercubeBlowup`, `eq_of_isEFDCertificate_hypercubeBlowup`, `exists_efdCertificate_lower_bound`, `exists_efdCertificate_lower_bound_omega` | Matching $\Omega(f n \log_2(n/f))$ lower bound for $f$-EFD certificates for all $n > f \ge 1$ |
| Definition 2.1 (`main.tex:304-306`) | `survivingEdgeSet`, `damagesEdge` | Edge-damage predicate $e \notin G - F$ |
| Algorithm 1 (`alg:mfd-greedy-certificate`, `main.tex:310-322`) | `GreedyAddCondition`, `greedyStep`, `ftGreedyMFDCertificate` | Greedy $f$-MFD certificate construction |
| Definition 2.2 (`def:blocking_set`, `main.tex:327-329`) | `prefixGraph`, `ConnectivityBlockingSet` | Ordered-edge connectivity blocking set |
| Observation 2.3 (`main.tex:334-336`) | `ConnectivityBlockingSet.blocks_cycle` | Every cycle in $G$ contains a block edge $e_i$ and meets $F_i$ |
| Definition 2.4 (`def:mfd_blocking_set`, `main.tex:344-346`) | `ConnectivityBlockingSet.IsMFD` | $f$-MFD connectivity blocking set |
| Lemma 2.5 (`lem:hereditary`, `main.tex:357-360`) | `ConnectivityBlockingSet.induce`, `ConnectivityBlockingSet.IsMFD.induce` | Induced subgraphs $G[S]$ inherit an $f$-MFD blocking set |
| Observation 2.6 (`main.tex:371-373`) | `ftGreedyMFDCertificate_has_mfdBlockingSet` | Output of Algorithm 1 admits an $f$-MFD blocking set in induced edge order |
| Lemma 2.7 (`main.tex:381-383`) | `exists_orientation_outdegree_le_of_mfdBlockingSet`, `card_edgeSet_le_of_mfdBlockingSet`, `card_edgeSet_le_of_mfdBlockingSet_of_two_mul_le`, `card_edgeSet_ftGreedyMFDCertificate_le` | Orientation with outdegree $\le 10 f \log_2((n + 2f)/f)$ and edge bound $\le 20 f n \log_2(n/f)$ for $n \ge 2f$ (in particular $n > 10f$) |
| Proposition 2.8 (`main.tex:410-412`) | `isMFDCertificate_ftGreedyMFDCertificate` | Output of Algorithm 1 is an $f$-MFD connectivity certificate |
| Multigraph VFD remark (`main.tex:451`) | `exists_simple_vfdCertificate_of_multigraph` | Every multigraph admits a simple spanning subgraph preserving all vertex-fault cuts |
| Multigraph multiplicity remark (`main.tex:453`) | `ftGreedyMultigraphMFDCertificate_multiplicity_le` | Greedy multigraph certificate keeps at most $f + 1$ parallel edges per vertex pair |
| Theorem 3.1 (`main.tex:457-459`) | `exists_multigraph_mfdCertificate_card_le`, `exists_multigraph_efdCertificate_lower_bound`, `multigraph_mfdCertificate_tight` | Tight $\Theta(f n \log_2 n)$ upper and lower bounds for $n$-vertex multigraphs |

## Formalization Notes

1. **Boundary behavior of $\min\{f n \log(n/f), n^2\}$ in Theorem 1.3 (`thm:size-fMFD`, `main.tex:233-235`, `arXiv:2411.11054`)**:
   In the stated range of all positive integers $n > f$, taking $f = n - 1$ makes
   $\log_2(n/f) = \log_2(1 + \frac{1}{n-1}) \le \frac{1}{(n-1)\ln 2}$, so the literal expression
   $\min\{f n \log_2(n/f), n^2\}$ is bounded above by $n / \ln 2 = O(n)$. On the other hand, for
   the complete graph $K_n$ with $f = n - 1$, every $f$-EFD (and hence every $f$-MFD) connectivity
   certificate must keep all $\binom{n}{2} = n(n - 1)/2$ edges (`Papers.arxiv_2411_11054.eq_top_of_isEFDCertificate_top`).
   This discrepancy is formally witnessed under standard Lean axioms (for arbitrary multiplicative
   constant $C$, additive constant $D$, and threshold $N$) by
   `Papers.arxiv_2411_11054.exists_no_literal_size_fMFD_bound`.

   The paper's Section 2 orientation proof (`main.tex:387-405`) establishes the exact outdegree bound
   $10 f \log_2\bigl((n + 2f)/f\bigr)$ for all $n, f \ge 1$ (and explicitly adds $n > 10f$ in
   Lemma 2.7 at `main.tex:382`, noting that $O(n^2)$ is tight when $n = O(f)$). We formalize three
   sharp repaired versions of Theorem 1.3 directly from that proof:
   - `Papers.arxiv_2411_11054.exists_mfdCertificate_card_le_min_log_shift`:
     $|E(H)| \le \min\bigl(10 f n \log_2((n + 2f)/f), n^2\bigr)$ for all $n, f \ge 1$.
   - `Papers.arxiv_2411_11054.exists_mfdCertificate_card_le_min_two_mul`:
     $|E(H)| \le 20 \min\bigl(f n \log_2(2n/f), n^2\bigr)$ for all $n > f \ge 1$.
   - `Papers.arxiv_2411_11054.exists_mfdCertificate_card_le_min_of_two_mul_le`:
     $|E(H)| \le 20 \min\bigl(f n \log_2(n/f), n^2\bigr)$ whenever $n \ge 2f$ and $f \ge 1$
     (subsuming the $n > 10f$ regime of Lemma 2.7).

## Modeling Notes

- **Multigraph mixed faulty degree (`main.tex:451-459`)**:
  In `Orientation.lean` and `Multigraph.lean`, the mixed faulty degree of $F = (F^V, F^E)$ at a
  surviving vertex $v \in V(G) \setminus F^V$ in a multigraph $G : \mathrm{Graph}\ \alpha\ \beta$ is
  defined as the cardinality of `multigraphDamagedEdges G v F` — the set of edges incident to $v$
  that do not survive in $G - F$ (either because the edge is in $F^E$ or its other endpoint is in
  $F^V$). On simple graphs embedded via `Graph.ofSimpleGraph`, this matches `damagedNeighbors G v F`
  bijectively (`main.tex:204`), and on multigraphs it matches both the pure edge-fault model
  (`IsMultigraphEFDCertificate`) and the cut-orientation induction step (`main.tex:453`). For pure
  vertex faults, `exists_simple_vfdCertificate_of_multigraph` captures the remark (`main.tex:451`)
  that parallel edges fail together so any multigraph reduces to a simple spanning subgraph.
- **Small-ratio regime in Theorem 1.4 (`thm:lb-fMFD`, `main.tex:241-243`)**:
  For $n \ge 2f \ge 2$, `exists_efdCertificate_lower_bound` uses the blown-up hypercube
  `hypercubeBlowup d f` with $d = \lfloor \log_2 \lfloor n/f \rfloor \rfloor \ge 1$ padded with
  isolated vertices to $n$ vertices (matching `main.tex:429-436`). For the remaining regime
  $f < n < 2f$, where $\lfloor n/f \rfloor = 1$ gives a trivial $0$-dimensional hypercube,
  `exists_efdCertificate_lower_bound` pads $K_{f+1}$ to $n$ vertices, yielding the exact universal
  lower bound $\frac{1}{8} f n \log_2(n/f)$ for every $n > f \ge 1$.

## Module Layout

- `Papers/arxiv_2411_11054/Defs.lean`: simple-graph fault sets, faulty degree, EFD/MFD/VFD
  certificates, connectivity blocking sets, and Algorithm 1.
- `Papers/arxiv_2411_11054/BlockingSet.lean`: cycle blocking, hereditary induced blocking sets,
  greedy blocking set, and correctness of Algorithm 1.
- `Papers/arxiv_2411_11054/Orientation.lean`: unified divide-and-conquer bounded-outdegree
  orientation engine on `Graph α β` and `Graph.Orientation`.
- `Papers/arxiv_2411_11054/UpperBound.lean`: simple-graph edge bounds (Section 2 Lemma, Theorem 1.3
  repairs, and `K_n` boundary counterexample).
- `Papers/arxiv_2411_11054/Multigraph.lean`: multigraph VFD reduction, greedy multigraph
  certificate, and tight $\Theta(f n \log_2 n)$ multigraph upper and lower bounds.
- `Papers/arxiv_2411_11054/LowerBound.lean`: blown-up hypercube construction, Theorem 1.4 lower
  bound for all $n > f \ge 1$, and non-degenerate witnesses.
