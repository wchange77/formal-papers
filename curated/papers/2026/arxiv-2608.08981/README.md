# Universal Rendezvous of Anonymous Agents with Footprints (`arXiv:2608.08981`)

Lean 4 formalization of Bibhuti Das, *"Universal Rendezvous of Anonymous Agents with Footprints"*
(`arXiv:2608.08981`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Universal Rendezvous of Anonymous Agents with Footprints*
- **Author(s)**: Bibhuti Das
- **Copyright**: Copyright © 2026 Bibhuti Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08981 (`arXiv:2608.08981`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

This formalization faithfully models deterministic synchronous rendezvous of two anonymous agents
on arbitrary countable connected port-labeled simple graphs with permanent footprints (built on
Mathlib's `SimpleGraph`), and addresses every compiled claim in `main.tex`:

- **Proved faithfully:** Proposition 2.1 (`proposition_condition`), Properties 1–3 of the binary
  string transformations `T₁`, `T₂`, `T₃`, the worked example `L = 10` (`example_L10`),
  Remark 2.1 (`remark_period_bounds`), and the full online specification and tape semantics of
  Algorithm 1 (`algorithmFootprint`, `run_tape_prefix`).
- **Repaired with compiling counterexamples (see `## Formalization Notes`):** the literal path
  encoding (`main.tex:189`) and the literal critical-segment bound of Lemma 2.1
  (`\label{th:nonsym}`, `main.tex:263-265`), for which we prove both a concrete counterexample on
  `P₃` (`lemma_nonsym_counterexample`) and the sharp repaired rendezvous theorem
  (`lemma_nonsym_repaired` / `lemma_nonsym_repaired_canonical`).
- **Refuted unconditionally under standard Lean axioms (see `## Refuted Key Results`):**
  Lemma 2.2, Theorem 2.1, and Corollary 2.1 are false in the
  stated model. Not only does `AlgorithmFootprint` fail on feasible symmetric instances for every
  path encoding (`lemma_sym_refuted`, `theorem_univ_refuted`), but in fact **no** deterministic
  anonymous rendezvous algorithm is universal across all connected instances in the footprint model
  (`corollary_no_universal_algorithm`).

## Refuted Key Results

All refutations below hold under **all** standing model hypotheses (finite connected simple graphs
on `Fin 6`—and their `ULift` images in every universe `u`—with distinct bases, finite port
labelings, simultaneous start, synchronous rounds, unbounded memory, and permanent footprints) and
are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Lemma 2.2 (`\label{th:sym}`, `main.tex:290-292`, `arXiv:2608.08981`)**: Disproved by
  `Papers.arxiv_2608_08981.lemma_sym_refuted`. On the connected, feasible, symmetric 6-vertex
  triangular prism `prism1Instance 0 1`, for every path encoding `enc : PortPath → List Bool`,
  `algorithmFootprint enc` never achieves rendezvous.
- **Theorem 2.1 (`\label{univ}`, `main.tex:299-302`, `arXiv:2608.08981`)**: Disproved by
  `Papers.arxiv_2608_08981.theorem_univ_refuted`. For every universe `u` and every path encoding
  `enc : PortPath → List Bool`, `¬ IsUniversal.{u} (algorithmFootprint enc)`.
- **Corollary 2.1 (`main.tex:310-312`, `arXiv:2608.08981`)**: Disproved directly by
  `Papers.arxiv_2608_08981.corollary_no_universal_algorithm`. For every universe `u`,
  `¬ ∃ alg : Algorithm, IsUniversal.{u} alg`: no deterministic anonymous algorithm is universal for
  the class of all connected instances in the model with footprints.

**Standing-hypothesis non-vacuity witness:**
`Papers.arxiv_2608_08981.nonvacuity_feasible_symmetric` certifies that the class of feasible,
connected, symmetric instances is genuinely inhabited (by `prism1Instance 0 1`, with explicit
3-round witness algorithm in `prism1_feasible`).

**Downstream results not formalized (depend on refuted Lemma 2.2 / Theorem 2.1):** None —
every compiled claim in `main.tex` is directly formalized, repaired, or refuted (Corollary 2.1 is
independently refuted for all algorithms rather than omitted).

## Formalization Notes

1. **Path binary encoding (`main.tex:189`, `arXiv:2608.08981`)**:
   In Section 2.2, `bᵢᵏ` is described as the plain concatenation of the binary representations of
   the port numbers `(p₁, q₁, …, pₖ, qₖ)`. Literally interpreted (`naivePathEncode`), this
   encoding can begin with `0` (e.g., path `[(0, 0)]`, witnessed by
   `Papers.arxiv_2608_08981.naivePathEncode_starts_zero`, which does not satisfy the `l₁ = 1`
   precondition of Property 3) and is not injective across distinct paths of the same length (e.g.,
   `[(1, 2)]` and `[(3, 0)]` both concatenate to `110`, witnessed by
   `Papers.arxiv_2608_08981.naivePathEncode_not_injective`). We parameterize
   `algorithmFootprint` by an arbitrary `enc : PortPath → List Bool`: our repaired non-symmetric
   theorem holds for every `1`-prefixed injective encoding—in particular for the canonical
   self-delimiting encoding `injectivePathEncode` (`injectivePathEncode_head`,
   `injectivePathEncode_injective`)—while our counterexample to Lemma 2.1's literal bound and our
   refutations of Lemma 2.2 and Theorem 2.1 hold universally for **every** `enc`.

2. **Lemma 2.1 (`\label{th:nonsym}`, `main.tex:263-265`, `arXiv:2608.08981`)**:
   The statement of Lemma 2.1 asserts that agents starting from non-symmetric bases meet by the end
   of the critical segment of the agent that starts executing its critical segment earlier, where
   the critical segment is defined (`main.tex:255`) as the `j`-th copy of `cⱼᵅ` in the `j`-th
   segment of `B_α` for the critical path `π = πⱼᵅ`. On the 3-vertex path `P₃` with `baseA = 0`
   (degree 2) and `baseB = 1` (degree 1), `k = 1`, `D = 1`, and for both agents the critical path
   is `[(0, 0)]` at index `j = 1`, so both agents start their critical segment at round `0` with
   identical chunks `T₃(enc [(0, 0)])` and move in lockstep (`0 ↔ 1`, crossing on the edge without
   meeting at a node) throughout the entire critical segment. This is formalized in
   `Papers.arxiv_2608_08981.lemma_nonsym_counterexample` for every `enc`.
   **Sharp repair:** rendezvous *does* hold for every connected non-symmetric instance under any
   injective `1`-prefixed encoding (`Papers.arxiv_2608_08981.lemma_nonsym_repaired` and
   `lemma_nonsym_repaired_canonical`), proved by choosing an off-diagonal copy `(σ', π')` in `B_α`
   where `σ'` is a length-`α` extension of a separating path (valid from one base, invalid from the
   other) and `π'` is a length-`α` extension of a shortest path between the bases.

3. **Lemma 2.2 (`\label{th:sym}`, `main.tex:290-292`), Theorem 2.1 (`\label{univ}`, `main.tex:299-302`), and Corollary 2.1 (`main.tex:310-312`, `arXiv:2608.08981`)**:
   - In `main.tex:253` and `main.tex:295`, the argument appeals to Proposition 2.1 to conclude that
     some footprint label `F_y` differs between the two agents during the execution of
     `AlgorithmFootprint`. Proposition 2.1 guarantees an asymmetry in an *isolated* parallel run
     `[G, u, v, π]` on a fresh unmarked graph, whereas `AlgorithmFootprint` explores paths
     cumulatively in lexicographic order of length `1, 2, …`, leaving permanent footprints across
     earlier explorations. On the connected, 3-regular, proper 3-edge-colored 6-vertex triangular
     prism `prism1Instance 0 1`, all pairs of vertices are symmetric (`InvPortGraph6.symmetric_all`)
     and the instance is feasible in 3 rounds (`prism1_feasible`). However, during level-1
     exploration of `AlgorithmFootprint`, taking ports `0` and `1` visits `{0, 2, 4}` (agent A) and
     `{1, 3, 5}` (agent B) symmetrically under the fixed-point-free involution `swap01`, marking
     all 6 vertices before port `2` is ever traversed; once all vertices are marked with identical
     histories and distinct positions, `InvPortGraph6.all_marked_never_meet` prevents rendezvous at
     every subsequent round (`lemma_sym_refuted`, `theorem_univ_refuted`).
   - More strongly, the same trapping mechanism refutes Corollary 2.1 for **all** deterministic
     anonymous algorithms (`corollary_no_universal_algorithm`). Given any algorithm `alg`, let `a`
     be the first port taken from the initial stay-only history, and let `b ≠ a` be the first port
     distinct from `a` taken after exploring along `a`. Before `b` is taken, `alg` only visits
     `{0, 1, 2, 3}` with `posB = swap01 posA` and identical histories, so `posA ∈ {0, 2}`. If
     `posA = 0`, evaluating `alg` on `prism1Instance a b` sends `(0, 1) → (4, 5)` via port `b`,
     marking all 6 vertices identically; if `posA = 2`, evaluating `alg` on `prism2Instance a b`
     (which shares involution `invA` on port `a` and is feasible in 4 rounds, `prism2_feasible`)
     sends `(2, 3) → (4, 5)` via port `b`, again marking all 6 vertices identically and trapping the
     agents forever. Lifting both 6-vertex families via `Instance.ulift` yields the refutation in
     every universe `u`.

## Module Index & Source Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_08981.*`) | Module | Status |
| :--- | :--- | :--- | :--- |
| Model, views, symmetry, footprints (`main.tex:82-140`) | `PortGraph`, `PortPath`, `PortGraph.view`, `PortGraph.Symmetric`, `Instance`, `Algorithm`, `Instance.runState`, `AchievesRendezvous`, `Feasible`, `IsUniversal` | `Model.lean` | Formalized |
| Proposition 2.1 (`\label{condition}`, `main.tex:143-152`) | `proposition_condition` | `Model.lean` | Proved faithfully |
| String transforms `T₁, T₂, T₃` & Properties 1–3 (`main.tex:156-176`) | `T1`, `T2`, `T3`, `T1_not_prefix_of_ne`, `T2_exists_one_zero_of_ne`, `T3_exists_one_zero_of_ne`, `T3_three_ones_iff`, `chunkList_three_ones_iff` | `StringTransform.lean` | Proved faithfully |
| Worked example `L = 10` (`main.tex:178`) | `example_L10` | `StringTransform.lean` | Proved faithfully |
| Path encoding (`main.tex:189`) | `naivePathEncode_starts_zero`, `naivePathEncode_not_injective`, `injectivePathEncode`, `injectivePathEncode_head`, `injectivePathEncode_injective` | `StringTransform.lean` | Note + canonical repair |
| Algorithm 1 (`\label{algo1}`, `main.tex:188-243`) | `algorithmFootprint`, `singleRun`, `run_single_bit_passive`, `run_single_bit_active`, `run_tape_prefix` | `AlgorithmFootprint.lean`, `TapeSemantics.lean` | Formalized |
| Remark 2.1 (`main.tex:257-259`) | `remark_period_bounds` | `AlgorithmFootprint.lean` | Proved faithfully |
| Lemma 2.1 (`\label{th:nonsym}`, `main.tex:263-265`) | `lemma_nonsym_counterexample`, `lemma_nonsym_repaired`, `lemma_nonsym_repaired_canonical`, `nonvacuity_nonsymmetric` | `NonSymmetric.lean` | Counterexample to literal bound + sharp repair |
| 6-vertex prism counterexample families | `Instance.ulift`, `InvPortGraph6`, `InvPortGraph6.symmetric_all`, `InvPortGraph6.all_marked_never_meet`, `prism1Instance`, `prism2Instance`, `prism1_feasible`, `prism2_feasible` | `PrismGraphs.lean` | Proved |
| Lemma 2.2 (`\label{th:sym}`, `main.tex:290-292`) | `lemma_sym_refuted`, `nonvacuity_feasible_symmetric` | `Refutations.lean` | Refuted |
| Theorem 2.1 (`\label{univ}`, `main.tex:299-302`) | `theorem_univ_refuted` | `Refutations.lean` | Refuted |
| Corollary 2.1 (`main.tex:310-312`) | `corollary_no_universal_algorithm` | `Refutations.lean` | Refuted |
