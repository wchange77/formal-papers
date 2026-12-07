# Formalization of arXiv:2011.10446 — *Hop-Constrained Oblivious Routing*

## Formalization Notes

All statement discrepancies and formalization clarifications discovered in
`main2.tex` (*Hop-Constrained Oblivious Routing*, Mohsen Ghaffari,
Bernhard Haeupler, and Goran Zuzic) are documented below with:
(1) exact source location, (2) mathematical explanation of the counterexample, (3) compiling Lean 4
counterexample satisfying all remaining original hypotheses, and (4) sharp amended theorem(s).

---

### 1. Missing Connectivity Hypothesis for Total Routing Schemes (Theorem 3.1 & Theorem 1.3)

1. **Source location**:
   - `main2.tex`, Section 1.3, Theorem 1.3,
     lines 230–234.
   - `main2.tex`, Section 3, Theorem 3.1,
     lines 390–392, referencing Definition 1.1, lines 165–167.
   - `main2.tex`, Section 4.3, lines 751–769 (completion proof).
2. **Counterexample explanation**:
   Definition 1.1 defines a total routing scheme
   $R = \{R_{u, v}\}_{u, v \in V}$ as a family of $|V|^2$ probability distributions over paths
   between *every* ordered pair $u, v \in V$. However, Theorem 3.1 and
   Theorem 1.3 quantify over "every (general) capacitated graph $G = (V, E, c)$"
   (respectively, "every undirected (multi)-graph $G = (V, E)$") without requiring $G$ to be
   connected. On any disconnected finite graph with at least two vertices in distinct connected
   components—specifically `⊥ : SimpleGraph (Fin 2)` with unit capacities $c \equiv 1$—there is
   no walk in $G$ from `0` to `1`, so `G.Walk 0 1` is empty, `PMF (G.Walk 0 1)` is empty, and **no
   total routing scheme `G.HopRoutingScheme` exists at all**, even though all remaining hypotheses
   (`Fintype (Fin 2)`, `Nonempty (Fin 2)`, `HasPolyBoundedWeights 0 (fun _ ↦ 1)`, `1 ≤ h`) hold.

   In the proof on lines 751–769, conditioning `R_{s, t}` on paths inside $E(G)$ is only well-defined
   for pairs `(s, t)` with `G.edist s t ≤ h`; unreachable pairs `(s, t)` are handled implicitly by
   observing `opt_G^{(h)}(D) = ∞` whenever `D_{s, t} > 0`, which still requires an arbitrary filler
   distribution in `PMF (G.Walk s t)` to instantiate a total scheme.
3. **Compiling Lean counterexamples** (`PaperLib/Combinatorics/ObliviousRouting/HopConstrained.lean` & `Papers/arxiv_2011_10446/IntegralRouting.lean`):
   - `SimpleGraph.not_exists_hopRoutingScheme_bot_fin_two`: proves
     `IsEmpty (⊥ : SimpleGraph (Fin 2)).HopRoutingScheme` and
     `optHopCongestion (⊥ : SimpleGraph (Fin 2)) (fun _ ↦ 1) 1 (fun u v ↦ if u = 0 ∧ v = 1 then 1 else 0) = ⊤`.
   - `Papers.«arxiv_2011_10446».exists_bot_fin_two_partial_vs_total_routing`: exhibits `(⊥ : SimpleGraph (Fin 2))`
     satisfying `Nontrivial (Fin 2)`, `HasPolyBoundedWeights 0 (fun _ ↦ 1)`, and
     `IsEmpty (⊥ : SimpleGraph (Fin 2)).HopRoutingScheme`, while `Papers.«arxiv_2011_10446».thmGeneralRouting_partial`
     constructs a valid simple-path-supported partial scheme without `G.Connected`.
4. **Sharp amended theorems** (`Papers/arxiv_2011_10446/GeneralRouting.lean` & `Papers/arxiv_2011_10446/IntegralRouting.lean`):
   - **Connectivity-free partial-scheme theorem**: `Papers.«arxiv_2011_10446».thmGeneralRouting_partial` drops
     `G.Connected` completely and constructs a simple-path-supported `PartialHopRoutingScheme G h`
     defined on every $h$-hop reachable pair `G.edist s t ≤ h`, matching the full mathematical scope
     of the Section 4.3 proof for all reachable demands.
   - **Total-scheme theorems under connectivity**: `Papers.«arxiv_2011_10446».thmGeneralRouting`,
     `Papers.«arxiv_2011_10446».thm_main_informal_capacitated`, `Papers.«arxiv_2011_10446».thm_main_informal_unit`, and
     `Papers.«arxiv_2011_10446».thm_main_whp_capacitated` explicitly include `G.Connected`, yielding total
     `G.HopRoutingScheme`s across all pairs `(s, t) ∈ V × V`.

---

### 2. Unrestricted All-Pairs Hop Stretch Fails Even on Connected Graphs (`main2.tex:345, 390–392, 568`)

1. **Source location**:
   - `main2.tex`, Section 2.2, Definition 2.8 (Definition of $h$-hop oblivious
     routing), lines 342–348 (specifically item 1, line 345: "for all $s, t \in V$ all paths
     $p \in \mathrm{supp}(R_{s, t})$ have $\mathrm{hop}(p) \le \beta \cdot h$").
   - `main2.tex`, Section 3, Theorem 3.1,
     lines 390–392 (together with Section 1.3, Theorem 1.3, lines 230–234).
   - `main2.tex`, Section 4.1, Definition 4.2,
     lines 565–569 (specifically line 568: "for all $s, t \in V$ all paths $p \in \mathrm{supp}(R_{s, t})$
     have $\mathrm{hop}(p) \le \beta h$").
2. **Counterexample explanation**:
   Even on **connected** unit-capacity graphs `G` satisfying `G.HasPolyBoundedWeights 0 (fun _ ↦ 1)`,
   no routing scheme $R = \{R_{s, t}\}_{s, t \in V}$ can satisfy `hop(p) ≤ β · h` for *all* pairs
   `s, t ∈ V` when `dist_G(s, t) > β · h`. Specifically, consider the connected $n$-vertex path graph
   `G = SimpleGraph.pathGraph n` (`n ≥ 2`) with unit capacities and hop constraint `h = 1`. Every
   walk between vertex `n - 1` and vertex `0` has length at least `n - 1`, so any total routing scheme
   satisfying `hop(p) ≤ β · 1` for all `s, t` forces `n - 1 ≤ β`. Letting `n → ∞`, no universal
   constant `c_hop` can satisfy `n - 1 ≤ c_hop · (log (n + 2))^7`, giving a counterexample to the unguarded all-pairs
   hop-stretch statement of Theorem 3.1 even under `G.Connected`. (On complete
   graphs `completeGraph V` used in intermediate lemmas of Sections 3.2, 4.2, and 4.3, `edist s t ≤ 1 ≤ h`
   holds automatically for every `s, t` and `h ≥ 1`, so `G.edist s t ≤ h` imposes no restriction
   there.)
3. **Compiling Lean counterexamples** (`Papers/arxiv_2011_10446/GeneralRouting.lean`):
   - `Papers.«arxiv_2011_10446».pathGraph_unrestricted_hop_stretch_ge`: proves for every `n ≥ 2` that
     `pathGraph n` satisfies `Connected` and `HasPolyBoundedWeights 0 (fun _ ↦ 1)`, yet any total
     `HopRoutingScheme` on `pathGraph n` whose support walks for all pairs `(s, t)` have length at
     most `β * 1` forces `(n : ℝ) - 1 ≤ β`.
   - `Papers.«arxiv_2011_10446».not_exists_unrestricted_hop_stretch_thmGeneralRouting`: proves `¬ ∃ c_hop : ℝ, ...`
     that the unrestricted all-pairs hop-stretch conclusion of Theorem 3.1 is false
     even when restricted to connected unit-capacity graphs (`HasPolyBoundedWeights 0`) at `h = 1`.
4. **Sharp amended definitions and theorems** (`PaperLib/Combinatorics/ObliviousRouting/HopConstrained.lean`, `Papers/arxiv_2011_10446/{Subflow,GeneralRouting,IntegralRouting}.lean`):
   - `SimpleGraph.IsHopObliviousRouting`, `SimpleGraph.IsPartialHopObliviousRouting`, and
     `Papers.«arxiv_2011_10446».IsHopSubflowRouting` guard the walk-length bound with `G.edist s t ≤ h →`
     (covering every pair appearing in any feasible $h$-hop demand `D` with
     `optHopCongestion G c h D < ∞`).
   - `Papers.«arxiv_2011_10446».thmGeneralRouting_partial` and `Papers.«arxiv_2011_10446».thmGeneralRouting` achieve the
     repaired `G.edist s t ≤ h`-guarded hop stretch; `Papers.«arxiv_2011_10446».thm_main_informal_capacitated` and
     `Papers.«arxiv_2011_10446».thm_main_informal_unit` additionally prove the **unguarded** hop bound
     `(p.length : ℝ) ≤ c_hop * (log (|V| + 2)) ^ 7 * h` for every requested packet `(req i).1, (req i).2`
     of every $h$-hop feasible integral demand (`(p_opt i).length ≤ h` implies `G.edist ≤ h`).

---

### 3. Source Precision Clarifications (Non-Counterexample)

1. **Capacitated integral congestion lower bound `1 ≤ C_star * c_min`** (`main2.tex`, Section 2.2, line 355):
   - Line 355 explicitly assumes $C^* \cdot c_e \ge 1$ to absorb the additive $O(\log n)$ Chernoff
     concentration term into $O(c_e \cdot \alpha \cdot C^*)$. On general capacitated graphs where
     edge capacities may differ or drop below $1$, `Papers/arxiv_2011_10446/IntegralRouting.lean`
     preserves this exact condition as `(∃ i : Fin k, (req i).1 ≠ (req i).2) → 1 ≤ C_star * c_min`
     in `Papers.«arxiv_2011_10446».thm_main_informal_capacitated` and `Papers.«arxiv_2011_10446».thm_main_whp_capacitated`. On
     unit-capacity graphs (`c ≡ 1`), `Papers.«arxiv_2011_10446».thm_main_informal_unit` derives `1 ≤ C_star`
     automatically for every non-diagonal integral demand without extra hypotheses.
2. **Shifted logarithm `log (|V| + 2)`, nonnegative exponent `C₀ := max C 0`, and small-$h$ lower-bound constant** (`main2.tex`, Sections 2–4):
   - Big-$O$ polylogarithmic factors `O(log^k n)` and `log (h log n)` vanish or become negative when
     `|V| = 1` or `|V| = 2`; Lean formalizations use `Real.log (Fintype.card V + 2) > 1`
     (`one_lt_log_card_add_two`), which is uniformly `Θ(log |V|)` for `|V| ≥ 2` and avoids `log 1 = 0`
     degeneracy.
   - `HasPolyBoundedWeights C c` allows any real `C : ℝ`; completion weights use `C₀ := max C 0`
     (`GeneralRouting.lean`) so nonnegativity holds universally.
   - In Section 3.1 (`main2.tex`, lines 426–434), routing a `0`- or small-`h` scheme on
     `spiderLadderGraph k` (`diam = 4`) gives exact universal constant `1 / 6` across all `h ≥ 1`
     (`treeBasedRouting_spiderLadderGraph_lower_bound`) and sharper constant `1 / 2` for `h ≥ 4`
     (`treeBasedRouting_spiderLadderGraph_lower_bound_of_four_le`).
3. **Explicit simple-path simplification (`bypassScheme`)** (`main2.tex`, line 355 & line 733):
   - Both `GeneralRouting.lean` and `IntegralRouting.lean` enforce `∀ p ∈ (R s t).support, p.IsPath`
     directly via `SimpleGraph.bypassScheme`, ensuring `{0, 1}`-valued per-edge indicators in the
     Chernoff bounds.
4. **Bounded-length fallback in Lemma 4.3 (`exists_half_subflowRouting_of_isD1Router`)**:
   - The manuscript (Section 4.1, Lemma 4.3) defines $R^T_{s, t}$ by returning "an arbitrary path
     otherwise" when $s \notin V(T)$ or $t \notin V(T)$, which can violate the hop-stretch bound
     $\beta \cdot h$. In `Subflow.lean`, `exists_half_subflowRouting_of_isD1Router` replaces this
     unspecified fallback with a bounded-length ($\le h \le \beta \cdot h$) fallback path for all
     pairs with `G.edist s t ≤ h` and states the result existentially as
     `∃ R : G.HopRoutingScheme, IsHopSubflowRouting G c h (1 / 2) β α R` (deriving `G.Connected`
     automatically from $\varepsilon \le 1 / (4h)$), so hop stretch holds without weakening
     downstream uses.
5. **Formalization scope (computational aspects)**:
   - This formalization covers the mathematical existence and quantitative approximation guarantees
     of Sections 1–4; Section 5's polynomial-time sampling and computational complexity aspects are
     outside the scope of this existence-focused formalization.

## Source & Attribution

- **Title**: *Hop-Constrained Oblivious Routing*
- **Author(s)**: Mohsen Ghaffari, Bernhard Haeupler, Goran Zuzic
- **Copyright**: Copyright © 2023 Mohsen Ghaffari, Bernhard Haeupler, Goran Zuzic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.10446 (`arXiv:2011.10446v2`); DOI: https://doi.org/10.1137/21m1443467; SIAM Journal on Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Source file**: `main2.tex`
- **Root module**: `Papers/arxiv_2011_10446.lean` (`Papers.«arxiv_2011_10446»`)
- **Scope**: Formalizes all mathematical existence and approximation results in Sections 1–4; Section 5's polynomial-time sampling and computational complexity aspects are outside the scope of this formalization.
- **Shared `PaperLib` Infrastructure Used**:
  - `PaperLib.Combinatorics.WeightedGraph.HopDistance`
  - `PaperLib.Probability.ProbabilityMassFunction.Subdistribution`
  - `PaperLib.Combinatorics.ObliviousRouting.PartialTreeEmbedding`
  - `PaperLib.Combinatorics.ObliviousRouting.HopConstrained`
  - `PaperLib.Combinatorics.ObliviousRouting.HopClustering`
  - `PaperLib.Combinatorics.ObliviousRouting.HopPaddedTree`
  - `PaperLib.Combinatorics.ObliviousRouting.HopTreeEmbedding`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s; every theorem—including the Haeupler–Hershkowitz–Zuzic partial tree embedding theorem (`SimpleGraph.haeuplerHershkowitzZuzic_partialEmbeddingDistrib`)—is proved unconditionally under standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Highlights & Architectural Design

1. **Reusable Hop-Constrained Graph, Padded Clustering & Subdistribution Infrastructure (`HopDistance.lean`, `Subdistribution.lean`, `PartialTreeEmbedding.lean`, `HopConstrained.lean`, `HopClustering.lean`, `HopPaddedTree.lean`, `HopTreeEmbedding.lean`)**:
   - Introduced undirected walk edge multiplicities (`Walk.edgeCount`), bounded-hop weighted distances (`hopWeightedDist`, `completeHopDist`), partial and dominating tree embeddings (`PartialTreeEmbedding`, `WeightedPartialTreeEmbedding`), hop-shift padded cluster hierarchies (`clusterCenter`, `survivingSet`, `paddedTree`, `paddedWeightedEmbedding`), an unconditional proof under standard Lean axioms of `haeuplerHershkowitzZuzic_partialEmbeddingDistrib` alongside base cases and hypothesis-sharpness counterexamples, total and partial $h$-hop oblivious routing schemes (`HopRoutingScheme`, `PartialHopRoutingScheme`, `optHopCongestion`, `IsHopObliviousRouting`), tree-based routing reduction (`hopCongestionENN_treeBasedRouting_le_half_mul_of_d1Demand`), PMF $\gamma$-subdistributions (`PMF.IsSubdistribution`), subdistribution couplings (`PMF.subdistributionCoupling`), and i.i.d. first-success amplification (`PMF.firstSome`).
2. **Tree-Based Routing Impossibility Lower Bound (`TreeLowerBound.lean`)**:
   - Constructed the diameter-$4$ unit-capacity spider-ladder graph family `Papers.«arxiv_2011_10446».spiderLadderGraph k` (`(Fin k × Fin k) ⊕ Unit`) and proved unconditionally that any complete-tree-based $h$-hop oblivious routing satisfies `√n ≤ 6 * α * β * h` (and `√n ≤ 2 * α * β * h` for `h ≥ 4`), with explicit spanning-tree and negative witnesses on `spiderLadderGraph 3` and `spiderLadderGraph 7`.
3. **$\mathcal{D}^{(1)}$-Routers via Compact-Convex Minimax LP Duality (`D1Router.lean`)**:
   - Defined `Papers.«arxiv_2011_10446».IsD1Router` and proved existence (`Papers.«arxiv_2011_10446».exists_d1Router`) with dilation `O((log n)^3 / ε)` and congestion `O(log n * log(log n / ε))` on finite complete capacitated graphs using finite-dimensional Hahn–Banach / Sion minimax separation (`geometric_hahn_banach_compact_closed`) and `SimpleGraph.haeuplerHershkowitzZuzic_partialTreeEmbedding_expected_walk_weight`.
4. **Hop-Constrained Subflow Routing & Failure Correction (`Subflow.lean`, `SubflowCorrection.lean`)**:
   - Proved finite-graph optimal $h$-hop walk attainment (`exists_optimal_walks_optHopCongestion`), formalized `IsHopSubflowRouting`, proved Lemma 4.3 (`exists_half_subflowRouting_of_isD1Router`), proved Lemma 4.4 (`exists_pow_subflowRouting_of_subflowRouting`), and derived inverse-polynomial failure amplification `n ^ (-r)` with `O((log n)^7)` hop stretch and `O((log n)^2 * (log (h * log n))^2)` congestion approximation (`exists_inv_poly_subflowRouting`).
5. **General Graph Completion, Integral Sampling & Informal Main Theorems (`GeneralRouting.lean`, `IntegralRouting.lean`)**:
   - Proved both the connectivity-free partial-scheme theorem (`thmGeneralRouting_partial`) and connected total-scheme theorem (`thmGeneralRouting`) by completing `G` with virtual capacity `c_min * n ^ (-7)` and conditioning out virtual edges on reachable pairs.
   - Lifted fractional oblivious routings to independent integral sampling (`walkPiMeasure`, `maxWalkCongestion`) with Chernoff edge/union bounds, Jensen exponential-moment expected max congestion (`integral_routing_expected_max_le`), unit-capacity and capacitated informal main theorems (`thm_main_informal_unit`, `thm_main_informal_capacitated`, `thm_main_whp_capacitated`), and concrete `[Nontrivial]` witnesses on `cycleGraph 4` and `⊥ : SimpleGraph (Fin 2)`.

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2011.10446v2`, `main2.tex`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1.3 (Theorem 1.3), Sec. 2.2 (lines 351–356) | `IntegralRouting.lean` | `Papers.«arxiv_2011_10446».thm_main_informal_unit`, `Papers.«arxiv_2011_10446».thm_main_informal_capacitated`, `Papers.«arxiv_2011_10446».thm_main_whp_capacitated`, `Papers.«arxiv_2011_10446».integral_routing_expected_max_le` |
| Sec. 2.1 (Definition 2.1–Theorem 2.4) | `PartialTreeEmbedding.lean`, `HopClustering.lean`, `HopPaddedTree.lean`, `HopTreeEmbedding.lean` | `SimpleGraph.PartialTreeEmbedding`, `SimpleGraph.WeightedPartialTreeEmbedding.IsDominating`, `SimpleGraph.IsHopPartialEmbeddingDistrib`, `SimpleGraph.haeuplerHershkowitzZuzic_partialEmbeddingDistrib` |
| Sec. 2.2 & Sec. 3.1 (Lemma 3.4) | `HopConstrained.lean` | `SimpleGraph.IsHopObliviousRouting`, `SimpleGraph.IsPartialHopObliviousRouting`, `SimpleGraph.treeBasedRouting`, `SimpleGraph.hopCongestionENN_treeBasedRouting_le_half_mul_of_d1Demand` |
| Sec. 3.1 (Lemma 3.5, lines 425–434) | `TreeLowerBound.lean` | `Papers.«arxiv_2011_10446».spiderLadderGraph`, `Papers.«arxiv_2011_10446».treeBasedRouting_spiderLadderGraph_lower_bound`, `Papers.«arxiv_2011_10446».exists_unit_capacity_diam_four_family_tree_lower_bound` |
| Sec. 3.2 (Definition 3.6, Lemma 3.7) | `D1Router.lean` | `Papers.«arxiv_2011_10446».IsD1Router`, `Papers.«arxiv_2011_10446».exists_d1Router` |
| Sec. 4.1 (Definition 4.2, Lemma 4.3) | `Subdistribution.lean`, `Subflow.lean` | `PMF.IsSubdistribution`, `Papers.«arxiv_2011_10446».IsHopSubflowRouting`, `Papers.«arxiv_2011_10446».exists_half_subflowRouting_of_isD1Router` |
| Sec. 4.2 (Lemma 4.4, Corollary 4.5) | `SubflowCorrection.lean` | `Papers.«arxiv_2011_10446».exists_pow_subflowRouting_of_subflowRouting`, `Papers.«arxiv_2011_10446».exists_inv_poly_subflowRouting` |
| Sec. 4.3 (Theorem 3.1) | `GeneralRouting.lean` | `Papers.«arxiv_2011_10446».thmGeneralRouting_partial`, `Papers.«arxiv_2011_10446».thmGeneralRouting`, `Papers.«arxiv_2011_10446».not_exists_unrestricted_hop_stretch_thmGeneralRouting` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Combinatorics/WeightedGraph/HopDistance.lean` | 575 |
| `PaperLib/Probability/ProbabilityMassFunction/Subdistribution.lean` | 987 |
| `PaperLib/Combinatorics/ObliviousRouting/PartialTreeEmbedding.lean` | 816 |
| `PaperLib/Combinatorics/ObliviousRouting/HopConstrained.lean` | 1,463 |
| `PaperLib/Combinatorics/ObliviousRouting/HopClustering.lean` | 1,213 |
| `PaperLib/Combinatorics/ObliviousRouting/HopPaddedTree.lean` | 1,032 |
| `PaperLib/Combinatorics/ObliviousRouting/HopTreeEmbedding.lean` | 1,454 |
| `Papers/arxiv_2011_10446.lean` | 114 |
| `Papers/arxiv_2011_10446/TreeLowerBound.lean` | 1,346 |
| `Papers/arxiv_2011_10446/D1Router.lean` | 1,006 |
| `Papers/arxiv_2011_10446/Subflow.lean` | 1,117 |
| `Papers/arxiv_2011_10446/SubflowCorrection.lean` | 1,074 |
| `Papers/arxiv_2011_10446/GeneralRouting.lean` | 1,078 |
| `Papers/arxiv_2011_10446/IntegralRouting.lean` | 1,185 |
| **Total** | **14,460** |
