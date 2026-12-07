# Smallest Suffixient Set Maintenance in Near-Real-Time (`arXiv:2604.27548`)

A Lean 4 formalization of Dominik Köppl and Gregory Kucherov, *Smallest suffixient set maintenance
in near-real-time* (`arXiv:2604.27548`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Smallest suffixient set maintenance in near-real-time*
- **Author(s)**: Dominik Köppl, Gregory Kucherov
- **Copyright**: \Copyright{D. Köppl and G. Kucherov}
- **Source**: https://arxiv.org/abs/2604.27548 (`arXiv:2604.27548`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All algorithmic results (**Theorem 5**, **Theorem 8**, and **Theorem 13**) are proved
unconditionally under standard Lean axioms as compositional verified modules
(`Cslib.DataStructure.Module` and `Cslib.DataStructure.Module.ChargeBound`) reducing online
suffix tree, SRE, and SSS maintenance to abstract state-transition specifications for colored
predecessor (`coloredPredSpec`), dynamic LCA (`dynamicLCASpec`), growable bit vectors
(`bitVectorSpec`), and metadata registers (`regSpec`). The cited external data-structure bounds
— Mortensen (2006, Theorem 3, `O((log log m)^2)`), Giyora–Kaplan (2009, Theorem 4,
`O(log log m)` for `|C| = O(log^{1/4} m)`), Cole–Hariharan (2005, `O(1)` dynamic LCA), and
Brodnik et al. (1999, `O(1)` resizable bit-vector access) — are parameterized cleanly as
`StateTransitionImpl`/`Bound` and Mathlib `Asymptotics.IsBigO` hypotheses on `T_CP` / `T_CP1`
rather than postulated as axioms. Each main theorem is also paired with an unconditional
non-vacuity witness on `canonicalImpl` (`theorem_final_weiner_canonical_witness`,
`theorem_right_to_left_canonical_witness`, and `theorem_left_to_right_canonical_witness`).

## Formalization Notes

All references below are to the staged source `main.tex` of `arXiv:2604.27548`.

1. **Lemma 12 (`lem:explicitmark`, `main.tex:651`) — guard `ν ≠ α` for explicit color cover maintenance.**
   The displayed statement of Lemma 12 states that *"explicitly coloring the immediate parent of
   $\lambda$ unless it was explicitly colored before correctly maintains the set $D$ of explicitly
   colored nodes."* When the immediate parent $\nu$ of $\lambda$ already equals $\alpha$ (i.e.,
   $\nu$ already has an $x$-link before the round) and has only a single defined $\Sigma$-W-link,
   $\nu$ still has only one $\Sigma$-W-link after the round and therefore does not belong to
   $M = \{u \mid \text{$u$ has $\ge 2$ defined $\Sigma$-W-links}\}$. Unconditionally inserting
   $\nu$ into $D$ then violates the cover invariant $D \subseteq M$. This edge case is witnessed
   unconditionally under standard Lean axioms by
   `Papers.arxiv_2604_27548.lem_explicitmark_unguarded_counterexample` on
   $w = \mathtt{baa}$, $\$ = \mathtt{\$}$, $x = \mathtt{a}$, $D = \{\varepsilon\}$, where
   $\nu = \mathtt{a}$ is the immediate parent of $\lambda = \mathtt{aab\$}$ in
   $\mathsf{ST}(\overleftarrow{w}\$)$. The paper's own preceding derivation (`main.tex:647–649`)
   restricts explicit-color updates to the path strictly below $\alpha$ ($\nu \neq \alpha$,
   equivalently $\neg\mathrm{HasSigmaWLink}(w, \$, \nu, x)$). Under this exact condition, the
   repaired statement `Papers.arxiv_2604_27548.lem_explicitmark` holds unconditionally and
   drives the verified left-to-right algorithm in `LeftToRightAlgo.lean` (**Theorem 13**).

2. **Lemma 6 (`lem:SREedges`, `main.tex:407–414`) — root edge case at length 1.**
   For the degenerate single-character string $w = \$$ consisting solely of the sentinel, the root
   node $u = \varepsilon$ satisfies conditions (i)–(iii) of Lemma 6 for $x = \$$ (it is a node of
   $\mathsf{ST}(\$)$ with a descending $\$$-edge and no hard W-links), yet $(\varepsilon, \$)$ is
   not an SRE because $\varepsilon$ is not right-maximal in $\$$. This boundary case is witnessed
   unconditionally by `Papers.arxiv_2604_27548.lem_SREedges_singleton_counterexample`. For all
   non-empty strings of length `2 ≤ w.length` (every string with at least one non-sentinel
   character), `Papers.arxiv_2604_27548.lem_SREedges` holds for all $u \in \Sigma^*$; for any
   non-empty substring $u \neq \varepsilon$, `Papers.arxiv_2604_27548.lem_SREedges_ne_nil`
   holds without any length guard.

3. **Minor proof-prose clarifications (`main.tex:446` and `main.tex:661`).**
   - In the proof sketch of Lemma 7(a) (`main.tex:446`), the remark that $\gamma$ *"does not have
     any hard W-link"* is stronger than necessary (the pre-existing node $\gamma$ may already
     have hard W-links in $\mathsf{ST}(w)$, none of whose targets can have a descending $y$-edge).
     Lemma 7(a) itself holds unconditionally and is proved directly via this exact invariant in
     `Papers.arxiv_2604_27548.lem_righttoleft_hard`.
   - At `main.tex:661`, the prose writes *"the rightmost start position of
     $\mathrm{label}(\nu) \cdot x$ in $\overleftarrow{w}$"* where $x \cdot \mathrm{label}(\nu)$
     is meant in the reversed string $\overleftarrow{w}$ (consistent with the next sentence at
     `main.tex:662`, which follows the W-link $W_x(\nu)$). Our formalization uses `x :: ν` in
     `Papers.arxiv_2604_27548.leftmostEndPos?_eq_rightmostStartDist_target`.

## Architecture & Upstream Reuse

All declarations live under `namespace Papers.arxiv_2604_27548` and are re-exported through the
root module `Papers/arxiv_2604_27548.lean`.

- **Upstream `CslibFrontier` reuse**: The online algorithmic modules build directly on
  `CslibFrontier.DataStructure.StateTransition.CostHoare` and
  `CslibFrontier.DataStructure.StateTransition.Composition` (`StateTransitionSpec`,
  `StateTransitionSpec.ofFn`, `StateTransitionSpec.product`, `Module`, `Module.ofFn`,
  `Module.comp`, `Module.realize`, `Bound`, `Module.ChargeBound`, `Module.ChargeBound.ofFn`,
  `Module.ChargeBound.comp`, and `Module.ChargeBound.realize`).
- **Upstream `Mathlib` reuse**: Finite sets, list infixes/prefixes/suffixes, real logarithms,
  and asymptotic big-O bounds (`Asymptotics.IsBigO` over `Filter.atTop`).

### Modules

| Module | Paper Section | Summary |
| :--- | :--- | :--- |
| `Defs.lean` | §2 | Right-maximal substrings, SREs, suffixient sets, SSSs, `χ(w)`, Example 1 |
| `SuffixTree.lean` | §3.1 | Unique-sentinel suffix trees, hard/soft W-links, Lemma 1, Weiner step |
| `EulerTour.lean` | §3.2 | Rooted ordered trees, Euler tour, LCA, fringe coloring, Lemma 2 |
| `SuffixTreeEuler.lean` | §3.2 | Embedding suffix trees into `RTree`, hard-W-link Euler-tour recovery |
| `RightToLeft.lean` | §4.1 | Lemma 6 (with length-1 witness), Lemma 7, rightmost end-distance updates |
| `LeftToRight.lean` | §4.2.1 | Lemma 9, Lemma 10, Lemma 11, Operation (B) target characterization |
| `LeftToRightMaint.lean` | §4.2.2 | Lemma 12 counterexample & repair, Operation (B) Euler-LCA, start distances |
| `DynamicTree.lean` | §3.2–4 | Dynamic `insertLeaf` / `splitEdge` preserving `IsSuffixTreeRTree` |
| `Primitives.lean` | §3.2–3.3 | `Cslib` primitive specs, `fringeColoredAncestorModule`, `IsBigO` lemmas |
| `WeinerAlgo.lean` | §3.3 | **Theorem 5** (`final-weiner`) module, exact cost bound, asymptotics |
| `RightToLeftAlgo.lean` | §4.1 | **Theorem 8** right-to-left SRE/SSS module, exact cost bound, asymptotics |
| `LeftToRightHelpers.lean` | §4.2.2 | Single-letter witness, Operation (B) `PUnit` reduction, leftmost-SSS steps |
| `LeftToRightClients.lean` | §4.2.2 | `ltrSuffixientSpec`, dual-fringe clients, `weinerBothClient` |
| `LeftToRightAlgo.lean` | §4.2.2 | **Theorem 13** left-to-right SRE/SSS module, exact cost bound, asymptotics |

## Paper-to-Lean Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2604_27548`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §2 right-maximal, $E_r(w)$, $S_r(w)$ (L117–135) | `IsRightMaximal`, `IsRightExtension`, `IsSRE`, `sreSet`, `sreFinset`, `sreSet_unique_minimal_cover` | `Defs.lean` |
| §2 distinct SRE end positions (L137; Cenzato–Olivares–Prezza Lem. 1) | `OccursEndingAt`, `sre_occursEndingAt_inj` | `Defs.lean` |
| §2 suffixient set, SSS, $\chi(w)$ (L138–149) | `IsSuffixientSet`, `IsSSS`, `chi`, `chi_eq_card`, `rightmostSSS`, `leftmostSSS`, `isSSS_rightmostSSS`, `isSSS_leftmostSSS`, `isSSS_iff_exists_choice` | `Defs.lean` |
| Example 1 (`ex:suffixient_example`, L142–145) | `example1W`, `example1V`, `example1_w_sreFinset`, `example1_w_unique_isSSS`, `example1_v_sreFinset`, `example1_v_allSSS_card` | `Defs.lean` |
| §3.1 suffix tree, W-links (L164–177) | `HasUniqueSentinel`, `IsSTNode`, `HasDescendingEdge`, `IsSTChild`, `IsClosestDescendant`, `HasWLink`, `HasHardWLink`, `HasSoftWLink`, `IsWLinkTarget` | `SuffixTree.lean` |
| Lemma 1 (`lem:SREreversed`, L180–190) | `lem_SREreversed_i`, `lem_SREreversed_ii`, `lem_SREreversed_iii` | `SuffixTree.lean` |
| §3.2 soft W-link recovery via closest hard descendant (L341) | `soft_wLink_unique_closest_hard_descendant`, `RTree.suffixTree_softWLink_eq_eulerSucc` | `SuffixTree.lean`, `SuffixTreeEuler.lean` |
| §3.1 one round of Weiner's algorithm (L213–220) | `IsLowestWLinkAncestor`, `weiner_step_isSTNode_iff`, `weiner_step_hasWLink_iff`, `weiner_step_hasHardWLink_hard_iff`, `weiner_step_hasHardWLink_soft_iff`, `IsSuffixTreeRTree.weiner_hard`, `IsSuffixTreeRTree.weiner_soft`, `IsSuffixTreeRTree.weiner_not_mem` | `SuffixTree.lean`, `DynamicTree.lean` |
| §3.2 Fringe colored ancestor & Colored predecessor (L261–296) | `RTree`, `RTree.eulerTour`, `RTree.lca`, `coloredPredSpec`, `dynamicLCASpec`, `fringeColoredAncestorSpec`, `fringeColoredAncestorModule`, `fringeColoredAncestor_chargeBound` | `EulerTour.lean`, `Primitives.lean` |
| Lemma 2 (`lem:KN`, L322–325) | `RTree.lem_KN`, `RTree.lem_KN_two_sided`, `RTree.suffixTree_lowestWLinkAncestor_eq_euler` | `EulerTour.lean`, `SuffixTreeEuler.lean` |
| Theorem 3 (`thm:Mortensen`, L359–362; cited external bound) | Parameterized as `hCP : (fun m => (T_CP m : ℝ)) =O[atTop] (fun m => (Real.log (Real.log m)) ^ 2)` in `*_isBigO_mortensen` | `Primitives.lean`, `WeinerAlgo.lean`, `RightToLeftAlgo.lean`, `LeftToRightAlgo.lean` |
| Theorem 4 (`thm:GioraKaplan`, L370–373; cited external bound) | Parameterized as `hCP : (fun m => (T_CP m : ℝ)) =O[atTop] (fun m => Real.log (Real.log m))` in `*_isBigO_giyoraKaplan` | `Primitives.lean`, `WeinerAlgo.lean`, `RightToLeftAlgo.lean`, `LeftToRightAlgo.lean` |
| **Theorem 5** (`final-weiner`, L385–389) | `weinerSTSpec`, `weinerSTFullModule`, `weinerStepBound`, `weinerSTFull_chargeBound`, `theorem_final_weiner_bound`, `theorem_final_weiner_isBigO_mortensen`, `theorem_final_weiner_isBigO_giyoraKaplan`, `theorem_final_weiner_canonical_witness` | `WeinerAlgo.lean` |
| Lemma 6 (`lem:SREedges`, L407–414) | `lem_SREedges`, `lem_SREedges_ne_nil`, `lem_SREedges_singleton_counterexample` | `RightToLeft.lean` |
| Lemma 7 (`lem:righttoleft`, L436–466) | `lem_righttoleft_hard`, `lem_righttoleft_soft`, `lem_righttoleft_not_mem`, `lem_righttoleft_singleton`, `chi_cons_bounds` | `RightToLeft.lean` |
| §4.1 rightmost end distances & SSS bit vector (L468–480) | `rightmostEndDist`, `rightmostSSSDists`, `rightmostSSS_eq_image_rightmostSSSDists`, `rightmostSSSDists_hard_update`, `rightmostSSSDists_soft_update` | `RightToLeft.lean` |
| **Theorem 8** (L483–485) | `rtlSuffixientSpec`, `rtlSuffixientFullModule`, `rtlStepBound`, `rtlSuffixientFull_chargeBound`, `theorem_right_to_left_bound`, `theorem_right_to_left_isBigO_mortensen`, `theorem_right_to_left_isBigO_giyoraKaplan`, `theorem_right_to_left_canonical_witness` | `RightToLeftAlgo.lean` |
| Lemma 9 (`lem:SRElefttoright`, L532–537) | `revSent`, `HasSigmaWLink`, `HasTwoSigmaWLinks`, `HasUniqueSigmaWLink`, `lem_SRElefttoright` | `LeftToRight.lean` |
| Lemma 10 & Lemma 11 (`lem:lefttoright`, L573–618) | `IsOpBTarget`, `lem_lefttoright_a`, `lem_lefttoright_clauses`, `lem_lefttoright_complete`, `lem_lefttoright_nil`, `chi_append_bounds` | `LeftToRight.lean`, `LeftToRightMaint.lean` |
| §4.2.2 Operation (A) & Operation (B) (L629–657) | `weinerLowestWLinkAnc_eq_euler`, `opB_eq_euler_lca`, `opB_eq_euler_lca_punit` | `WeinerAlgo.lean`, `LeftToRightMaint.lean`, `LeftToRightHelpers.lean` |
| Lemma 12 (`lem:explicitmark`, L650–653) | `IsExplicitColorCover`, `lem_explicitmark_unguarded_counterexample`, `lem_explicitmark` | `LeftToRightMaint.lean` |
| §4.2.2 reversed rightmost start distances & leftmost SSS (L659–664) | `rightmostStartDist`, `leftmostEndPos?_eq_rightmostStartDist_target`, `leftmostSSS_append_a`, `leftmostSSS_append_b_two`, `leftmostSSS_append_b_one` | `LeftToRightMaint.lean`, `LeftToRightHelpers.lean` |
| **Theorem 13** (L667–669) | `ltrSuffixientSpec`, `ltrSuffixientFullModule`, `ltrStepBound`, `ltrSuffixientFull_chargeBound`, `theorem_left_to_right_bound`, `theorem_left_to_right_isBigO_mortensen`, `theorem_left_to_right_isBigO_giyoraKaplan`, `theorem_left_to_right_canonical_witness` | `LeftToRightClients.lean`, `LeftToRightAlgo.lean` |
