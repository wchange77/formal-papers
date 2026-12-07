# Formalization of *List Privacy Under Function Recoverability* (`arXiv:2307.05828`)

Complete Lean 4 (`v4.36.0`, `module` system) formalization of:

> Ajaykrishnan Nageswaran and Prakash Narayan, "List Privacy Under Function Recoverability,"
> *IEEE Transactions on Information Theory*, 2024 (`arXiv:2307.05828`).
> Locked source: `an-pn-IT2024.tex`.

## Formalization Notes

*List Privacy Under Function Recoverability* (A. Nageswaran and P. Narayan, *IEEE Transactions on
Information Theory*, 2024; `an-pn-IT2024.tex`).

All mathematical claims of Theorem 1, Lemma 3(iii), Theorem 2, `[Nages19, Lemma 1]`,
`[Nages19, Theorem 2]`, and the worked examples hold unconditionally under standard Lean axioms. However, in
`an-pn-IT2024.tex` line 308 (Eq. (5)), the maximizing set $\Lambda_\rho$ is introduced as
an $\arg\max$ over $0 \le |\Lambda| \le l$ for $0 \le \rho \le 1$ (explicitly noted as non-unique in
Remark (iv), line 358), and Lemma 3(i), (ii), (iv), and (v) state
properties of $\Lambda_\rho$ and the root equation Eq. (15) across $0 \le \rho \le 1$
that fail for arbitrary maximizer choices at $\rho = 1$ or under interior ties. Each case is
documented below with compiling Lean counterexamples satisfying
all standing source hypotheses (`∀ x, 0 < (P_X x).toReal`, `Function.Surjective f`,
`1 ≤ l < Fintype.card X`) alongside sharp amended theorems.

---

### Note 1 — Lemma 3(i) at $\rho = 1$ (Eq. (29))

1. **Source location**: `an-pn-IT2024.tex`, Lemma 3(i), lines
   489–493, and Appendix A, lines 824–842 (Eqs. (29)–(30)).
2. **Mathematical issue**: Lemma 3(i) claims that for $0 \le \rho \le 1$, every maximizer
   $\Lambda_\rho$ of Eq. (5) satisfies $\Lambda_\rho \cap f^{-1}(i) =
   [f^{-1}(i)]_{|\Lambda_\rho \cap f^{-1}(i)|}$ for all $i \in \mathcal{Z}$. Appendix A's swap
   argument requires strict weight preference $1 > \rho$ for elements placed inside $\Lambda_\rho$
   over elements selected in $[f^{-1}(i) \setminus \Lambda_\rho]_{\min\{l - |\Lambda_\rho|,
   |f^{-1}(i) \setminus \Lambda_\rho|\}}$. At $\rho = 1$, both receive equal weight $1$, so a
   non-top fiber subset can still maximize the objective whenever the remaining fiber elements fit
   within $l - |\Lambda_\rho|$. Specifically, on $\mathcal{X} = \{0, 1, 2\}$, $\mathcal{Z} = \{0,
   1\}$, $f = (0, 0, 1)$, $P_X = (1/2, 3/10, 1/5)$, and $l = 2$, $\Lambda = \{1\}$ attains the global
   maximum $1$ at $\rho = 1$, yet $\Lambda \cap f^{-1}(0) = \{1\} \ne \{0\} = [f^{-1}(0)]_1$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2307_05828.not_forall_isLambdaMaximizer_isTopSubset_at_one`
   (`Papers/arxiv-2307.05828/MaximizerProperties.lean`).
4. **Sharp amended theorems**:
   - Universal validity on $0 \le \rho < 1$:
     `Papers.arxiv_2307_05828.IsLambdaMaximizer.isTopSubset_inter_fiberFinset`
     (`Papers/arxiv-2307.05828/MaximizerProperties.lean`).
   - Existence of a canonical fiber-top maximizer for all $0 \le \rho \le 1$ (including $\rho = 1$):
     `Papers.arxiv_2307_05828.exists_isLambdaMaximizer_inter_eq_topSubset`
     (`Papers/arxiv-2307.05828/MaximizerProperties.lean`).

---

### Note 2 — Lemma 3(ii) at $\rho = 1$ (Eq. (13))

1. **Source location**: `an-pn-IT2024.tex`, Lemma 3(ii), lines
   494–498 (Eq. (13)), and Appendix A, lines 845–903.
2. **Mathematical issue**: Lemma 3(ii) claims that for $f : \mathcal{X} \to \{0, 1\}$ and
   $0 \le \rho \le 1$, $\Lambda_\rho$ satisfies $l - |\Lambda_\rho| \le |f^{-1}(i) \setminus
   \Lambda_\rho|$ for $i \in \{0, 1\}$. At $\rho = 1$, $\Lambda = \emptyset$ always maximizes
   Eq. (5) (and trivially satisfies the fiber-top condition), yet violates
   $l - |\emptyset| \le |f^{-1}(i)|$ whenever $|f^{-1}(i)| < l < |\mathcal{X}|$ (for example on
   $\mathcal{X} = \{0, 1, 2\}$, $f = (0, 0, 1)$, $P_X = (1/2, 3/10, 1/5)$, and $l = 2$, where
   $2 - 0 = 2 > 1 = |f^{-1}(1)|$). Appendix A line 897 uses $\rho \le 1$ where strict inequality
   $\rho < 1$ (together with $P_X(x) > 0$ and $l < |\mathcal{X}|$) is needed to rule out ties.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2307_05828.not_forall_binary_isLambdaMaximizer_sub_card_le_at_one`
   (`Papers/arxiv-2307.05828/MaximizerProperties.lean`).
4. **Sharp amended theorems**:
   - Universal validity on $0 \le \rho < 1$ under full support and $l < |\mathcal{X}|$:
     `Papers.arxiv_2307_05828.IsLambdaMaximizer.sub_card_le_card_sdiff_fiberFinset`
     (`Papers/arxiv-2307.05828/MaximizerProperties.lean`).
   - Existence of a canonical binary maximizer satisfying both Lemma 3(i) and Lemma 3(ii) across all
     $0 \le \rho \le 1$ (including $\rho = 1$, via subsequential limit as $\rho \uparrow 1$):
     `Papers.arxiv_2307_05828.exists_canonical_binary_isLambdaMaximizer`
     (`Papers/arxiv-2307.05828/MaximizerProperties.lean`) and
     `Papers.arxiv_2307_05828.exists_maximizer_listRhoPrivacy_binary_min_eq_sub`
     (`Papers/arxiv-2307.05828/BinaryAchievability.lean`).

---

### Note 3 — Lemma 3(iv) Upper Bound on $|\Lambda_1|$

1. **Source location**: `an-pn-IT2024.tex`, Lemma 3(iv), lines
   506–507, and Appendix A, lines 928–945.
2. **Mathematical issue**: Lemma 3(iv) asserts that $0 \le |\Lambda_1| \le \max\{0, l - \min_{i \in
   \mathcal{Z}} |f^{-1}(i)|\}$. On $\mathcal{X} = \{0, 1, 2, 3\}$ with uniform $P_X$, $f = (0, 0,
   1, 1): \mathrm{Fin}\,4 \to \mathrm{Fin}\,2$, and $l = 3$, we have $\min_i |f^{-1}(i)| = 2$ so
   $l - \min_i |f^{-1}(i)| = 1$, yet $\Lambda = \{1, 2\}$ of cardinality $2 > 1$ achieves the global
   maximum $1$ at $\rho = 1$. Moreover, on this same instance **no** subset $\Lambda' \subseteq
   \mathrm{Fin}\,4$ can simultaneously satisfy $|\Lambda'| \le 1$ and Lemma 3(ii)'s bound
   $3 - |\Lambda'| \le |f^{-1}(i) \setminus \Lambda'|$ for both $i \in \{0, 1\}$ (summing over
   $i = 0, 1$ forces $6 - 2|\Lambda'| \le 4 - |\Lambda'|$, hence $|\Lambda'| \ge 2$).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2307_05828.not_forall_isLambdaMaximizer_card_le_sub_min_fiber_at_one`
   (`Papers/arxiv-2307.05828/MaximizerProperties.lean`).
4. **Sharp amended theorems**:
   - Canonical minimum maximizer cardinality `Papers.arxiv_2307_05828.minMaximizerCard` satisfies
     `minMaximizerCard P_X f l 1 = 0 ≤ max 0 (l - min_i |f⁻¹(i)|)`:
     `Papers.arxiv_2307_05828.minMaximizerCard_one`
     (`Papers/arxiv-2307.05828/MaximizerProperties.lean`).

---

### Note 4 — Lemma 3(iv) Interior Monotonicity Under Arbitrary Tie-Breaking

1. **Source location**: `an-pn-IT2024.tex`, Lemma 3(iv), lines
   506–507.
2. **Mathematical issue**: Lemma 3(iv) states that $|\Lambda_\rho|$ is nonincreasing on
   $0 \le \rho \le 1$. Even strictly inside $(0, 1)$ with full-support $P_X$ and surjective $f$, two
   adjacent cardinality slices $\alpha(\rho, m)$ and $\alpha(\rho, m - 1)$ can coincide along a
   non-degenerate interval of $\rho$, so arbitrary selection among tied maximizers need not be
   nonincreasing: on $\mathcal{X} = \mathrm{Fin}\,5$, $\mathcal{Z} = \mathrm{Fin}\,3$,
   $f = (0, 1, 1, 2, 2)$, $P_X = (2/5, 1/5, 1/10, 1/5, 1/10)$, and $l = 3$, both $\alpha(\rho, 2)$
   and $\alpha(\rho, 1)$ equal $2/5 + (3/5)\rho$ across $[2/3, 1]$, so at
   $0 < \rho_1 = 7/10 < \rho_2 = 18/25 < 1$, $\Lambda_{\rho_1} = \{0\}$ ($|\Lambda_{\rho_1}| = 1$)
   and $\Lambda_{\rho_2} = \{1, 3\}$ ($|\Lambda_{\rho_2}| = 2 > 1$) are both valid maximizers.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2307_05828.not_forall_isLambdaMaximizer_card_antitone_on_Ioo`
   (`Papers/arxiv-2307.05828/SliceMonotonicity.lean`).
4. **Sharp amended theorems**:
   - Global antitonicity of the canonical minimum maximizer cardinality `minMaximizerCard` on
     $[0, 1]$, together with pairwise single-crossing of `cardSliceMax`:
     `Papers.arxiv_2307_05828.minMaximizerCard_antitoneOn` and
     `Papers.arxiv_2307_05828.cardSliceMax_le_imp_of_le`
     (`Papers/arxiv-2307.05828/SliceMonotonicity.lean`).

---

### Note 5 — Lemma 3(v) Root Multiplicity in Eq. (15)

1. **Source location**: `an-pn-IT2024.tex`, Lemma 3(v), lines
   508–519 (Eq. (15)), and Theorem 2 Footnote 1, lines 707–710.
2. **Mathematical issue**: Lemma 3(v) defines $\rho_j$ ($j = 1, \ldots, l$) as "the solution to"
   Eq. (15) ($\alpha(\rho, l - j + 1) = \alpha(\rho, l - j)$). While for $j = 1$ the
   root $\rho_1$ is strictly unique under full support (`maximizerBreakpoint_one_unique`), for
   $j \ge 2$ the two piecewise-affine slice maxima can share an identical affine segment, making the
   solution set of Eq. (15) a non-degenerate closed interval rather than a singleton:
   on the same $\mathrm{Fin}\,5 \to \mathrm{Fin}\,3$, $l = 3$ instance above at $j = 2$,
   $\alpha(\rho, 2) = \alpha(\rho, 1) = 2/5 + (3/5)\rho$ holds for every $\rho \in [2/3, 1]$
   (producing distinct interior roots such as $2/3$ and $3/4$). In addition, Footnote 1 in the proof
   of Theorem 2 (line 707) writes $|\Lambda_\rho| \le l - 1$ for $\rho > \rho_1$ while Step 2 covers
   $\rho_1 \le \rho \le 1$; at the breakpoint $\rho = \rho_1$, slice $l - 1$ ties slice $l$, so one
   must select a maximizer from slice $\le l - 1$ (`minMaximizerCard_le_sub_of_maximizerBreakpoint_le`).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2307_05828.not_unique_cardSliceMax_eq_solution`
   (`Papers/arxiv-2307.05828/SliceMonotonicity.lean`).
4. **Sharp amended theorems**:
   - Canonical least-root breakpoint `Papers.arxiv_2307_05828.maximizerBreakpoint` satisfying
     $\rho_0 = 0 < 1/|\mathcal{Z}| \le \rho_1 \le \cdots \le \rho_l \le \rho_{l+1} = 1$, exact
     adjacent-slice equality Eq. (15) at every $\rho_j$, least-root minimality, strict
     uniqueness for $j = 1$, existence of cardinality $l - j$ maximizers on $[\rho_j, \rho_{j+1}]$,
     and `minMaximizerCard = l - j` on $[\rho_j, \rho_{j+1})$:
     `Papers.arxiv_2307_05828.maximizerBreakpoint_mono`,
     `Papers.arxiv_2307_05828.cardSliceMax_eq_at_maximizerBreakpoint`,
     `Papers.arxiv_2307_05828.maximizerBreakpoint_le_of_cardSliceMax_eq`,
     `Papers.arxiv_2307_05828.maximizerBreakpoint_pos`,
     `Papers.arxiv_2307_05828.inv_card_le_maximizerBreakpoint_one`,
     `Papers.arxiv_2307_05828.maximizerBreakpoint_one_unique`,
     `Papers.arxiv_2307_05828.exists_isLambdaMaximizer_card_eq_sub_of_mem_Icc`, and
     `Papers.arxiv_2307_05828.minMaximizerCard_eq_sub_of_mem_Ico`
     (`Papers/arxiv-2307.05828/SliceMonotonicity.lean`).

---

### Minor Presentation Note (Non-Mathematical)

* **Figure 1 axis label** (line 383): the TikZ horizontal axis rounds the
  second breakpoint of the seven-element $l = 3$ example to `0.67`, whereas the exact rational value
  is $\rho_2 = 2 / 3$ (`Papers.arxiv_2307_05828.maximizerBreakpoint_figOne` in
  `Papers/arxiv-2307.05828/BinaryAchievability.lean`).

## Source & Attribution

- **Title**: *List Privacy Under Function Recoverability*
- **Author(s)**: Ajaykrishnan Nageswaran, Prakash Narayan
- **Copyright**: Copyright © 2023 Ajaykrishnan Nageswaran, Prakash Narayan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.05828 (`arXiv:2307.05828`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All cited results from prior work — specifically `[Nages19, Lemma 1]` (equivalence of modular
  add-noise query responses and fiberwise constant stochastic matrices) and `[Nages19, Theorem 2]`
  (closed-form data $\rho$-privacy and tightness of the converse at list size $l = 1$) — are proved
  directly in the formalization. The open non-binary achievability questions discussed informally in
  Section IV contain no formal theorem claims and are not assumed anywhere.

## Canonical Layer 1–2 Carriers

All probabilistic, information-theoretic, and piecewise-linear objects are modeled on canonical
`Mathlib` and `TauCeti` types inside `namespace Papers.arxiv_2307_05828`:

- **Priors, channels & Markov kernels**: `PMF X`, `X → PMF Z`,
  `InformationTheory.IsDiscreteMarkovKernel` (`TauCeti.InformationTheory.Channel.Kernel`), and
  `ProbabilityTheory.Kernel X Z` (`ProbabilityTheory.IsMarkovKernel`), bridged via explicit
  equivalences `channelEquivDiscreteMarkovKernel` and `channelEquivMarkovKernel`.
- **Coupled random-variable realizations & Markov chains**: `MeasureTheory.Measure Ω`
  (`IsProbabilityMeasure P`), `IsCoupledQR`, `IsDiscreteMarkovChain`, `IsAddNoiseChannel`, and
  modular addition `addModFin`.
- **Piecewise affineness**: `TauCeti.IsPiecewiseAffineOn` (`TauCeti.Topology.PL.Map` /
  `TauCeti.Topology.PL.FiniteInf`).

## Module Layout & Source Correspondence

Umbrella export: `Papers/arxiv-2307.05828.lean`.

| Module | Lines | Source coverage | Key declarations |
|:--- | ---: |:--- |:--- |
| `Defs.lean` | 975 | Section II (Definitions 1–2, preliminary Remark) & add-noise model (Eqs. (9)–(11), `[Nages19, Lemma 1]`) | `IsRhoRecoverable`, `IsCoupledQR`, `IsMAPListEstimator`, `channelListPrivacy`, `listRhoPrivacy`, `dataRhoPrivacy`, `exists_isRhoRecoverable_achieves_listRhoPrivacy`, `exists_isAddNoiseChannel_of_isDiscreteMarkovChain`, `IsAddNoiseChannel.exists_coupled_addModFin_realization` |
| `TopSubsets.lean` | 945 | Top-$t$ subsets $[A]_t$, $L_t^*$, $[A]^m$, Eq. (5), Eq. (8) primitives | `pmfSetProb`, `fiberFinset`, `IsTopSubset`, `topSubset`, `topUnivSubset`, `nthTopElem`, `sum_le_two_fiber_topWeightSubset`, `upperBoundObj`, `IsLambdaMaximizer`, `cardSliceMax`, `listPrivacyUpperBound` |
| `MaximizerProperties.lean` | 987 | Lemma 3(i), Lemma 3(ii), endpoint Lemma 3(iv), and $\rho = 1$ boundary disproofs | `IsLambdaMaximizer.isTopSubset_inter_fiberFinset`, `exists_isLambdaMaximizer_inter_eq_topSubset`, `IsLambdaMaximizer.sub_card_le_card_sdiff_fiberFinset`, `exists_canonical_binary_isLambdaMaximizer`, `minMaximizerCard` |
| `SliceMonotonicity.lean` | 1,477 | Global Lemma 3(iv), Lemma 3(v) (Eq. (15)), Eq. (20), and interior tie/root disproofs | `cardSliceMax_concave_nat`, `cardSliceMax_le_imp_of_le`, `maximizerBreakpoint`, `minMaximizerCard_antitoneOn`, `cardSliceMax_eq_at_maximizerBreakpoint`, `maximizerBreakpoint_one_unique`, `maximizerBreakpoint_one_lt_one` |
| `UpperBound.lean` | 943 | Theorem 1, Remarks (i)–(vi) (`[Nages19, Theorem 2]`), Lemma 3(iii) (Eq. (14)), Worked Example 2 (`Fin 5 → Fin 3`, $l = 2$) | `listRhoPrivacy_eq_of_le_inv_card`, `listRhoPrivacy_one`, `listRhoPrivacy_le_listPrivacyUpperBound`, `isPiecewiseAffineOn_listPrivacyUpperBound`, `dataRhoPrivacy_eq_listPrivacyUpperBound`, `listRhoPrivacy_slackExample_eq_listPrivacyUpperBound` |
| `BinaryAchievability.lean` | 1,327 | Theorem 2 (Eq. (12), Eq. (21)), Worked Example 1 (`Fin 4 → Fin 2`), Figure 1 (`Fin 7 → Fin 2`, $l = 3$) | `binaryAchievChannel`, `exists_indep_addModFin_realization_binaryAchievChannel`, `channelListPrivacy_binaryAchievChannel`, `listRhoPrivacy_binary_eq_listPrivacyUpperBound`, `listRhoPrivacy_binaryExample_strictChain`, `maximizerBreakpoint_figOne`, `listRhoPrivacy_figOne` |

## Intended-Domain Non-Vacuity

- **Intended-domain joint benchmark**: `figOnePMF` and `figOneMap : Fin 7 → Fin 2` ($l = 3$) in
  `BinaryAchievability.lean` instantiate a full-support non-uniform distribution (`figOnePMF_pos`)
  and surjective target (`surjective_figOneMap`) simultaneously exercising all four distinct affine
  regimes with strictly separated interior breakpoints $(0, 3/5, 2/3, 3/4, 1)$
  (`maximizerBreakpoint_figOne`, `listRhoPrivacy_figOne`), complemented by the uniform four-element
  binary benchmark (`binaryExampleMap`) and the five-element ternary slack benchmark
  (`slackExampleMap`).
- **Formalization notes**: Boundary ($\rho = 1$) and interior tie-breaking / root-multiplicity subtleties
  in Lemma 3(i), (ii), (iv), and (v) are documented with five compiling Lean counterexamples and
  paired sharp amended theorems in `## Formalization Notes`.
