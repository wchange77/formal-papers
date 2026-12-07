# Universal Discrete Filtering With Lookahead or Delay (`arXiv:2501.10609`)

Lean 4 formalization of the mathematical definitions, constructions, lemmas, propositions,
theorems, and corollaries in *Universal Discrete Filtering With Lookahead or Delay*
(`main.tex`).

All declarations live in `namespace Papers.arxiv_2501_10609` and are proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Universal Discrete Filtering With Lookahead or Delay*
- **Author(s)**: Pumiao Yan, Jiwon Jeong, Naomi Sagan, Tsachy Weissman
- **Copyright**: Copyright © 2026 Pumiao Yan, Jiwon Jeong, Naomi Sagan, Tsachy Weissman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10609 (`arXiv:2501.10609`); DOI: https://doi.org/10.1109/tit.2025.3633236; IEEE Transactions on Information Theory (Rank #113)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Formalized results**: Every formal mathematical definition, lemma, theorem, and corollary
  in `main.tex`, together with standalone formalizations of the
  algorithmic building blocks (`empiricalChannelMatrix`, `lz78DirichletSPA`, exact SPA-induced
  `lz78*Filter`s, `lz78ShiftedTrain`, `lz78PruneDict` on `lz78Dict w`, and Theorem V.1's
  unsmoothed `mcDelayFilter`), covering:
  - Invertible discrete memoryless channels (DMCs), conditional posterior maps (Lemma II.1,
    Lemma III.5), Bayes optimal estimators (Lemma III.2), and single-step $\ell_1$ Lipschitz
    bounds (Lemmas A.1–A.4).
  - Sequential probability assignments (Definition III.3), induced delayed/lookahead conditional
    PMFs (Eqs. (18)–(19)), and universal filters across arbitrary signed offsets $k \in \mathbb{Z}$.
  - Mismatched excess-loss bounds via relative entropy for causal, delayed, and lookahead
    filtering (Theorems III.4, III.6, III.7), the individual-sequence corollary
    (Corollary III.8), and mutual-information upper bounds (Theorems III.9, III.10).
  - Subtractive-loss lower bounds via maximum-entropy distortion curves $\phi(D)$,
    causally conditioned entropy $H(X^n \Vert Z^{n+l})$ (Theorem III.11), full-block
    denoising specialization (Corollary III.12), and the binary Hamming curve
    $\phi(D)$ (Section VI.I).
  - Finite-uncertainty uniform mixture bounds (Section IV.A.1), constructive existence of
    universal SPAs via countable mixtures of rational Markov SPAs (Section IV.B, Eq. (12)),
    denoisability (Definition IV.1), and asymptotic optimality for every integer offset
    (Theorem IV.2).
  - Empirical channel matrix estimation (Section V.A, Eq. (17)), expected $\ell_1$ error bounds
    for empirical PMFs (Lemma A.5), and the Monte Carlo delayed filtering excess-loss bound
    (Theorem V.1), together with a joint non-vacuity witness on the Section VI.F stationary
    binary Markov-DMC system.
  - LZ78 prefix-tree parsing (Definition VI.1), naive and Dirichlet-smoothed LZ78 SPAs
    (including $\gamma = 1/2$), input-shifted dictionary training, threshold branch pruning on
    `lz78Dict w`, exact SPA-induced LZ78 filters, and HMM forward, delayed, and backward
    smoothing recursions (Section VI.G).
- **Non-theorem prose & experimental sections**: Section IV.A.2's informal discussion citing
  external parametric MDL redundancy bounds and Section VI.C's external citation of LZ78
  log-loss optimality are literature commentary rather than proved theorems of the paper
  (Theorem IV.2 is proved for arbitrary `IsUniversalSPA`, and existence of a universal SPA
  is proved constructively in `UniversalSchemes.lean`). The combined experimental pseudocode
  pipelines of Algorithms 1 and 2 (`\label{alg:filtering}`, `\label{alg:filtering_MC}` — wiring
  $\Pi^{\mathrm{approx}}$ into pre-trained/shifted/pruned trees, heuristic branch-count delay
  and lookahead approximations, and $\gamma$-smoothed Monte Carlo counts) and the numerical
  simulation plots / Wiener benchmark experiments in Section VI are heuristic implementations
  and empirical evaluations outside the formal theorem scope, while the underlying mathematical
  building blocks, Markov-DMC system, HMM recursions, and exact binary Hamming $\phi(D)$
  formula are formalized.

## Module Map

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| `Papers.arxiv_2501_10609.ChannelDefs` | DMC matrices, `invTranspose`, `channelConstC1/C2/C3`, `bayesEstimator`, Lemma A.1 | II, III.A–B, App. A |
| `Papers.arxiv_2501_10609.DMCPosterior` | Lemmas II.1, III.2, III.5, and Lemmas A.2–A.4 | II.B, III.A–B, App. A |
| `Papers.arxiv_2501_10609.EmpiricalL1Expectation` | Expected $\ell_1$ convergence rate for empirical distributions (Lemma A.5) | App. A |
| `Papers.arxiv_2501_10609.SequentialProbability` | `SequentialProbAssignment` (Def III.3), `jointPMF`, delayed/lookahead PMFs | III.A, V.C |
| `Papers.arxiv_2501_10609.InducedFilters` | SPA/Bayes filter constructors, law bridges, squared-error mean (Eq. (14)) | III.B, IV.B |
| `Papers.arxiv_2501_10609.ExcessLossBounds` | Pinsker, Theorems III.4, III.6, III.7, Corollary III.8, Theorems III.9–III.10 | III.B–C, App. A |
| `Papers.arxiv_2501_10609.SubtractiveLowerBounds` | $\phi(D)$, $\phi^{-1}$, `causalCondEntropy`, Theorem III.11, Cor. III.12, Hamming $\phi$ | III.C.2, VI.I, App. A |
| `Papers.arxiv_2501_10609.UniversalSchemes` | Uniform mixtures, `IsUniversalSPA`, `exists_isUniversalSPA`, Def. IV.1, Thm. IV.2 | IV.A.1, IV.B |
| `Papers.arxiv_2501_10609.MarkovSystemAndHMM` | Empirical channel estimation (Eq. (17)), HMM recursions, Markov-DMC system | V.A, VI.F–G |
| `Papers.arxiv_2501_10609.MonteCarloBounds` | Monte Carlo delay filter/kernel, Theorem V.1, joint non-vacuity witness | V.B, App. A |
| `Papers.arxiv_2501_10609.LZ78Tree` | Deterministic LZ78 tree parsing and node/child counts (Definition VI.1) | VI.A–B |
| `Papers.arxiv_2501_10609.LZ78SPA` | Naive/Dirichlet LZ78 SPAs, input shifting, pruning, exact LZ78 SPA filters | VI.B–D |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2501_10609'
```
