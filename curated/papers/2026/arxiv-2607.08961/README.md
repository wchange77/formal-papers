# NL-PAC: Specification Ambiguity and Certified Minimax Risk Floors in LLM-Mediated Supervision

Formalization in Lean 4 of all mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and illustrative examples from `arXiv:2607.08961v1`, proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2607_08961`.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *NL-PAC: Specification Ambiguity and Certified Minimax Risk Floors in LLM-Mediated Supervision*
- **Author(s)**: Berkay Anahtarci
- **Copyright**: Copyright © 2026 Berkay Anahtarci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08961 (`arXiv:2607.08961v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version formalized**: `arXiv:2607.08961v1` (`nlpac_arxiv_single.tex`, compiled content up to `\end{document}`).
- **Mathematical completeness**: Every mathematical definition, lemma, proposition, theorem, corollary, algorithm specification, and worked example across Sections 2–4 and Appendices B and C.9 is formalized and proved without `sorry`. Empirical benchmark runs, plots, and dataset tables in Section 5 and experimental diagnostics in Appendix C.1–C.8 are non-theorem experimental reporting outside proof scope.

## Module Map

- `Papers/arxiv_2607_08961.lean` — Root export importing all eight formalization modules.
- `Papers/arxiv_2607_08961/Channels.lean` — Generative admissibility channels, prompt-conditioned admissibility scores, justification oracles and decoders, sample laws, deployed target blindness, oracle error rate, disagreement pseudometric, and the constrained first-token verbalizer channel.
- `Papers/arxiv_2607_08961/Geometry.lean` — Thresholded admissible sets, overlap mass $D^\star_\tau$, ambiguity class $\mathcal{F}_{\tau,\zeta}$ and core $\mathsf{Sel}_\tau$, maximal-spread selectors, representation theorem, and bracket tightness.
- `Papers/arxiv_2607_08961/MinimaxDefs.lean` — Randomized classifier and mediated learner risk, seed-randomized equivalence, sample-size minimax risk $R_m(\mathcal{G})$, blind minimax value $V_{\mathrm{blind}}(\mathcal{G})$, and target-blind sample-size invariance.
- `Papers/arxiv_2607_08961/MultiplicityDefs.lean` — Admissible multiplicity $k(x)$, multiplicity score $\phi$, exact blind value $V^\star_\tau$, uniform admissible kernel, and bounded i.i.d. Hoeffding concentration bounds.
- `Papers/arxiv_2607_08961/SemanticFloor.lean` — Two-point blind-channel floor, diameter floor, two-point minimax tightness, and localized unresolvedness.
- `Papers/arxiv_2607_08961/ExactMinimax.lean` — Cyclic selector family, exact deployed minimax value, placement bounds and neighborhood bracket, coherent-reading subclass, $\eta$-uniform coverage, and coherent-reading bridge.
- `Papers/arxiv_2607_08961/ExposedCertificates.lean` — Master ambiguity statistic, zero-overlap regime, pairwise and finite-family floor certificates, end-to-end overlap certificate, deployed interval, and joint exact-value certificate.
- `Papers/arxiv_2607_08961/PluginCertificates.lean` — Sampled-decoding plug-in master statistic and depth prescription, threshold-margin necessity, split-budget audit, plug-in exact-value certificate, content-moderation example, and a three-label non-vacuity instantiation.

## Building

```bash
lake build
```
