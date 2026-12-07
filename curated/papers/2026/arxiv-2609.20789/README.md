# Mutual Evaluation and Supervision without Peers

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Mutual Evaluation and Supervision without Peers*
- **Author**: Zachary Robertson (Department of Computer Science, Stanford University)
- **Copyright**: Copyright © 2026 Zachary Robertson (retained by the author under the source license)
- **Source**: [arXiv:2609.20789v1](https://arxiv.org/abs/2609.20789) (`arXiv:2609.20789v1`, submitted September 17, 2026; revised September 18, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Both the original preprint and this adapted formalization are provided "as is", without warranties or conditions of any kind (see Section 5 of the CC BY 4.0 license at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2609_20789/` and `Papers/arxiv_2609_20789.lean`, together with this `README.md`, constitute an AI-generated Lean 4 formalization adapted from Zachary Robertson's preprint (`arXiv:2609.20789v1`), translating the definitions, mathematical statements, worked examples, and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This formalization covers all definitions, theorems, corollaries, claims, and worked examples in Sections 1–7 of `arXiv:2609.20789v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 8 (*Efficiency and limitations*, `sections/efficiency.tex`) explicitly states *"The remarks in this section are not formalized."* and is omitted accordingly.

## Section-to-Module Mapping

| Source Section | Content | Lean Module(s) |
|:--- |:--- |:--- |
| Section 1 (`sections/introduction.tex`) | Conditional-independence DPI $I(Y_1; Y_2) \le I(X; Y_1)$ and binary XOR motivating example | [`MutualInfo.lean`](Papers/arxiv_2609_20789/MutualInfo.lean), [`Annotations.lean`](Papers/arxiv_2609_20789/Annotations.lean) |
| Section 2 (`sections/framework.tex`) | Two-worker mutual evaluation games, reporting kernels, four-return outcome laws, weak robustness | [`Defs.lean`](Papers/arxiv_2609_20789/Defs.lean), [`Game.lean`](Papers/arxiv_2609_20789/Game.lean) |
| Section 3 (`sections/annotations.tex`) | Pearson and Shannon mutual information, valid binary critics, finite annotation representation | [`Defs.lean`](Papers/arxiv_2609_20789/Defs.lean), [`MutualInfo.lean`](Papers/arxiv_2609_20789/MutualInfo.lean), [`Annotations.lean`](Papers/arxiv_2609_20789/Annotations.lean) |
| Section 4 (`sections/replication.tex`) | Replication sample space, Pearson collision and KL two-clock mechanisms, almost-sure termination, integrability, collision-ratio identity, unbiasedness | [`Defs.lean`](Papers/arxiv_2609_20789/Defs.lean), [`Replication.lean`](Papers/arxiv_2609_20789/Replication.lean) |
| Section 5 (`sections/information-and-incentives.tex`) | Pearson and KL envelopes, posterior regret, zero-regret sufficiency, nuisance-bit examples, critic/worker garbling bounds, truthful Nash equilibrium | [`InformationIncentives.lean`](Papers/arxiv_2609_20789/InformationIncentives.lean) |
| Section 6 (`sections/value-and-regret.tex`) | Value decomposition and committed-loss identities | [`Game.lean`](Papers/arxiv_2609_20789/Game.lean) |
| Section 7 (`sections/peer-prediction.tex`) | CA commitment vs. VPP reoptimization timing, equilibrium transfer, total-variation Boolean game, worked bit-flip example | [`Game.lean`](Papers/arxiv_2609_20789/Game.lean), [`PeerPrediction.lean`](Papers/arxiv_2609_20789/PeerPrediction.lean) |
| Umbrella Export | Re-exports all seven submodules | [`../arxiv-2609.20789.lean`](Papers/arxiv_2609_20789/) |
