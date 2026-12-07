# LoRA-RC: Reservoir Computing with Low-Rank Adaptation (`arXiv:2609.12327v1`)

Lean 4 formalization of the mathematical definitions, algorithms, metric-projection geometry, and
uniform incremental input-to-state stability ($\delta$ISS) guarantees from Wenbin Wan, *LoRA-RC:
Reservoir Computing with Low-Rank Adaptation* (`arXiv:2609.12327v1`).

## Formalization Notes

All definitions, algorithms, lemmas, theorems, and corollaries in Sections 2 and 3 of Wenbin Wan,
*LoRA-RC: Reservoir Computing with Low-Rank Adaptation* (`arXiv:2609.12327v1`), are formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Bounded input-difference convention in Theorem 1 and Corollary 2**: In Lean, the sequence
  supremum norm `seqLinfNorm` is real-valued via `Real.sSup`, which maps sets that are not bounded
  above to `0`. Accordingly, `uniform_diss` (Theorem 1) and `cor_prediction_sensitivity`
  (Corollary 2) include the explicit hypothesis `BddAbove (Set.range fun j ↦ ‖s j - s' j‖)` to
  formalize the paper's implicit $\ell^\infty$-bounded input-difference convention
  ($\|s - s'\|_\infty < \infty$). The underlying finite-horizon sum bound
  `reservoirTrajectory_diff_sum_le` is proved without this hypothesis and holds for arbitrary input
  sequences.

## Source & Attribution

- **Title**: *LoRA-RC: Reservoir Computing with Low-Rank Adaptation*
- **Author(s)**: Wenbin Wan
- **Copyright**: Copyright © 2026 Wenbin Wan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12327 (`arXiv:2609.12327v1`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, lemmas, theorems, and corollaries in Sections 2 and 3 of
`arXiv:2609.12327v1` are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section 2 (Preliminaries)**: Spectral and Frobenius matrix norms, Euclidean componentwise
  Lipschitz-1 activations (Assumption 1, including `Real.tanh`), leaky reservoir state dynamics
  (Equation (1)), linear readout prediction, and the closed-form ridge regression readout minimizer
  $W^{\mathrm{out}}_0 = Y R^\top (R R^\top + \lambda I)^{-1}$.
- **Section 3 and Section 3.1 (Architecture & Offline Initialization)**: Admissible core
  spectral-norm ball $\mathcal{M}$ (Definition 1), low-rank recurrent decomposition
  $W_k = W_0 + U M_k V^\top$, base stability (Assumption 2), initial admissibility (Assumption 3),
  orthonormal adaptation bases (Assumption 4), and the offline design procedure (Algorithm 1)
  enforcing Assumptions 2–4 (Remark 1).
- **Section 3.2 (Online Prediction and Update)**: Frobenius-distance projection onto closed
  spectral-norm balls ($\mathcal{M}$ and the readout ball of radius $\bar{R}$), Chebyshev existence
  and uniqueness (Remark 2), closed-form singular-value clipping $P \bar{\Sigma} Q^\top$,
  first-order low-pass filter unrolling
  $M_k = \beta \sum_{\ell=1}^k (1 - \beta)^{k - \ell} \hat{M}_\ell$, and the online prediction and
  update algorithm (Algorithm 2).
- **Section 3.3 (Stability Analysis)**: Per-step admissible-set invariance (Lemma 1), uniform
  incremental input-to-state stability (Theorem 1, Equation (6)) with contraction rate
  $a = (1 - \alpha) + \alpha \kappa < 1$ and gain $\alpha \|W^{\mathrm{in}}\| / (1 - a)$,
  step-to-step recurrent matrix variation bound $\|W_{k+1} - W_k\| \le 2 \beta \rho_M$
  (Corollary 1), and prediction sensitivity bound (Corollary 2).

Section 4 reports numerical simulations on the Lorenz-63 system (Table 1 and Figure 2) rather than
mathematical theorems and is outside the scope of formal proof.

## Module Map

- `Papers/arxiv_2609_12327.lean`: Root umbrella module re-exporting all formalization leaves.
- `Papers/arxiv_2609_12327/Defs.lean`: Spectral/Frobenius norms, componentwise Lipschitz
  activations, leaky reservoir trajectory, admissible core set, architecture assumptions, and
  online update signals.
- `Papers/arxiv_2609_12327/Projection.lean`: Chebyshev property of spectral-norm balls under
  Frobenius distance, metric projections `admissibleProj` and `readoutProj`, and singular-value
  clipping closed form.
- `Papers/arxiv_2609_12327/Algorithms.lean`: Ridge regression closed-form optimality and
  uniqueness, offline design (Algorithm 1), low-pass filter unrolling, and online update
  trajectory (Algorithm 2).
- `Papers/arxiv_2609_12327/Stability.lean`: Readout norm invariance, admissible-set invariance
  (Lemma 1), uniform $\delta$ISS (Theorem 1), step-variation rate (Corollary 1), prediction
  sensitivity (Corollary 2), and a concrete joint non-vacuity witness.
