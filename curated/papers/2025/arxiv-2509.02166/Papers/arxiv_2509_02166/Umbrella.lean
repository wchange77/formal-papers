module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enzhi Zhou, Yue Xiao, Ziyue Liu, Sotiris A.
   Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Beamforming Design for
   Pinching Antenna Systems with Multiple Receive Antennas", arXiv:2509.02166 (v1),
   https://arxiv.org/abs/2509.02166. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02166.Asymptotics
public import Papers.arxiv_2509_02166.CentralPlacement
public import Papers.arxiv_2509_02166.PhaseAlignment
public import Papers.arxiv_2509_02166.SimulationBounds
public import Papers.arxiv_2509_02166.SimulationWitness
public import Papers.arxiv_2509_02166.SlidingWindow
public import Papers.arxiv_2509_02166.SystemModel
public import Papers.arxiv_2509_02166.TwoStagePlacement

/-!
# Beamforming Design for Pinching Antenna Systems with Multiple Receive Antennas

This umbrella module exports the complete formalization of Enzhi Zhou, Yue Xiao, Ziyue Liu,
Sotiris A. Tegos, Panagiotis D. Diamantoulakis, and George K. Karagiannidis,
"Beamforming Design for Pinching Antenna Systems with Multiple Receive Antennas"
(`arXiv:2509.02166v1`), under standard Lean axioms.

## Modules

* `Papers.arxiv_2509_02166.SystemModel`: 2D/3D geometry, channel model, MRC SNR optimality,
  circular complex Gaussian post-processing noise invariance via `properComplexGaussianMeasure`,
  and placement feasibility/existence.
* `Papers.arxiv_2509_02166.CentralPlacement`: center-outward permutation, inverse path-loss
  localization, strict concavity, symmetric-array optimality, and counterexample without the
  array-span bound.
* `Papers.arxiv_2509_02166.PhaseAlignment`: sequential Eq. (11) channel approximation bounds,
  phase wrapping, law of cosines, neighbor-aware $\lambda/2$ boundary preservation, Taylor and
  linearized candidate positions, single-antenna closed form, and multi-antenna cluster and
  covering-midpoint gain bounds.
* `Papers.arxiv_2509_02166.SlidingWindow`: minimum-range subset selection, midpoint rule,
  global optimality and linear pointer complexity of spatial-span sliding window, and non-uniform
  and uniform ($\tilde{Z} = 3$) counterexamples to the literal index-difference algorithm.
* `Papers.arxiv_2509_02166.Asymptotics`: virtual-user single-antenna benchmark scheme, uniform
  far-field asymptotic decay ($d \to \infty$), coherent gain distance monotonicity, and simulation
  array optimality.
* `Papers.arxiv_2509_02166.TwoStagePlacement`: end-to-end two-stage placement synthesis using
  Proposition 1's `phaseDerivApprox`, Remark 1 specialization, unified binary merge-sort and
  sliding-window $\mathcal{O}(N M \tilde{Z} \log(M \tilde{Z}))$ work bound, feasibility, and
  step-wise and global channel gain bounds.
* `Papers.arxiv_2509_02166.SimulationBounds`: complex phasor cone bounds, generalized pair
  midpoint selection, and simulation configuration estimates.
* `Papers.arxiv_2509_02166.SimulationWitness`: inductive sub-millimeter convergence, gain
  bounds, and joint intended-domain non-vacuity witness on the multi-antenna simulation system.
-/

@[expose] public section

namespace Papers.arxiv_2509_02166

end Papers.arxiv_2509_02166
