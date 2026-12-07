module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujin Kook, Won-Yong Shin, Seong-Lyun Kim,
   Seung-Woo Ko, "Energy-Efficient Edge Learning via Joint Data Deepening-and-Prefetching",
   arXiv:2402.11925 (v1), https://arxiv.org/abs/2402.11925. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2402_11925.Defs
public import Papers.arxiv_2402_11925.ClarityMetrics
public import Papers.arxiv_2402_11925.ThresholdDesign
public import Papers.arxiv_2402_11925.PrefetchingOpt
public import Papers.arxiv_2402_11925.ChannelFluctuation
public import Papers.arxiv_2402_11925.EnergyEfficiency

/-!
# Formalization of *Energy-Efficient Edge Learning via Joint Data Deepening-and-Prefetching*

Root umbrella module re-exporting all Lean 4 formalization modules for `arXiv:2402.11925v1`
(`Kook, Shin, Kim, Ko`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `Papers.«arxiv-2402.11925».Defs`: feature prefix projection, zero-padded reconstruction,
  monomial offloading power and energy, data depth, data-deepening filtration, hierarchical
  edge inference, and deepening ratio.
- `Papers.«arxiv-2402.11925».ClarityMetrics`: binary SVM hyperplane projection and distance
  clarity alongside multi-class negative Shannon entropy and posterior probability gap.
- `Papers.«arxiv-2402.11925».ThresholdDesign`: Gaussian Mahalanobis chi-square quantile
  threshold calibration, compact ellipsoid overlap maximization, and multi-class empirical
  error-clarity thresholding.
- `Papers.«arxiv-2402.11925».PrefetchingOpt`: two-stage stochastic prefetching formulation,
  strictly convex upper-bound reduction via Ahle's binomial raw-moment bound, KKT optimality,
  closed-form and clamped global policies, and parameter sensitivity asymptotics.
- `Papers.«arxiv-2402.11925».ChannelFluctuation`: Jensen inverse-channel inequality and
  unit-mean Gamma fading channel inverse-moment and fluctuation monotonicity.
- `Papers.«arxiv-2402.11925».EnergyEfficiency`: OSC vs. JD2P expected energy comparison,
  training-fraction energy-gain ratio optimization, discrepancy counterexamples, and an
  end-to-end multi-round non-vacuity witness.
-/

public section

namespace Papers.arxiv_2402_11925

end Papers.arxiv_2402_11925
