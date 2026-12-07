module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20108.ObservationModels.DDPMProcess
public import Papers.arxiv_2512_20108.ObservationModels.QuantizedChannel
public import Papers.arxiv_2512_20108.ObservationModels.ScalarQuantizer
public import Papers.arxiv_2512_20108.ObservationModels.SpatialLinear

/-!
# Problem Formulation, Observation Models, and Diffusion Preliminaries

Umbrella module re-exporting Section II (Problem Formulation and Preliminaries), the linear and
quantized model ingredients from Section III, and the shared operators used in Appendices A and B
of *Generative Spectrum Cartography: Unified Reconstruction and Active Sensing via Diffusion
Models* (`arXiv:2512.20108v2`), under standard Lean axioms.

## Submodules

* `Papers.arxiv_2512_20108.ObservationModels.SpatialLinear`: 2D PSD vectorization, partial
  isometry masks, linear-Gaussian observation model, and LMMSE Kalman operators.
* `Papers.arxiv_2512_20108.ObservationModels.ScalarQuantizer`: scalar standard normal PDF/CDF
  extensions, extended-real scalar quantization, and Gaussian interval coordinate likelihood.
* `Papers.arxiv_2512_20108.ObservationModels.QuantizedChannel`: vectorized quantized observation
  map, pushforward measure, and Markov observation kernel.
* `Papers.arxiv_2512_20108.ObservationModels.DDPMProcess`: DDPM forward/reverse kernels,
  cumulative retention schedule $\bar{\alpha}_t$, Tweedie estimator, and reverse sampling step.
-/
