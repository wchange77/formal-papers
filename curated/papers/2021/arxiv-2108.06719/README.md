# Synchronization of Frequency Modulated Multi-Agent Systems

Lean 4 formalization of Zhiyong Chen, *Synchronization of Frequency Modulated Multi-Agent Systems* (`arXiv:2108.06719v1`).

## Source & Attribution

- **Title**: *Synchronization of Frequency Modulated Multi-Agent Systems*
- **Author(s)**: Zhiyong Chen
- **Copyright**: Copyright © 2021 Zhiyong Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06719 (`arXiv:2108.06719v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

Every compiled mathematical definition, lemma, corollary, theorem, remark, and analytical model specification in `FMMAS.tex` (`arXiv:2108.06719v1`) and Fig. `\ref{fig.topo}` (`topo.jpg`) is formalized and verified with zero `sorry`s.

The exact 10-edge six-agent directed communication network illustrated in Fig. `\ref{fig.topo}` (`topo.jpg`) and the analytical oscillator models of Section VI Examples 1 and 2 are formally verified in `Examples.lean`. The remaining figure assets (`neuron.jpg` in Section I and MATLAB simulation / noise-robustness trajectories `exmp1*.pdf`, `exmp2*.pdf` in Section VI) are motivational or numerical simulation plots.

One compiled algebraic discrepancy in the Section III two-argument observer error-reduction step is documented with a verified counterexample and sharp repairs under `## Formalization Notes` below. In Section V, the network-level small-gain inequality `limsup ‖ϕ(t)‖ ≤ γ ‖A‖ limsup ‖χ(t)‖` is proved directly with the paper's exact constant `γ ‖A‖` via Schur-weighted aggregate observer Lyapunov functions.

## Formalization Notes

1. **Two-argument observer injection $\kappa(x, \hat x)$ vs. explicit $\hat\omega$-dependent formula** (`FMMAS.tex`, `arXiv:2108.06719v1`, Section II `\eqref{observeri}` lines 343–348, Section III `\eqref{observer}` lines 407–411, Lemma 3.1 proof lines 444–449 & 527–535, and Section VI Example 1 line 1576):
   - **Divergence**: In `\eqref{observeri}`, `\eqref{observer}`, line 447, line 534, and Example 1 (line 1576), the observer injection is written as a two-argument map $\kappa(x, \hat x)$ independent of $\hat\sigma$ (and hence of $\hat\omega = E\hat\sigma + \omega_c$). However, line 534 writes $\kappa(x, \hat x) = -\beta\tilde x - f(x) E K(\hat x)\tilde x - [f(\hat x) - f(x)]\hat\omega$, which explicitly uses $\hat\omega$ to cancel $[f(\hat x) - f(x)]\hat\omega$ and obtain `\eqref{tildexdynamics}` ($\dot{\tilde x} = f(x) E\nu - \beta\tilde x$, line 530).
   - **Verified counterexample**: `Papers.arxiv_2108_06719.no_twoArg_kappa_error_reduction_example1` (`Papers/arxiv_2108_06719/ObserverDesign.lean`) proves on Example 1's parameters ($E = [4.5, 0]$, $\omega_c = 3$, $f(v) = J v$) that for any $\beta \in \mathbb{R}$, $K_o \in \mathbb{R}^{2 \times 1}$, and $\hat x \neq x$, no $\hat\sigma$-independent vector $\kappa_{\mathrm{val}} \in \mathbb{R}^2$ satisfies $\hat\omega f(\hat x) - \omega f(x) + \kappa_{\mathrm{val}} = f(x) E \nu - \beta(\hat x - x)$ for all $(\sigma, \hat\sigma)$.
   - **Formalized repairs**:
     - Typing $\kappa$ with three arguments $(x, \hat x, \hat\sigma)$ matching $\mu$ (`observerKappa` in `ObserverDesign.lean`, algebraically equivalent to using $f(x)\hat\omega$ in `\eqref{observer}` via `carrierFreq_smul_add_observerKappa`) makes line 534 well-typed and yields both Lemma 3.1 (`exists_frequency_observer_gain`) and Theorem 5.1 (`exists_synchronizing_observer`) without altering any standing assumptions or gain bounds.
     - For linear skew-symmetric carriers $f(v) = J v$ ($J^\top = -J$, as in Example 1), the residual $\hat\omega J \tilde x$ is orthogonal to $\tilde x$ in $\dot V_2(\tilde x) = \langle \tilde x, \dot{\tilde x}\rangle$, so the literal two-argument observer (`IsFrequencyObserverTwoArg`) also satisfies Lemma 3.1 (`exists_frequency_observer_twoArg_skewSymm` in `Observer.lean`).
2. **Minor proof-level constants and Example 1 observer gain scaling**:
   - In Lemma 3.1 (`FMMAS.tex:556, 638`), $\rho$ is a placeholder for $\|PB\|$ from `\eqref{nubound2}`, and lines 575–590 / 663–688 omit a factor of $1/2$ when differentiating $V_1(\nu) = \nu^\top P\nu / 2$ and $\bar V_2(\tilde x) = \lambda_{\min}(P)\|\tilde x\|^2 / 2$; `observerBeta` enforces both `\eqref{beta3}` and $\beta \ge \frac{1}{8\lambda_{\min}(P)} + 2\lambda_{\min}(P)\theta^2\alpha^2$, preserving the exact final ISS gain $4\|PB\|\sqrt{\varpi(P)}$.
   - In Theorem 5.1 (`FMMAS.tex:1038, 1055–1057`), $\pi_i^a \ge 0$ (it can be $0$ at a spanning-tree root where $A_i = 0$ and $L_i U = 0$, or when $M = 0$), and $\|L_i U\| \le \|L U\|$, $\|A \mathbf{1}\| \le \sqrt{n}\|A\|$ are non-strict; choosing $b_\chi = 1 + \max_i (\pi_i^a / \pi_i^b)$ preserves $\pi_i^b > 0$ and $\pi_i^a + (1 - \pi_i^b) b_\chi < b_\chi$.
   - In Section VI Example 1 (`FMMAS.tex:1569`), $K_o = [1.80, 1.76]^\top$ makes $S - K_o E$ Hurwitz (`example1_observerError_isHurwitzStable`), while joint small-gain synthesis (`example1_joint_synchronization_theorem`) selects $(K_o, P)$ via `exists_observer_lyapunov_planar_scaled` to meet $\|P B\|\sqrt{\varpi(P)} < \gamma_o$.

## Module Structure

All paper declarations reside in `namespace Papers.arxiv_2108_06719` and are re-exported by `Papers/arxiv_2108_06719.lean`:

- **`Papers/arxiv_2108_06719/Defs.lean`** — Problem formulation (Sections I–II): frequency-modulated oscillator dynamics, frequency observer predicates (`IsFrequencyObserver`, `IsFrequencyObserverTwoArg`), network adjacency and directed spanning-tree connectivity (Assumption 1), distributed control decomposition, closed-loop dynamics, and state/frequency synchronization targets.
- **`Papers/arxiv_2108_06719/LyapunovISS.lean`** — Matrix, Lyapunov, and ISS foundations: Kronecker L2 operator-norm bounds, Hurwitz Lyapunov matrix construction, finite-horizon and global ISS `limsup` comparison, Perron–Frobenius/Schur network aggregation weights, and Kronecker–Riccati modal Hurwitz stability.
- **`Papers/arxiv_2108_06719/ObserverDesign.lean`** — Nonlinear observer gain construction (Section III): gain operator `K(x̂)`, Fréchet derivative, coordinate transformation `(ν, x̃)`, compact-annulus Lipschitz/norm bounds, two-argument `κ` discrepancy counterexample on Example 1's carrier, skew-symmetric oscillator norm conservation (Remark 3.3), and planar observer Lyapunov construction (Corollary 3.1).
- **`Papers/arxiv_2108_06719/Observer.lean`** — Frequency observer convergence (Section III): finite-horizon tube invariance, global composite Lyapunov ISS inequalities, Lemma 3.1 (`exists_frequency_observer_gain`), and skew-symmetric two-argument variant (`exists_frequency_observer_twoArg_skewSymm`).
- **`Papers/arxiv_2108_06719/Consensus.lean`** — Perturbed consensus (Section IV): Laplacian `H`-matrix coordinate decomposition, finite-horizon `ζ`/`χ` bounds, Lemma 4.1 (`perturbed_consensus_gain`, `exists_perturbed_consensus_gain`), and Remark 4.1 algebraic Riccati gain design (`isHurwitzStable_consensusMatrix_of_riccati`).
- **`Papers/arxiv_2108_06719/Synchronization.lean`** — Closed-loop synchronization (Section V): Theorem 5.1 (`exists_synchronizing_observer`, `exists_synchronizing_observer_explicit`, `exists_synchronizing_observer_of_lt_inv`) and Remark 5.1 uniform semi-global observer synthesis.
- **`Papers/arxiv_2108_06719/Examples.lean`** — Examples and non-vacuity (Section VI & Remark 5.2): six-agent directed topology with verified Laplacian spectrum, Example 1 sinusoidal oscillators, Example 2 Hindmarsh–Rose neuronal oscillators, joint Theorem 5.1 satisfiability witnesses for both six-agent systems, and a non-degenerate closed-loop trajectory witnessing frequency synchronization without phase synchronization (Remark 5.2).

### Shared Library Support

- **`PaperLib.Combinatorics.Digraph.SpanningTreeSpectrum`** — Directed spanning in-tree spectral characterization for weighted out-Laplacians (`Digraph.HasSpanningInTree`, simple zero eigenvalue, nonnegative normalized left kernel vector, and reduced Hurwitz `H`-matrix similarity decomposition `Matrix.exists_outLaplacian_hMatrix_fin`).
