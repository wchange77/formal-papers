# Which Waveguide Network Realizes a Prescribed Transmission Profile? An Exact Forward Construction

Lean 4 formalization of Tristan M. Lawrie, *Which Waveguide Network Realizes a Prescribed Transmission Profile? An Exact Forward Construction* (`arXiv:2606.23645v1`), developed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies observed while formalizing Tristan M. Lawrie, *Which Waveguide Network Realizes a Prescribed Transmission Profile? An Exact Forward Construction* (`arXiv:2606.23645v1`, `main.tex`).

### 1. Refractive-Index Placement in the Single-Layer Transmission Formula (Section III, Equations (26)–(27))

- **Source location**: `main.tex`, Section III, lines 720–727, 768–796, 815–821, and 833–841 (equations (12)–(13), (19)–(20), (24), (26), and (27)).
- **Note**: Setting $k_l = k_r = k$ and $k_d = k_u = k_p = n_p k$ in the $4 \times 4$ vertex scattering matrix $S_v$ (equation (20)), combining with the bond phase matrix $P$ (equation (24)), and evaluating the Schur complement $S_p = S_{\mathcal{LL}} + S_{\mathcal{LB}}[I - P S_{\mathcal{BB}}]^{-1} P S_{\mathcal{BL}}$ (equation (26)) produces the off-diagonal transmission entry
  $$t_{\mathrm{Schur}} = \frac{i \sin(k n_p \ell_p)}{n_p \bigl(\cos(k_y p \ell - \phi_p) - \cos(k n_p \ell_p)\bigr) + i \sin(k n_p \ell_p)},$$
  where $n_p$ multiplies $\cos(k_y p \ell - \phi_p) - \cos(k n_p \ell_p)$ in the denominator. Equation (27) (`\eqref{eq: Transmission Definition}`) instead writes
  $$t_p = \frac{i n_p \sin(k n_p \ell_p)}{\cos(k_y p \ell - \phi_p) - \cos(k n_p \ell_p) + i n_p \sin(k n_p \ell_p)},$$
  where $n_p$ multiplies $i \sin(k n_p \ell_p)$ (which arises when the vertex junction impedance ratio uses $k_p = k / n_p$ while the bond propagation phase retains $k n_p \ell_p$, or when $n_p = 1$).
- **Lean counterexample**: `Papers.arxiv_2606_23645.layerTransmission_ne_layerScatteringMatrix_counterexample` in `Papers/arxiv_2606_23645/QuantumGraphLayer.lean` evaluates both formulas at the physical parameters $k = 1$, $n_p = 2$, $\ell_p = \pi / 4$, $k_y = 0$, $\ell = 1$, $\phi_p = 0$, $p = 1$, proving $(S_p)_{0,1} = i / (2 + i)$ while $t_p = 2i / (1 + 2i)$ and $i / (2 + i) \ne 2i / (1 + 2i)$.
- **Amended formalization**: `Papers.arxiv_2606_23645.layerScatteringMatrix_of_refractiveIndex` proves the exact Schur complement for general $k_p = n_p k$, `Papers.arxiv_2606_23645.layerScatteringMatrix_unit_index` proves exact agreement with equation (27) when $n_p = 1$, and Sections IV–VI use `layerTransmission` (`t_p` of equation (27)) as required by the harmonic reactance series of equation (36).

### 2. Pure-Sine Harmonic Edge Case in Principal-Branch $\arctan(b/a)$ Magnetic Phase (Sections V and VI, Equations (47) and (53))

- **Source location**: `main.tex`, Section V, lines 1024–1052 and 1263 (equations (46)–(47)), and Section VI, lines 1339–1377 (equations (52)–(53)).
- **Note**: Equations (47) and (53) write $\phi_p = \arctan(b_p / a_p)$ and $\phi_{p,q} = \arctan(b_{p,q} / a_{p,q})$ to invert $a = ((-1)^q / n) \cos\phi$ and $b = ((-1)^q / n) \sin\phi$ with $n = 1/\sqrt{a^2 + b^2} > 0$. As noted on line 1263, whenever $a \ne 0$, choosing the parity of $q$ so that $(-1)^q a > 0$ makes the principal-branch formula exact. However, for a pure sine harmonic ($a = 0, b \ne 0$), $\cos(\arctan r) = 1 / \sqrt{1 + r^2} > 0$ for every finite real $r \in \mathbb{R}$, so no real argument to $\arctan$ yields $a = 0$; recovering $(0, b)$ requires the limiting quarter-turn phase $\phi = \pm\pi/2$.
- **Lean counterexample**: `Papers.arxiv_2606_23645.synthMagneticPhaseArctan_pure_sine_counterexample` in `Papers/arxiv_2606_23645/ParameterSynthesis.lean` proves for $(a, b) = (0, 1)$ (where $n = 1 > 0$) that $((-1)^q / n)\cos(\arctan r) \ne 0$ for every $q \in \mathbb{Z}$ and every $r \in \mathbb{R}$, whereas the four-quadrant phase `synthMagneticPhase 0 1 q` recovers $(0, 1)$ for every $q \in \mathbb{Z}$.
- **Amended formalization**: `synthRefractiveIndex_arctan_cos` and `synthRefractiveIndex_arctan_sin` formalize principal-branch $\arctan(b/a)$ recovery under $(-1)^q a > 0$ (whose satisfiability for all $a \ne 0$ above the physical separation bound is proved in `exists_resonantIndex1D_arctan` and `exists_resonantIndex2D_arctan`), while `synthMagneticPhase` defines $\phi = \arg((-1)^q(a + i b))$, coinciding identically with $\arctan(b/a)$ whenever $(-1)^q a > 0$ (`synthMagneticPhase_eq_arctan`) and recovering $(a, b)$ unconditionally across all four quadrants including pure sine harmonics (`synthRefractiveIndex_cos`, `synthRefractiveIndex_sin`).

## Source & Attribution

- **Title**: *Which Waveguide Network Realizes a Prescribed Transmission Profile? An Exact Forward Construction*
- **Author(s)**: Tristan M. Lawrie
- **Copyright**: Copyright © 2026 Tristan M. Lawrie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23645 (`arXiv:2606.23645v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical definitions, quantum-graph scattering derivations, Fourier series decompositions, and exact parameter-synthesis constructions of Sections II–VI of `arXiv:2606.23645v1` (equations (1)–(55)) under standard Lean axioms:

- **Section II (`Papers/arxiv_2606_23645/InterfaceScattering.lean`, equations (1)–(9))**: 2D Helmholtz plane-wave scattering across a thin interface separating semi-infinite half-spaces $\Omega_-$ and $\Omega_+$, continuity $T = 1 + R$, Robin jump boundary reactance $F(k_y) = i(1/T(k_y) - 1) = k^2\alpha(k_y)/(2k_x)$, and passive energy conservation $|R|^2 + |T|^2 = 1$ with $0 < |T|^2 \le 1$.
- **Section III (`Papers/arxiv_2606_23645/QuantumGraphVertex.lean` and `Papers/arxiv_2606_23645/QuantumGraphLayer.lean`, equations (10)–(28))**: Periodic single-layer `MetricGraph` carrier with vertex degree $4$, 1D magnetic Schrödinger operator $(-i\partial_z + A)^2\psi = k_e^2\psi$ on edges, Bloch plane-wave solutions, integral gauge transformation removing edge magnetic potentials, Kirchhoff–Neumann vertex conditions and equivalence with the $4 \times 4$ vertex scattering matrix $S_v$ (including flux-weighted reciprocity and unitarity), Peierls phase line integrals, bond phase matrix $P$, Schur-complement single-layer scattering matrix $S_p$, and passive single-layer energy conservation.
- **Section IV (`Papers/arxiv_2606_23645/InfiniteLayerCascade.lean`, equations (29)–(36))**: Two-layer coupling with inter-layer phase $\Psi = e^{i k \epsilon}$, convergence of the multiple-scattering trajectory series $\sum_{j=0}^\infty t_2 \Psi (r_2 \Psi r_1 \Psi)^j t_1 = t_2 \Psi t_1 / (1 - r_1 r_2 \Psi^2)$, zero-spacing limit $\epsilon \to 0^+$ ($\Psi \to 1$) yielding additivity of reactances, finite-set cascade recursion, and equivalence of infinite-connection cascades with harmonic reactance series.
- **Section V (`Papers/arxiv_2606_23645/ParameterSynthesis.lean`, `Papers/arxiv_2606_23645/FourierSeries1D.lean`, and `Papers/arxiv_2606_23645/InverseDesign1D.lean`, equations (37)–(49))**: Passive intensity-to-reactance inversion $F(k_y) = \sqrt{1/T_{\mathrm{mag}}(k_y) - 1}$, 1D trigonometric Fourier expansion on $[-\pi/\ell, \pi/\ell]$ via `AddCircle (2 * Real.pi / ℓ)`, quarter-wave resonant parameter synthesis $(n_p, \phi_p, \ell_p)$, parity selection for principal-branch $\arctan(b_p / a_p)$, physical bond-length bound $\ell_p \ge p\ell$, unrestricted active-support and full $\mathbb{N}$-indexed 1D exact forward constructions (`exact_forward_construction_support_1D`, `exact_forward_construction_1D`), finite-valency realization (`concrete_single_harmonic_filter_1D`), and smooth infinite-harmonic Poisson realization (`poisson_infinite_filter_1D`).
- **Section VI (`Papers/arxiv_2606_23645/HalfLatticeFourier2D.lean` and `Papers/arxiv_2606_23645/InverseDesign2D.lean`, equations (50)–(55))**: 2D half-lattice $\Omega = \{(0,0)\} \cup \{(p,q) : p > 0\} \cup \{(0,q) : q > 0\}$, 2D periodic `MetricGraph` carriers, 2D trigonometric Fourier expansion on $[-\pi/\ell, \pi/\ell]^2$ via `UnitAddTorus (Fin 2)`, 2D parameter synthesis $(n_{p,q}, \phi_{p,q}, \ell_{p,q})$, Euclidean separation bound $\ell_{p,q} \ge \ell\sqrt{p^2 + q^2}$, unrestricted active-support and full $\Omega$-indexed 2D exact forward constructions (`exact_forward_construction_support_2D`, `exact_forward_construction_2D`), finite-valency realization (`concrete_single_harmonic_filter_2D`), and smooth infinite-harmonic 2D Poisson realization (`poisson_infinite_filter_2D`).

The numerical COMSOL beam simulations and finite-valency pruning plots in Figures 3 and 4 of `arXiv:2606.23645v1` are illustrative numerical demonstrations rather than theorem statements; the formalization verifies exact closed-form finite-valency and infinite-harmonic passive filter realizations alongside the general 1D and 2D synthesis theorems.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root Umbrella | `Papers/arxiv_2606_23645.lean` | Re-exports all nine modules |
| Section II (eqs. (1)–(9)) | `Papers/arxiv_2606_23645/InterfaceScattering.lean` | `leftHalfSpaceField_helmholtz`, `rightHalfSpaceField_helmholtz`, `interface_continuity_iff`, `interface_robin_jump_iff`, `passive_energy_conservation` |
| Section III (eqs. (10)–(20)) | `Papers/arxiv_2606_23645/QuantumGraphVertex.lean` | `layerMetricGraph1D_vertexDegree`, `blochEdgeWavefunction_solves_magneticSchrodinger`, `gaugeTransformed_kirchhoff_at_zero_iff`, `vertexScatteringMatrix_iff_kirchhoff`, `vertexScatteringMatrix_flux_unitary_real` |
| Section III (eqs. (21)–(28)) | `Papers/arxiv_2606_23645/QuantumGraphLayer.lean` | `bondPhaseMatrix_iff_edge_phases`, `lead_amplitudes_eq_layerScatteringMatrix`, `layerScatteringMatrix_eq`, `layer_passive_energy_conservation`, `layerTransmission_ne_layerScatteringMatrix_counterexample` |
| Section IV (eqs. (29)–(36)) | `Papers/arxiv_2606_23645/InfiniteLayerCascade.lean` | `coupledTwoLayerScattering_eq`, `hasSum_twoLayerTrajectory`, `tendsto_twoLayerTransmission_zero_spacing`, `finsetCascadeTransmission_insert`, `infiniteFilterTransmission_layerTransmission_eq_series` |
| Sections V–VI Synthesis | `Papers/arxiv_2606_23645/ParameterSynthesis.lean` | `normSq_transmissionOfReactance_reactanceOfIntensity`, `exists_resonantIndex_arctan_sign`, `synthMagneticPhase_eq_arctan`, `layerReactance_synth`, `synthBondLength_ge_euclidean2D_iff` |
| Section V Fourier (eqs. (40)–(41)) | `Papers/arxiv_2606_23645/FourierSeries1D.lean` | `filterMetricGraph1D`, `supportFilterMetricGraph1D`, `hasSum_fourier1D_of_summable`, `fourier_poissonReactance1D` |
| Section V Inverse Design (eqs. (37)–(49)) | `Papers/arxiv_2606_23645/InverseDesign1D.lean` | `exact_forward_construction_support_1D`, `exact_forward_construction_1D`, `concrete_single_harmonic_filter_1D`, `poisson_infinite_filter_1D` |
| Section VI Fourier (eqs. (50), (52)) | `Papers/arxiv_2606_23645/HalfLatticeFourier2D.lean` | `halfLattice2D_neg_iff`, `filterMetricGraph2D`, `supportFilterMetricGraph2D`, `hasSum_fourier2D_of_summable`, `fourier_poissonReactance2D` |
| Section VI Inverse Design (eqs. (50)–(55)) | `Papers/arxiv_2606_23645/InverseDesign2D.lean` | `infiniteFilterTransmission2D_eq_filterTransmission2D`, `exact_forward_construction_support_2D`, `exact_forward_construction_2D`, `concrete_single_harmonic_filter_2D`, `poisson_infinite_filter_2D` |
| Formalization notes & Notes | `## Formalization Notes` | Statement discrepancies, counterexamples, and amended statements |
