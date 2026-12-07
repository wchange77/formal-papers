# High Order Mimetic Symplectic Methods For Hamiltonian Systems

Lean 4 formalization of Anand Srinivasan and José E. Castillo, *High Order Mimetic Symplectic
Methods For Hamiltonian Systems* (`arXiv:2310.04998v1`, submitted 2023-10-07).

## Scope & Verification

Every mathematical definition, operator construction, conservation law, symplecticity theorem,
time-reversibility theorem, fourth-order truncation/local-error bound, and numerical-example
equation in `arXiv:2310.04998v1` (`SymplecticMethods_Report.tex`, Sections 2–4) is formalized
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical
CPU timing and floating-point benchmark plots (Figures 1–5 in Section 4) are outside mathematical
theorem scope, while the underlying continuum and semi-discrete PDEs, continuum and semi-discrete wave
Hamiltonians, continuum shallow-water mass and Hamiltonian conservation, semi-discrete
shallow-water mass conservation and lake-at-rest equilibrium, and Gaussian initial conditions
for both Example 1 (1D wave equation) and Example 2 (1D nonlinear shallow-water equations) are
formalized in `ShallowWater.lean`. Ten typographical, notational, and mathematical discrepancies or
specialization adjustments in the preprint are documented with adjusted formulations and (where
applicable) compiling Lean counterexamples in `## Formalization Notes`.

## Module Map

- [`MimeticContinuum.lean`](Papers/arxiv_2310_04998/MimeticContinuum.lean): Three-dimensional extended Gauss divergence
  theorem specializing Section 2, Eq. (1) from general smooth 3D regions
  $\Omega \subset \mathbb{R}^3$ to rectangular boxes $[a, b] \subset \mathbb{R}^3$
  (`extended_gauss_divergence_box3D`), 1D integration by parts, staggered 1D grid geometry,
  weighted diagonal quadrature inner products, mimetic boundary operator
  $\hat{\mathbf{B}} = Q\hat{\mathbf{D}} + \mathbf{G}^T P$, and second-order exact-duality
  staggered mimetic operators (Section 2, Eqs. 1–7).
- [`MimeticOperators4.lean`](Papers/arxiv_2310_04998/MimeticOperators4.lean): Fourth-order Castillo–Grone / Corbino–Castillo
  staggered divergence (`corbinoDiv4`), gradient (`corbinoGrad4`), strictly positive diagonal
  quadratures (`corbinoQuadQ4`, `corbinoQuadP4`), exact discrete global conservation laws, and
  second-order staggered interpolants (Section 2, Eqs. 3–6).
- [`MimeticBoundary4.lean`](Papers/arxiv_2310_04998/MimeticBoundary4.lean): Fourth-order mimetic boundary operator
  $\hat{\mathbf{B}}_4 = Q_4 \hat{\mathbf{D}}_4 + \mathbf{G}_4^T P_4$, interior duality away
  from 6-cell boundary layers, non-exactness, zero defect row/column sums, and $\mathcal{O}(h^2)$
  boundary pairing convergence (Section 2, Eq. 7).
- [`MimeticAccuracy4.lean`](Papers/arxiv_2310_04998/MimeticAccuracy4.lean): Fourth-order polynomial exactness up to
  degree 4 (`corbinoDiv4_mulVec_poly4`, `corbinoGrad4_mulVec_poly4`) and $\mathcal{O}(h^4)$ Taylor
  truncation error bounds on $C^5$ fields (`corbinoDiv4_trunc_bound`, `corbinoGrad4_trunc_bound`)
  (Section 2, Eq. 6).
- [`WaveHamiltonian.lean`](Papers/arxiv_2310_04998/WaveHamiltonian.lean): Continuum and semi-discrete 1D two-way wave
  energy balance, Hamiltonian time-invariance, self-adjointness of the mimetic Laplacian
  $\mathbf{L} = \hat{\mathbf{D}}\mathbf{G}$, and canonical block symplectic matrix form
  $\mathcal{J} Q^{-1} \nabla_{\mathbf{u},\mathbf{v}} \mathbf{H}$ (Sections 2.1–2.2, Eqs. 8–25).
- [`RelaxationRungeKutta.lean`](Papers/arxiv_2310_04998/RelaxationRungeKutta.lean): Explicit Runge–Kutta stages, classical
  RK4 tableau, Cooper–Sanz-Serna symplecticity obstruction for explicit RK methods, Relaxation
  Runge–Kutta (RRK) energy-norm conservation, semi-discrete wave quadratic energy formula, and
  bisection convergence bounds for `RRK-root` (Section 3.1, Eqs. 26–31).
- [`SplittingDefs.lean`](Papers/arxiv_2310_04998/SplittingDefs.lean): Block-off-diagonal linear generators, second- and
  fourth-order truncated exponentials, eight-word free-algebra splitting jets (`SplittingJet4`),
  and full 30-word degree-4 nonlinear Lie-series splitting jets (`FullSplittingJet4`,
  `splittingStep_hasSmoothLocalOrder_four_of_fullJet4`) for separable Hamiltonian systems
  (Section 3).
- [`SymplecticIntegrators.lean`](Papers/arxiv_2310_04998/SymplecticIntegrators.lean): Forest–Ruth, Omelyan–Mryglod–Folk
  PEFRL, staggered Leapfrog, and fourth-order 5-stage concatenated composition methods — exact
  time-reversibility, Fréchet symplecticity, and both linear and general $C^\infty$ nonlinear
  fourth-order local accuracy (`forestRuthStep_hasSmoothLocalOrder_four`,
  `pefrlParamStep_hasSmoothLocalOrder_four_of_polys`, `comp4Step_hasSmoothLocalOrder_four`)
  (Sections 3.2–3.3, Eqs. 32–36).
- [`ShallowWater.lean`](Papers/arxiv_2310_04998/ShallowWater.lean): Example 1 Gaussian initial displacement positivity and
  joint non-vacuity witness on `N = 12` fourth-order mimetic operators (with non-empty interior
  duality range `6 ≤ k ≤ 7`), continuum 1D nonlinear shallow-water mass and Hamiltonian conservation
  (`hasDerivAt_shallowWaterMass_eq_zero`, `hasDerivAt_shallowWaterEnergy_eq_zero`), coupled
  semi-discrete shallow-water system (`shallowWaterDiscreteRhs`) with semi-discrete mass
  conservation (`hasDerivAt_discreteShallowWaterMass_corbino4_eq_zero`) and lake-at-rest
  equilibrium (`shallowWaterDiscreteRhs_const_zero`), and Example 2 Gaussian initial condition
  positivity (Section 4, Eqs. 37–38).

## Formalization Notes

The following mathematical discrepancies and specialization or domain adjustments appear relative
to the compiled LaTeX source `SymplecticMethods_Report.tex` (`arXiv:2310.04998v1`, submitted
2023-10-07):

1. **Matrix dimensions of the staggered interpolants $I_D$ and $I_G$ (Section 2, line 130)**
   - **Source statement**: Line 130 writes
     $I_D \in \mathbb{R}^{(N+1) \times (N+2)} : \mathcal{N} \to \hat{\mathcal{C}}$ and
     $I_G \in \mathbb{R}^{(N+2) \times (N+1)} : \hat{\mathcal{C}} \to \mathcal{N}$.
   - **Mathematical issue**: Because nodal vectors in $\mathcal{N}$ lie in $\mathbb{R}^{N+1}$ and
     extended cell-center vectors in $\hat{\mathcal{C}}$ lie in $\mathbb{R}^{N+2}$, the printed
     matrix dimensions of $I_D$ and $I_G$ are swapped relative to their stated domain and
     codomain.
   - **Formalization**: `staggeredInterpD2` in [`MimeticOperators4.lean`](Papers/arxiv_2310_04998/MimeticOperators4.lean)
     has type `Matrix (Fin (N + 2)) (Fin (N + 1)) ℝ` (mapping $\mathcal{N} \to \hat{\mathcal{C}}$,
     `staggeredInterpD2_mulVec_affine`), while `staggeredInterpG2` has type
     `Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ` (mapping $\hat{\mathcal{C}} \to \mathcal{N}$,
     `staggeredInterpG2_mulVec_affine`).

2. **Matrix dimensions of the boundary operator $\mathbf{B}$ (Section 2, line 131)**
   - **Source statement**: The text writes $\mathbf{B} \in \mathbb{R}^{(N+2) \times (N+2)}$.
   - **Mathematical issue**: Because $\mathbf{v} \in \mathbb{R}^{N+1}$,
     $\hat{\mathbf{f}} \in \mathbb{R}^{N+2}$, $\hat{\mathbf{D}} \in \mathbb{R}^{(N+2) \times (N+1)}$,
     and $\mathbf{G}^T P \in \mathbb{R}^{(N+2) \times (N+1)}$, both the pairing
     $\langle \mathbf{B}\mathbf{v}, \hat{\mathbf{f}} \rangle$ in Eq. (5) and the matrix identity
     $Q\hat{\mathbf{D}} + \mathbf{G}^T P = \hat{\mathbf{B}}$ in Eq. (7) require $\mathbf{B}$ to
     be rectangular of dimension $(N + 2) \times (N + 1)$ (`boundaryMatrix_dim_ne` in
     [`MimeticContinuum.lean`](Papers/arxiv_2310_04998/MimeticContinuum.lean)).
   - **Formalization**: `exactBoundaryMatrix` is defined in
     `Matrix (Fin (N + 2)) (Fin (N + 1)) ℝ` with `-1` in entry `(0, 0)`, `+1` in entry
     `(Fin.last (N + 1), Fin.last N)`, and `0` elsewhere (`discrete_gauss_divergence_of_exact_boundary`
     in [`MimeticContinuum.lean`](Papers/arxiv_2310_04998/MimeticContinuum.lean)).

3. **Explicit Runge–Kutta stage slope recurrence (Section 3.1, Eq. 27, line 235)**
   - **Source statement**: Eq. (27) prints
     $\mathbf{k}_s^n = \mathbf{u}^n + \Delta t \sum_{j=1}^{i-1} f(t^n + c_j \Delta t, a_{ij}\mathbf{k}_j^n)$.
   - **Mathematical issue**: This conflates the internal stage state $Y_i$ with the stage slope
     $\mathbf{k}_i^n$ and places $a_{ij}$ inside the nonlinear evaluation $f$.
   - **Formalization**: `explicitRKStageY` and `explicitRKStageK` in
     [`RelaxationRungeKutta.lean`](Papers/arxiv_2310_04998/RelaxationRungeKutta.lean) implement the standard explicit
     Runge–Kutta recurrence $Y_i = \mathbf{u}^n + \Delta t \sum_{j < i} a_{ij} \mathbf{k}_j^n$ and
     $\mathbf{k}_i^n = f(t^n + c_i \Delta t, Y_i)$, matching Eq. (28) (`norm_sq_explicitRKStep_sub`).

4. **Extraneous additive term $+\mathbf{R}$ in the RRK wave energy quadratic (Section 3.1, Eq. 31, lines 256–259)**
   - **Source statement**: Eq. (31) writes
     $E^{n+1} = E^n + (\gamma^n)^2 \Delta t^2 \mathbf{T} + 2\gamma^n \Delta t \mathbf{E} + \mathbf{R}$,
     where $\mathbf{R} = \langle \mathbf{v}^n, \mathbf{v}^n \rangle_Q + \langle \mathbf{u}^n, \mathbf{u}^n \rangle_Q$
     and $\mathbf{E} = \langle \mathbf{v}^n, \mathbf{d}_v^n \rangle_Q + \langle \mathbf{u}^n, \mathbf{G}\mathbf{d}_u^n \rangle_P$.
   - **Mathematical issue**: Expanding $E(\mathbf{u}^n + \gamma^n \Delta t\,\mathbf{d}_u^n, \mathbf{v}^n + \gamma^n \Delta t\,\mathbf{d}_v^n)$
     already includes $E^n$, so the trailing $+\mathbf{R}$ term is spurious (and the second inner
     product in $\mathbf{E}$ pairs $\mathbf{G}\mathbf{u}^n$ with $\mathbf{G}\mathbf{d}_u^n$ in
     $\mathbb{R}^{N+1}$ rather than $\mathbf{u}^n \in \mathbb{R}^{N+2}$ with
     $\mathbf{G}\mathbf{d}_u^n \in \mathbb{R}^{N+1}$). At $\gamma^n = 0$, the exact energy
     satisfies $E^{n+1} = E^n$, whereas the literal right-hand side of Eq. (31) evaluates to
     $E^n + \mathbf{R} \ne E^n$ whenever $\mathbf{R} > 0$
     (`waveEnergyQuad_literalEq31_ne_at_zero` and `exists_waveEnergyQuad_literalEq31_ne_at_zero` in
     [`RelaxationRungeKutta.lean`](Papers/arxiv_2310_04998/RelaxationRungeKutta.lean)).
   - **Formalization**: `waveEnergyQuad_rrk_eq` and `waveEnergyQuad_rrk_preserved` in
     [`RelaxationRungeKutta.lean`](Papers/arxiv_2310_04998/RelaxationRungeKutta.lean) prove the exact quadratic expansion
     $E^{n+1} = E^n + (\gamma^n)^2 \Delta t^2 \mathbf{T} + 2\gamma^n \Delta t \mathbf{E}_{\mathrm{cross}}$
     with $\mathbf{E}_{\mathrm{cross}} = \langle \mathbf{v}^n, \mathbf{d}_v^n \rangle_Q + \langle \mathbf{G}\mathbf{u}^n, \mathbf{G}\mathbf{d}_u^n \rangle_P$.

5. **Sign of the position update in the Forest–Ruth scheme (Section 3.2, Eq. 32, line 266)**
   - **Source statement**: Eq. (32) prints $\mathbf{u}_{i+1} = \mathbf{u}_i - c_i \Delta t\,\mathbf{v}_i$
     together with $\mathbf{v}_{i+1} = \mathbf{v}_i + d_i \Delta t\,F(\mathbf{u}_{i+1})$.
   - **Mathematical issue**: For the semi-discrete wave equation $\mathbf{u}_t = \mathbf{v}$,
     $\mathbf{v}_t = \mathbf{L}\mathbf{u}$ (Eq. 22), the minus sign reverses the velocity coupling
     to $\mathbf{u}_t = -\mathbf{v}$, turning a restoring force $F(\mathbf{u}) = -\mathbf{u}$ into
     $\mathbf{u}_{tt} = +\mathbf{u}$ (`forestRuthLiteralStep_first_order_neg` in
     [`SymplecticIntegrators.lean`](Papers/arxiv_2310_04998/SymplecticIntegrators.lean)).
   - **Formalization**: `forestRuthStep` in
     [`SymplecticIntegrators.lean`](Papers/arxiv_2310_04998/SymplecticIntegrators.lean) uses the positive drift update
     $\mathbf{u}_{i+1} = \mathbf{u}_i + c_i \Delta t\,\mathrm{vel}(\mathbf{v}_i)$, which is
     symplectic (`isSymplecticFDerivAt_forestRuthStep`), time-reversible (`forestRuthStep_neg_self`),
     and fourth-order accurate on both linear and general $C^\infty$ nonlinear separable systems
     (`forestRuth_linear_order_four`, `forestRuthStep_hasSmoothLocalOrder_four`).

6. **Negative substeps and final-stage typo in the PEFRL scheme (Section 3.2, line 272 & Eq. 33, line 278)**
   - **Source statement**: Line 272 states that PEFRL avoids the backward substeps of Forest–Ruth,
     and Eq. (33) (line 278) prints $\mathbf{u}^{n+1} = \mathbf{u}_4 + \Delta t\,\xi\,\mathbf{u}^{n+1}$.
   - **Mathematical issue**:
     1. Both the kick coefficient $\lambda \approx -0.02094 < 0$ (`pefrlLambda_neg`) and the
        central drift coefficient $1 - 2(\chi + \xi) \approx -1.80038 < 0$ (`pefrl_mid_drift_neg`)
        are strictly negative, so PEFRL still contains backward substeps.
     2. Writing $\mathbf{u}^{n+1}$ on the right-hand side of $\mathbf{u}^{n+1} = \mathbf{u}_4 + \Delta t\,\xi\,\mathbf{u}^{n+1}$
        makes the final update implicit $(1 - \Delta t\,\xi)^{-1}\mathbf{u}_4$, which fails to
        preserve nonzero equilibria (`pefrlLiteralStep_ne_equilibrium`) and is not symplectic
        (`not_isSymplecticFDerivAt_pefrlLiteralStep` in
        [`SymplecticIntegrators.lean`](Papers/arxiv_2310_04998/SymplecticIntegrators.lean)).
   - **Formalization**: `pefrlParamStep` / `pefrlStep` in
     [`SymplecticIntegrators.lean`](Papers/arxiv_2310_04998/SymplecticIntegrators.lean) use the explicit final drift
     $\mathbf{u}^{n+1} = \mathbf{u}_4 + \Delta t\,\xi\,\mathrm{vel}(\mathbf{v}^{n+1})$, which is
     explicit, symplectic (`isSymplecticFDerivAt_pefrlParamStep`), time-reversible
     (`pefrlParamStep_neg_self`), second-order accurate unconditionally and fourth-order accurate
     whenever the PEFRL order equations hold on general $C^\infty$ nonlinear separable systems
     (`pefrlParamStep_hasSmoothLocalOrder_two`, `pefrlParamStep_hasSmoothLocalOrder_four_of_polys`,
     `exists_pefrlOrderPolys_eq_zero`), with `< 10^{-16}` degree-4 truncation residual for the
     published 16-digit parameters (`pefrl_order_four_residual_lt`,
     `pefrlStep_nonlinear_jet4_residual_lt`).

7. **Time-reversibility of Forest–Ruth and PEFRL (Section 3.3, line 283)**
   - **Source statement**: Line 283 states that the FR and PEFRL schemes do not possess
     time-reversibility because they are not staggered in time.
   - **Mathematical issue**: Both Forest–Ruth and PEFRL have palindromic splitting weight
     sequences and satisfy exact time-reversibility $\Phi_{-\Delta t} \circ \Phi_{\Delta t} = \mathrm{id}$
     (`forestRuthStep_neg_self` and `pefrlParamStep_neg_self` in
     [`SymplecticIntegrators.lean`](Papers/arxiv_2310_04998/SymplecticIntegrators.lean)).

8. **Harmonic-oscillator specialization in the concatenated composition scheme (Section 3.3, Eqs. 35–36, lines 289–294)**
   - **Source statement**: Eqs. (35)–(36) write the $s$-stage composition recurrence as
     $\mathbf{u}_k - \mathbf{u}_{k-1} = -(\beta_k + \alpha_{k-1})\,\Delta t\,\mathbf{v}_{k-1}$,
     $\mathbf{v}_k - \mathbf{v}_{k-1} = (\beta_k + \alpha_k)\,\Delta t\,\mathbf{u}_k$, and
     $\mathbf{u}^{n+1} - \mathbf{u}_s = -\alpha_s\,\Delta t\,\mathbf{v}_s$,
     $\mathbf{v}^{n+1} = \mathbf{v}_s$ (referring in prose to an "$s$-order composition method",
     where $s$ denotes the stage count, e.g. $s = 5$ for order 4).
   - **Mathematical issue**: As written, Eqs. (35)–(36) specialize the vector field to the linear
     harmonic oscillator $\mathbf{u}_t = -\mathbf{v}$, $\mathbf{v}_t = \mathbf{u}$ rather than the
     general separable system $\mathbf{u}_t = \mathrm{vel}(\mathbf{v})$,
     $\mathbf{v}_t = \mathrm{force}(\mathbf{u})$ (such as Eq. 22).
   - **Formalization**: `compConcatStep` and `comp4Step` in
     [`SymplecticIntegrators.lean`](Papers/arxiv_2310_04998/SymplecticIntegrators.lean) formalize the general
     $(\mathrm{vel}, \mathrm{force})$ recurrence (`compConcatStep_eq_sympEuler_fold`,
     `isSymplecticFDerivAt_comp4Step`, `comp4Step_neg_self`, `comp4Step_linear_order_four`,
     `comp4Step_hasSmoothLocalOrder_four`), while
     `compLiteralOscillatorStep` records the literal specialization $\mathrm{vel}(\mathbf{v}) = -\mathbf{v}$,
     $\mathrm{force}(\mathbf{u}) = \mathbf{u}$.

9. **Spatial domain of Example 1 (Section 4.1, line 304)**
   - **Source statement**: Line 304 states the initial condition
     $u_0(x) = \exp(-100(x - 0.5)^2)$ and $v_0(x) = 0$ with spatial domain $x \in [-30, 30]$.
   - **Mathematical issue**: The Gaussian pulse $u_0(x) = \exp(-100(x - 0.5)^2)$ is centered at
     $x = 0.5$ with width matched to the unit interval $[0, 1]$ used in Section 2.1 (Eqs. 8–20),
     whereas $[-30, 30]$ matches Example 2 (Section 4.2, line 342, where
     $\eta_0(x) = 1 + 0.1\exp(-x^2)$ is centered at $0$).
   - **Formalization**: `continuumWaveEnergy_waveExample1_pos` and the `N = 12` fourth-order joint
     witness `wave_mimetic_symplectic_joint_witness` in [`ShallowWater.lean`](Papers/arxiv_2310_04998/ShallowWater.lean)
     formalize Example 1 on $[0, 1]$ matching Section 2.1, while Example 2
     (`shallowWaterEnergy_shallowWaterExample2_pos`) uses $[-30, 30]$.

10. **Velocity gradient vs. surface-elevation gradient in the shallow-water momentum equation (Section 4.2, Eqs. 37–38, lines 336 & 340)**
    - **Source statement**: Eq. (37) writes $u_t + g(\nabla \cdot u) + (u \cdot \nabla)u = 0$, and
      Eq. (38) (line 340; the inline Hamiltonian on line 338 is unnumbered) writes
      $\mathbf{u}_t = -g \hat{\mathbf{D}}\mathbf{u} - \mathbf{u} \cdot \mathbf{G}\mathbf{u}$,
      differentiating velocity $u$ in the gravity term instead of the surface elevation $\eta$.
    - **Mathematical issue**: Under the literal printed momentum PDE $u_t + g u_x + u u_x = 0$
      paired with $\eta_t + ((D + \eta)u)_x = 0$ and Dirichlet boundary conditions
      $u(t, a) = u(t, b) = 0$, the shallow-water Hamiltonian
      $\mathcal{H}(t, \eta, u) = \frac{1}{2}\int_a^b [g\eta^2 + (D + \eta)u^2]\,\mathrm{d}x$ satisfies
      $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{H} = \int_a^b g(D + \eta)u(\eta_x - u_x)\,\mathrm{d}x \ne 0$
      (`hasDerivAt_shallowWaterEnergy_literalEq37` and
      `exists_shallowWaterEnergy_literalEq37_not_conserved` in [`ShallowWater.lean`](Papers/arxiv_2310_04998/ShallowWater.lean)).
    - **Formalization**: Replacing $g(\nabla \cdot u)$ by the hydrostatic pressure gradient
      $g \nabla \eta$ ($u_t + g \eta_x + u u_x = 0$, semi-discrete
      $-g\mathbf{G}\mathbf{e} - \mathbf{u} \odot (\mathbf{G} I_D \mathbf{u})$ on nodal velocity
      $\mathbf{u} \in \mathbb{R}^{N+1}$ and extended cell elevation $\mathbf{e} \in \mathbb{R}^{N+2}$
      in `shallowWaterDiscreteURhs`, paired with `shallowWaterDiscreteEtaRhs` into
      `shallowWaterDiscreteRhs`) yields exact conservation
      $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{H}(t, \eta, u) = 0$ under Dirichlet velocity boundary
      conditions (`hasDerivAt_shallowWaterEnergy_eq_zero`, plus lake-at-rest equilibrium
      `shallowWaterDiscreteRhs_const_zero`, in [`ShallowWater.lean`](Papers/arxiv_2310_04998/ShallowWater.lean)).

## Source & Attribution

- **Title**: *High Order Mimetic Symplectic Methods For Hamiltonian Systems*
- **Author(s)**: Anand Srinivasan, Jose E. Castillo
- **Copyright**: Copyright © 2023 Anand Srinivasan, Jose E. Castillo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.04998 (`arXiv:2310.04998v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
