# Variational Symplectic Diagonally Implicit Runge–Kutta Methods for Isospectral Systems (`arXiv:2112.13721`)

## Source & Attribution

- **Title**: *Variational symplectic diagonally implicit Runge–Kutta methods for isospectral systems*
- **Author(s)**: Clauson Carvalho da Silva, Christian Lessig
- **Copyright**: Copyright © 2022 Clauson Carvalho da Silva, Christian Lessig (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.13721v1 (`arXiv:2112.13721v1`); DOI: https://doi.org/10.1007/s10543-022-00932-0; BIT Numerical Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All formal definitions and theorems in `Papers.arxiv_2112_13721` and their reusable library prerequisites in `PaperLib` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

The compiled LaTeX source (`bit.tex` up to `\end{document}` at line 105) covers `macros.tex`, `intro.tex`, `preliminaries.tex`, `rk_cayley.tex`, `variational.tex`, `numerics.tex`, `conclusion.tex`, and `right_invariance.tex`, together with the four figures (`gawlik.pdf`, `rigid_body_experiments_2.pdf`, `toda_experiments.pdf`, `barotropic_experiments.pdf`). Numerical experiment plots comparing floating-point trajectory deviations against analytical conservation laws (Figs. 1–4) are outside pure-mathematical theorem proving; every mathematical definition, derivation, theorem, remark, algorithm, concrete Butcher tableau, physical model, and local nonlinear trajectory existence guarantee in §§2–5 and Appendix A is formalized, with counterexamples and sharp repairs for verified source statement discrepancies documented under `## Formalization Notes` below.

## Reusable Library Extensions (`PaperLib`)

- `PaperLib.Geometry.Lie.QuadraticGroup`: real Frobenius inner product identities, orthogonal projection `Matrix.frobeniusProj`, Frobenius coadjoint operator `Matrix.coadjointStarProj`, conjugate-transpose closure `Matrix.IsConjTransposeClosed`, quadratic subgroups `Matrix.quadraticSubgroup`, quadratic Lie subalgebras `Matrix.quadraticLieSubalgebra`, specializations to `O(n)`, `U(n)`, `Sp(2l, ℝ)`, `so(n)`, `u(n)`, `sp(l, ℝ)`, and a counterexample showing reductive quadratic subalgebras need not be `†`-closed.
- `PaperLib.Geometry.Lie.ScaledCayley`: scaled matrix Cayley retraction `Matrix.scaledCayley`, differential `Matrix.dScaledCayley`, inverse differential `Matrix.dScaledCayleyInv`, continuous linear maps, quadratic group and subalgebra invariance, Frobenius norm topology compatibility (`Matrix.frobeniusTopologicalSpace_eq`, reusing `Matrix.frobeniusTopologicalSpace` from `PaperLib.Analysis.OperatorSpace.LindbladGenerator`), Fréchet derivative trivializations, left- and right-invariant two-step retraction variation formulas, and continuous similarity and Casimir trace-power conservation.
- `PaperLib.NumericalAnalysis.TimeIntegration.SymplecticDIRK`: canonical `s`-stage symplectic DIRK tableau `ButcherTableau.symplecticDIRK`, uniqueness classification for nonzero-weight node-consistent symplectic DIRKs, intermediate sub-step decomposition into iterated 1-stage implicit midpoint steps, order-1/order-2 equivalence and 2-stage order-3 barrier, and Yoshida's 3-stage 4th-order scheme (`ButcherTableau.yoshidaSymplecticDIRK`).

## Paper Modules (`Papers/arxiv-2112.13721/`)

All paper-specific declarations live inside `namespace Papers.arxiv_2112_13721` and are re-exported by [`Papers/arxiv-2112.13721.lean`](Papers/arxiv_2112_13721/):

- [`Preliminaries.lean`](Papers/arxiv_2112_13721/Preliminaries.lean) (§2): forward/reversed ordered stage products `stageProd` and `stageProdRev`, matrix similarity `IsSimilarTo` and invariants (`charpoly`, `det`, `trace`, trace powers, `spectrum`, eigenvalues), skew-Hermitian Cayley invertibility and subgroup preservation, and the differential Cayley adjoint identities.
- [`LiePoisson.lean`](Papers/arxiv_2112_13721/LiePoisson.lean) (§2.2, Appendix A): left and right momentum maps (`leftMomentumMap`, `rightMomentumMap`), Frobenius dual pairing `frobeniusRealDualCLM`, quadratic-form Fréchet derivatives and gradients, left- and right-invariant Hamiltonian vector fields (`hamLeftVecField`, `hamRightVecField`), continuous Lie–Poisson reduction, and Cayley inverse calculus with two-step variation.
- [`ErrataAlgebraic.lean`](Papers/arxiv_2112_13721/ErrataAlgebraic.lean): explicit counterexamples and sharp repairs for algebraic/retraction statement discrepancies on `†`-closure vs. reductivity, right-trivialization adjoint inversion, and step-size invertibility on non-compact quadratic groups (`Sp(2, ℝ)`).
- [`ErrataVariational.lean`](Papers/arxiv_2112_13721/ErrataVariational.lean): explicit counterexamples and sharp repairs for variational/physical statement discrepancies on symmetric `B`, general Frobenius coadjoint similarity, Euler–Poincaré sign, and the factor-of-2 discrepancy in the extended Toda Hamiltonian.
- [`RigidBody.lean`](Papers/arxiv_2112_13721/RigidBody.lean) (§5.2): inverse-inertia operator `rigidBodyInvCLM`, Euler Hamiltonian `rigidBodyHamiltonian`, generator `rigidBodyB`, continuous conservation of energy, angular momentum norm, Casimirs, and `so(3, ℝ)`, plus asymmetric diagonal witness `rigidBodyWitnessW0`.
- [`TodaLattice.lean`](Papers/arxiv_2112_13721/TodaLattice.lean) (§5.3): periodic tridiagonal matrices `IsPeriodicTridiagonal`, skew Lax operator `todaBOp`, continuous Lax closure and invariant conservation, extended `gl(n, ℝ)` generator `todaExtendedB` bridging to `todaHtildeRepaired`, and `4 × 4` witness `todaW0`.
- [`BarotropicVorticity.lean`](Papers/arxiv_2112_13721/BarotropicVorticity.lean) (§5.4): spin-`(N-1)/2` `su(2)` generators, Hoppe–Zeitlin discrete Laplacian `hoppeLaplacian` and projected inverse `hoppeLaplacianInvCLM`, stream-function generator `barotropicB`, discrete enstrophy/Casimir/`su(N)`/`sl(N, ℂ)` conservation, and `3 × 3` witness `barotropicWitnessW0`.
- [`CayleySDIRK.lean`](Papers/arxiv_2112_13721/CayleySDIRK.lean) (§3): linear cotangent-bundle SDIRK stage equations, midpoint composition, Cayley product factorizations, quadratic/unitary/orthogonal group preservation, reduced staggered Cayley integrator `IsStaggeredCayleyStep`, cotangent reconstruction, single- and multi-step isospectrality, and Remark `rem:averaging_cotangent_bundle`.
- [`VariationalSDIRK.lean`](Papers/arxiv_2112_13721/VariationalSDIRK.lean) (§4): Frobenius adjoint `frobeniusAdjoint`, discrete action `sdirkDiscreteAction`, flattening equivalence to `PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator`, fixed-endpoint summation by parts, and discrete Euler–Poincaré stationarity characterizations.
- [`VariationalComparison.lean`](Papers/arxiv_2112_13721/VariationalComparison.lean) (§4): equivalence between quadratic discrete Euler–Poincaré equations and `IsStaggeredCayleyStep`, full-step coadjoint update, continuous vs. discrete similarity invariants, and Gawlik et al. half-step equivalence together with a positive-definite 3D rigid-body non-isospectrality counterexample.
- [`RightInvariance.lean`](Papers/arxiv_2112_13721/RightInvariance.lean) (Appendix A): right-invariant cotangent SDIRK reduction, staggered left-Cayley updates, `so(3)` time-direction distinction against left-invariant SDIRK, `stageProdRev` factorizations, right-invariant discrete variational theorem, and `rightInvariance_typo_mismatch`.
- [`AlgorithmAndExperiments.lean`](Papers/arxiv_2112_13721/AlgorithmAndExperiments.lean) (§5.1): explicit matrix leapfrog formulation `IsMatrixLeapfrogStep`, multi-step `IsAlgorithm1Trajectory`, three-way equivalence with `IsStaggeredCayleyStep` and discrete Euler–Poincaré equations, Banach-contraction nonlinear stage solvability (`existsUnique_implicitStep_of_abs_le`), closed-subspace invariance, and uniform multi-step trajectory existence with 1-step non-stationarity (`exists_isAlgorithm1Trajectory_of_small_step`).
- [`SDIRKTableaux.lean`](Papers/arxiv_2112_13721/SDIRKTableaux.lean) (§5.1): palindromic 4th-order SDIRK reduction theorem (`palindromic_symplecticDIRK_orderFour`) and verified tableaus for 1-stage implicit midpoint, 2-stage 2nd-order SDIRK (`twoStageSymplecticDIRK`), Yoshida's 3-stage 4th-order SDIRK, and the symmetric 7-stage 4th-order SDIRK (`sevenStageSymplecticDIRK`).
- [`BenchmarkTrajectories.lean`](Papers/arxiv_2112_13721/BenchmarkTrajectories.lean) (§§5.2–5.4): continuous-linear generators (`rigidBodyBCLM`, `todaBOpCLM`, `todaExtendedBCLM`, `barotropicBCLM`), multi-step conservation laws, local small-step trajectory existence, and concrete non-stationary multi-step SDIRK trajectories on `rigidBodyWitnessW0`, `todaW0`, and `barotropicWitnessW0`.

## Formalization Notes

Every item recorded below corresponds to a compiled statement in `arXiv:2112.13721` (`bit.tex`) for which this formalization provides both an explicit counterexample on genuine matrix Lie group/algebra carriers under the paper's standing assumptions and the sharp repaired theorem under standard Lean axioms.

### 1. Quadratic Matrix Lie Group Defining Relation (`preliminaries.tex:31`)

- **Compiled location**: Section 2.1 (`preliminaries.tex`, line 31).
- **Source statement**: Defines a quadratic matrix Lie group $G \subset \mathrm{GL}(N)$ by *"there exists a $J$ such that $J^\dagger \, g \, J = g, \forall g$"*, followed on line 33 by the tangent condition $J \xi + \xi^\dagger J = 0$ and on line 34 by the examples $\mathrm{O}(n)$, $\mathrm{SO}(n)$ ($J = \mathrm{Id}$), and $\mathrm{Sp}(2N, \mathbb{R})$ ($J$ the symplectic matrix).
- **Mathematical discrepancy**: The defining bilinear-form invariance condition is $g^\dagger J g = J$ (differentiating at $g = \mathrm{Id}$ gives $J\xi + \xi^\dagger J = 0$), whereas $J^\dagger g J = g$ is conjugation by $J$. For $J = \mathrm{Id}$ on $\mathbb{R}^2$, $2\,\mathrm{Id} \notin \mathrm{O}(2)$ satisfies $\mathrm{Id}^\dagger (2\,\mathrm{Id}) \mathrm{Id} = 2\,\mathrm{Id}$; for $\mathrm{Sp}(2, \mathbb{R})$, $g = \mathrm{diag}(2, 1/2) \in \mathrm{Sp}(2, \mathbb{R})$ satisfies $J^\dagger g J = \mathrm{diag}(1/2, 2) \neq g$; and differentiating $J^\dagger g(t) J = g(t)$ gives $J^\dagger \xi J = \xi$, which fails for $\xi = \mathrm{diag}(1, -1) \in \mathfrak{sp}(1, \mathbb{R})$.
- **Formal disproof & sharp repair**:
  - Disproof: `Papers.arxiv_2112_13721.erratum_quadratic_group_printed_mismatch` (`ErrataAlgebraic.lean`).
  - Sharp repairs: `Papers.arxiv_2112_13721.erratum_quadratic_group_iff_repaired` (`ErrataAlgebraic.lean`), `Matrix.quadraticSubgroup`, `Matrix.mem_quadraticSubgroup_one_iff_orthogonalGroup`, and `Matrix.mem_quadraticSubgroup_J_iff_symplecticGroup` (`PaperLib/Geometry/Lie/QuadraticGroup.lean`).

### 2. Reductivity vs. Conjugate-Transpose Closure of Matrix Lie Subalgebras (`preliminaries.tex:71–72`)

- **Compiled location**: Section 2.2 (`preliminaries.tex`, lines 71–72).
- **Source statement**: For a matrix Lie subalgebra $\mathfrak{g} \subseteq \mathfrak{gl}(n)$ identified with $\mathfrak{g}^*$ via the Frobenius inner product $\langle \xi, \eta \rangle = \mathrm{tr}(\xi^\dagger \eta)$, *"For the case where $\mathfrak{g}$ is a reductive Lie algebra, it is known that $[\mathfrak{g}^\dagger, \mathfrak{g}] \subset \mathfrak{g}$ and therefore the Lie-Poisson equation becomes $\dot{\mu} = [\nabla H(\mu)^\dagger, \mu]$."*
- **Mathematical discrepancy**: Reductivity is an intrinsic Lie-algebra property, whereas $[\mathfrak{g}^\dagger, \mathfrak{g}] \subseteq \mathfrak{g}$ depends on the matrix embedding relative to the conjugate transpose. For the quadratic form $J = \mathrm{diag}(1, 4, 1) = D^\mathsf{T} D$ ($D = \mathrm{diag}(1, 2, 1)$) on $\mathbb{R}^3$, the quadratic Lie subalgebra $\mathfrak{g}_J = \{\xi \in \mathfrak{gl}_3(\mathbb{R}) \mid J\xi + \xi^\mathsf{T} J = 0\}$ is Lie-isomorphic via $\xi \mapsto D \xi D^{-1}$ to the simple compact Lie algebra $\mathfrak{so}(3)$ (hence reductive), yet for $\xi = 4 E_{01} - E_{10} \in \mathfrak{g}_J$ and $\mu = E_{12} - 4 E_{21} \in \mathfrak{g}_J$, $[\xi^\mathsf{T}, \mu] \notin \mathfrak{g}_J$ and $\Pi_{\mathfrak{g}_J}([\xi^\mathsf{T}, \mu]) \neq [\xi^\mathsf{T}, \mu]$.
- **Formal disproof & sharp repair**:
  - Disproofs: `Papers.arxiv_2112_13721.erratum1_coadjoint_not_in_algebra` and `Papers.arxiv_2112_13721.erratum1_quadraticLieSubalgebra_conjTranspose_mul_equiv_so` (`ErrataAlgebraic.lean`).
  - Sharp repairs: `Papers.arxiv_2112_13721.erratum1_coadjointStarProj_eq_lie_iff` (`ErrataAlgebraic.lean`), `Matrix.coadjointStarProj_eq_lie_of_isConjTransposeClosed` (`PaperLib/Geometry/Lie/QuadraticGroup.lean`), and `Papers.arxiv_2112_13721.liePoissonRHS_eq_coadjointStarProj` (`LiePoisson.lean`), using conjugate-transpose closure (`Matrix.IsConjTransposeClosed`, satisfied by $\mathfrak{gl}_n$, $\mathfrak{sl}_n$, $\mathfrak{u}(n)$, $\mathfrak{su}(n)$, $\mathfrak{so}(n)$, and $\mathfrak{sp}(2l, \mathbb{R})$).

### 3. Spurious Inverse in the Right-Trivialization Adjoint Identity (`preliminaries.tex:22`)

- **Compiled location**: Section 2.1 (`preliminaries.tex`, line 22).
- **Source statement**: *"A basic property of the right trivialization used throughout the paper is $\mathrm{d}\tau_\xi = \mathrm{Ad}_{\tau(\xi)} \circ \mathrm{d}\tau^{-1}_{-\xi}$."*
- **Mathematical discrepancy**: Differentiation of $\tau(\xi)\tau(-\xi) = e$ yields $\mathrm{d}\tau_\xi = \mathrm{Ad}_{\tau(\xi)} \circ \mathrm{d}\tau_{-\xi}$ (without an inverse on $\mathrm{d}\tau_{-\xi}$). For the Cayley transform on $\mathrm{SO}(2)$ with $\xi = \eta = \bigl(\begin{smallmatrix} 0 & 2 \\ -2 & 0 \end{smallmatrix}\bigr) \in \mathfrak{so}(2)$, $\mathrm{dcay}_\xi(\eta) = \frac{1}{2}\eta$ whereas $\mathrm{Ad}_{\mathrm{cay}(\xi)}(\mathrm{dcay}^{-1}_{-\xi}(\eta)) = 2\eta \neq \frac{1}{2}\eta$.
- **Formal disproof & sharp repair**:
  - Disproof: `Papers.arxiv_2112_13721.erratum2_dScaledCayley_ne_ad_dScaledCayleyInv_neg` (`ErrataAlgebraic.lean`).
  - Sharp repairs: `Papers.arxiv_2112_13721.erratum2_dScaledCayley_eq_ad_dScaledCayley_neg`, `Papers.arxiv_2112_13721.erratum2_dScaledCayley_eq_ad_dScaledCayley_neg_of_mem_so` (`ErrataAlgebraic.lean`), `Papers.arxiv_2112_13721.dScaledCayley_eq_conj_neg` (`Preliminaries.lean`), and `Matrix.rightTriv_eq_conj_neg_of_hasFDerivAt` (`PaperLib/Geometry/Lie/ScaledCayley.lean`).

### 4. Step-Size Singularity for Non-Compact Quadratic Lie Groups (`rk_cayley.tex:12`, `numerics.tex:156`)

- **Compiled location**: Section 3 (`rk_cayley.tex`, line 12) and Algorithm 1 (`numerics.tex`, line 156).
- **Source statement**: Section 3 writes that for quadratic matrix Lie groups, *"a symplectic Runge-Kutta method applied linearly to Hamilton's equations in Eq. (3) yields $g_n \in G, \forall n$,"* and Algorithm 1 line 6 states the implicit stage equation without a step-size bound (whereas `rk_cayley.tex:133` notes solvability for sufficiently small $h$).
- **Mathematical discrepancy**: On non-compact quadratic Lie groups such as $\mathrm{Sp}(2, \mathbb{R})$ ($J = \bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr)$), $\xi \in \mathfrak{g}_J$ can have real eigenvalues $\pm 1$. At step size $h = 2$ and $A = \mathrm{diag}(1, -1) \in \mathfrak{sp}(1, \mathbb{R})$, $\mathrm{Id} - \frac{h}{2} A = \mathrm{diag}(0, 2)$ is singular, $g_1 (\mathrm{Id} - \frac{h}{2} A) = \mathrm{Id} + \frac{h}{2} A$ has no solution $g_1 \in M_2(\mathbb{R})$, and for $\mu_0 = E_{12} \in \mathfrak{sp}(1, \mathbb{R})$ with constant $B \equiv A$, $\mathrm{dcay}^{-1}_{h B(\mu_c)}(\mu_c) = \mu_0$ has no solution $\mu_c \in M_2(\mathbb{R})$.
- **Formal disproof & sharp repair**:
  - Disproofs: `Papers.arxiv_2112_13721.erratum3_sp_two_cayley_not_unit` and `Papers.arxiv_2112_13721.erratum3_implicit_step_no_solution` (`ErrataAlgebraic.lean`).
  - Sharp repairs: unconditional solvability and subgroup preservation on skew-Hermitian / orthogonal Lie algebras (`Papers.arxiv_2112_13721.erratum3_so_unconditional_step_and_cayley`), quantitative linear Cayley step preservation for $|h|\,\|\xi\|_{\mathrm{F}} < 2$ (`Papers.arxiv_2112_13721.erratum3_quadratic_step_of_norm_lt_two`), and Banach-contraction nonlinear stage and multi-step trajectory existence for sufficiently small $|h|$ (`Papers.arxiv_2112_13721.existsUnique_implicitStep_of_abs_le` and `Papers.arxiv_2112_13721.exists_isAlgorithm1Trajectory_of_small_step` in `AlgorithmAndExperiments.lean`).

### 5. Cotangent Midpoint Remark Index and Variable Typo (`rk_cayley.tex:164–166`)

- **Compiled location**: Section 3, Remark (`rem:averaging_cotangent_bundle`, `rk_cayley.tex`, lines 164–166).
- **Source statement**: Writes $g_{n,c_i} = g_{n,r_i} + \frac{h_i}{2} k_{n,i}^g = \frac{g_{n,r_i} + g_{n,r_{i+1}}}{2}$ and $p_{n,c_i} = g_{n,r_i} + \frac{h_i}{2} k_{n,i}^p = \frac{p_{n,r_i} + p_{n,r_{i+1}}}{2}$.
- **Mathematical discrepancy**: In the 1-based intermediate indexing of Section 3 (`rk_cayley.tex:31–44`), the $i$-th SDIRK substep runs between $r_{i-1}$ and $r_i$, and the momentum half-step starts from $p_{n,r_{i-1}}$ rather than $g_{n,r_i}$. Already for the 1-stage implicit midpoint method on $T^*\mathrm{SO}(2)$ ($g_0 = \mathrm{Id}$, $p_0 = \mathrm{dcay}^{-1}_{J_2}(J_2)$, $B = \mathrm{id}$, $h = 1$), $g_{n,r_0} + \frac{h_0}{2} k_{n,0}^p \neq p_{n,c_0} = \frac{p_{n,r_0} + p_{n,r_1}}{2}$.
- **Formal disproof & sharp repair**:
  - Disproof: `Papers.arxiv_2112_13721.erratum_rem_averaging_cotangent_typo` (`CayleySDIRK.lean`).
  - Sharp repairs: `Papers.arxiv_2112_13721.stage_eq_cotangent_midpoint_avg` and `Papers.arxiv_2112_13721.stage_momentum_eq_cotangent_midpoint_avg` (`CayleySDIRK.lean`).

### 6. Symmetry and Non-Unitary Similarity in Section 4 (`variational.tex:9–48, 212`)

- **Compiled location**: Section 4, Theorem 4.1 (`th:variational_generalSDIRK`, `variational.tex`, lines 9–48) and the remark on discrete similarity (`variational.tex`, line 212).
- **Source statement**:
  1. Theorem 4.1 defines $\ell(\xi) = \frac{1}{2}\langle B^{-1}(\xi^\dagger), \xi \rangle$ for an arbitrary smooth invertible $B \colon \mathfrak{g}^* \to \mathfrak{g}$ and sets $\mu_{n,c_i} = B^{-1}(\xi_{n,c_i}^\dagger)$ without assuming Frobenius self-adjointness of $\xi \mapsto B^{-1}(\xi^\dagger)$.
  2. Line 212 states that the coadjoint update $\mu_{n+1} = \mathrm{Ad}^*_{(\prod \tau(h_j \xi_{n,c_j}))^{-1}} \mu_n$ is equivalent to $g_{n+1} \mu_{n+1} g_{n+1}^{-1} = g_n \mu_n g_n^{-1}$.
- **Mathematical discrepancy**:
  1. If $M(\xi) \coloneqq B^{-1}(\xi^\dagger)$ has a nonzero skew-adjoint part under the real Frobenius pairing, then $\frac{\delta \ell}{\delta \xi} = \frac{1}{2}(M + M^\dagger)\xi \neq M\xi$, so action stationarity governs $\frac{1}{2}(M + M^\dagger)\xi$ rather than $\mu = B^{-1}(\xi^\dagger)$. (The Lean formalization also retains the tacit SDIRK non-degeneracy assumptions $h \neq 0$ and $b_i \neq 0$ implicit in `preliminaries.tex:205–206` and `variational.tex:69`.)
  2. Under the Frobenius identification $\mathfrak{g}^* \cong \mathfrak{g}$, $\mathrm{Ad}^*_{Q^{-1}}(\mu_0) = Q^\dagger \mu_0 (Q^\dagger)^{-1}$, so for $g_1 = g_0 Q$ the conserved quantity on general non-unitary groups (such as $\mathrm{Sp}(2, \mathbb{R})$ with $Q = \mathrm{diag}(2, 1/2)$) is $(g_n^\dagger)^{-1} \mu_n g_n^\dagger$, which reduces to $g_n \mu_n g_n^{-1}$ when $g_n^\dagger = g_n^{-1}$.
- **Formal disproof & sharp repair**:
  - Disproofs: `Papers.arxiv_2112_13721.erratum4a_nonSymmetric_B_violates_discreteEP` and `Papers.arxiv_2112_13721.erratum4c_nonUnitary_conj_mismatch` (`ErrataVariational.lean`).
  - Sharp repairs: `Papers.arxiv_2112_13721.erratum4_variational_discreteEP_repaired`, `Papers.arxiv_2112_13721.erratum4_sdirk_chain_discreteEP_repaired`, `Papers.arxiv_2112_13721.erratum4_conjTranspose_similarity_repaired` (`ErrataVariational.lean`), `Papers.arxiv_2112_13721.variational_generalSDIRK_retraction_iff` (`VariationalSDIRK.lean`), and `Papers.arxiv_2112_13721.discrete_coadjoint_similarity_invariant` (`VariationalComparison.lean`).

### 7. Sign of the Continuous Euler–Poincaré Equation Under Left Trivialization (`variational.tex:202–209`)

- **Compiled location**: Section 4, Remark (`variational.tex`, lines 202–209).
- **Source statement**: *"In the continuous case, identifying $\mathfrak{g}$ and $\mathfrak{g}^*$, the Euler-Poincaré equation for an isospectral flow is $\dot{\mu} = [\xi, \mu]$. The solution $\mu(t)$ and the group curve satisfying $g^{-1}(t)\dot{g}(t) = \xi(t)$ are related by $g(t)\mu(t)g(t)^{-1} = g(0)\mu(0)g(0)^{-1}$ for all $t$."*
- **Mathematical discrepancy**: For left-trivialized velocity $\dot{g} = g \xi$, the product rule gives $\frac{\mathrm{d}}{\mathrm{d}t}\bigl(g \mu g^{-1}\bigr) = g(\dot{\mu} + [\xi, \mu])g^{-1}$. Along the $\mathrm{SO}(3)$ one-parameter curve $g(t) = R_x(t) \in \mathrm{SO}(3)$ ($\xi = \widehat{e_1} \in \mathfrak{so}(3)$, $\dot{g}(t) = g(t)\xi$) and global ODE solution $\mu(t) = g(t)\mu_0 g(t)^\mathsf{T} \in \mathfrak{so}(3)$ ($\mu_0 = \widehat{e_2}$, $\dot{\mu}(t) = +[\xi, \mu(t)]$ for all $t \in \mathbb{R}$), one has $\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=0}(g\mu g^{-1}) = 2[\xi, \mu_0] \neq 0$ and $g(\pi/4)\mu(\pi/4)g(\pi/4)^{-1} \neq g(0)\mu(0)g(0)^{-1}$ (note that in Section 3, $g$ evolves with $\xi = B(\mu)^\dagger = -B(\mu)$ on skew-Hermitian algebras, so $\dot{\mu} = [B(\mu), \mu] = -[\xi, \mu]$).
- **Formal disproof & sharp repair**:
  - Disproof: `Papers.arxiv_2112_13721.erratum5_pos_bracket_not_conj_constant` (`ErrataVariational.lean`).
  - Sharp repairs: `Papers.arxiv_2112_13721.erratum5_hasDerivAt_conj_eq_zero_iff`, `Papers.arxiv_2112_13721.erratum5_hasDerivAt_inv_conj_eq_zero_of_right_triv` (`ErrataVariational.lean`), and `Papers.arxiv_2112_13721.continuous_similarity_invariant_of_liePoisson` (`VariationalComparison.lean`).

### 8. Missing Factor of `1/2` in the Extended Toda Lattice Hamiltonian (`numerics.tex:94`)

- **Compiled location**: Section 5.3 (`numerics.tex`, lines 94–95).
- **Source statement**: Defines the extended Hamiltonian on $\mathfrak{gl}(n)$ as $\tilde{H}(W) = -\mathrm{Tr}(W^\dagger B(W)) + H(W)$ with $H(W) = 2\,\mathrm{Tr}(W^2)$ and states *"The dynamics of the extended Lie-Poisson system are $\dot{W} = [\mathrm{d}\tilde{H}(W)^\dagger, W]$"* generalizing $\dot{L} = [B(L), L]$ on symmetric periodic tridiagonal matrices.
- **Mathematical discrepancy**: Because $W \mapsto B(W)$ is linear and symmetric with respect to the real Frobenius inner product $\langle U, V \rangle = \mathrm{Tr}(U^\mathsf{T} V)$, the quadratic functional $-\mathrm{Tr}(W^\mathsf{T} B(W)) = -\langle W, B(W) \rangle$ has Frobenius gradient $-2 B(W)$. Consequently $\nabla \tilde{H}(W) = 4 W^\mathsf{T} - 2 B(W)$, and on the paper's symmetric $4 \times 4$ benchmark matrix $W_0$ (`numerics.tex:99`), $[(\nabla \tilde{H}(W_0))^\mathsf{T}, W_0] = 2[B(W_0), W_0] \neq [B(W_0), W_0]$. Including the standard quadratic factor $\frac{1}{2}$ — i.e., $\tilde{H}_{\mathrm{rep}}(W) = -\frac{1}{2}\mathrm{Tr}(W^\mathsf{T} B(W)) + H(W)$ — agrees with $H(W)$ on all symmetric matrices and yields the exact Toda Lax vector field $[B(W), W]$.
- **Formal disproof & sharp repair**:
  - Disproof: `Papers.arxiv_2112_13721.erratum6_toda_factor_two_discrepancy` (`ErrataVariational.lean`).
  - Sharp repairs: `Papers.arxiv_2112_13721.erratum6_toda_repaired_flow` (`ErrataVariational.lean`) and `Papers.arxiv_2112_13721.todaExtendedB_liePoisson_bridge` (`TodaLattice.lean`).

### 9. Missing Inverse on $\hat{\Delta}$ in the Barotropic Matrix Equation (`numerics.tex:124`)

- **Compiled location**: Section 5.4 (`numerics.tex`, line 124, `eq:barotropic:matrix`).
- **Source statement**: Prints $\dot{W} = N^{3/2} \, [\hat{\Delta} W, W]$, while Eq. `eq:euler_equation` (`numerics.tex:107`) states the continuous barotropic vorticity equation $\dot{\zeta} = \{\zeta, \Delta^{-1}\zeta\}$.
- **Mathematical discrepancy**: By Poisson-bracket quantization on $S^2$, the discrete stream function is $\hat{\Delta}^{-1} W$ rather than $\hat{\Delta} W$. At truncation $N = 3$ on the explicit traceless skew-Hermitian initial vorticity $W_0 = X_1 + i\,\mathrm{diag}(1, -2, 1) \in \mathfrak{su}(3)$ ($X_1$ a spin-$1$ generator with $\hat{\Delta} X_1 = -2 X_1$ and $\hat{\Delta} Y = -6 Y$), $N^{3/2}[\hat{\Delta} W_0, W_0] = 4 \cdot 3^{3/2} [X_1, Y]$, whereas the stream-function flow $N^{3/2}[\hat{\Delta}^{-1} W_0, W_0] = -\frac{1}{3} \cdot 3^{3/2} [X_1, Y] \neq N^{3/2}[\hat{\Delta} W_0, W_0]$.
- **Formal disproof & sharp repair**:
  - Disproof: `Papers.arxiv_2112_13721.erratum_barotropic_laplacian_ne_inv` (`BarotropicVorticity.lean`).
  - Sharp repairs: `Papers.arxiv_2112_13721.hoppeLaplacianInvCLM`, `Papers.arxiv_2112_13721.barotropicB`, and `Papers.arxiv_2112_13721.hasGradientAt_barotropicHamiltonian` (`BarotropicVorticity.lean`).

### 10. Left-Momentum Argument in the Right-Invariant Hamilton Equations (`right_invariance.tex:9–10`)

- **Compiled location**: Appendix A (`right_invariance.tex`, lines 5–11).
- **Source statement**: Defines the right-invariant momentum map $\mathcal{J}(g, p) = p g^\dagger$ and right-invariant Hamiltonian $\tilde{H}(g, p) = H(p g^\dagger)$, but writes the canonical right-invariant system as $\dot{g} = \nabla H(g^\dagger p) g = B(g^\dagger p)^\dagger g$ and $\dot{p} = -\nabla H(g^\dagger p)^\dagger p = -B(g^\dagger p) p$ (evaluating $\nabla H$ and $B$ at the left-invariant momentum $g^\dagger p$ rather than $p g^\dagger$, and writing $(h^\dagger)^{-1}$ for $(h^\dagger)^{-1} p$ on line 5).
- **Mathematical discrepancy**: On non-abelian matrix groups (already on $\mathrm{SO}(2)$), $g^\dagger p \neq p g^\dagger$, so $- [B(g^\dagger p), p g^\dagger]$ is not a function of the right-invariant momentum $\mu = p g^\dagger$ alone and fails to reduce to a closed Lie–Poisson equation on $\mathfrak{g}^*$. Evaluating $B$ at $\mathcal{J}(g, p) = p g^\dagger$ gives $\dot{g} = B(p g^\dagger)^\dagger g$, $\dot{p} = -B(p g^\dagger) p$, and the closed reduced equation $\dot{\mu} = -[B(\mu), \mu]$, which discretizes to lines 17–18 of `right_invariance.tex`.
- **Formal disproof & sharp repair**:
  - Disproof: `Papers.arxiv_2112_13721.rightInvariance_typo_mismatch` (`RightInvariance.lean`).
  - Sharp repairs: `Papers.arxiv_2112_13721.rightMomentumMap_leftAction`, `Papers.arxiv_2112_13721.hasDerivAt_rightMomentumMap_liePoisson` (`LiePoisson.lean`), and `Papers.arxiv_2112_13721.rightSDIRK_isRightStaggeredCayleyStep` (`RightInvariance.lean`).
