# Formalization of `arXiv:2508.11911` — *Reduced-Order Modeling of Hamiltonian Dynamics Based on Symplectic Neural Networks*

## Formalization Notes

The notes below record statement discrepancies and formalization notes encountered while formalizing
the source `ex_article.tex` of Yongsheng Chen, Wei Guo,
Qi Tang, and Xinghui Zhong, *Reduced-Order Modeling of Hamiltonian Dynamics Based on Symplectic
Neural Networks* (`arXiv:2508.11911v1`, DOI `https://doi.org/10.1137/25m1791238`, *SIAM Journal on
Scientific Computing*). Every item below cites the exact compiled source location, explains the
mathematical discrepancy, provides a compiling Lean 4 counterexample on canonical carriers, and
records the corresponding amended theorem proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Single-Step Reversible Hénon Anti-Symplecticity (`Section 3.1`)

1. **Source location**: `ex_article.tex`, lines 661–672
   (Definition 3.1, `arXiv:2508.11911v1`).
2. **Discrepancy & counterexample**: Lines 661–672 introduce the reversible Hénon mapping
   \[
     H(V, \eta)\begin{pmatrix} x \\ y \end{pmatrix}
     = \begin{pmatrix} y + \eta \\ x + \nabla V(y) \end{pmatrix}
   \]
   immediately after stating that this building block *"enables intricate nonlinear transformations
   while preserving symplectic structure."* With $+x + \nabla V(y)$ in the second block, the
   Jacobian $DH(x, y) = \begin{bmatrix} 0 & I_n \\ I_n & \nabla^2 V(y) \end{bmatrix}$ is
   anti-symplectic: $(DH)^\top J_{2n} DH = -J_{2n}$ and $\det(DH) = (-1)^n$. Already for $n = 1$,
   $V = 0$, and $\eta = 0$, $H(0, 0)(x, y) = (y, x)$ reverses symplectic orientation.
3. **Compiling Lean counterexamples**:
   - `Dynamics.transpose_euclidJacobian_henonStep_mul_poissonMatrix` and
     `Dynamics.not_isSymplecticMap_henonStep`
     (`PaperLib/Dynamics/Hamiltonian/SymplecticHenon/HenonLayer.lean`, for all $n \ge 1$ and
     $V \in C^2$)
   - `Papers.arxiv_2508_11911.not_isSymplecticMap_henonStep_one_zero` and
     `Papers.arxiv_2508_11911.det_euclidJacobian_henonStep`
     (`Papers/arxiv_2508_11911/HenonNetArchitecture.lean`)
4. **Amended statements**:
   - Four-fold composition $\mathcal{H}(V, \eta) = [H(V, \eta)]^4$ (equation `(3.2)`, lines
     677–681) negates $J_{2n}$ four times and is symplectic for every $V \in C^2$:
     `Dynamics.isSymplecticMap_henonLayer`, `Dynamics.isSymplecticMap_henonComp`, and
     `Papers.arxiv_2508_11911.isSymplecticMap_henonNetEval`.
   - Replacing $+x$ by $-x$ (`Papers.arxiv_2508_11911.signedHenonStep`) yields a single-step
     symplectic Hénon transformation:
     `Papers.arxiv_2508_11911.isSymplecticMap_signedHenonStep`.

---

### 2. Omitted Display Formula and One-Sidedness of the Nonlinear Symplectic Pseudo-Inverse (`Section 3.2`)

1. **Source location**: `ex_article.tex`, lines 764–782
   (Definition 3.6, `arXiv:2508.11911v1`).
2. **Discrepancy & counterexample**: The compiled `definition` environment (Definition 3.6) at
   lines 764–771 reads *"The one-sided symplectic pseudo-inverse of the symplectic embedding is
   defined by"* with no compiled display equation inside the environment, while lines 772–782
   denote the map by $g^{-1}$ and state its block Jacobian
   $Dg^{-1} = \begin{bmatrix} P^\top H_V & -P^\top \\ P^\top & 0 \end{bmatrix}$ and
   $Dg^{-1} = J_{2k}^\top (Dg)^\top J_{2n}$. Whenever $0 \le k < n$, no map
   $g \colon \mathbb{R}^{2k} \to \mathbb{R}^{2n}$ of the form `(3.6)` (Definition 3.4) is
   surjective, so the map $g^+(u, v) = \bigl(P^\top(-v + \nabla V(u - \eta)),\, P^\top(u - \eta)\bigr)$
   matching $Dg^{-1}$ is strictly a left inverse ($g^+ \circ g = \mathrm{id}_{\mathbb{R}^{2k}}$) and
   not a two-sided inverse ($g \circ g^+ \ne \mathrm{id}_{\mathbb{R}^{2n}}$, witnessed at
   $k = 1, n = 2$, $w = (e_2, 0)$).
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2508_11911.not_surjective_nonlinearSymplecticLift_of_lt`
   - `Papers.arxiv_2508_11911.ne_id_nonlinearSymplecticLift_comp_pseudoInv_of_lt`
   - `Papers.arxiv_2508_11911.exists_stiefel_nonlinearSymplecticLift_strict_one_sided`
     (`Papers/arxiv_2508_11911/NonlinearEmbedding.lean`)
4. **Amended statements**:
   - Explicit one-sided pseudo-inverse `Papers.arxiv_2508_11911.nonlinearSymplecticLiftPseudoInv`
     satisfying exact left-invertibility
     `Papers.arxiv_2508_11911.nonlinearSymplecticLiftPseudoInv_comp_self` whenever $P^\top P = I_k$,
     two-sided invertibility
     `Papers.arxiv_2508_11911.nonlinearSymplecticLift_comp_pseudoInv_of_orthogonal` when $k = n$
     and $P P^\top = I_n$, block Jacobian
     `Papers.arxiv_2508_11911.euclidJacobian_nonlinearSymplecticLiftPseudoInv`, and the symplectic
     pseudo-inverse identity
     `Papers.arxiv_2508_11911.euclidJacobian_nonlinearSymplecticLiftPseudoInv_eq_pseudoInv`
     ($Dg^+(g(z)) = J_{2k}^\top Dg(z)^\top J_{2n}$).

---

### 3. Symplectic Pseudo-Inverse Uniqueness, Transpose Placement, and Universal Approximation Hypotheses (`Section 3.4`)

1. **Source location**: `ex_article.tex`, line 983 and lines
   987–1022 (Theorem 3.9, `arXiv:2508.11911v1`).
2. **Discrepancies & counterexamples**:
   - **(3a) Left-inverse non-uniqueness**: Line 983 states *"The symplectic pseudo-inverse $\iota^+$
     is uniquely defined by the condition $\iota^+ \iota = I_{2k}$."* For every $0 < k < n$ (e.g.
     $k = 1, n = 2$), $\iota \in \mathbb{R}^{2n \times 2k}$ has nontrivial left nullspace, so
     infinitely many matrices $L \ne \iota^+$ satisfy $L \iota = I_{2k}$.
   - **(3b) Transpose placement in co-symplecticity**: Line 983 writes $(\iota^+)^\top J_{2n} \iota^+
     = J_{2k}$. Since $\iota^+ \in \mathbb{R}^{2k \times 2n}$ and $(\iota^+)^\top \in
     \mathbb{R}^{2n \times 2k}$, $(\iota^+)^\top J_{2n}$ is not conformable for $k \ne n$, while the
     conformable product $(\iota^+)^\top J_{2k} \iota^+$ has rank at most $2k < 2n$ and never equals
     $J_{2n}$ when $k < n$.
   - **(3c) Global-domain and non-polynomial activation hypotheses in Theorem 3.9**:
     Lines 987–997 state universal approximation for *"an arbitrary symplectic embedding
     $\Phi \colon \mathbb{R}^{2k} \to \mathbb{R}^{2n}$ defined on a compact domain $\Omega \subset
     \mathbb{R}^{2k}$."* First, if $\Phi$ is defined only on a punctured neighborhood
     $U \subsetneq \mathbb{R}^{2k}$ of $\Omega$ — such as $\Phi(z) = \sqrt{(\|z\|^2 + 3)/\|z\|^2}\, z$
     on $U = \mathbb{R}^2 \setminus \{0\}$ around $\Omega = S^1$ — no global $C^2$ symplectic map
     (and in particular no composite HénonNet embedding $\sigma$) can satisfy
     $\sup_{z \in S^1} \|\Phi(z) - \sigma(z)\| < 1/2$ by winding-number surjectivity and symplectic
     area preservation. Second, if the scalar neural activation $a \in C^\infty(\mathbb{R})$ is
     affine ($a = \mathrm{id}$), every HénonNet of arbitrary depth reduces to a pure phase-space
     translation $z \mapsto z + c$, which cannot approximate nonlinear cubic ridge flows on the unit
     ball even after composing with linear $G$-reflectors.
3. **Compiling Lean counterexamples**:
   - **3a**: `Matrix.exists_ne_symplecticPseudoInv_mul_eq_one_iff` (`SymplecticStiefel.lean`),
     `Papers.arxiv_2508_11911.not_unique_left_inverse_symplecticStiefelInclusion_one_two`, and
     `Papers.arxiv_2508_11911.not_unique_left_inverse_symplecticStiefelInclusion`
     (`CompositeUniversal.lean`).
   - **3b**: `Papers.arxiv_2508_11911.not_transpose_inclusion_pseudoInv_mul_poissonMatrix_eq` and
     `Papers.arxiv_2508_11911.not_transpose_inclusion_pseudoInv_mul_poissonMatrix_eq_one_two`
     (`CompositeUniversal.lean`).
   - **3c**: `Dynamics.not_exists_global_symplecticMap_approx_puncturedPlaneRadialEmbedding`
     (`AreaObstruction.lean`),
     `Papers.arxiv_2508_11911.not_exists_compositeSymplecticEmbedding_approx_puncturedPlane`
     (`CompositeUniversal.lean`), and `Dynamics.HenonNet.not_exists_comp_linear_eval_id_approx_ridgeFlow`
     (`HenonNet.lean`).
4. **Amended statements**:
   - **3a**: `Papers.arxiv_2508_11911.unique_left_inverse_symplecticStiefelInclusion_iff`
     ($k = 0 \lor k = n$) and
     `Papers.arxiv_2508_11911.eq_symplecticPseudoInv_iff_mul_self_and_symplectic_orth`
     (uniqueness under left inversion plus vanishing on the symplectic orthogonal complement of
     $\mathrm{range}(\iota)$).
   - **3b**: `Papers.arxiv_2508_11911.symplecticPseudoInv_inclusion_mul_poissonMatrix_mul_transpose`
     ($\iota^+ J_{2n} (\iota^+)^\top = J_{2k}$).
   - **3c**: `Papers.arxiv_2508_11911.universal_approx_compositeSymplecticEmbedding`,
     `Papers.arxiv_2508_11911.universal_approx_compositeSymplecticEmbedding_sSup`, and
     `Papers.arxiv_2508_11911.universal_approx_compositeSymplecticEmbedding_tanh`
     (`CompositeUniversal.lean`), verified jointly non-vacuous on the nonlinear cubic rectangular
     embedding `Papers.arxiv_2508_11911.cubicRectangularSymplecticEmbedding` ($k = 1, n = 2$) in
     `Papers.arxiv_2508_11911.nonvacuous_universal_approx_compositeSymplecticEmbedding`.

---

### 4. Multi-Step Unrolling Summation Limit (`Section 4.3`) and Semi-Discrete Wave / NLS Hamiltonians (`Section 5`)

1. **Compiled source locations** (`arXiv:2508.11911v1`):
   - **(4a) Multi-step unrolling upper summation limit**: `ex_article.tex`, lines 1386, 1398, and
     1426 (multi-step ROM and Hamiltonian losses in Section 4.3).
   - **(4b) Traveling-wave boundary reflection & semi-discrete wave Hamiltonian**: `ex_article.tex`,
     lines 1481, 1498–1501, 1517–1529, and 1699–1711 (Examples 5.1 and 5.2).
   - **(4c) Semi-discrete periodic nonlinear Schrödinger Hamiltonian**: `ex_article.tex`, lines
     1842–1865 (Example 5.3, discrete NLS Hamiltonian).
2. **Discrepancies & counterexamples**:
   - **(4a)**: For snapshots $x_0, \dots, x_T$ and rollout horizon $M \ge 1$, valid $M$-step windows
     satisfy $i + (M - 1) + 1 \le T$, i.e. $0 \le i \le T - M$. The printed upper limit
     $\sum_{i=0}^{T - M - 1}$ omits the final window $i = T - M$; in particular at $M = 1$ and
     $T = 1$, the printed multi-step ROM loss has an empty prediction sum and does not reduce to the
     one-step ROM loss.
   - **(4b)**: First, the unreflected traveling wave $u(x, t) = u^0(x - \omega t)$ satisfies the
     homogeneous Dirichlet boundary condition $u(0, t) = u(1, t) = 0$ prior to boundary arrival,
     but gives $u(1, 5) = 1 \ne 0$ at $a_0 = 8, x_0 = 0, \omega = 0.1, t = 5$. Second, the block
     matrix $L = \mathrm{diag}(I_N, \kappa D_{xx})$ gives $J_{2N} L (q, p) = (\kappa D_{xx} p, -q)$
     rather than $(p, \kappa D_{xx} q)$, while the printed discrete sum $H(z)$ halves the boundary
     stiffness weights ($3/2 \ne 2$ at $N = 2$).
   - **(4c)**: The printed discrete NLS Hamiltonian in Example 5.3 writes
     $\Delta x \sum_{i=1}^N \bigl(\frac{(q_{i-1} q_i - q_i^2)^2 + (p_{i-1} p_i - p_i^2)^2}{\Delta x^2}
     + \frac{\epsilon}{4}(p_i^2 + q_i^2)\bigr)$, which has quartic differences
     $(q_{i-1} q_i - q_i^2)^2$ in place of $-\frac{1}{2}(q_i - q_{i-1})^2$, quadratic rather than
     quartic $\frac{\epsilon}{4}(p_i^2 + q_i^2)^2$, and an extra factor $\Delta x$, so
     $J_{2N} \nabla H(z)$ does not match $J_{2N} L z + J_{2N} g(z)$ at lines 1842–1860.
3. **Compiling Lean counterexamples**:
   - **4a**: `Papers.arxiv_2508_11911.not_printedRomMultiStepLoss_one_eq_romOneStepLoss`
     (`UnifiedTraining.lean`).
   - **4b**: `Papers.arxiv_2508_11911.waveTravelingSol_one_five_eq_one`,
     `Papers.arxiv_2508_11911.not_forall_waveTravelingSol_boundary_eq_zero`,
     `Papers.arxiv_2508_11911.not_forall_poissonMatrix_mul_printedWaveMatrixL`, and
     `Papers.arxiv_2508_11911.gradient_printedWaveDiscreteHamiltonian_two_ne`
     (`LinearWaveBenchmarks.lean`).
   - **4c**: `Papers.arxiv_2508_11911.not_printedSchrodingerDiscreteHamiltonian_generates_ode`
     (`NonlinearSchrodinger.lean`).
4. **Amended statements**:
   - **4a**: Complete-horizon `Papers.arxiv_2508_11911.romMultiStepLoss` and
     `Papers.arxiv_2508_11911.hamiltonianMultiStepLoss` satisfying exact $M = 1$ reduction
     (`Papers.arxiv_2508_11911.romMultiStepLoss_one`,
     `Papers.arxiv_2508_11911.hamiltonianMultiStepLoss_one`) and zero-loss characterization
     (`Papers.arxiv_2508_11911.romMultiStepLoss_eq_zero_iff`), related to the printed formula by
     `Papers.arxiv_2508_11911.romMultiStepLoss_eq_printedRomMultiStepLoss_add`
     (`UnifiedTraining.lean`).
   - **4b**: Pre-arrival boundary vanishing
     `Papers.arxiv_2508_11911.waveTravelingSol_boundary_eq_zero_of_two_le` and
     `Papers.arxiv_2508_11911.waveTravelingSol_boundary_zero_of_mem_Icc`, together with the
     repaired operator `Papers.arxiv_2508_11911.repairedWaveMatrixL` (`= diag(-κ D_{xx}, I_N)`)
     and discrete Hamiltonian `Papers.arxiv_2508_11911.repairedWaveDiscreteHamiltonian` satisfying
     `Papers.arxiv_2508_11911.repairedWaveDiscreteHamiltonian_eq_sum_sq`,
     `Papers.arxiv_2508_11911.gradient_repairedWaveDiscreteHamiltonian`, and
     `Papers.arxiv_2508_11911.poissonMatrix_gradient_repairedWaveDiscreteHamiltonian`
     (`LinearWaveBenchmarks.lean`).
   - **4c**: Repaired periodic discrete NLS Hamiltonian
     `Papers.arxiv_2508_11911.repairedSchrodingerDiscreteHamiltonian` satisfying
     `Papers.arxiv_2508_11911.repairedSchrodingerDiscreteHamiltonian_quadratic_eq`,
     `Papers.arxiv_2508_11911.gradient_repairedSchrodingerDiscreteHamiltonian`,
     `Papers.arxiv_2508_11911.poissonMatrix_gradient_repairedSchrodingerDiscreteHamiltonian`, and
     discrete $L^2$-mass conservation
     `Papers.arxiv_2508_11911.discreteSchrodingerMass_conserved` (`NonlinearSchrodinger.lean`).

## Source & Attribution

- **Title**: *Reduced-Order Modeling of Hamiltonian Dynamics Based on Symplectic Neural Networks*
- **Author(s)**: Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong
- **Copyright**: Copyright © 2025 Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.11911 (`arXiv:2508.11911v1`, August 2025 preprint source in `ex_article.tex` with shared macros in `ex_shared.tex`); DOI: https://doi.org/10.1137/25m1791238; *SIAM Journal on Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **External pillars proved constructively under standard Lean axioms**: All cited mathematical pillars — universal $\le 4n$ symplectic $G$-reflector generation of $\mathrm{Sp}(2n, \mathbb{R})$ (Mackey–Mackey–Tisseur 2003), transitive action and homogeneous quotient $\mathrm{SpSt}(2k, 2n) \simeq \mathrm{Sp}(2n, \mathbb{R}) / \mathrm{Sp}(2(n - k), \mathbb{R})$ (Bendokat–Zimmermann–Absil 2021), compact $C^1$ universal approximation for smooth non-polynomial feedforward networks (`Real.tanh`, `Real.sigmoid`, `Real.softplus`), Lie–Trotter ridge-Hamiltonian splitting, and global compactly supported Hamiltonian isotopy extension of symplectic embeddings — are proved from first principles in `PaperLib`.
- **Mathematical scope**: Covers all mathematical definitions, propositions, theorems, reduced-order modeling constructions, training loss formulations, and continuous/semi-discrete benchmark Hamiltonian PDEs in Sections 2–5 of `ex_article.tex` (empirical training MSE tables and numerical plots in Section 5 report experimental runs rather than mathematical theorems). Statement discrepancies and explicit regularity/domain hypotheses are documented in `## Formalization Notes`.

## Canonical Mathematical Carriers

| Paper Object | Canonical Lean Carrier |
|:--- |:--- |
| Configuration space $\mathbb{R}^n$ | `EuclideanSpace ℝ (Fin n)` |
| Phase space $\mathbb{V} \cong \mathbb{R}^{2n}$ | `EuclideanSpace ℝ (Fin n ⊕ Fin n)` (`Dynamics.phasePair`, `Dynamics.phaseQ`, `Dynamics.phaseP`, `Dynamics.phaseSplitLIE`) |
| Canonical Poisson matrix $J_{2n} = \begin{bmatrix} 0_n & I_n \\ -I_n & 0_n \end{bmatrix}$ | `Dynamics.poissonMatrix n` (`= -Matrix.J (Fin n) ℝ`) |
| Canonical symplectic form $\Omega$ | `Dynamics.canonicalSymplecticForm n : TauCeti.SymplecticForm (EuclideanSpace ℝ (Fin n ⊕ Fin n))` |
| Real symplectic group $\mathrm{Sp}(2n, \mathbb{R})$ | `Matrix.symplecticGroup (Fin n) ℝ` |
| Symplectic Stiefel manifold $\mathrm{SpSt}(2k, 2n)$ | `Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ` |
| Real Stiefel manifold $\mathrm{St}(k, n)$ | `Matrix.stiefelMatrixSet (Fin n) (Fin k)` |
| Symplectic embeddings / symplectomorphisms | `Dynamics.IsSymplecticMap`, `Dynamics.IsSymplecticMapOn` (`Dynamics.euclidJacobian`) |
| Scalar feedforward neural potentials $V_i \colon \mathbb{R}^n \to \mathbb{R}$ | `NeuralNetwork.ANN` / `NeuralNetwork.ANNChain n 1` (`realizeEuclidScalar`) |
| Hénon neural networks ($\text{H\'enonNet}$) | `Dynamics.HenonNet n` and `Papers.arxiv_2508_11911.henonNetEval` |

## Reusable `PaperLib` Prerequisites

1. `PaperLib.Algebra.OptimalFactorizationsSymplectic.{TransvectionGeneration,SymplecticStiefel}`:
   sign-invariant rank-one symplectic reflectors, characteristic-free universal $\le 4n$
   transvection generation over arbitrary fields, `Matrix.symplecticStiefelSet`,
   `Matrix.symplecticPseudoInv`, full-rank/dimension threshold $k \le n$, transitive
   $\mathrm{Sp}(2n, K)$ action, and homogeneous quotient `Matrix.symplecticStiefelQuotientEquiv`
   with stabilizer isomorphism `Matrix.symplecticStiefelStabilizerMulEquiv`.
2. `PaperLib.NumericalAnalysis.NeuralNetwork.SmoothApproximation`:
   non-polynomiality characterization via nonvanishing iterated derivatives, `ANN.ofShallowParams`
   depth-$2$ realization, compact $C^k$ and Euclidean value-and-gradient $C^1$ universal
   approximation (`Real.tanh`, `Real.sigmoid`, `Real.softplus`), and affine/polynomial-activation
   sharpness counterexamples.
3. `PaperLib.Dynamics.Hamiltonian.SymplecticHenon.{SymplecticMap,HenonLayer,RidgeFlow,RidgeSplitting,IsotopyExtension,AreaObstruction,HenonNet}`:
   canonical Euclidean phase-space calculus, reversible Hénon steps and four-fold symplectic layers,
   bounded-ball shear realization, $C^1$-perturbation stability, closed-form ridge Hamiltonian flows
   and 11-layer conjugation, Lie–Trotter approximation of compactly supported Hamiltonian flows,
   smooth Alexander rescaling and tubular partition-of-unity global Hamiltonian isotopy extension,
   punctured-plane $\Omega = S^1 \subseteq \mathbb{R}^2 \setminus \{0\}$ area-obstruction
   counterexample, HénonNet universal approximation, and `id`-activation translation sharpness.

## Section-to-Module Map (`Papers/arxiv_2508_11911/`)

All declarations in `Papers/arxiv_2508_11911/` are isolated inside `namespace Papers.arxiv_2508_11911` and re-exported by `Papers/arxiv_2508_11911.lean`:

- `SymplecticPhaseSpace.lean`: Section 2 (lines 125–179) — canonical basis `(2.2)`, wedge/matrix symplectic forms `(2.3)`–`(2.4)`, and $\mathrm{Sp}(2n, \mathbb{R})$ / $\mathrm{SpSt}(2k, 2n)$ subspace bases.
- `HamiltonianGoverning.lean`: Section 2 (lines 180–296) — Hamilton's equations `(2.10)`–`(2.11)`, autonomous flow conservation of $H$, $\Omega$, and Liouville volume, implicit Störmer–Verlet symplecticity `(2.12)`, and linear/nonlinear symplectic lifts & symplectic inverse `(2.17)`–`(2.18)`.
- `HenonNetArchitecture.lean`: Section 3.1 (lines 657–720) — single-step anti-symplecticity vs. signed Hénon step (Definition 3.1), four-fold Hénon layer `(3.2)`, feedforward HénonNet (Definition 3.2), analytical inverse (Proposition 3.3), and HénonNet universal approximation.
- `NonlinearEmbedding.lean`: Section 3.2 (lines 725–809) — nonlinear symplectic lift (Definition 3.4, `(3.6)`), Stiefel equivalence $(Dg)^\top J_{2n} Dg = J_{2k} \iff P \in \mathrm{St}(k, n)$ (Theorem 3.5), one-sided pseudo-inverse $g^+$ (Definition 3.6), and direct embedding `HénonNet ∘ ι` (`(3.11)`–`(3.12)`).
- `LinearReflectors.lean`: Section 3.3 (lines 893–956) — $G$-reflector calculus, analytical inverse, unit-normalized Euclidean operator-norm bound $\|G\|_2 \le 1 + |\beta|$, $\le 4n$ reflector generation of $\mathrm{Sp}(2n, \mathbb{R})$, surjectivity of $S \mapsto S\iota$ onto $\mathrm{SpSt}(2k, 2n)$, and quotient fiber structure.
- `CompositeUniversal.lean`: Section 3.4 (lines 959–1028) — composite symplectic embedding & analytical left inverse (Definitions 3.7–3.8), line 983 pseudo-inverse & punctured-domain analyses, **Universal Approximation Theorem (Theorem 3.9)**, and joint intended-domain non-vacuity witness on a nonlinear cubic rectangular embedding ($k = 1, n = 2$).
- `SymplecticAutoencoder.lean`: Sections 4.1–4.2 (lines 1253–1316) — coordinate truncation $\tau = \iota^+$, `G`-reflector stack Lipschitz bounds (`gReflectorMatrix`, `gReflectorProd`), symplectic encoder/decoder round-trip $f_{\mathrm{enc}} \circ f_{\mathrm{dec}} = \mathrm{id}$, neural `HenonNet` specializations (`neuralSymplecticEncoder`, `neuralSymplecticDecoder`, `neuralSymplecticLatentFlow`) and Section 3.4 composite inverse bridge, reconstruction loss $\mathcal{L}_r$, latent HénonNet flow $\mathcal{L}_f$, and rollout conjugacy.
- `UnifiedTraining.lean`: Section 4.3 (lines 1317–1428) — one-step and multi-step autoregressive ROM and Hamiltonian losses, printed vs. complete-horizon unrolling windows, Lipschitz noise-injection perturbation bounds, and joint nonlinear ROM non-vacuity witness.
- `LinearWaveBenchmarks.lean`: Section 5 (lines 1439–1810) — snapshot MSE, ELU regularity ($C^1$ at $\alpha = 1$, not $C^2$ at $0$), Example 5.1 1D linear wave and discrete Laplacian $D_{xx}$, Example 5.2 parametric wave, and repaired discrete wave Hamiltonians.
- `NonlinearSchrodinger.lean`: Section 5 (lines 1813–1968) — Example 5.3 periodic focusing cubic nonlinear Schrödinger equation, canonical formulation, repaired discrete NLS Hamiltonian, and discrete $L^2$-mass conservation.
- `## Formalization Notes`: Statement discrepancies and formalization notes with compiling counterexamples and amended statements.
