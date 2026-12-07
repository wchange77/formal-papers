# Deep Neural Networks with Symplectic Preservation Properties (`arXiv:2407.00294v1`)

Lean 4 formalization of Qing He and Wei Cai, *"Deep Neural Networks with Symplectic Preservation
Properties"* (`arXiv:2407.00294v1`), developed completely under standard Lean axioms.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Qing He and
Wei Cai, *"Deep Neural Networks with Symplectic Preservation Properties"* (`arXiv:2407.00294v1`).

### 1. Transposed Variables in the Complementary Real NVP Coupling Block

- **Source location**: `main.tex` (`arXiv:2407.00294v1`), Section 2.2,
  Equation (18), lines 203–209.
- **Note**: Following the lower Real NVP coupling block
  $x_A = z_A$, $x_B = \mathrm{e}^{s(z_A)} \odot z_B + b(z_A)$, the
  complementary block intended to hold $x_B$ unchanged and transform $x_A$ is written as
  $$y_A \leftarrow \mathrm{e}^{\tilde{s}(x_A)} \odot x_B + \tilde{b}(x_A), \qquad y_B \leftarrow x_B$$
  with $\tilde{s}, \tilde{b} : \mathbb{R}^{N-n} \to \mathbb{R}^n$.
  1. When $n \neq N - n$, evaluating $\tilde{s}, \tilde{b}$ at $x_A \in \mathbb{R}^n$ and taking
     the Hadamard product with $x_B \in \mathbb{R}^{N-n}$ does not match the stated domain
     $\mathbb{R}^{N-n}$ and codomain $\mathbb{R}^n$.
  2. Even when $N = 2n$ ($N - n = n$), evaluating $\tilde{s}, \tilde{b}$ at $x_A$ while scaling
     $x_B$ yields a non-injective transformation (for example, when $\tilde{b} = 0$, every input
     $(x_A, 0)$ maps to $(0, 0)$), so the composed two-block mapping fails to be invertible.
- **Lean counterexamples and amended formulation** (`Papers/arxiv_2407_00294/RealNVP.lean`):
  - `not_injective_realNVPUpperLiteral_of_zero_shift` and
    `exists_ann_realNVPUpperLiteral_not_bijective` exhibit concrete non-injective instances
    (including positive-dimension `Real.tanh`-activated feedforward neural networks) of the
    literal formula `realNVPUpperLiteral`.
  - Replacing $x_A$ and $x_B$ in the update for $y_A$ gives
    $$y_A = \mathrm{e}^{\tilde{s}(x_B)} \odot x_A + \tilde{b}(x_B), \qquad y_B = x_B$$
    (`realNVPUpper`), which is well-typed for all $n, m = N - n$, admits the closed-form inverse
    $x_A = \mathrm{e}^{-\tilde{s}(y_B)} \odot (y_A - \tilde{b}(y_B))$, $x_B = y_B$
    (`realNVPUpperInverse`), and composes with the lower block (`realNVPTwoBlock`) to yield an
    invertible diffeomorphism modifying every coordinate (`exists_realNVPTwoBlock_ne_coords`).

## Source & Attribution

- **Title**: *Deep Neural Networks with Symplectic Preservation Properties*
- **Author(s)**: Qing He, Wei Cai
- **Copyright**: Copyright © 2024 Qing He, Wei Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00294 (`arXiv:2407.00294v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, constructions, differential-form and
Jacobian characterizations, expressivity bounds, architecture definitions, explicit inversion
laws, parameter-dependent extensions, and polar-coordinate mapping properties across Sections 1–5.1
of `arXiv:2407.00294v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Symplectic geometry and Hamiltonian flows (Section 2.1)**: Standard symplectic matrix $\Omega$
  and $2$-form $\omega = \sum_{i=1}^n \mathrm{d}q_i \wedge \mathrm{d}p_i$, equivalence of
  pointwise/global symplecticity with $J_\varphi^\top \Omega J_\varphi = \Omega$,
  $J_\varphi \in \mathrm{Sp}(2n, \mathbb{R})$, and $\varphi^* \omega = \omega$, volume
  preservation $\det J_\varphi = 1$, forward Hamiltonian flow symplecticity, and converse
  recovery of a $C^2$ Hamiltonian from any $C^2$ symplectic flow.
- **Symplectic shearing and coordinate stretching (Sections 2.1.1–2.1.2)**: Hessian symmetry and
  symplecticity of $\mathrm{qSh}_F$ and $\mathrm{pSh}_G$; general coordinate stretching
  $(q, p) \mapsto (k(q, p) \odot q, p / k(q, p))$, the differential-form and Poincaré-lemma
  symplecticity criteria, and nonlinear symplectic stretching $\mathrm{St}_\Phi$ with
  Hadamard invariant $Q \odot P = q \odot p$.
- **Real NVP and Real VP analysis (Sections 2.2 & 3.1)**: Real NVP coupling blocks, explicit
  inverses, repaired complementary block (see `## Formalization Notes`), stretching/shearing
  decomposition, and `Real.tanh`-activated neural network witnesses showing that volume-preserving
  mean subtraction ("Real VP", $\det J = 1$) does not guarantee symplecticity for $n > 1$.
- **Linear expressivity bounds (Section 3.1)**: Dimensions $n(n+1)/2$ and $n(2n+1)$ of symmetric
  matrices and $\mathfrak{sp}(2n, \mathbb{R})$ ($3n(n+1)/2 < n(2n+1)$ for $n > 1$), the sharp
  $< 4$ shearing-block obstruction, and four-block representations of $-I_{2n}$ and diagonal
  stretchings.
- **SymplectoNet (SpNN) architecture and INN inversion (Sections 3.1–3.2)**: Arbitrary finite
  compositions of $\mathrm{qSh}_F$, $\mathrm{pSh}_G$, and $\mathrm{St}_\Phi$, feedforward neural
  network instantiations (`NeuralNetwork.ANN`), closed-form reversed-order inversion, global
  symplecticity, and the canonical three-block architecture
  $\mathrm{pSh}_G \circ \mathrm{St}_\Phi \circ \mathrm{qSh}_F$.
- **Parameter-dependent SymplectoNet families (Section 4)**: Parameterized blocks on
  $\mathbb{R}^{2n + K}$, time-dependent specialization ($K = 1$) with $C^2$ Hamiltonian
  realization, and explicit counterexamples showing that time-parameterized SymplectoNet families
  need not form one-parameter groups or admit time-independent Hamiltonians.
- **Polar nonlinear mapping and five-block network (Section 5.1)**: Symplecticity of
  $(q, p) \mapsto (\sqrt{2q}\cos p, \sqrt{2q}\sin p)$ on $q > 0$, non-differentiability at
  $q = 0$, injectivity obstruction on $[0, 2\pi]$ versus injectivity on $[0, 3\pi/2]$, and the
  five-block SymplectoNet architecture. (The numerical optimization run with Adamax over 40,000
  epochs in Section 5.1 is an empirical benchmark and is not formalized.)

## Module Map

| Source Section | Lean Module | Key Results |
|:--- |:--- |:--- |
| Sec. 2.1 | [SymplecticPreliminaries.lean](Papers/arxiv_2407_00294/SymplecticPreliminaries.lean) | `stdSymplecticMatrix`, `constSmooth_stdSymplecticForm_eq_sum_wedge`, `isSymplecticAt_iff_mem_symplecticGroup`, `mpullback_stdSymplecticForm_eq_iff_isSymplecticMap`, `isSymplecticMap_of_isHamiltonianFlow`, `exists_hamiltonian_of_symplectic_flow` |
| Sec. 2.1.2, 3.1 | [LinearExpressivity.lean](Papers/arxiv_2407_00294/LinearExpressivity.lean) | `diagonal_mem_symplecticGroup_iff_exists_inv`, `finrank_symmMatrixSubmodule`, `finrank_symplecticLieSubmodule`, `three_mul_finrank_symmMatrix_lt_symplecticLie`, `exists_symplectic_not_prod_lt_four_shears`, `exists_four_symplecticShearMatrices_prod_eq_diagonal_stretch` |
| Sec. 2.1.1, 3.1–3.2 | [SymplecticShearing.lean](Papers/arxiv_2407_00294/SymplecticShearing.lean) | `hessianMatrix`, `isSymm_hessianMatrix`, `qShear`, `pShear`, `qShearEquiv`, `pShearEquiv`, `isSymplecticMap_qShear`, `isSymplecticMap_pShear` |
| Sec. 2.1.2, 3.1–3.2 | [SymplecticStretching.lean](Papers/arxiv_2407_00294/SymplecticStretching.lean) | `coordStretch`, `mpullback_stdSymplecticForm_coordStretch`, `isSymplecticMap_coordStretch_iff_exists_primitive`, `symplecticStretch`, `hadamardProd_symplecticStretch`, `isSymplecticMap_symplecticStretch` |
| Sec. 2.2, 3.1 | [RealNVP.lean](Papers/arxiv_2407_00294/RealNVP.lean) | `realNVPForward`, `realNVPInverse`, `not_injective_realNVPUpperLiteral_of_zero_shift`, `realNVPUpper`, `realNVPTwoBlock`, `realNVPShear_comp_realNVPStretch`, `exists_realVP_det_eq_one_and_not_isSymplecticMap` |
| Sec. 3.1–3.2 | [SymplectoNet.lean](Papers/arxiv_2407_00294/SymplectoNet.lean) | `SpNN`, `SpNN.eval`, `SpNN.inv`, `SpNN.inv_eval_eval`, `SpNN.isSymplecticMap_eval`, `ANNSpNN`, `threeBlockSpNN`, `threeBlockSpNN_inv_eval` |
| Sec. 4 | [ParameterizedSymplectoNet.lean](Papers/arxiv_2407_00294/ParameterizedSymplectoNet.lean) | `ParamSpNN`, `ParamSpNN.isSymplecticMap_eval`, `TimeSpNN`, `exists_hamiltonian_of_timeSpNN`, `not_oneParamGroup_nonGroupTimeSpNN`, `not_autonomous_hamiltonian_nonGroupTimeSpNN` |
| Sec. 5.1 | [PolarSymplecticMap.lean](Papers/arxiv_2407_00294/PolarSymplecticMap.lean) | `polarMap`, `polarSymplecticMap`, `isSymplecticAt_polarSymplecticMap`, `not_differentiableAt_polarMap_zero`, `no_spNN_eq_polarSymplecticMap_two_pi`, `injOn_polarMap_annularSector`, `fiveBlockSpNN` |
