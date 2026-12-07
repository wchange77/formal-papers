# Scalable Mechanistic Neural Networks (`arXiv:2410.06074v1`)

Lean 4 formalization of the mathematical definitions, algorithms, derivations, and complexity analyses in *Scalable Mechanistic Neural Networks for Differential Equations and Machine Learning* (`arXiv:2410.06074v1`).

## Source & Attribution

- **Title**: *Scalable Mechanistic Neural Networks for Differential Equations and Machine Learning*
- **Author(s)**: Jiale Chen, Dingling Yao, Adeel Pervez, Dan Alistarh, Francesco Locatello
- **Copyright**: Copyright © 2025 Jiale Chen, Dingling Yao, Adeel Pervez, Dan Alistarh, Francesco Locatello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06074 (`arXiv:2410.06074v1`); International Conference on Learning Representations, 2025, pp. 10018-10039
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2410_06074` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  - Overdetermined linear system `A y = b`, diagonal weight matrix `W`, and weighted least-squares formulation `y = (Aᵀ W A)⁻¹ Aᵀ W b` (Section 3.1, Appendix A.1).
  - Symmetric block-tridiagonal assembly `Aᵀ W A = M` and `Aᵀ W b = β`, positive semidefiniteness, positive definiteness under non-degeneracy, and variational weighted least-squares optimality (Section 3.2, Appendix A.2).
  - Inductive Schur-complement positive-definiteness preservation, blockwise LDL-Cholesky decomposition `P L Lᵀ Pᵀ = M` (Algorithm 3 `Decompose`), forward/backward block substitution (Algorithm 4 `Substitute`), and exact solver forward pass `M y = β` (Algorithm 1 `SolverForwardPass`, Section 3.2).
  - Analytic adjoint differentiation `∂ℓ/∂β = M⁻¹ (∂ℓ/∂y)` and `∂ℓ/∂M = -(∂ℓ/∂β) yᵀ` (Appendix A.3), blockwise backward adjoints for `M_t` and `N_t` (Algorithm 2 `SolverBackwardPass`), and single-step training and testing procedures (Algorithms 5–6, Appendix A.4).
  - Structural and asymptotic time/space complexity bounds (`O(T V^3 R^3)` time, `O(T V^2 R^2)` space, `Θ(T^2)` speedup over dense `O(T^3 V^3 R^3)` solvers) and `1 - O(1/T)` block-tridiagonal sparsity (Section 3.2).
  - Original MNN smoothness approximation errors, constraint-count overdetermination, primal KKT singularity, dual KKT equivalence and closed-form solution, and slack-induced dense coupling breaking block tridiagonality (Appendix C).
  - Closed-form solutions and initial-value problem verifications for all six standalone validation linear ODEs (Appendix B.1) and exact polynomial Taylor smoothness identities.
  - End-to-end Fréchet differentiability of `(c, d, u, s) ↦ (M, N, β)` and solver output `y(c, d, u, s)` (Section 3.1, Appendix A.2), specialization of training/testing algorithms to `smnnAssemble` with a concrete ODE witness, overdetermined original-MNN infeasibility (Appendix C), and polynomial smoothness annihilation by `A`.
- **Empirical benchmarks**: Numerical runtime tables and experimental plots (Section 4, Appendices B.2–B.3) report empirical measurements rather than mathematical theorems and are outside formal proof scope.

## Module Structure

- `Papers/arxiv_2410_06074.lean` — Root umbrella importing all formalization modules.
- `Papers/arxiv_2410_06074/BlockTridiagSolver.lean` — Block-tridiagonal matrices, inductive Schur complements, blockwise LDL-Cholesky decomposition (`Algorithm 3`), block substitution (`Algorithm 4`), and `solverForwardPass` (`Algorithm 1`).
- `Papers/arxiv_2410_06074/LinearSystem.lean` — Overdetermined linear system `A y = b`, diagonal weight matrix `W`, and block definitions `M_t`, `N_t`, and `β_t` (`Section 3.1`, `Appendices A.1–A.2`).
- `Papers/arxiv_2410_06074/NormalEquations.lean` — Normal-equation assembly `Aᵀ W A = M` and `Aᵀ W b = β`, block-tridiagonal sparsity, positive definiteness, weighted least-squares optimality, and a non-degenerate linear ODE witness.
- `Papers/arxiv_2410_06074/BackwardPassGradients.lean` — Fréchet-derivative adjoint derivations (`Appendix A.3`), `solverBackwardPass` (`Algorithm 2`), and training/testing procedures (`Algorithms 5–6`, `Appendix A.4`).
- `Papers/arxiv_2410_06074/ComplexityAnalysis.lean` — Non-asymptotic and asymptotic time/space complexity bounds and `1 - O(1/T)` block-tridiagonal sparsity (`Section 3.2`).
- `Papers/arxiv_2410_06074/OriginalMNN.lean` — Original MNN primal-dual KKT singularity/equivalence and slack-induced dense coupling (`Appendix C`).
- `Papers/arxiv_2410_06074/StandaloneODEs.lean` — Six standalone validation linear ODE IVPs (`Appendix B.1`) and exact polynomial Taylor smoothness identities.
- `Papers/arxiv_2410_06074/EndToEnd.lean` — End-to-end differentiability of `(c, d, u, s) ↦ (M, N, β, y)`, `smnnAssemble`-specialized training/testing pipeline with concrete ODE witness, original-MNN infeasibility, and polynomial jet annihilation.
- `## Formalization Notes` — Formalization notes log.
