# Deconvolution with a Box (`arXiv:2407.11685`)

Lean 4 formalization of Pedro F. Felzenszwalb, *"Deconvolution with a Box"* (`arXiv:2407.11685`).

## Source & Attribution

- **Title**: *Deconvolution with a Box*
- **Author(s)**: Pedro Felzenszwalb
- **Copyright**: Copyright © 2024 Pedro Felzenszwalb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.11685 (`arXiv:2407.11685`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, recursive filter identity, proposition, observation, and theorem in `box2.tex` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Standing non-degeneracy bounds ($1 \le k \le n$ for box width $k$ inside a signal of length $n$, and $0 < n$ when $k \mid n$ in sharpness constructions) are stated explicitly in theorem hypotheses. Figure 1 in the paper is an illustrative 2D numerical simulation rather than a mathematical claim and is outside the formal theorem scope.

## Module Structure

- [`Papers/arxiv_2407_11685.lean`](Papers/arxiv_2407_11685/): root export module importing all formalization leaves.
- [`Defs.lean`](Papers/arxiv_2407_11685/Defs.lean): regular ("valid") $(n - k + 1) \times n$ box convolution matrix `regularBoxMatrix`, circular $n \times n$ box convolution matrix `circularBoxMatrix` (with equivalence to `Matrix.circulant`), $\ell_1$-norm `l1Norm` (bridged to `PiLp 1`), $\ell_0$ support size `l0Norm`, and coordinate support restriction `restrictToSet`.
- [`Kernel.lean`](Papers/arxiv_2407_11685/Kernel.lean): recursive filter identity (`regularBoxMatrix_mulVec_succ`), kernel characterization (`mem_ker_regularBoxMatrix_iff`, Proposition 1), kernel inclusion $\ker(B) \subseteq \ker(A)$ (`ker_circularBoxMatrix_le_regularBoxMatrix`, Observation 1), kernel equality $\ker(B) = \ker(A)$ when $k \mid n$ (`ker_circularBoxMatrix_eq_regularBoxMatrix_of_dvd`, Observation 2), and kernel dimension $\dim(\ker(A)) = k - 1$ (`finrank_ker_regularBoxMatrix`, Observation 3).
- [`Recovery.lean`](Papers/arxiv_2407_11685/Recovery.lean): strict nullspace property on supports of cardinality $< \lfloor n/k \rfloor$ (`nullspace_property_regularBoxMatrix`, `nullspace_property_circularBoxMatrix`) and exact $\ell_1$ recovery (`unique_l1_minimizer_regular`, `unique_l1_minimizer_circular`, Theorem 1).
- [`Tightness.lean`](Papers/arxiv_2407_11685/Tightness.lean): $k$-periodic unit-spike signals (`periodicSpike`), sharpness of the $n/k$ sparsity threshold for $\ell_1$ minimization (`not_unique_l1_minimizer_regular`, `not_unique_l1_minimizer_circular`, Theorem 2), sharpness for $\ell_0$ minimization (`not_unique_l0_minimizer_regular`, `not_unique_l0_minimizer_circular`, Observation 4), and verification on the paper's $n = 6, k = 3$ example (`example_n6_k3_properties`).

## Result Correspondence

| Source (`box2.tex`) | Lean 4 Declaration (`Papers.arxiv_2407_11685`) |
|:--- |:--- |
| Recursive filter equation (lines 114–115) | `regularBoxMatrix_mulVec_succ` |
| Proposition 1 (lines 117–120) | `mem_ker_regularBoxMatrix_iff` |
| Observation 1 (lines 131–133) | `ker_circularBoxMatrix_le_regularBoxMatrix` |
| Observation 2 (lines 135–137) | `ker_circularBoxMatrix_eq_regularBoxMatrix_of_dvd` |
| Observation 3 (lines 142–144) | `finrank_ker_regularBoxMatrix` |
| Nullspace property lemma (lines 161–180) | `nullspace_property_regularBoxMatrix`, `nullspace_property_circularBoxMatrix` |
| Theorem 1 (lines 151–154) | `unique_l1_minimizer_regular`, `unique_l1_minimizer_circular` |
| Theorem 2 (lines 196–200) | `not_unique_l1_minimizer_regular`, `not_unique_l1_minimizer_circular` |
| Observation 4 (lines 207–213) | `not_unique_l0_minimizer_regular`, `not_unique_l0_minimizer_circular` |
