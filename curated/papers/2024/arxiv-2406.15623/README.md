# Formalization of *Marrying Compressed Sensing and Deep Signal Separation* (`arXiv:2406.15623v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Truman Hickok and Sriram Nagaraj, *"Marrying Compressed Sensing and Deep Signal Separation"*,
> `arXiv:2406.15623v1` (2024-06-21), `cdss.tex`.

## Formalization Notes

Formalization notes for Truman Hickok and Sriram Nagaraj, *"Marrying Compressed Sensing and Deep
Signal Separation"*, `arXiv:2406.15623v1` (2024-06-21; compiled source
`cdss.tex`).

### 1. Ordered-Tuple Separation Under Commutative Mixing (`cdss.tex`, Section II.B–C, lines 84, 86)

- **Source location**: Section II.B (line 84) and Section II.C (line 86).
- **Note**: Section II.B defines the mixing operator $\circledast$ to be
  commutative and associative ($x \circledast y = y \circledast x$), yet writes the target
  separated output for $x^{\circledast} = x_{i_1} \circledast \cdots \circledast x_{i_k}$ as the
  ordered column tuple $(x_{i_1}, \ldots, x_{i_k})^T$, and defines a separation oracle
  $\mathcal{O}$ by $\mathcal{O}(x^{\circledast}) = x$. When $k \ge 2$ and the dictionary contains
  two distinct signals $x_{i_0} \neq x_{i_1}$, the mixtures
  $x_{i_0} \circledast x_{i_1} \circledast \cdots$ and
  $x_{i_1} \circledast x_{i_0} \circledast \cdots$ are identical elements of $\mathbb{R}^D$, so no
  function $\mathcal{O} : \mathbb{R}^D \to \mathbb{R}^{kD}$ can simultaneously return both ordered
  tuples.
- **Lean counterexamples** (`Papers/arxiv_2406_15623/Witnesses.lean`):
  - `Papers.arxiv_2406_15623.not_exists_isOrderedSeparator_of_comm`: proves
    `¬ ∃ O, IsOrderedSeparator op x k O` for every mixing operator satisfying `IsMixingOp op`,
    `2 ≤ k`, and distinct dictionary signals `x i₀ ≠ x i₁`.
  - `Papers.arxiv_2406_15623.not_exists_isOrderedSeparator_bssDictionary`: specializes this
    impossibility to the concrete $2$-sparse dictionary `Papers.arxiv_2406_15623.bssDictionary` in
    $\mathbb{R}^4$ under Hadamard mixing (`Papers.arxiv_2406_15623.hadamardMix`), even though a
    canonical-order and permutation-equivariant separator exists
    (`Papers.arxiv_2406_15623.bssCanonicalSeparator`).
- **Amended statements**: `Papers.arxiv_2406_15623.IsCanonicalSeparator` (exact recovery on sorted
  index tuples `Monotone idx`) and `Papers.arxiv_2406_15623.IsPermSeparator` (recovery up to a
  permutation in $S_k$ over all index tuples) in `Papers/arxiv_2406_15623/Defs.lean`, with
  `OracleTheorems.lean` proving equivalence
  (`Papers.arxiv_2406_15623.IsMixingOp.isPermSeparator_of_isCanonicalSeparator`) and transferring
  both notions through compression.

### 2. Converse of Theorem 1: Off-Manifold Uniqueness and $\Phi^\dagger = R$ (`cdss.tex`, lines 87–91)

- **Source location**: Section II.C, Theorem 1 (lines 87–91; note also line 87 prints "a perfect
  separation operator $R$" where a perfect reconstruction operator $R$ is intended as on line 90).
- **Statement discrepancies**:
  1. **Global operator equality off $\Phi \bar{\mathcal{X}}_k$**: Theorem 1 fixes a given oracle
     $\mathcal{O}$ on $\bar{\mathcal{X}}_k$ and a perfect reconstructor $R$, and states that every
     oracle $\hat{\mathcal{O}}$ on $\Phi \bar{\mathcal{X}}_k$ is of the form
     $(\Phi \otimes I_k) \mathcal{O} R$. As maps $\mathbb{R}^d \to \mathbb{R}^{kd}$, two oracles on
     $\Phi \bar{\mathcal{X}}_k$ need only agree on the subset $\Phi \bar{\mathcal{X}}_k$; for
     that fixed $(\mathcal{O}, R)$, $\hat{\mathcal{O}}$ can differ from
     $(\Phi \otimes I_k) \mathcal{O} R$ outside $\Phi \bar{\mathcal{X}}_k$.
  2. **Identification $R = \Phi^\dagger$ in the proof (line 90)**: The proof writes
     `(\Phi \otimes I_k) \mathcal{O} \Phi^{\dagger} = (\Phi \otimes I_k) \mathcal{O} R`, asserting
     that a perfect reconstructor $R$ on $\bigcup_{m=1}^N \bar{\mathcal{X}}_m$ is the Moore–Penrose
     pseudoinverse $\Phi^\dagger$. When the signals lie in a sparse subspace rather than
     $\mathrm{range}(\Phi^\dagger)$, a linear or nonlinear perfect reconstructor $R$ need not
     equal $\Phi^\dagger$ (and $\Phi^\dagger$ itself need not be a perfect reconstructor on
     $\mathcal{X}$).
- **Lean counterexamples** (`Papers/arxiv_2406_15623/Witnesses.lean`):
  - `Papers.arxiv_2406_15623.exists_isCanonicalSeparator_compressed_ne_compressedSeparator`:
    constructs an oracle `O_hat'` on
    `compressedMixedSignals bssSensingMatrix hadamardMix bssDictionary 2` that agrees with
    `compressedSeparator bssSensingMatrix bssCanonicalSeparator bssPerfectReconstructor` on
    `compressedMixedSignals`, yet differs at `0 ∉ compressedMixedSignals ...`.
  - `Papers.arxiv_2406_15623.bssPerfectReconstructor_ne_pinv`: proves `bssPerfectReconstructor` is a
    perfect reconstructor on `bssDictionary` whereas `bssSensingMatrix.pinv = bssSensingMatrixᵀ`
    fails to reconstruct `bssDictionary 0` (`(2, 1, 0, 0) ≠ (2, 1, 2, 1)`).
- **Amended statements**: `Papers.arxiv_2406_15623.eqOn_compressedSeparator_of_isCanonicalSeparator`,
  `Papers.arxiv_2406_15623.isCanonicalSeparator_compressed_iff_eqOn` (`Set.EqOn` on
  `compressedMixedSignals`), and
  `Papers.arxiv_2406_15623.exists_perm_compressedSeparator_of_isPermSeparator` in
  `Papers/arxiv_2406_15623/OracleTheorems.lean`.

### 3. Imperfect Reconstruction Error Bound for $\hat{\mathcal{O}} = (\Phi \otimes I_k) \mathcal{O} R$ (`cdss.tex`, lines 93–97)

- **Source location**: Section II.C, unlabelled second theorem and its proof (lines 93–97).
- **Note**: The theorem states that for any oracle $\mathcal{O}$ on uncompressed
  mixtures and any reconstructor $R$ satisfying $\|x - R \Phi x\| < \varepsilon$ for all
  $x \in \mathcal{X}$, the composite operator $\hat{\mathcal{O}} = (\Phi \otimes I_k)\mathcal{O} R$
  satisfies $\|(R \otimes I_k) \hat{\mathcal{O}} \Phi x^{\circledast} - x\| < L \varepsilon$ with
  $L = \sqrt{k}$. However, the proof on line 96 applies the identity
  $\hat{\mathcal{O}} \Phi x^{\circledast} = (\Phi x_{i_1}, \ldots, \Phi x_{i_k})^T$ from Theorem 1,
  which holds when $\hat{\mathcal{O}}$ is an oracle on $\Phi \bar{\mathcal{X}}_k$ (or when $R$ is
  perfect so $R \Phi x^{\circledast} = x^{\circledast}$). When $R$ is only $\varepsilon$-accurate
  and $\mathcal{O}$ is an unregularized oracle on $\mathbb{R}^D$, the perturbed point
  $R \Phi x^{\circledast}$ need not lie at $x^{\circledast}$ (and can even equal a different
  mixture in $\bar{\mathcal{X}}_k$), causing $\mathcal{O}(R \Phi x^{\circledast})$ to jump by an
  arbitrarily large amount.
- **Lean counterexample** (`Papers/arxiv_2406_15623/Witnesses.lean`):
  - `Papers.arxiv_2406_15623.exists_counterexample_unregularized_compressedSeparator_bound`: for
    every constant $L \in \mathbb{R}$ and every $\varepsilon > 0$, exhibits $2$-sparse signals in
    $\mathbb{R}^4$, homomorphic sensing `bssSensingMatrix`, a canonical separator `O₀`, and an
    affine reconstructor $R$ with $\|z - R(\Phi z)\| < \varepsilon$ for all
    $z \in \bar{\mathcal{X}}_2$, such that **every** canonical (or permutation-equivariant)
    separator $\mathcal{O}$ yields
    $L \varepsilon < \|(R \otimes I_2) (\Phi \otimes I_2) \mathcal{O} R (\Phi x^{\circledast}) - x\|$.
- **Amended statements** (`Papers/arxiv_2406_15623/OracleTheorems.lean`):
  - **Compressed-domain oracle form** (matching Equations (6)–(7) of the proof):
    `Papers.arxiv_2406_15623.norm_blockMap_sub_lt_sqrt_mul_of_isCanonicalSeparator` (for any
    compressed-domain oracle $\hat{\mathcal{O}}$),
    `Papers.arxiv_2406_15623.norm_blockMap_compressedSeparator_sub_lt_sqrt_mul` (with an exact
    reconstructor $R_0$ inside $\hat{\mathcal{O}} = (\Phi \otimes I_k)\mathcal{O} R_0$),
    `Papers.arxiv_2406_15623.exists_perm_norm_blockMap_sub_lt_sqrt_mul_of_isPermSeparator`, and
    general $\ell_p$ / $\ell_\infty$ scalings
    `Papers.arxiv_2406_15623.piLp_norm_blockMap_sub_lt_of_isCanonicalSeparator` and
    `Papers.arxiv_2406_15623.piLp_infty_norm_blockMap_sub_lt_of_isCanonicalSeparator`.
  - **Lipschitz-regularized stability for $\hat{\mathcal{O}} = (\Phi \otimes I_k)\mathcal{O} R$**:
    `Papers.arxiv_2406_15623.norm_blockMap_compressedSeparator_self_sub_lt`, bounding the error by
    $(L_{R \circ \Phi} L_{\mathcal{O}} + \sqrt{k})\varepsilon$ whenever $\mathcal{O}$ is
    $L_{\mathcal{O}}$-Lipschitz, $R \circ \Phi$ is $L_{R \circ \Phi}$-Lipschitz, and
    $\|z - R \Phi z\| \le \varepsilon$ on $\bar{\mathcal{X}}_k$.

## Source & Attribution

- **Title**: *Marrying Compressed Sensing and Deep Signal Separation*
- **Author(s)**: Truman Hickok, Sriram Nagaraj
- **Source**: https://arxiv.org/abs/2406.15623v1 (`arXiv:2406.15623v1`, 2024-06-21; `math.NA`)
- **Copyright**: Copyright © 2024 Truman Hickok and Sriram Nagaraj (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (Section 5 of CC BY 4.0).
- **Modifications & Non-Endorsement**: This Lean 4 formalization (`Papers/arxiv-2406.15623.lean`
  and `Papers/arxiv-2406.15623/*.lean`) and accompanying documentation (`README.md`)
  are an AI-generated formalization adapted from the source preprint; no endorsement by the
  original authors is implied.

## Scope

- **Theoretical scope (Sections I.A, II, and III)**: Formalizes all mathematical definitions and
  theoretical results from Sections I.A, II.A–C, and III.A–B of
  `cdss.tex`, including sparsity in a basis, restricted isometry
  bounds, associative-commutative-distributive mixing operators, Kronecker block-diagonal lifts,
  homomorphic sensing, perfect and approximate reconstruction, separation oracles, compressed
  separation equivalence, $\ell_p$ / $\ell_\infty$ error scaling, Lipschitz-regularized stability,
  symmetric linear autoencoders, the two-branch compressive autoencoder architecture, an explicit
  $50\%$-rate Euclidean witness ($D = 4, d = 2, k = 2, N = 2$), and compiling counterexamples.
- **Empirical scope (Sections IV–V omitted)**: Neural-network training schedules, random
  Bernoulli RIP sampling experiments, and MNIST / E-MNIST test-accuracy benchmarks in Sections IV–V
  are empirical machine-learning evaluations and are not formalized.
- **Formalization notes**: Three statement discrepancies in Section II.B–C are documented with compiling
  Euclidean counterexamples and amended theorems in `## Formalization Notes`.

## Canonical Carriers Reused

- Euclidean signal spaces $\mathbb{R}^D$, $\mathbb{R}^d$, and stacked spaces $\mathbb{R}^{kD}$,
  $\mathbb{R}^{kd}$ (`EuclideanSpace ℝ (Fin D)`, `PiLp 2`, `PiLp p`):
  `Mathlib.Analysis.InnerProductSpace.PiL2`, `Mathlib.Analysis.Normed.Lp.PiLp`
- Linear sensing maps, Kronecker block-diagonal matrices $I_k \otimes \Phi$, and symmetric
  decoders (`Matrix.toEuclideanLin`, `Matrix.kroneckerMap`):
  `Mathlib.LinearAlgebra.Matrix.ToLinearEquiv`, `Mathlib.LinearAlgebra.Matrix.Kronecker`
- Moore–Penrose pseudoinverse (`Matrix.pinv`, `Matrix.eq_pinv_iff_isMoorePenroseInverse`):
  `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`

All paper declarations live in `Papers.arxiv_2406_15623`.

## Module Architecture & Source Correspondence

| Module | Source items (`cdss.tex`) | Main Lean declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2406_15623/Defs.lean) | Section I.A (line 70), Section II.A–C (Equation (1), lines 80–88), Section III (lines 101–118) | `Papers.arxiv_2406_15623.supportCard`, `Papers.arxiv_2406_15623.IsKSparseInBasis`, `Papers.arxiv_2406_15623.IsKSparse`, `Papers.arxiv_2406_15623.isKSparse_of_one_le`, `Papers.arxiv_2406_15623.HasRestrictedIsometry`, `Papers.arxiv_2406_15623.norm_sq_toEuclideanLin_bounds_of_hasRestrictedIsometry`, `Papers.arxiv_2406_15623.IsMixingOp`, `Papers.arxiv_2406_15623.hadamardMix`, `Papers.arxiv_2406_15623.iteratedMix`, `Papers.arxiv_2406_15623.IsMixingOp.iteratedMix_comp_perm`, `Papers.arxiv_2406_15623.mixedSignals`, `Papers.arxiv_2406_15623.stackedEquiv`, `Papers.arxiv_2406_15623.blockMap`, `Papers.arxiv_2406_15623.kroneckerLift`, `Papers.arxiv_2406_15623.stackedEquiv_kroneckerLift_eq_kroneckerMap`, `Papers.arxiv_2406_15623.IsSensingHom`, `Papers.arxiv_2406_15623.compressedMixedSignals`, `Papers.arxiv_2406_15623.IsPerfectReconstructor`, `Papers.arxiv_2406_15623.IsOrderedSeparator`, `Papers.arxiv_2406_15623.IsCanonicalSeparator`, `Papers.arxiv_2406_15623.IsPermSeparator`, `Papers.arxiv_2406_15623.compressedSeparator`, `Papers.arxiv_2406_15623.twoBranchAutoencoder`, `Papers.arxiv_2406_15623.symmetricLinearDecoder` |
| [OracleTheorems.lean](Papers/arxiv_2406_15623/OracleTheorems.lean) | Section II.C (Theorem 1, unlabelled Theorem 2, lines 87–97), Section III (lines 101–118) | `Papers.arxiv_2406_15623.isCanonicalSeparator_compressedSeparator`, `Papers.arxiv_2406_15623.isPermSeparator_compressedSeparator`, `Papers.arxiv_2406_15623.isOrderedSeparator_compressedSeparator`, `Papers.arxiv_2406_15623.eqOn_compressedSeparator_of_isCanonicalSeparator`, `Papers.arxiv_2406_15623.isCanonicalSeparator_compressed_iff_eqOn`, `Papers.arxiv_2406_15623.exists_perm_compressedSeparator_of_isPermSeparator`, `Papers.arxiv_2406_15623.norm_blockMap_sub_lt_sqrt_mul_of_isCanonicalSeparator`, `Papers.arxiv_2406_15623.norm_blockMap_compressedSeparator_sub_lt_sqrt_mul`, `Papers.arxiv_2406_15623.exists_perm_norm_blockMap_sub_lt_sqrt_mul_of_isPermSeparator`, `Papers.arxiv_2406_15623.piLp_norm_blockMap_sub_lt_of_isCanonicalSeparator`, `Papers.arxiv_2406_15623.piLp_infty_norm_blockMap_sub_lt_of_isCanonicalSeparator`, `Papers.arxiv_2406_15623.norm_blockMap_compressedSeparator_self_sub_lt`, `Papers.arxiv_2406_15623.isCanonicalSeparator_twoBranchAutoencoder_iff`, `Papers.arxiv_2406_15623.norm_blockMap_twoBranchAutoencoder_sub_lt_sqrt_two_mul` |
| [Witnesses.lean](Papers/arxiv_2406_15623/Witnesses.lean) | Section II.A–C, Section III (joint $50\%$-rate witness and Section II.B–C counterexamples) | `Papers.arxiv_2406_15623.bssSparsifyingBasis`, `Papers.arxiv_2406_15623.bssSensingMatrix`, `Papers.arxiv_2406_15623.bssDictionary`, `Papers.arxiv_2406_15623.bssPerfectReconstructor`, `Papers.arxiv_2406_15623.bssCanonicalSeparator`, `Papers.arxiv_2406_15623.bssAutoencoderEnc`, `Papers.arxiv_2406_15623.bssAutoencoderDec`, `Papers.arxiv_2406_15623.twoBranchAutoencoder_bss_eq_compressedSeparator`, `Papers.arxiv_2406_15623.bssPerturbedReconstructor`, `Papers.arxiv_2406_15623.exists_joint_compressive_bss_witness`, `Papers.arxiv_2406_15623.not_exists_isOrderedSeparator_of_comm`, `Papers.arxiv_2406_15623.not_exists_isOrderedSeparator_bssDictionary`, `Papers.arxiv_2406_15623.exists_isCanonicalSeparator_compressed_ne_compressedSeparator`, `Papers.arxiv_2406_15623.pinv_bssSensingMatrix`, `Papers.arxiv_2406_15623.bssPerfectReconstructor_ne_pinv`, `Papers.arxiv_2406_15623.exists_counterexample_unregularized_compressedSeparator_bound` |

## Joint Non-Vacuity & Benchmark Witnesses

- **$50\%$-rate compressive BSS model (`Witnesses.lean`)**: `Papers.arxiv_2406_15623.exists_joint_compressive_bss_witness`
  constructs an explicit involutive basis (`bssSparsifyingBasis`), coordinate-projection sensing
  map (`bssSensingMatrix`) satisfying `IsSensingHom`, linearly independent $2$-sparse dictionary
  (`bssDictionary`), linear perfect reconstructor (`bssPerfectReconstructor`), globally
  $5$-Lipschitz canonical separator (`bssCanonicalSeparator`), exact rank-$1$-latent two-branch
  autoencoder realization, and $\varepsilon$-accurate Lipschitz-regularized imperfect reconstructor
  (`bssPerturbedReconstructor`) in $\mathbb{R}^4 \to \mathbb{R}^2$ ($k = 2$, $N = 2$).
- **Exact sparsity separation**: `Papers.arxiv_2406_15623.isKSparseInBasis_bssDictionary` and
  `Papers.arxiv_2406_15623.not_isKSparseInBasis_one_bssDictionary` confirm that each dictionary signal has
  support cardinality $2$ in the sparsifying basis (`supportCard_bssSparsifyingBasis_bssDictionary`).
- **Counterexamples**: `Witnesses.lean` provides explicit Euclidean counterexamples for ordered vs
  commutative separation, off-manifold oracle disagreement, $\Phi^\dagger \neq R$, and unbounded
  amplification without Lipschitz regularity.

## Verification Commands

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --module 'Papers.arxiv_2406_15623'`
- `lake exe module-system PaperLib Papers`
