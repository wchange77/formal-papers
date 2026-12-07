# Rate-Compatible Polar Codes for Automorphism Ensemble Decoding

Lean 4 formalization of Marvin Geiselhart, Jannis Clausius, and Stephan ten Brink,
*Rate-Compatible Polar Codes for Automorphism Ensemble Decoding*, `arXiv:2305.01214v1`
(2023), carried out strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2305_01214`.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`PolarDefs.lean`](Papers/arxiv_2305_01214/PolarDefs.lean) | LSB-first $n$-bit binary expansion (`binaryExpansion`), Arikan's $2^n \times 2^n$ Kronecker-power transform $\mathbf{G}_{2^n} = \mathbf{G}_2^{\otimes n}$ (`polarTransformMatrix`), binary polar codes `polarCode n I : TauCeti.LinearCode (ZMod 2) (Fin (2 ^ n))`, left-swap and binary-domination partial order $\preccurlyeq$ (`polarLE`), compliance (`CompliesWithPartialOrder`), and $\beta$-expansion weight $w_{\mathrm{p}}(i)$ (`polarizationWeight`) (Section II, eqs. (1)–(2)). |
| [`LupDecomposition.lean`](Papers/arxiv_2305_01214/LupDecomposition.lean) | Constructive LUP / Bruhat factorization $\mathbf{A} = \mathbf{L}_1 \mathbf{P}_\sigma \mathbf{L}_2$ of every invertible matrix $\mathbf{A} \in \mathrm{GL}_n(\mathbb{F}_2)$ (`lup_decomposition_gl`) used to generate $\mathrm{BLTA}(\mathbf{s})$. |
| [`AffineAutomorphisms.lean`](Papers/arxiv_2305_01214/AffineAutomorphisms.lean) | Code permutation automorphisms (`permAutGroup`), affine permutations (`affinePerm`, eq. (2)), affine automorphism subgroup (`affineAutGroup`), coordinate permutations $f_\sigma$ (`digitPerm`), stabilizers $\mathrm{Stab}(\mathcal{S})$ (`indexStab`), block profiles $\mathbf{s}$ (`IsBlockProfile`), block-preserving permutations $P_{\mathbf{s}}$ (`blockPermSubgroup`), and block lower-triangular affine group $\mathrm{BLTA}(\mathbf{s})$ (`bltaSubgroup`) (Section II-E). |
| [`BltaTheorem.lean`](Papers/arxiv_2305_01214/BltaTheorem.lean) | Lower-triangular affine automorphisms of partial-order-compliant polar codes (`lta_mem_affineAutGroup`) and **Theorem 1** (`theorem_one_affineAutGroup_eq_blta`: $\mathrm{Aut}_{\mathrm{aff}}(\mathcal{C}(\mathcal{I})) = \mathrm{BLTA}(\mathbf{s})$) (Section II-E). |
| [`SymmetricAugmentation.lean`](Papers/arxiv_2305_01214/SymmetricAugmentation.lean) | **Proposition 1** (`proposition_one_stab_union_iff`, `proposition_one_blta_union_iff`), $P_{\mathbf{s}}$-orbits $\mathcal{D}_i$ (`symmOrbit`), product-of-binomials orbit cardinality formula $|\mathcal{D}_i| = \prod_j \binom{s_j}{w_{\mathrm{h},\mathbf{s},j}(\hat{\mathbf{i}})}$ (`symmOrbit_card`), and impossibility of 1-bit dimensional granularity whenever $\max_j s_j \ge 2$ (`no_one_bit_granular_symm_sequence`) (Abstract, Section III-A, Section VI). |
| [`SymmetricPartialOrder.lean`](Papers/arxiv_2305_01214/SymmetricPartialOrder.lean) | Symmetric partial order $\mathcal{D}_i \preccurlyeq_{\mathbf{s}} \mathcal{D}_j$ (`symmOrbitLE`), orbit lifting (`symmOrbitLE_forall_exists`), reflexivity/transitivity/antisymmetry on orbits, compliance (`CompliesWithSymmPartialOrder`), and **Theorem 2** (`theorem_two_blta_le_permAut_iff`: $\mathrm{Aut}(\mathcal{C}) \supseteq \mathrm{BLTA}(\mathbf{s}) \iff \mathcal{I}$ complies with $\preccurlyeq_{\mathbf{s}}$) (Section III-B). |
| [`RateCompatibleConstruction.lean`](Papers/arxiv_2305_01214/RateCompatibleConstruction.lean) | Same-block positions $\mathcal{L}_{\mathbf{s},l}$, $\mathbf{s}$-symmetric $\beta$-weights $\beta_{\mathbf{s},l}$ (`symmBetaWeight`) and channel weights $w_{\mathrm{p},\mathbf{s}}(i)$ (`symmPolarizationWeight`), orbit invariance (eq. (3), `symmPolarizationWeight_digitPerm`), compatibility bounds (eq. (4), `symmPolarizationWeight_bounds`), uniqueness (`unique_symmBetaWeight_of_eq_and_compat`), **Lemma 1** (`lemma_one_symmBetaWeight_mono`), **Lemma 2** (`lemma_two_symmPolarizationWeight_mono`), **Algorithm 1** (`algSymmBetaSlice`, `rateCompInfoSet`), rate-compatible subcode nesting (`polarCode_rateCompInfoSet_mono`), and **Theorem 3** (`theorem_three_blta_le_permAut_alg`) (Section IV). |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2305_01214/ExamplesAndErrata.lean) | Section II-A binary expansion (`11 = 11010_2`), Table I ($n = 4, \mathbf{s} = [2, 2]$) orbit sizes, Figure 1 ($n = 5, \mathbf{s} = [1, 1, 3]$) 16 orbits and Hasse diamond relations, Table II ($N = 64, 128$) profiles and $\binom{4}{2} = 6$ granularity bound, AED candidate depermutation equivariance, joint intended-domain non-vacuity witness, and verified counterexamples to three formalization notes (Section II-A, II-E, III-A, III-B, IV, V-A). |

## Scope & Verification

* **Formalized scope**: Every mathematical definition, proposition, lemma, theorem, algorithm, diagram/table construction, and proof in Sections II–VI of `arXiv:2305.01214v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section V-B reports empirical Monte-Carlo AWGN/BPSK frame-error-rate simulations (`Fig. 2`), which are simulation benchmarks rather than mathematical claims.
* **Formalization notes**: Three minor mathematical inaccuracies in the compiled preprint (`arXiv:2305.01214v1`) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes` and [`ExamplesAndErrata.lean`](Papers/arxiv_2305_01214/ExamplesAndErrata.lean).

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source of
Marvin Geiselhart, Jannis Clausius, and Stephan ten Brink, *Rate-Compatible Polar Codes for
Automorphism Ensemble Decoding* (`arXiv:2305.01214v1`), together with machine-checked
counterexamples and repairs in [`ExamplesAndErrata.lean`](Papers/arxiv_2305_01214/ExamplesAndErrata.lean).

### 1. Section III-B (`main.tex:317`): Incomparability Within Orbits $\mathcal{D}_i$

* **Source claim**: Section III-B states that *"all elements of each group are comparable under the partial order and directly neighbor each other (left swap rule)"*.
* **Counterexample** (`erratum_sec3b_orbit_not_comparable` in [`ExamplesAndErrata.lean`](Papers/arxiv_2305_01214/ExamplesAndErrata.lean)): For $n = 4$ and the valid block profile $\mathbf{s} = [2, 2]$, the channel indices $6 = 0110_2$ and $9 = 1001_2$ both lie in the orbit $\mathcal{D}_5 = \{5, 6, 9, 10\}$ under $P_{[2,2]}$, yet neither $6 \preccurlyeq 9$ nor $9 \preccurlyeq 6$ holds (their $\beta = 2$ polarization weights are $2 + 4 = 6$ and $1 + 8 = 9$, while their binary Hamming weights are both $2$).
* **Impact & repair**: Only indices differing by swapping two bits *within the same block* are connected by sequences of left swaps, whereas simultaneous permutations in two distinct blocks (or multi-bit permutations within a block of size $\ge 3$) can produce incomparable pairs. The orbit-merging / lifting property (`symmOrbitLE_forall_exists`, `main.tex:319`) and **Theorem 2** (`theorem_two_blta_le_permAut_iff`) remain completely valid without this prose claim.

### 2. Section IV (`main.tex:396`): Equal $w_{\mathrm{p},\mathbf{s}}$ Does Not Imply Equal Hamming Weight or Preserved Minimum Distance

* **Source claim**: Section IV states that *"the potential increase in code dimension does not reduce the minimum distance of the code, as indices with the same $w_{\mathrm{p},\mathbf{s}}$ have also the same Hamming weight"*.
* **Counterexample** (`erratum_sec4_equal_weight_diff_hamming_and_minDist` in [`ExamplesAndErrata.lean`](Papers/arxiv_2305_01214/ExamplesAndErrata.lean)): Take $n = 4$, the valid block profile $\mathbf{s} = [1, 1, 2]$, and $\beta = \sqrt{2} \in (1, 2]$. Then $\beta_{\mathbf{s},0} = 1$, $\beta_{\mathbf{s},1} = \sqrt{2}$, and $\beta_{\mathbf{s},2} = \beta_{\mathbf{s},3} = \frac{1}{2}(2 + 2\sqrt{2}) = 1 + \sqrt{2}$. Consequently,
  $$w_{\mathrm{p},\mathbf{s}}(7) = w_{\mathrm{p},\mathbf{s}}(1110_2) = 1 + \sqrt{2} + (1 + \sqrt{2}) = 2 + 2\sqrt{2} = 2(1 + \sqrt{2}) = w_{\mathrm{p},\mathbf{s}}(0011_2) = w_{\mathrm{p},\mathbf{s}}(12),$$
  even though $7$ has binary Hamming weight $3$ while $12$ has binary Hamming weight $2$. At target dimension $K = 5$, the $\preccurlyeq_{\mathbf{s}}$-compliant set $\mathcal{I}_{\mathrm{clean}} = \{7, 11, 13, 14, 15\}$ has cardinality $5$ and minimum Hamming distance $8$, whereas Algorithm 1's tie-inclusive information set $\mathcal{I}_5 = \{7, 11, 12, 13, 14, 15\}$ includes row $12$ (of row weight $2^{4-2} = 4$) and reduces the minimum Hamming distance from $8$ to $4$.
* **Repair** (`hammingWeight_digitPerm` in [`ExamplesAndErrata.lean`](Papers/arxiv_2305_01214/ExamplesAndErrata.lean)): Indices in the *same $P_{\mathbf{s}}$-orbit* $\mathcal{D}_i$ always have identical binary Hamming weight (`hammingWeight_digitPerm`), so including a full orbit $\mathcal{D}_i$ preserves the minimum Hamming distance $2^{\min_{j \in \mathcal{I}} w_{\mathrm{H}}(\hat{\mathbf{j}})}$ whenever no distinct orbit of smaller binary Hamming weight ties in $w_{\mathrm{p},\mathbf{s}}$ (for instance, whenever $1, \beta, \dots, \beta^{n-1}$ are linearly independent over $\mathbb{Q}$, such as for transcendental $\beta \in (1, 2]$).

### 3. Section IV, Algorithm 1 (`main.tex:406`): Off-by-One Upper Summation Limit $l + s_k$

* **Source claim**: Line 3 of Algorithm 1 writes $\beta_{\mathbf{s},l:l+s_k} \gets \frac{1}{s_k} \sum_{i=l}^{l+s_k} \beta^i$, where the upper limit $l + s_k$ sums $s_k + 1$ powers instead of the $s_k$ indices $\{l, \dots, l + s_k - 1\}$ in block $k$ (contrast `main.tex:368`).
* **Counterexample** (`erratum_alg1_literal_upper_bound_violates_blta` in [`ExamplesAndErrata.lean`](Papers/arxiv_2305_01214/ExamplesAndErrata.lean)): Evaluating the literal inclusive sum $\frac{1}{s_k} \sum_{i=l}^{l+s_k} \beta^i$ for $n = 4$, $\mathbf{s} = [1, 3]$, and $\beta = 11/10 \in (1, 2]$ gives $\beta^{\mathrm{lit}}_0 = 1 + 11/10 = 21/10 > 17017/10000 = \beta^{\mathrm{lit}}_1$, violating Lemma 1, Lemma 2 ($1 \preccurlyeq 2$ with $w^{\mathrm{lit}}(1) = 21/10 > 17017/10000 = w^{\mathrm{lit}}(2)$), and Theorem 3 at $K = 12$ (where $1 \in \mathcal{I}$ but $2 \notin \mathcal{I}$, so $\mathrm{BLTA}([1, 3]) \not\le \mathrm{Aut}(\mathcal{C}(\mathcal{I}))$).
* **Formalization**: Replacing the upper summation bound $l + s_k$ by $l + s_k - 1$ (`algSymmBetaSlice` using `Finset.Ico offset (offset + s[k])` in [`RateCompatibleConstruction.lean`](Papers/arxiv_2305_01214/RateCompatibleConstruction.lean)) recovers $\beta_{\mathbf{s},l}$ identically (`algSymmBetaSlice_eq_symmBetaWeight`), restoring Lemma 1, Lemma 2, and Theorem 3.

## Source & Attribution

* **Title**: *Rate-Compatible Polar Codes for Automorphism Ensemble Decoding*
* **Author(s)**: Marvin Geiselhart, Jannis Clausius, Stephan ten Brink
* **Copyright**: Copyright © 2023 Marvin Geiselhart, Jannis Clausius, Stephan ten Brink (retained under CC BY 4.0).
* **Source**: https://arxiv.org/abs/2305.01214 (`arXiv:2305.01214v1`); arXiv cs.IT (2023).
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
* **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
