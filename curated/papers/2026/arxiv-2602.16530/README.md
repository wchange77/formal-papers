# FEKAN: Feature-Enriched Kolmogorov–Arnold Networks (`arXiv:2602.16530v1`)

Lean 4 formalization of the mathematical theory from Sidharth S. Menon and Ameya D. Jagtap, *FEKAN: Feature-Enriched Kolmogorov-Arnold Networks*, `arXiv:2602.16530v1`.

## Source & Attribution

- **Title**: *FEKAN: Feature-Enriched Kolmogorov-Arnold Networks*
- **Author(s)**: Sidharth S. Menon, Ameya D. Jagtap
- **Copyright**: Copyright © 2026 Sidharth S. Menon, Ameya D. Jagtap (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16530 (`arXiv:2602.16530v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: covers all compiled mathematical definitions, theorems, lemmas, and remarks in `arXiv:2602.16530v1` (`main.tex`), namely Section 2 (`featureEnrich`, Theorem 1 / Appendix A, Theorem 2 / Appendix B.5, Theorem 3 / Appendix B.6), Section 3.2 and Appendices C–F (`fourierEnrichLayer1D`, `pinnFekanLoss`, `separableFekanEval`), and all Appendix B definitions and intermediate results (Appendix B.1 Function Classes, Appendix B.2 Approximation Complexity, Appendix B.3 Lemma 1, Appendix B.4 Lemma 2, Appendix B.5 Theorem 2, and Appendix B.6 Theorem 3).
- **Empirical sections and excluded draft blocks**: numerical training experiments, Neural Tangent Kernel (NTK) eigenvalue drift plots, PDE solver benchmarks, and neural-operator evaluations in Section 2.2, Section 3, and Appendices C–F are empirical evaluations rather than mathematical theorems; commented-out `\begin{comment}` draft blocks in `main.tex` do not appear in the compiled article and are omitted.

## Module Map

### Paper Modules (`Papers.arxiv_2602_16530`)

| Module | Summary | Source Correspondence |
| :--- | :--- | :--- |
| [`Papers/arxiv_2602_16530.lean`](Papers/arxiv_2602_16530/) | Top-level umbrella exporting all six paper modules | Full theoretical core |
| [`Defs.lean`](Papers/arxiv_2602_16530/Defs.lean) | Unit cube, feature enrichment maps, 1D Fourier layer, SPI-FEKAN & PI-FEKAN definitions, KAN/FEKAN evaluation forms, function classes, `ℕ∞` complexity measures, `baseLift` & `augmentedClass` | §2, §3.2, App. A, App. B.1–B.2, App. B.6, App. C–F |
| [`FunctionClasses.lean`](Papers/arxiv_2602_16530/FunctionClasses.lean) | Continuity and `C^k` regularity of feature enrichment, Fourier layers, SPI-FEKAN, and PI-FEKAN loss; superposition continuity; function-class monotonicity, inclusions, and literal width collapse; `ℕ∞` complexity characterizations and ordering | §2, §3.2, App. A, App. B.1–B.4, App. C–F |
| [`Superposition.lean`](Papers/arxiv_2602_16530/Superposition.lean) | Repaired Feature-Enriched Kolmogorov Superposition Theorem (universal inner maps & shared outer map), remark feature examples (`sin`, `cos`, `x^p`, Fourier layer), full-width universality (`Set.univ`), and width bounds | Theorem 1, Remark, App. A, App. B.1–B.2 |
| [`CapacityGains.lean`](Papers/arxiv_2602_16530/CapacityGains.lean) | Centered bilinear witness `(x₀ - 1/2)(x₁ - 1/2)` and `1/8` single-outer lower bound (`n ≥ 2`), repaired Lemma 1 (general width `K ≥ 1` and explicit all-nonconstant witnesses), repaired Lemma 2 (`1 < 2` and `1 < ⊤`), repaired Theorem 2, and joint non-vacuity witness | Lemma 1, Lemma 2, Theorem 2, App. B.1–B.5 |
| [`RademacherAugmentation.lean`](Papers/arxiv_2602_16530/RademacherAugmentation.lean) | Base-lift invariance, Theorem 3 monotonicity & additive upper bound, exact equality saturation on nonempty bounded classes, coordinate & Euclidean specializations, absolute Rademacher variants, and strict-gap witness | Theorem 3, App. B.6 |
| [`Errata.lean`](Papers/arxiv_2602_16530/Errata.lean) | Machine-checked counterexamples and disproofs for literal Theorem 1, Lemma 1 (`n = 1`, coordinate & single-coordinate features, `m = 0`, `K ≥ 2n+1`, point separation), Lemma 2 (`sin(N ∑ x_q)`, `n = 1`), and Theorem 2 (`n = 1`, `m = 0`) | See `## Formalization Notes` below |

### Reusable Library Modules (`PaperLib`)

- `PaperLib.Analysis.Approximation.KolmogorovCover`: shifted interval covers of $[0, 1]$, the $d$-dimensional pigeonhole coverage bound, continuous monotone staircase approximation, and collision-free perturbation of monotone nodal arrays.
- `PaperLib.Analysis.Approximation.KolmogorovSuperposition`: Kahane's Baire-category proof of the universal Kolmogorov superposition theorem on $[0, 1]^d$, compact-box extensions ($\prod_q [a_q, b_q]$), and the quantitative single-outer-sum $1 / 8$ lower bound against $(x_0 - 1/2)(x_1 - 1/2)$ for $d \ge 2$.

Additional canonical infrastructure is imported directly from `Mathlib`, `PaperLib.NumericalAnalysis.NeuralNetwork.{FourierFeature,SigmoidUniversal,PhysicsInformed}`, and `PaperLib.Probability.EmpiricalProcess.Symmetrization`.

## Formalization Notes

During formalization of the compiled text of `arXiv:2602.16530v1` (`main.tex`), four literal statement or proof-step discrepancies were identified and verified by machine-checked counterexamples in [`Errata.lean`](Papers/arxiv_2602_16530/Errata.lean) under standard Lean axioms, alongside sharp repaired formulations proved in [`Superposition.lean`](Papers/arxiv_2602_16530/Superposition.lean) and [`CapacityGains.lean`](Papers/arxiv_2602_16530/CapacityGains.lean).

### 1. Theorem 1 (`main.tex:124–154`, Appendix A `main.tex:1531–1614`)

- **Outer-summand indexing on inner maps (`main.tex:138–151`, `main.tex:1549–1563`)**: The compiled statement writes the inner univariate maps as $\psi_q : \mathbb{R} \to \mathbb{R}$ ($q = 1, \dots, n+m$), independent of the outer summand index $i \in \{1, \dots, 2(n+m)+1\}$. Because every outer function $\phi_i$ then evaluates at the same scalar $S(\mathbf{x}) = \sum_{q=1}^n \psi_q(x_q) + \sum_{j=1}^m \psi_{n+j}(u_j(\mathbf{x}))$, the sum collapses to $\Phi(S(\mathbf{x}))$ with $\Phi = \sum_i \phi_i \in C(\mathbb{R}, \mathbb{R})$. When the features $u_j$ factor through single coordinates (e.g., $n = 2$, $m = 1$, $u_0(\mathbf{x}) = \sin(x_0)$), the literal form cannot uniformly approximate the continuous bilinear target $f(\mathbf{x}, y) = (x_0 - 1/2)(x_1 - 1/2)$ within $< 1/8$.
  - **Machine-checked counterexamples**: `Papers.arxiv_2602_16530.erratum_thm1_literal_false` ($n = 2$, $m = 1$, `sinFirstFeature`, verified nonconstant in `sinFirstFeature_nonconst`) and `Papers.arxiv_2602_16530.erratum_thm1_literal_single_coord_false` (all $n \ge 2$ and arbitrary single-coordinate continuous features).
- **Range rescaling in Appendix A (`main.tex:1584–1587`)**: Appendix A states that $F(v) := f(\mathbf{x}, u_1(\mathbf{x}), \dots, u_m(\mathbf{x}))$ is a continuous function on $[0, 1]^{n+m}$, even though continuous features $u_j : [0, 1]^n \to \mathbb{R}$ need not take values inside $[0, 1]$.
  - **Machine-checked witness**: `Papers.arxiv_2602_16530.erratum_thm1_range_escapes_unitCube`.
- **Repaired formalization**: `Papers.arxiv_2602_16530.feature_enriched_kolmogorov_superposition_common_outer`, `feature_enriched_kolmogorov_superposition`, and `feature_enriched_kolmogorov_superposition_fun` in [`Superposition.lean`](Papers/arxiv_2602_16530/Superposition.lean) allow outer-indexed continuous inner functions $\psi_{i,r} \in C(\mathbb{R}, \mathbb{R})$ (`HasFekanKolmogorovRep`) and restrict $f$ to the compact product box $[0, 1]^n \times \prod_{j=1}^m [\min u_j, \max u_j]$ via `KolmogorovSuperposition.exists_kolmogorov_superposition_piIcc_common_outer`.

### 2. Lemma 1 (`main.tex:1790–1810`, Appendix B.1 & B.3) and Theorem 2 Item 1 (`main.tex:208–232`, `main.tex:1902–1926`)

- **Compiled statement**: For *any* collection of continuous nonconstant features $u_1, \dots, u_m$, $\mathcal{R}_n \subsetneq \mathcal{R}_{n,m}$, justified by claiming that $\mathbf{x} \mapsto (\mathbf{x}, u_1(\mathbf{x}), \dots, u_m(\mathbf{x}))$ "separates more points in the domain than $\mathbf{x} \mapsto \mathbf{x}$" (`main.tex:1802–1807`).
- **Obstructions to the literal claim**:
  1. **Dimension $n = 1$**: Every continuous function on $[0, 1]^1$ already lies in width-$1$ $\mathcal{R}_1$ (via $\psi_1 = \mathrm{id}$ and $\phi_1 = F$ clamped to $[0, 1]$), so $\mathcal{R}_1 = \mathcal{R}_{1,m} = C([0, 1], \mathbb{R})$ for every continuous feature tuple $u$.
  2. **Coordinate and single-coordinate features ($n \ge 1$)**: If each $u_j(\mathbf{x}) = g_j(x_{q_j})$ factors through a single coordinate (e.g. the nonconstant coordinate feature $u_j(\mathbf{x}) = x_0$), then $\psi_{n+j} \circ u_j$ absorbs into the inner coordinate transform $\psi_{q_j}$, giving $\mathcal{R}_{n,m} = \mathcal{R}_n$ for both literal and outer-indexed classes at every width $K$.
  3. **Zero features ($m = 0$)**: When $m = 0$, every FEKAN class, family, and complexity coincides identically with its classical KAN counterpart.
  4. **Full outer-indexed width ($K \ge 2n + 1$)**: For outer-indexed classes, Kolmogorov's superposition theorem gives `kanClass n K = Set.univ = fekanClass u K` for every $K \ge 2n + 1$ and every $u$.
  5. **Point separation (`main.tex:1802–1807`)**: Because $\mathbf{x} \mapsto \mathbf{x}$ is already injective on $[0, 1]^n$, $\mathbf{x} \mapsto (\mathbf{x}, u_1(\mathbf{x}), \dots, u_m(\mathbf{x}))$ separates the exact same pairs of points.
- **Machine-checked counterexamples**: `Papers.arxiv_2602_16530.erratum_lem1_dim_one_false`, `erratum_lem1_dim_one_sin_witness`, `erratum_lem1_coord_feature_false`, `erratum_lem1_all_nonconst_coord_collapse`, `erratum_lem1_single_coord_collapse`, `literal_lemma1_coord_counterexample`, `erratum_zero_features_collapse`, `erratum_lem1_full_width_false`, and `erratum_lem1_featureEnrichCube_injective`.
- **Repaired formalization**: `Papers.arxiv_2602_16530.lemma1_enlargement_of_not_mem_kanClass` (general $K \ge 1$), `lemma1_enlargement_of_not_mem_kanClass_one`, and `lemma1_enlargement_explicit` in [`CapacityGains.lean`](Papers/arxiv_2602_16530/CapacityGains.lean) establish strict inclusions `kanClass n K ⊂ fekanClass u K` (for $K \ge 1$ whenever $\exists j,\, u_j \notin \text{kanClass } n\, K$) and `literalKanFamily n ⊂ literalFekanFamily u` (explicitly realized for every $n \ge 2$, $m \ge 1$ with all $u_j$ nonconstant by $u_j(\mathbf{x}) = (x_0 - 1/2)(x_1 - 1/2)$).

### 3. Lemma 2 Proof Construction (`main.tex:1825–1896`, Appendix B.4)

- **Oscillatory witness lies in width-$1$ $\mathcal{R}_n$**: Appendix B.4 sets $u_1(\mathbf{x}) = \sin(N(x_1 + \cdots + x_n))$ and $F(\mathbf{x}) = g(u_1(\mathbf{x}))$ (`main.tex:1833–1838`) and concludes $\mathrm{Comp}_n(F, \varepsilon) \ge C > 1$ (`main.tex:1886`). Because each univariate inner map $\psi_q$ in $\mathcal{R}_n$ may depend on $N$, setting $\psi_q(t) = N t$ and $\phi_1 = g \circ \sin$ represents $F$ *exactly* with a single outer unit ($K = 1$), giving $\mathrm{Comp}_n(F, \varepsilon) \le 1$ for all $\varepsilon \ge 0$ and $\mathrm{Comp}_n(F, \varepsilon) = 1 = \mathrm{Comp}_{n,m}(F, \varepsilon)$ whenever $\|F\|_\infty > \varepsilon$.
- **Machine-checked counterexamples**: `Papers.arxiv_2602_16530.erratum_lem2_comp_sin_sum_in_literalKanClass_one`, `erratum_lem2_sin_sum_in_kanClass_one`, `erratum_lem2_sin_sum_complexity_eq_one`, and `erratum_lem2_sin_sum_explicit_witness` ($n = 2$, $m = 1$, $N = \pi/2$, $\varepsilon = 1/2$).

### 4. Dimension $n = 1$ Boundary for Lemma 2 and Theorem 2 (`main.tex:208–232`, `main.tex:1814–1926`, Appendix B.4–B.5)

- **Obstruction at $n = 1$**: At dimension $n = 1$, every continuous $F \in C([0, 1]^1, \mathbb{R})$ satisfies `fekanApproxComplexity u F ε = kanApproxComplexity 1 F ε` and `literalFekanApproxComplexity u F ε = literalKanApproxComplexity 1 F ε` for all $u$ and $\varepsilon$, so strict capacity gains require $n \ge 2$ and $m \ge 1$.
- **Machine-checked counterexamples**: `Papers.arxiv_2602_16530.erratum_lem2_dim_one_false`, `erratum_thm2_dim_one_false`, and `erratum_zero_features_collapse`.
- **Repaired formalization**: `Papers.arxiv_2602_16530.lemma2_complexity_reduction_exact_values`, `lemma2_complexity_reduction`, `theorem2_complementary_capacity_gains`, and `exists_theorem2_capacity_gains_witness` in [`CapacityGains.lean`](Papers/arxiv_2602_16530/CapacityGains.lean) establish the strict separation for all $n \ge 2$, $m \ge 1$, $F(\mathbf{x}) = u_0(\mathbf{x}) = (x_0 - 1/2)(x_1 - 1/2)$, and $0 < \varepsilon < 1/8$:
  $$\text{fekanApproxComplexity } u\, F\, \varepsilon = 1 < 2 = \text{kanApproxComplexity } n\, F\, \varepsilon,$$
  and in the literal outer-index-free classes, `literalFekanApproxComplexity u F ε = 1 < ⊤ = literalKanApproxComplexity n F ε`.
