# Formalization of `arXiv:2509.17886`

Lean 4 formalization of *Improving Cramér–Rao Bound And Its Variants: An Extrinsic Geometry Perspective* by Sunder Ram Krishnan (`arXiv:2509.17886`).

## Scope

All compiled definitions, regularity hypotheses, geometric identities, first-order and higher-order variance bounds, and all four analytical examples from `CRB.tex` are formalized inside `namespace Papers.arxiv_2509_17886` and verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with no external megatheorem axioms.

- **Proposition 8 discrepancy & sharp repair**: Proposition 8 (`CRB.tex:864–875`, Section 4.3) is missing a compatibility condition needed for strict improvement at order $m \ge 2$. We formalize a genuine-carrier counterexample at $m = 3$ on the paper's own symmetric quartic location model (`Papers.arxiv_2509_17886.counterexample_prop_single_Naug_relations`), prove the exact necessary-and-sufficient and repaired sufficient criteria in `AugmentedNormal.lean`, and prove both downstream Section 5 examples unconditionally. See [Formalization Notes](#formalization-notes).
- **Figure note**: Figure 1 (`graph.png`, `CRB.tex:1285–1290`) is a visualization plot of the explicit rational leakage ratio $\frac{\langle H_3 s_0, W_2^\perp \rangle^2}{\|W_2^\perp\|^2} = \frac{96(c^2 + c + 27)^2}{(2c^2 + 4c + 173)(19c^2 + 12c + 876)}$ proved in `HermiteBound.lean` (`norm_starProjection_augNormalSubspace_hermiteTilt_two_sq`).

## Module Map

Umbrella module: [`Papers/arxiv_2509_17886.lean`](Papers/arxiv_2509_17886/) (`Papers.arxiv_2509_17886`).

| Module | Source correspondence (`CRB.tex`) | Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2509_17886/Defs.lean) | §2.1–2.2, §2.4 (Assumption 1) | Square-root embedding $s_\theta$, $L^2(\mu)$ Fréchet-jet regularity (`IsRegularStatisticalModel`), unbiased estimator regularity (`IsUnbiasedRegularEstimator`), dominated $L^2(\mu)$ differentiation, weight isometry $\mathcal{J}$ |
| [`Geometry.lean`](Papers/arxiv_2509_17886/Geometry.lean) | §2.1–2.2 (Remark 1) | Jet, score, score-image, curvature, and augmented normal subspaces; Gram matrices; induced connection coefficients $\Gamma_{mk}$; second fundamental vectors $\mathrm{II}_m$; projection bounds |
| [`BellJets.lean`](Papers/arxiv_2509_17886/BellJets.lean) | §2.3–2.4 | Exponential Bell / Faà di Bruno jet expansions ($\eta_k$, $\eta_1, \eta_2, \eta_3$, $W_k$), order-$1$/order-$2$ moment identities, unbiased estimator score/jet inner-product and variance bridges |
| [`FirstOrderBound.lean`](Papers/arxiv_2509_17886/FirstOrderBound.lean) | §3 (Theorem 2) | Orthogonal tangent-normal variance decomposition, Cramér–Rao recovery, residual lower bound and collinearity equality criterion, first-order curvature-corrected CRB |
| [`HigherOrderBounds.lean`](Papers/arxiv_2509_17886/HigherOrderBounds.lean) | §4.1–4.2 (Theorem 3, Lemma 4, Theorem 5) | Bordered Bhattacharyya matrix $B^{(m)}$, Schur-complement determinant/inverse formulas, square-root isometric transfer, higher-order curvature-corrected jet bounds |
| [`AugmentedNormal.lean`](Papers/arxiv_2509_17886/AugmentedNormal.lean) | §4.3 (Lemma 6, Proposition 7, Proposition 8) | Containment $\widetilde{\mathcal{T}}_m \subseteq \mathcal{T}_m \oplus \mathcal{N}_m^{\mathrm{aug}}$, universal comparison $\mathcal{B}_{\mathrm{score}}^{(m)} \le \mathcal{C}_{\mathrm{aug}}^{(m)}$, exact and repaired strict-improvement criteria |
| [`CurvedNormalModel.lean`](Papers/arxiv_2509_17886/CurvedNormalModel.lean) | §5, Example 2 | Curved normal family $\mathcal{N}(\theta, 1+\theta^2)$, raw scores $Y_1, Y_2$, polynomial $L^2$/moment engine, $L^2$ jet regularity and unbiasedness of $T(X) = X$ |
| [`CurvedNormalBound.lean`](Papers/arxiv_2509_17886/CurvedNormalBound.lean) | §5, Example 2 | Score moments, $2 \times 2$ jet Gram matrix, $\Gamma_{11}$, $\|\mathrm{II}_1\|^2$, $\langle Z_0 s_\theta, \mathrm{II}_1 \rangle$, curvature-corrected CRB, strict gain for $\theta \neq 0$, saturation at $\theta = 0$ |
| [`HermiteBasis.lean`](Papers/arxiv_2509_17886/HermiteBasis.lean) | §5, Example 3 | Probabilists' Hermite polynomials $H_0,\dots,H_4$, Gaussian square-root envelope $s_0$, orthogonality, five-mode Hermite–Gaussian $L^2(\mathrm{volume})$ coordinate calculus |
| [`HermiteModel.lean`](Papers/arxiv_2509_17886/HermiteModel.lean) | §5, Example 3 | Hermite–Gaussian tilted family, partition function $Z(\theta)$ and $Z(0)=1, Z'(0)=0, Z''(0)=12$, scores $Y_1(0), Y_2(0)$, order-$2$ $L^2$ jet regularity for all $c \in \mathbb{R}$ |
| [`HermiteBound.lean`](Papers/arxiv_2509_17886/HermiteBound.lean) | §5, Example 3, Figure 1 | Observable $H_3(X)$, jets $\eta_1, \eta_2$, $\mathrm{II}_1$, $W_2^\perp$, explicit leakage ratio, strict gains $\mathcal{B}_{\mathrm{score}}^{(1)} < \mathcal{C}^{(1)} < 6$ and $\mathcal{B}_{\mathrm{score}}^{(2)} < \mathcal{B}_{\mathrm{jet}}^{(2)} < \mathcal{C}_{\mathrm{aug}}^{(2)}$ for all $c \in \mathbb{R}$ |
| [`QuarticFamily.lean`](Papers/arxiv_2509_17886/QuarticFamily.lean) | §4.1 (Example 1) & §5, Example 4 | General quartic location family $f_\alpha(x;\theta)$, Gaussian-tail integrability, arbitrary-order $L^2$ jet regularity and unbiasedness of $T_\alpha(X) = X - \mu_\alpha$ |
| [`SymmetricQuartic.lean`](Papers/arxiv_2509_17886/SymmetricQuartic.lean) | §4.1 (Example 1) | Symmetric quartic model ($\alpha = 0$), scores $Y_1, Y_2, Y_3$, parity orthogonality, $\mathcal{B}^{(2)} = \mathcal{B}^{(1)} < \mathrm{Var}_\theta[T]$, saturation $\mathcal{B}^{(3)} = \mathrm{Var}_\theta[T]$, exact Gamma formulas |
| [`QuarticMoments.lean`](Papers/arxiv_2509_17886/QuarticMoments.lean) | §5, Example 4 | Stein-type moment recurrences, explicit order-$2$ jets and Bell remainder $W_2$, Gram entries, universal linear independence of order-$2$ jets and scores for all $\alpha, \theta \in \mathbb{R}$ |
| [`QuarticCounterexample.lean`](Papers/arxiv_2509_17886/QuarticCounterexample.lean) | §4.1 (Example 1) & §4.3 (Proposition 8) | Genuine-carrier counterexample `counterexample_prop_single_Naug_relations` to unamended Proposition 8 at $m = 3$ |
| [`AsymmetricQuartic.lean`](Papers/arxiv_2509_17886/AsymmetricQuartic.lean) | §5, Example 4 | Universal non-inclusion $\mathcal{N}_2^{\mathrm{aug}} \not\subseteq \widetilde{\mathcal{T}}_2$, universal comparison $\mathcal{B}_{\mathrm{score}}^{(2)} \le \mathcal{C}_{\mathrm{aug}}^{(2)}$, cubic Taylor asymptotics, punctured-neighborhood strict improvement $\mathcal{B}_{\mathrm{score}}^{(2)} < \mathcal{C}_{\mathrm{aug}}^{(2)}$ |

### Shared Foundations Used

In addition to `Mathlib` and `TauCeti` (notably `TauCeti.MeasureTheory.Function.WeightL2Isometry`, `TauCeti.Probability.Distributions.Gaussian.Moments`, `TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp`, and `TauCeti.Probability.Distributions.Gaussian.Hermite.Basis`), this formalization uses three paper-independent `PaperLib` modules:

- `PaperLib.Analysis.InnerProductSpace.GramProjection`: finite-family Gram projection coordinates, bordered Gram Schur-complement determinant and inverse formulas, nested subspace monotonicity, and one-step normal augmentation.
- `PaperLib.Combinatorics.Enumerative.ExponentialBellExt`: partial and complete exponential Bell polynomials, sub-leading Bell remainders, and partition-multiplicity identities.
- `PaperLib.Analysis.Calculus.FaaDiBrunoExt`: real-analytic exponential Faà di Bruno formula and iterated derivatives of $\sqrt{f}$.

## Source & Attribution

- **Title**: *Improving Cramér–Rao Bound And Its Variants: An Extrinsic Geometry Perspective*
- **Author(s)**: Sunder Ram Krishnan
- **Copyright**: Copyright © 2025 Sunder Ram Krishnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.17886 (`arXiv:2509.17886`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source paper: Sunder Ram Krishnan, *Improving Cramér–Rao Bound And Its Variants: An Extrinsic Geometry Perspective* (`arXiv:2509.17886`, `CRB.tex`).

### 1. Proposition 8 (`CRB.tex:864–875`, Section 4.3)

### Statement in the source preprint

In Section 4.3 (`CRB.tex:864–871`), Proposition 8 asserts that for $m \ge 2$, if
$$\operatorname{Proj}_{\mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0 \neq 0 \qquad\text{and}\qquad \mathcal{N}_m^{\mathrm{aug}} \not\subseteq \widetilde{\mathcal{T}}_m,$$
then the strict inequality $\mathcal{C}_{\mathrm{aug}}^{(m)} > \mathcal{B}_{\mathrm{score}}^{(m)}$ holds.

### Mathematical discrepancy and counterexample

Under all standing assumptions of the paper (model regularity, Assumption 1, linear independence of both the order-$m$ jet tuple $(\eta_1, \dots, \eta_m)$ and raw-score tuple $(Y_1, \dots, Y_m)$, and unbiasedness/regularity of the estimator $T$), the two stated conditions do not by themselves imply strict inequality $\mathcal{C}_{\mathrm{aug}}^{(m)} > \mathcal{B}_{\mathrm{score}}^{(m)}$. The proof at `CRB.tex:874` deduces that the relative orthogonal complement $(\mathcal{T}_m \oplus \mathcal{N}_m^{\mathrm{aug}}) \ominus \widetilde{\mathcal{T}}_m$ contains a nonzero component of $\operatorname{Proj}_{\mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0$, which can fail when $\operatorname{Proj}_{\mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0$ is non-zero yet the full projection $\operatorname{Proj}_{\mathcal{T}_m \oplus \mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0$ already lies in $\widetilde{\mathcal{T}}_m$ (because its $\mathcal{T}_m$-component cancels its component orthogonal to $\widetilde{\mathcal{T}}_m$).

The paper's own symmetric quartic location model from Section 4.1 (Example 1, $f(x;\theta) = Z(0)^{-1} e^{-(x-\theta)^4}$ with unbiased estimator $T(x) = x$) provides an explicit counterexample at order $m = 3$ for every $\theta \in \mathbb{R}$:

- All regularity, unbiasedness, and order-$3$ linear independence hypotheses hold.
- $\widetilde{Z}_0 = (x - \theta) s_\theta = \frac{1}{24} \widetilde{Y}_3 \in \widetilde{\mathcal{T}}_3 \setminus \mathcal{T}_3$, so $r = \operatorname{Proj}_{\mathcal{T}_3^\perp} \widetilde{Z}_0 \neq 0$.
- Since $W_3^\perp = -12 r \in \mathcal{N}_3^{\mathrm{aug}}$, one has $\operatorname{Proj}_{\mathcal{N}_3^{\mathrm{aug}}} \widetilde{Z}_0 = r \neq 0$.
- Because $W_2^\perp \in \mathcal{N}_3^{\mathrm{aug}}$ has polynomial degree $6$ while every element of $\widetilde{\mathcal{T}}_3$ has degree at most $3$, one has $\mathcal{N}_3^{\mathrm{aug}} \not\subseteq \widetilde{\mathcal{T}}_3$.
- Nevertheless, $\widetilde{Z}_0 \in \widetilde{\mathcal{T}}_3 \subseteq \mathcal{T}_3 \oplus \mathcal{N}_3^{\mathrm{aug}}$ implies
  $$\mathcal{C}_{\mathrm{aug}}^{(3)} = \|\widetilde{Z}_0\|^2 = \mathcal{B}_{\mathrm{score}}^{(3)} = \mathrm{Var}_\theta[T].$$

This counterexample is formalized under standard Lean axioms in `Papers/arxiv_2509_17886/QuarticCounterexample.lean` as `Papers.arxiv_2509_17886.counterexample_prop_single_Naug_relations`.

### Sharp repair and impact on downstream results

In `Papers/arxiv_2509_17886/AugmentedNormal.lean`, we formalize both the exact necessary-and-sufficient characterizations (following directly from Proposition 7) and repaired sufficient conditions:

- **Exact criteria**: `Papers.arxiv_2509_17886.scoreImageBound_lt_augCurvBound_iff` ($\operatorname{Proj}_{(\mathcal{T}_m \oplus \mathcal{N}_m^{\mathrm{aug}}) \ominus \widetilde{\mathcal{T}}_m} \widetilde{Z}_0 \neq 0$) and `Papers.arxiv_2509_17886.scoreImageBound_lt_augCurvBound_iff_not_mem` ($\operatorname{Proj}_{\mathcal{T}_m \oplus \mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0 \notin \widetilde{\mathcal{T}}_m$).
- **Repaired sufficient conditions**:
  - `Papers.arxiv_2509_17886.scoreImageBound_lt_augCurvBound_of_proj_mem` (adding $\operatorname{Proj}_{\mathcal{T}_m} \widetilde{Z}_0 \in \widetilde{\mathcal{T}}_m$ and $\operatorname{Proj}_{\mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0 \notin \widetilde{\mathcal{T}}_m$),
  - `Papers.arxiv_2509_17886.scoreImageBound_lt_augCurvBound_two_of_proj_mem` (at $m = 2$, where $\dim \mathcal{N}_2^{\mathrm{aug}} \le 1$, adding $\operatorname{Proj}_{\mathcal{T}_2} \widetilde{Z}_0 \in \widetilde{\mathcal{T}}_2$ to the original two hypotheses suffices),
  - `Papers.arxiv_2509_17886.scoreImageBound_lt_augCurvBound_of_scoreProj_mem_jetSubspace` (when $\operatorname{Proj}_{\widetilde{\mathcal{T}}_m} \widetilde{Z}_0 \in \mathcal{T}_m$, e.g. $\mathcal{B}_{\mathrm{score}}^{(m)} = 0$, $\operatorname{Proj}_{\mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0 \neq 0$ alone suffices).

Both downstream analytical examples in Section 5 (Example 3 and Example 4) remain completely valid and are proved in full in `Papers/arxiv_2509_17886/HermiteBound.lean` and `Papers/arxiv_2509_17886/AsymmetricQuartic.lean`.
