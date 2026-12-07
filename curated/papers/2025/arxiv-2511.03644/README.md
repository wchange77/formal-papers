# Geometrically Robust Least Squares Through Manifold Optimization (`arXiv:2511.03644v1`)

Lean 4 formalization of *Geometrically robust least squares through manifold optimization* by Jeremy Coulson, Alberto Padoan, and Cyrus Mostajeran (`arXiv:2511.03644v1`). All definitions, propositions, theorems, and examples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms.

## Formalization Notes

All statements below refer to `arXiv:2511.03644v1` (*Geometrically robust least squares through manifold optimization*, Jeremy Coulson, Alberto Padoan, and Cyrus Mostajeran, `root.tex`).

### 1. Interior / Unconstrained Requirement for First-Order Minimax Stationarity (`root.tex`, Section 2, line 118)

- **Source statement (`arXiv:2511.03644v1`, Section 2, Definition 2.1 & line 118)**:
  Definition 2.1 (lines 114–116) defines a local minimax point `(x_*, y_*)` of a constrained minimax problem `f : X × Y → ℝ`, where `X ⊆ M` and `Y ⊆ N` are subsets of smooth finite-dimensional Riemannian manifolds `M` and `N` (in particular, `Y = B^d_ρ(ŷ)` is a closed metric ball in Eq. 4). Immediately following Definition 2.1, line 118 states:
  > *"A necessary condition for `(x_*, y_*)` to be a local minimax point is that the Riemannian (partial) gradients denoted by `grad_x f(x_*, y_*)` and `grad_y f(x_*, y_*)` are zero [Han et al., 2023, Proposition 3]."*

- **Note**:
  Proposition 3 of Han, Mishra, Jawanpuria, and Gao (*Transactions on Machine Learning Research*, 2023) applies to *unconstrained* minimax problems on `M × N` (equivalently, points in the topological interior `interior X ×ˢ interior Y`). When `X` or `Y` is a proper constrained subset with boundary (such as the closed uncertainty ball `Y = B^d_ρ(ŷ)`), a local minimax point `(x_*, y_*)` lying on the boundary of `Y` maximizes `y ↦ f(x_*, y)` only over feasible directions pointing into `Y` and need not have vanishing Riemannian gradient `grad_y f(x_*, y_*)`. (Note that once the authors pass to the unconstrained smooth penalty relaxation on `M × N` in Eqs. 7–8, every local minimax point is interior to `M × N`, so vanishing of both partial gradients holds unconditionally there.)

- **Formalized resolution & counterexample**:
  - **Amended constrained theorem**: `Papers.arxiv_2511_03644.eq_zero_mgradient_of_isLocalMinimaxPoint_mem_interior` (and partial components `eq_zero_mgradient_left_of_isLocalMinimaxPoint`, `eq_zero_mgradient_right_of_isLocalMinimaxPoint`) in `Papers/arxiv_2511_03644/RiemannianMinimax.lean` proves `grad_x f(x_*, y_*) = 0` and `grad_y f(x_*, y_*) = 0` for any `C¹` function `f` at a local minimax point `(x_*, y_*)` satisfying `x_* ∈ interior X` and `y_* ∈ interior Y`.
  - **Unconstrained corollary**: `Papers.arxiv_2511_03644.eq_zero_mgradient_of_isLocalMinimaxPointUnconstrained` proves unconditional vanishing of both partial Riemannian gradients on `M × N` (`X = univ`, `Y = univ`), which applies directly to the smooth unconstrained relaxation in Eqs. 7–8.
  - **Formalized counterexample on constrained subsets**: `Papers.arxiv_2511_03644.exists_isLocalMinimaxPoint_constrained_mgradient_ne_zero` in `Papers/arxiv_2511_03644/RobustLeastSquares.lean` constructs the real-analytic function `f(x, y) = x² + y` on the smooth finite-dimensional Riemannian manifolds `M = ℝ` and `N = ℝ` with `X = ℝ` and compact ball `Y = [0, 1] = B_{1/2}(1/2)`, proving that `(0, 1) ∈ X × Y` satisfies `IsLocalMinimaxPoint` while `grad_y f(0, 1) = 1 ≠ 0`.

## Source & Attribution

- **Title**: *Geometrically robust least squares through manifold optimization*
- **Author(s)**: Jeremy Coulson, Alberto Padoan, Cyrus Mostajeran
- **Copyright**: Copyright © 2025 Jeremy Coulson, Alberto Padoan, Cyrus Mostajeran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03644 (`arXiv:2511.03644v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every mathematical formulation, structural claim, optimization transformation, Riemannian representation, and benchmark example in `arXiv:2511.03644v1` is formalized under standard Lean axioms on canonical shared geometric carriers (`EuclideanSpace ℝ (Fin n)`, `Matrix (Fin n) (Fin k) ℝ`, `TauCeti.finiteGrassmannian ℝ k n` equipped with its Boumal Section 9.16 projector Riemannian metric `TauCeti.finiteGrassmannian.grassmannianMetric k n`, and `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k` equipped with its canonical Frobenius submanifold metric `Stiefel.stiefelMetric`):

1. **Riemannian Minimax Optimization, Penalty Smoothing & TSRGDA (`Papers/arxiv_2511_03644/RiemannianMinimax.lean`)**:
   - Constrained and unconstrained local minimax optimality (`IsLocalMinimaxPoint`, `IsLocalMinimaxPointUnconstrained`) matching Definition 2.1.
   - Componentwise splitting of product Riemannian gradients (`tangentSpaceProdEquiv_mgradient`) and first-order necessary conditions (`eq_zero_mgradient_of_isLocalMinimaxPoint_mem_interior` and `eq_zero_mgradient_of_isLocalMinimaxPointUnconstrained`; see `## Formalization Notes` for the boundary requirement on constrained domains).
   - Exact penalty relaxation (`exactPenaltyObjective`, Eq. 6) and log-sum-exp smoothing (`smoothPenaltyObjective`, Eq. 7), proving exact uniform approximation within `λ u log 2`, pointwise `u → 0⁺` convergence, `C^n` / `C^ω` smoothness preservation, and closed-form sigmoid partial gradients.
   - Product Levi-Civita connection, geodesic, and exponential map splitting (`christoffelMap_leviCivitaConnection_prod`, `isGeodesicCurveOn_prodMk`, `riemannianExp_prod`), together with the timescale-separated Riemannian gradient descent ascent (TSRGDA) update rule (`tsrgdaStep`, `tsrgdaIterates`, Eq. 9) and stationarity fixed-point theorem (`tsrgdaStep_eq_self_of_mgradient_eq_zero`).

2. **Classical, Matrix-Ball, and Grassmannian Robust Least Squares (`Papers/arxiv_2511_03644/RobustLeastSquares.lean`)**:
   - Classical least squares (`classicalLeastSquaresResidual`, Eq. 1), convexity, normal-equation optimality characterization, and global minimizer existence.
   - Exact worst-case closed forms (`IsGreatest`) for Frobenius matrix-ball perturbations (`isGreatest_frobeniusRobustLeastSquares`: `max_{‖A - Â‖_F ≤ ρ} ‖A x - b‖₂² = (‖Â x - b‖₂ + ρ ‖x‖₂)²`, Eq. 2) and El Ghaoui–Lebret joint `[A b]` Frobenius perturbations (`isGreatest_elGhaouiRobustLeastSquares`: `(‖Â x - b̂‖₂ + ρ √(‖x‖₂² + 1))²`, Eq. 3), together with existence of global minimizers for both regularized objectives.
   - Geometrically robust least squares on `ℝⁿ × Gr(k, n)` (`geoLeastSquaresCost`, `grassmannMetricBall`, Eqs. 4–5): primal convexity (`convexOn_geoLeastSquaresCost_left`), dual geodesic non-concavity and non-convexity along an explicit great-circle geodesic on `Gr(1, 2)` (`exists_not_concave_geoLeastSquaresCost_right`), compactness of chordal uncertainty balls, and existence of constrained local minimax solutions (`exists_isLocalMinimaxPoint_geoLeastSquaresCost_chordalBall`).
   - Stiefel representation and chordal-distance projector identity (`chordalDist_toGrassmann_eq_frobenius_norm`, `sq_chordalDist_toGrassmann_eq_half_sum_sq`: `d_κ(im Y₁, im Y₂) = (1 / √2) ‖Y₁ Y₁ᵀ - Y₂ Y₂ᵀ‖_F`, Eq. 10).
   - Real-analyticity (`C^ω`) of the smoothed Grassmannian robust least squares objective (`contMDiff_smoothGeoLeastSquares`, Eq. 8), closed-form primal gradient `grad_x = 2 P_y(x - b)`, isometric horizontal-lift representation of the dual gradient on the Stiefel manifold (`mgradient_stiefel_smoothGeoLeastSquares`, `norm_mgradient_stiefel_smoothGeoLeastSquares`), unconditional componentwise TSRGDA step formula via geodesic completeness (`tsrgdaStep_smoothGeoLeastSquares_eq_prod`), and existence of a global saddle / unconstrained local minimax fixed point (`exists_isLocalMinimaxPointUnconstrained_smoothGeoLeastSquares`).

3. **Planar Rank-One Grassmannian Benchmark (`Papers/arxiv_2511_03644/GrassmannExample.lean`)**:
   - Exact formalization of the Section 3 example (`n = 2`, `k = 1`, `ŷ = span(1, 0)ᵀ`, `b = (cos(π/16), sin(π/16))ᵀ`, `d = chordalDist`, `ρ = sin(π/8)`, `u = 0.01`, `λ = 70`, `η_x = 0.01`, `η_y = 0.1`).
   - Unit-speed analytic local Riemannian isometry `circleLineWithMetric : ℝ → Gr(1, 2)` (`isLocalRiemannianIsometry_circleLineWithMetric`), exact angular characterization of the chordal uncertainty ball `|θ| ≤ π/8` and its two dashed boundary lines `θ = ±π/8` (Figure 1), and strict inequality `sin(π/8) < π/8` between chordal and Riemannian geodesic distances at the boundary.
   - Exact Frobenius gradient-norm identity (Figure 2) and rigorous proof — both via an explicit Intermediate Value Theorem sign change on `(-π/8, 0)` (`exists_interior_chordalBall_stationary_fixedPoint`) and via global minimax analysis (`exists_globalSaddle_isLocalMinimaxPointUnconstrained_example`) — of an interior-of-ball unconstrained local minimax / global saddle point `(exampleB, y_*)` with `θ_* ∈ (-π/8, 0)` whose partial and full Riemannian gradients vanish and which is fixed by TSRGDA for all iterations.

4. **Reusable Riemannian Grassmannian & Stiefel Foundations (`PaperLib/Geometry/Riemannian/`)**:
   - `PaperLib.Geometry.Riemannian.Grassmannian`: analytic permuted-graph manifold structure on `finiteGrassmannian 𝕜 r N`, orthogonal-projector immersion, Boumal Section 9.16 Riemannian metric `TauCeti.finiteGrassmannian.grassmannianMetric r N`, and global geodesic completeness (`Grassmannian.expDomain_grassmannian_eq_univ`).
   - `PaperLib.Geometry.Riemannian.StiefelSubmersion`: canonical Frobenius metric `Stiefel.stiefelMetric E k` on `stiefel E k`, analytic quotient map `Stiefel.toGrassmann`, horizontal/vertical tangent characterization, and the Riemannian submersion theorem `St(r, N) → Gr(r, N)` (`Stiefel.isRiemannianSubmersion_toGrassmannWithMetric`) with isometric horizontal gradient lifting.
   - `PaperLib.Geometry.Riemannian.GrassmannianRankOne`: smooth Riemannian isometry `(RPⁿ, roundMetric n) ≃ (Gr(1, n + 1), grassmannianMetric 1 (n + 1))` (`Grassmannian.realProjectiveRiemannianIsometry n`), closed-form geodesic distance `arccos |⟪u, v⟫|`, diameter `π / 2`, sine law `chordalDist = sin(dist)`, and strict inequality `chordalDist < dist` for distinct lines.
