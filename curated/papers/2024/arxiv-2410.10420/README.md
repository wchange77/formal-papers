# SLERP-TVDRK (STVDRK) Methods for Ordinary Differential Equations on Spheres

Lean 4 formalization of *SLERP-TVDRK (STVDRK) Methods for Ordinary Differential Equations on
Spheres* by Shingyu Leung, Wai Ming Chau, and Young Kyu Lee (`arXiv:2410.10420`,
*Journal of Scientific Computing*, 2024).

## Source & Attribution

- **Title**: *SLERP-TVDRK (STVDRK) Methods for Ordinary Differential Equations on Spheres*
- **Author(s)**: Shingyu Leung, Wai Ming Chau, Young Kyu Lee
- **Copyright**: Copyright © 2024 Shingyu Leung, Wai Ming Chau, Young Kyu Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.10420 (`arXiv:2410.10420`); DOI: https://doi.org/10.1007/s10915-024-02702-2; *Journal of Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, scheme, proposition, theorem, stability condition,
  example model, and appendix proof in `leuchalee24_NoFormat.tex`
  is formalized under `namespace Papers.arxiv_2410_10420` and exported by
  `Papers/arxiv_2410_10420.lean`.
- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
  zero `sorry`s and zero external `megatheorem` axioms.
- Numerical convergence plots and software solver benchmarks (`MATLAB` `ode15s`, `Octave` `DASSL`,
  `Radau-IIA`, `DOP54`, and fast-sweeping viscosity contour figures in Section 4) are empirical
  computations rather than proved mathematical theorems; the underlying mathematical models, error
  measures, exact test solutions, and sphere-invariance properties are formalized in full.
- Seven minor, locally repairable source discrepancies were identified in the compiled LaTeX source; each
  is proved via an explicit standard-Lean-axioms counterexample/disproof alongside its sharp repair
  and all downstream results. See [Formalization Notes](#formalization-notes) for full details.

## Module Map

| Module | Paper Sections | Key Contents |
|---|---|---|
| `Papers/arxiv_2410_10420.lean` | Umbrella | Re-exports all eight modules below |
| `Papers/arxiv_2410_10420/SphereExpAndSlerp.lean` | §§1, 2.1, 3.1, 3.5 (Fig. 1(a)) | Radial projection `sphereProj`, velocity extensions `velExt`/`radialHomogExt`, sphere-invariant Lipschitz flows, `sphereExp` and geodesic uniqueness, quaternion `exp`/`log`/`pow`/Shoemake SLERP, `sphereSlerp`, and `‖s‖ < π` consistency vs `π < ‖s‖ < 2π` mis-interpolation |
| `Papers/arxiv_2410_10420/ProjectedAndSlerpRK.lean` | §§2.2 (Table 1), 3.1–3.3 | Projected RK methods (`PFE`, `PRK2`–`PRK4`, `PTVDRK2`/`2'`, `PTVDRK3`/`3'`), `PTVDRK2 = PRK2` and `PTVDRK2' ≠ PTVDRK2`, `SFE`/`STVDRK2`/`STVDRK3`, great-circle angle progression, `progressiveSlerp`, `STVDRK4`/`SSSPRK(5,4)`/`SSSPRK(10,4)`, non-associativity (`q₃ ≠ q₃'`), and Fréchet mean existence |
| `Papers/arxiv_2410_10420/AccuracyAndOrder.lean` | §3.4, Appendix A (Fig. 10(a)) | Norm accuracy (`‖p^FE‖`, `‖p^SFE‖ = 1`, `‖p^STVDRK‖ = 1`), Proposition 1 (`‖p^FE - p^SFE‖ = O(h²)`), Theorem 1 (`‖p^SFE - p*‖ = O(h²)`), general-dimension `‖p^RK2‖ = 1 + O(h⁴)` via `‖p^{n+1}‖² = 1 + (h²/4)‖a - b‖²`, planar Appendix A expansion, and sign erratum disproof |
| `Papers/arxiv_2410_10420/InternalProjectionOrder.lean` | §3.2, Appendix B (Fig. 10(b)) | Exact great-circle angle updates for `PFE`/`PTVDRK2'`/`PTVDRK3'`, paper's linear-angle algebraic model, Appendix B cubic-term errata disproofs, rigorous proof that `PTVDRK3'` is strictly second-order accurate (`O(h³)` local, not `O(h⁴)`), and local-order comparison with `SFE`/`STVDRK2`/`STVDRK3` |
| `Papers/arxiv_2410_10420/LinearAndAStability.lean` | §§3.5, 4.2 | Skew-symmetric linear model ODE (normal form, no attractive equilibrium), nonlinear projected ODE `g(q) = (I - q qᵀ) M q`, exact Jacobian + non-symmetric erratum disproof, A-stability intervals `[-2, 0]` and `[μ*, 0]` (`-2.513 < μ* < -2.512`), benchmark matrix `diag(1/2, -1/2, -1/2)` + multiplicity erratum, and Section 4.2 step-size thresholds (`1.99/2.01`, `2.51/2.52`) |
| `Papers/arxiv_2410_10420/GeometricStabilityAndLieGroups.lean` | §§3.5 (Fig. 1(b)), 3.6 | Co-hemisphericity of non-coplanar triples, geometric SLERP step-size conditions (`h‖f‖ < π` for `SFE`, `h‖f‖ < π/2` for `STVDRK2`/`STVDRK3`), Fig. 1(b) mis-interpolation witness, Crouch–Grossman exponential count `s(s+1)/2`, hat matrix, and Rodrigues rotation equivalence with `SFE` |
| `Papers/arxiv_2410_10420/VorticesAndEikonal.lean` | §§4.1, 4.3 | Four-point vortices flow, `E₂`/`E_norm` error measures, exact sphere invariance for all SLERP integrators, surface eikonal Hamiltonian ray tracing, off-sphere errata disproofs for `f₁`/`f₂`, exact `v ≡ 1` ray solution, coupled `STVDRK2`–`TVDRK2`, and inhomogeneous velocities `exp(-z²)` and `1 + Y₃¹(θ, φ) > 0` |
| `Papers/arxiv_2410_10420/PHarmonicFlow.lean` | §4.4 | `p`-harmonic flows on `S²`, vector triple-product identity, double-cross-product sign erratum disproof, discrete `p`-energy dissipation (repaired) vs ascent (paper's sign), and discontinuous projected initial curve |

## Selected Paper-to-Lean Correspondence

- **Proposition 1** (Section 3.4, `‖p^FE - p^SFE‖ = O(h²)`): `Papers.arxiv_2410_10420.feStep_sub_sfeStep_isBigO`
- **Theorem 1** (Section 3.4, `‖p^SFE - p*‖ = O(h²)`): `Papers.arxiv_2410_10420.sfeStep_sub_exact_isBigO`, `Papers.arxiv_2410_10420.sfeStep_sub_exact_isBigO_of_contDiffAt`
- **Appendix A** (`‖p^RK2‖ = 1 + O(h⁴)`): `Papers.arxiv_2410_10420.norm_tvdrk2Step_sub_one_isBigO`, `Papers.arxiv_2410_10420.norm_appendixApNext_taylor_isBigO`, `Papers.arxiv_2410_10420.appendixA_norm_h4_coeff_sign_erratum`
- **Appendix B** (`PTVDRK3'` is second-order): `Papers.arxiv_2410_10420.ptvdrk3PrimeStep_greatCircle_local_error_isBigO`, `Papers.arxiv_2410_10420.ptvdrk3PrimeStep_greatCircle_not_third_order`
- **Section 3.5 A-stability & geometric stability**: `Papers.arxiv_2410_10420.abs_stabPoly1_le_one_iff`, `Papers.arxiv_2410_10420.abs_stabPoly2_le_one_iff`, `Papers.arxiv_2410_10420.abs_stabPoly3_le_one_iff`, `Papers.arxiv_2410_10420.muStar_bounds`, `Papers.arxiv_2410_10420.stvdrk2Step_geometric_stability`, `Papers.arxiv_2410_10420.stvdrk3Step_geometric_stability`

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2410_10420
lake exe axioms --module Papers.arxiv_2410_10420
```

## Formalization Notes

All references below are to the compiled LaTeX source
`leuchalee24_NoFormat.tex` of
Shingyu Leung, Wai Ming Chau, and Young Kyu Lee,
*SLERP-TVDRK (STVDRK) Methods for Ordinary Differential Equations on Spheres*
(`arXiv:2410.10420`, *Journal of Scientific Computing*, 2024,
DOI `10.1007/s10915-024-02702-2`).

Every item below is a minor, locally repairable mathematical discrepancy: the formalization proves
an explicit standard-Lean-axioms counterexample/disproof on the paper's genuine carrier, proves
the sharp corrected statement, and completes all downstream claims.

---

### 1. Section 3.4 (`leuchalee24_NoFormat.tex:544`): Omitted `‖s₀‖²` factor in `‖p^FE‖`

- **Compiled statement**: For `p^FE = p^n + h s₀` with `p^n ⊥ s₀` and `‖p^n‖ = 1`, the paper writes
  `‖p^FE‖ = √(1 + h²)` and deduces `‖p^FE‖ = 1 + O(h²)`.
- **Discrepancy**: By the Pythagorean theorem, `‖p^FE‖ = √(1 + h² ‖s₀‖²)`; the displayed formula
  omits the factor `‖s₀‖²` and holds verbatim only when `‖s₀‖ = 1`. The asymptotic claim
  `‖p^FE‖ = 1 + O(h²)` remains true for every tangent vector `s₀`.
- **Formalized disproof and repair**:
  - Disproof and exact characterization:
    `Papers.arxiv_2410_10420.norm_feStep_paper_formula_false` (smooth tangential rotation field
    `f (x, y, z) = (-2y, 2x, 0)` on `S²` at `p = (1, 0, 0)` with `‖f p t‖ = 2 ≠ 1`) and
    `Papers.arxiv_2410_10420.norm_feStep_eq_sqrt_one_add_sq_iff`.
  - Sharp norm formula, unit-speed specialization, and `O(h²)` bound:
    `Papers.arxiv_2410_10420.norm_feStep_eq_sqrt`,
    `Papers.arxiv_2410_10420.norm_feStep_eq_sqrt_of_unit_vel`, and
    `Papers.arxiv_2410_10420.norm_feStep_sub_one_isBigO` in
    `Papers/arxiv_2410_10420/AccuracyAndOrder.lean`.

---

### 2. Section 3.5 (`leuchalee24_NoFormat.tex:609`): Jacobian of the projected linear field `g(q)`

- **Compiled statement**: For the nonlinear projected model ODE
  `g(q) = M q - (qᵀ M q) q` (Equation (4)), the paper states that the Jacobian is
  `Dg(q) = M - (qᵀ M q) I - 2 q qᵀ M`.
- **Discrepancy**: Differentiating `q ↦ (qᵀ M q) q` by the product rule yields
  `Dg(q) h = M h - (qᵀ M q) h - (hᵀ M q + qᵀ M h) q`, whose matrix representation is
  `M - (qᵀ M q) I - q qᵀ (M + Mᵀ)`. The paper's formula `M - (qᵀ M q) I - 2 q qᵀ M` holds when
  `M` is symmetric (including the diagonal matrices analyzed immediately afterward), but fails for
  general non-symmetric `3 × 3` matrices `M`.
- **Formalized disproof and repair**:
  - Disproof: `Papers.arxiv_2410_10420.jacobian_projLinearField_paper_formula_false`
    (counterexample `M = !![0, 1, 0; 0, 0, 0; 0, 0, 0]` at `q = e₁`).
  - Exact Fréchet derivative and symmetric repair:
    `Papers.arxiv_2410_10420.hasFDerivAt_projLinearField`,
    `Papers.arxiv_2410_10420.projLinearFieldPaperJacobianMat_eq_of_isSymm`, and
    `Papers.arxiv_2410_10420.projLinearFieldJacobianMat_diagonal_apply` in
    `Papers/arxiv_2410_10420/LinearAndAStability.lean`.

---

### 3. Section 4.2 (`leuchalee24_NoFormat.tex:782`): Eigenvalue multiplicities of `M = diag(1/2, -1/2, -1/2)`

- **Compiled statement**: For `M = diag(1/2, -1/2, -1/2)`, the paper writes:
  *"the matrix M is characterized by three eigenvalues. Among these, 1/2 and -1/2 each have a
  multiplicity of 2."*
- **Discrepancy**: A `3 × 3` matrix cannot have two distinct eigenvalues each of multiplicity `2`
  (their multiplicities would sum to at least `4 > 3`). For `M = diag(1/2, -1/2, -1/2)`, the
  eigenvalue `1/2` has multiplicity `1` (eigenspace spanned by `e₁`) and `-1/2` has multiplicity
  `2` (eigenspace `span {e₂, e₃}`). The subsequent stability analysis at `±e₁` (where both tangent
  eigenvalues of `Dg(±e₁)` equal `-1/2 - 1/2 = -1`) is unaffected.
- **Formalized disproof and repair**:
  `Papers.arxiv_2410_10420.benchmark_eigenvalue_multiplicity_erratum` and
  `Papers.arxiv_2410_10420.benchMatrix_equilibria_and_tangent_eigenvalues` in
  `Papers/arxiv_2410_10420/LinearAndAStability.lean`.

---

### 4. Section 4.3 (`leuchalee24_NoFormat.tex:907–908`): Off-sphere ray-tracing vector fields `f₁, f₂`

- **Compiled statement**: Starting from the Hamiltonian
  `H(x, k, u) = (1/2) (v(x)² (‖k‖² - (k · n)²) - 1)` with `n = x / ‖x‖`, the paper writes
  - `f₁(x, k) := ∇_k H = v(x)² (k - (x · k) x / ‖x‖)`, and
  - `f₂(x, k) := -∇_x H = (v(x)² (x · k) / ‖x‖) (k - ((x · k) / ‖x‖) x) - (1 / v(x)) ∇v(x)`.
- **Discrepancy**: Because `(k · n)² = (x · k)² / ‖x‖²`, the exact partial gradients for `x ≠ 0` are
  - `∇_k H = v(x)² (k - ((x · k) / ‖x‖²) x)`, and
  - `-∇_x H = (v(x)² (x · k) / ‖x‖²) (k - ((x · k) / ‖x‖²) x) - v(x) (‖k‖² - (x · k)² / ‖x‖²) ∇v(x)`.
  The paper's formulas omit one power of `‖x‖` in the denominators (hence disagree with `∇_k H` and
  `-∇_x H` whenever `‖x‖ ≠ 1`) and substitute the zero-energy relation `v(x)² (‖k‖² - (k · n)²) = 1`
  into the `∇v` term (hence agree with `-∇_x H` only on `S² ∩ {H = 0}`). On the unit sphere
  `‖x‖ = 1` and zero-energy shell `H = 0` — which the exact Hamiltonian flow leaves invariant —
  both sets of formulas coincide.
- **Formalized disproofs and repairs**:
  - Disproofs: `Papers.arxiv_2410_10420.eikonal_f1_paper_ne_exact_off_sphere` and
    `Papers.arxiv_2410_10420.eikonal_f2_paper_ne_exact_off_sphere`.
  - Exact Hamiltonian gradients, on-shell agreement, and invariance:
    `Papers.arxiv_2410_10420.hasFDerivAt_eikonalHamiltonian_snd`,
    `Papers.arxiv_2410_10420.hasFDerivAt_eikonalHamiltonian_fst`,
    `Papers.arxiv_2410_10420.eikonalF1Exact_eq_paper_of_norm_eq_one`,
    `Papers.arxiv_2410_10420.eikonalF2Exact_eq_paper_of_norm_eq_one_and_zero_energy`, and
    `Papers.arxiv_2410_10420.eikonal_hamiltonian_and_sphere_invariant` in
    `Papers/arxiv_2410_10420/VorticesAndEikonal.lean`.

---

### 5. Section 4.4 (`leuchalee24_NoFormat.tex:988`): Sign error in the double-cross-product `p`-harmonic flow

- **Compiled statement**: The paper rewrites the `p`-harmonic gradient-descent flow
  `m_t = Δ_p m + ‖∇m‖^p m` on `S²` as `m_t = m × (m × Δ_p m)`.
- **Discrepancy**: For any unit vector `m ∈ S²` and vector `w ∈ ℝ³`, the vector triple product
  identity gives `m × (m × w) = (m · w) m - w`, so `-m × (m × Δ_p m) = Δ_p m - (m · Δ_p m) m = Δ_p m + ‖∇m‖^p m`.
  Consequently `m × (m × Δ_p m) = -(Δ_p m + ‖∇m‖^p m)` has the opposite sign and yields gradient
  *ascent* (`dE_p/dt ≥ 0`) rather than gradient descent (`dE_p/dt ≤ 0`).
- **Formalized disproof and repair**:
  - Disproof: `Papers.arxiv_2410_10420.pHarmonicFlow_doubleCross_sign_erratum` (on a non-geodesic
    latitude circle on `S²`) and `Papers.arxiv_2410_10420.hasDerivAt_discretePEnergy_paper`
    (discrete `p`-energy non-decreasing under `+m × (m × Δ_p m)`).
  - Repair: `Papers.arxiv_2410_10420.pHarmonicRhs_eq_neg_cross_cross` and
    `Papers.arxiv_2410_10420.hasDerivAt_discretePEnergy_repaired` (discrete `p`-energy
    dissipation under `-m × (m × Δ_p m)`) in `Papers/arxiv_2410_10420/PHarmonicFlow.lean`.

---

### 6. Appendix A (`leuchalee24_NoFormat.tex:1031`): Sign error in the `h⁴` coefficient of `‖p^{n+1}‖`

- **Compiled statement**: For the planar TVDRK2 update `p^{n+1} = (1/2)(p^n + p^(2))`, the paper
  states the Taylor expansion
  `‖p^{n+1}‖ = 1 + (1/8)(a - b)² h² - (1/128)((a - b)⁴ + 16 a³ b) h⁴ + O(h⁶)`.
- **Discrepancy**: Computing `‖p^{n+1}‖² = 1 + (h²/4)(a - b / √(1 + a² h²))² + a² b² h⁴ / (4(1 + a² h²))`
  and expanding `√(1 + u)` yields
  `‖p^{n+1}‖ = 1 + (1/8)(a - b)² h² + (1/128)(16 a³ b - (a - b)⁴) h⁴ + O(h⁶)`.
  The sign of the `16 a³ b` term inside the parentheses is reversed. In particular, when `a = b = 1`,
  `‖p^{n+1}‖ = 1 + (1/8) h⁴ + O(h⁶) > 1` for every `h ≠ 0`, whereas the paper's formula gives
  `1 - (1/8) h⁴ + O(h⁶)`. The main Appendix A theorem `‖p^RK2‖ = 1 + O(h⁴)` for Lipschitz `f`
  remains true (and holds in any real inner product space via the exact identity
  `‖p^{n+1}‖² = 1 + (h²/4) ‖a - b‖²`).
- **Formalized disproof and repair**:
  - Disproof: `Papers.arxiv_2410_10420.appendixA_norm_h4_coeff_sign_erratum`.
  - Corrected expansion and general-dimension theorem:
    `Papers.arxiv_2410_10420.norm_appendixApNext_taylor_isBigO`,
    `Papers.arxiv_2410_10420.norm_tvdrk2Step_sq`, and
    `Papers.arxiv_2410_10420.norm_tvdrk2Step_sub_one_isBigO` in
    `Papers/arxiv_2410_10420/AccuracyAndOrder.lean`.

---

### 7. Appendix B (`leuchalee24_NoFormat.tex:1038`): Cubic Taylor terms in the `PTVDRK3'` angle analysis

- **Compiled statement**: Analyzing `θ' = θ` on a great circle, the paper writes:
  1. `θ^{n+1} = θ^n + arctan(h θ^n) = (1 + h - (1/3) h³ + (1/5) h⁵ + ⋯) θ^n`, and
  2. for `PTVDRK3'`, `θ^{n+1} = (1 + h + (1/2) h² - (1/6) h³ - ⋯) θ^n`.
- **Discrepancy**:
  1. Expanding `arctan(h θ^n)` gives `θ^n + h θ^n - (1/3) h³ (θ^n)³ + ⋯`; the factor `(θ^n)²` in
     the cubic term is omitted (the displayed formula agrees only when `θ^n ∈ {-1, 0, 1}`).
  2. In Table 1 (`leuchalee24_NoFormat.tex:257–266`), the internal-projection stages `q₃ = P((3 p^n + q₂)/4)`
     and `p^{n+1} = P((p^n + 2 q₄)/3)` are projected convex combinations with unequal weights
     `w = 1/4` and `w = 2/3`. Unlike an equal-weight midpoint (`w = 1/2`), a projected unequal-weight
     combination of unit vectors at angles `θ₁, θ₂` differs from `(1 - w) θ₁ + w θ₂` by an
     `O((θ₂ - θ₁)³)` angular term. Including both the exact `arctan` expansion and the exact
     projected-combination angles, the actual Table 1 `PTVDRK3'` scheme yields
     `θ^{n+1} = θ₀ + h θ₀ + (1/2) h² θ₀ + ((1/6) θ₀ - (3/8) θ₀³) h³ + O(h⁴)`
     (so at `θ₀ = 1` the `h³` coefficient is `-5/24`, not `-1/6`).
  The main conclusion of Appendix B — that `PTVDRK3'` suffers order reduction and is strictly
  second-order accurate rather than third-order accurate — remains completely true.
- **Formalized disproofs and repairs**:
  - Disproofs: `Papers.arxiv_2410_10420.appendixB_pfe_missing_theta_cubed_erratum` and
    `Papers.arxiv_2410_10420.appendixB_ptvdrk3Prime_h3_coeff_erratum`.
  - Corrected expansion and rigorous order-reduction theorem on the actual `ptvdrk3PrimeStep`:
    `Papers.arxiv_2410_10420.ptvdrk3PrimeAngle_taylor_isBigO`,
    `Papers.arxiv_2410_10420.ptvdrk3PrimeStep_greatCircle_local_error_isBigO`, and
    `Papers.arxiv_2410_10420.ptvdrk3PrimeStep_greatCircle_not_third_order` in
    `Papers/arxiv_2410_10420/InternalProjectionOrder.lean`.
