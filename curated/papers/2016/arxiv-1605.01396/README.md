# Squares that Look Round: Transforming Spherical Images (`arXiv:1605.01396v1`)

Lean 4 formalization of the mathematical definitions, constructions, and results in
Saul Schleimer and Henry Segerman, *"Squares that Look Round: Transforming Spherical Images"*
(`arXiv:1605.01396v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero megatheorems or unproved hypotheses.

## Formalization Notes

The notes below record mathematical statement discrepancies and boundary refinements encountered
while formalizing Saul Schleimer and Henry Segerman, *"Squares that Look Round: Transforming
Spherical Images"* (`arXiv:1605.01396v1`, `spherical_image_effects.tex`).

### 1. Conjugacy Normal Forms of Möbius Transformations (Section *"Möbius transformations"*, lines 247–250)

- **Compiled source statement** (`spherical_image_effects.tex`, Section *"Möbius transformations"*,
  lines 247–250):
  > *"These give $M = (e^{i\theta}, 0; 0, 1)$ (elliptic), $M = (\lambda, 0; 0, 1)$ (hyperbolic),
  > and $M = (1, w; 0, 1)$ (parabolic). Every Möbius transformation is equivalent, via
  > conjugation, to one of these."*
- **Note**: In $\mathrm{PGL}_2(\mathbb{C}) \cong \mathrm{PSL}_2(\mathbb{C})$, the quantity
  $\mathrm{tr}(A)^2 / \det(A) \in \mathbb{C}$ is invariant under matrix conjugation and nonzero
  scalar multiplication. For each of the three normal forms listed in Section *"Möbius
  transformations"*, this invariant is real:
  - For $M = (e^{i\theta}, 0; 0, 1)$ with $\theta \in \mathbb{R}$,
    $\mathrm{tr}(M)^2 / \det(M) = (e^{i\theta} + 1)^2 / e^{i\theta} = 2 + 2\cos\theta \in [0, 4]$.
  - For $M = (\lambda, 0; 0, 1)$ with $\lambda \in \mathbb{R} \setminus \{0\}$,
    $\mathrm{tr}(M)^2 / \det(M) = (\lambda + 1)^2 / \lambda = \lambda + 2 + \lambda^{-1} \in \mathbb{R}$.
  - For $M = (1, w; 0, 1)$ with $w \in \mathbb{C}$,
    $\mathrm{tr}(M)^2 / \det(M) = 4 \in \mathbb{R}$.

  By contrast, a strictly *loxodromic* (spiral-scaling) Möbius transformation combining non-unit
  radial scaling with a non-half-turn rotation, such as $M(z) = 2iz$, has matrix representative
  $\mathrm{diag}(2i, 1)$ with
  \[
    \frac{\mathrm{tr}(M)^2}{\det(M)} = \frac{(2i + 1)^2}{2i} = 2 + \frac{3}{2}i \notin \mathbb{R},
  \]
  and therefore is not conjugate in $\mathrm{PGL}_2(\mathbb{C})$ or $\mathrm{PSL}_2(\mathbb{C})$
  to any elliptic, real-hyperbolic, or parabolic normal form.
- **Formalized counterexample and adjusted formulation** (`Papers.arxiv_1605_01396.Mobius`):
  - `Papers.arxiv_1605_01396.loxodromic_two_i_not_gl_scalar_conj` and
    `Papers.arxiv_1605_01396.loxodromic_two_i_not_psl_conj` prove on canonical
    $\mathrm{GL}_2(\mathbb{C})$ and $\mathrm{PSL}_2(\mathbb{C})$ carriers that $z \mapsto 2iz$ is
    not conjugate (modulo nonzero scalars) to `ellipticMobius θ`, `hyperbolicMobius lam hlam`, or
    `parabolicMobius w` for any $\theta, \lambda \in \mathbb{R}$ and $w \in \mathbb{C}$.
  - `Papers.arxiv_1605_01396.psl2c_conjugacy_classification` proves the complete classification:
    every element of $\mathrm{PSL}_2(\mathbb{C})$ is conjugate in $\mathrm{PSL}_2(\mathbb{C})$
    either to a parabolic translation $z \mapsto z + w$ ($w \in \mathbb{C}$) or to a general
    loxodromic diagonal transformation $z \mapsto \lambda e^{i\theta} z$ with $\lambda > 0$ and
    $\theta \in \mathbb{R}$ (`loxodromicMobius`), which specializes to elliptic rotations when
    $\lambda = 1$ and real-hyperbolic scalings when $\theta \in \pi \mathbb{Z}$.

### 2. Closed-Disk Schottky Complement Relation and Typography (Section *"Schottky groups"*, lines 830–838)

- **Compiled source statement** (`spherical_image_effects.tex`, Section *"Schottky groups"*,
  lines 830–838):
  > *"The four disks are called $D_a$, $D_A$, $D_b$, and $D_A$ ... $D_A = A(\widehat{\mathbb{C}} - D_a)$."*
- **Note**: Line 830 prints $D_A$ twice (a typographical slip for $D_B$). Moreover, when the
  Schottky disks $D_a, D_A, D_b, D_B \subset \widehat{\mathbb{C}}$ are taken to be closed disks,
  $a^{-1}(\widehat{\mathbb{C}} \setminus D_a) = \mathrm{int}\,D_A$ is open rather than closed, so
  the exact set equality for closed disks uses the complement of the interior:
  $D_A = a^{-1}(\widehat{\mathbb{C}} \setminus \mathrm{int}\,D_a)$ and
  $D_B = b^{-1}(\widehat{\mathbb{C}} \setminus \mathrm{int}\,D_b)$.
- **Formalized formulation** (`Papers.arxiv_1605_01396.Schottky`):
  - `Papers.arxiv_1605_01396.SchottkyGeneratorPair` pairs the four pairwise disjoint closed disks
    $D_a, D_A, D_b, D_B$ via interior-to-exterior bijections (`map_interior_DA`, `map_interior_Da`,
    `map_interior_DB`, `map_interior_Db`), yielding
    `Papers.arxiv_1605_01396.SchottkyGeneratorPair.DA_eq_inv_smul_compl_interior_Da` and
    `Papers.arxiv_1605_01396.SchottkyGeneratorPair.DB_eq_inv_smul_compl_interior_Db`.

### 3. Boundary-Orbit Exclusion in Single-Generator Schottky Reduction to Droste (Section *"Schottky groups"*, lines 857–859)

- **Compiled source statement** (`spherical_image_effects.tex`, Section *"Schottky groups"*,
  lines 857–859):
  > *"Note that if we use a Schottky group with only one generator (and two disks) then we recover
  > the straight Droste effect."*
- **Note**: With closed disks $D_a = \{z \mid \|z\| \ge r_2\} \cup \{\infty\}$ and
  $D_A = \{z \mid \|z\| \le r_1\}$ and open fundamental region
  $\{z \mid r_1 < \|z\| < r_2\}$, any point on a boundary circle $\|z\| = r_1 (r_2 / r_1)^k$
  ($k \in \mathbb{Z}$) reaches $\|w\| = r_1$ or $\|w\| = r_2$ and then alternates between the two
  closed disk boundaries under the single-step map instead of landing in the open annulus.
- **Formalized formulation** (`Papers.arxiv_1605_01396.Schottky`):
  - `Papers.arxiv_1605_01396.drosteSingleSchottkyEscapePullback_eq_straightDrostePullback` includes
    the explicit boundary-orbit guard `∀ k : ℤ, ‖z‖ ≠ r₁ * (r₂ / r₁) ^ k` and proves exact
    agreement of the one-generator Schottky escape-time pullback with `straightDrostePullback` on
    all other nonzero complex points.

## Source & Attribution

- **Title**: *Squares that Look Round: Transforming Spherical Images*
- **Author(s)**: Saul Schleimer, Henry Segerman
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1605.01396 (`arXiv:1605.01396v1`); arXiv cs.GR (2016)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiomatic Footprint

All mathematical content across the six sections of `arXiv:1605.01396v1` is formalized inside
`namespace Papers.arxiv_1605_01396` on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`OnePoint ℂ`, `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, `ℙ ℂ (Fin 2 → ℂ)`,
`GL (Fin 2) ℂ`, `PSL(2, ℂ)`, `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, `PeriodPair`,
`PeriodPair.weierstrassP`, `ordinaryHypergeometric`, and `FreeGroup (Fin 2)`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Purely visual photographic renders in the
figures (such as camera photographs and Photoshop-traced raster masks) illustrate the mathematical
transformations formalized below and introduce no separate theorem statements beyond those proved in
the modules.

See `## Formalization Notes` for notes on strictly loxodromic Möbius transformations in Section
*"Möbius transformations"* and closed-disk boundary details in Section *"Schottky groups"*.

## Module Map

- [`Mobius.lean`](Papers/arxiv_1605_01396/Mobius.lean) (`Papers.arxiv_1605_01396.Mobius` — Sections *"Introduction"* and
  *"Möbius transformations"*):
  - Equirectangular parametrization `equirectangularToSphere`, longitude $2\pi$-periodicity, and
    non-conformality (`equirectangular_not_conformal`).
  - Stereographic projection `stereographicToRiemannSphere`, inverse `riemannSphereToSphere`, and
    homeomorphism `stereographicHomeomorph : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ OnePoint ℂ`.
  - Möbius transformations `mobiusMatrix` and `mobiusHomeomorph`, equivariance with the
    projective line `ℙ ℂ (Fin 2 → ℂ)` (`mobius_equivProjectivization`), composition/inversion laws,
    and complex-analytic conformality (`mdifferentiable_mobius`, `mfderiv_mobius_coe_ne_zero`).
  - Elliptic (`ellipticMobius`), hyperbolic (`hyperbolicMobius`, with antipodal distance scaling
    `hyperbolicMobius_scaling`), parabolic (`parabolicMobius`), and loxodromic (`loxodromicMobius`)
    normal forms, two-point fixed conjugacy (`exists_mobius_conj_elliptic_fixing`,
    `exists_mobius_conj_hyperbolic_fixing`), loxodromic counterexample
    (`loxodromic_two_i_not_psl_conj`), and full conjugacy classification
    (`psl2c_conjugacy_classification`).
  - Spherical-distance isometries (`mobiusSphereAction`): characterization of distance-preserving
    Möbius transformations as $\mathrm{PSU}(2)$ (`mobiusSphereAction_isometry_iff_mem_range_toPSL`),
    rotations in $\mathrm{SO}(3)$ (`mobiusSphereAction_isometry_iff_exists_so3`), geodesic-distance
    isometries (`mobiusSphereAction_isometry_iff_geodesic_dist`), and $\mathrm{PSU}(2)$-conjugates
    of elliptic rotations fixing antipodal points
    (`mobiusSphereAction_isometry_iff_su2_conj_elliptic`,
    `exists_antipodal_fixed_of_isometry_mobiusSphereAction`).
- [`PullPush.lean`](Papers/arxiv_1605_01396/PullPush.lean) (`Papers.arxiv_1605_01396.PullPush` — Section *"Pulling back,
  pushing forward, and branch points"*):
  - Pixel-free spherical image pullback `imagePullback` and pushforward `imagePushforward`
    duality (`imagePullback_symm_eq_pushforward`).
  - Squaring map `sphereSq` ($z \mapsto z^2$), order-two branch points at $0$ and $\infty$, and
    two-sheeted fibers on $\mathbb{C}^\times$ (`exists_two_preimages_sphereSq`).
  - Rational self-maps `rationalSphereMap` of $\widehat{\mathbb{C}}$: continuity
    (`continuous_rationalSphereMap`), degree-1 coprime maps are Möbius transformations
    (`rationalSphereMap_eq_mobius_of_deg_eq_one`), degree $\ge 2$ coprime maps fail to be injective
    and exhibit a finite critical point, multiple pole, or branch point at $\infty$
    (`rationalSphereMap_has_branch_point_of_two_le_deg`), and Ahlfors §4.3.2 rationality and
    dichotomy for continuous maps complex-differentiable away from finitely many points
    (`exists_rationalSphereMap_of_mdifferentiableAt_compl_finite`,
    `mobius_or_branch_point_of_mdifferentiableAt_compl_finite`).
  - Cayley $\pi/2$-rotation `cayleyQuarterTurn` ($z \mapsto \frac{1+z}{1-z}$, fixing $\pm i$ of
    order $4$) and the exponential pullback variant
    $S(z) = -e^{-\lambda (1+z)/(1-z)}$ (`expVariantMap`) with horizontal $2\pi i k / \lambda$
    Cayley periodicity and infinitely many logarithmic right-inverse branches (`logVariantBranch`,
    `expVariantMap_logVariantBranch`).
- [`Droste.lean`](Papers/arxiv_1605_01396/Droste.lean) (`Papers.arxiv_1605_01396.Droste` — Section *"The Droste effect"*):
  - Straight Droste annulus `drosteAnnulus`, unique radial scaling exponent
    `existsUnique_zpow_mem_drosteAnnulus`, pullback `straightDrostePullback`, and radial
    self-similarity `straightDrosteImage_selfSimilar`.
  - Logarithmic strip unwrapping `logStrip`, `exp_mem_drosteAnnulus_iff`, and double periodicity of
    `straightDrosteImage` under $\mathbb{Z}\log\lambda \oplus \mathbb{Z}(2\pi i)$
    (`straightDrosteImage_exp_periodic`).
  - De Smit–Lenstra twisted Droste slope `twistedDrosteSlope`, branch-independence of the
    logarithmic spiral pullback (`twistedDrosteImage_exp_branch_independent`), spiral
    self-similarity (`twistedDrosteImage_spiral_selfSimilar`), and specialization at twist $n = 0$
    to the straight Droste effect (`twistedDrosteImage_zero_eq_straight`).
- [`Weierstrass.lean`](Papers/arxiv_1605_01396/Weierstrass.lean) (`Papers.arxiv_1605_01396.Weierstrass` — Section
  *"Weierstrass and Schwarz-Christoffel"*):
  - Square lattice ($\mathbb{Z}[i]$) and hexagonal lattice ($\mathbb{Z}[\omega]$,
    $\omega = \frac{1 + i\sqrt{3}}{2}$) Weierstrass $\wp$-functions `squareWeierstrassP` and
    `hexagonalWeierstrassP`, double periodicity, half-period critical values, and two-sheeted
    branched covering `squareTorusWeierstrassMap` from the square torus to $\widehat{\mathbb{C}}$.
  - Normalized square ($g_2 = 4, g_3 = 0$) and hexagonal ($g_2 = 0, g_3 = -\sqrt{2}$) Weierstrass
    functions and exact Lattès rational semiconjugacies $\wp(\alpha u) = R_\alpha(\wp(u))$ for all
    four multipliers in Figures 7 and 8:
    - $\alpha = 1 + i$: $z \mapsto \frac{i}{2}(-z + 1/z)$ (`weierstrassP_normalizedSquare_one_add_I_mul`),
    - $\alpha = 2$: $z \mapsto \frac{(z^2 + 1)^2}{4z(z^2 - 1)}$ (`weierstrassP_normalizedSquare_two_mul`),
    - $\alpha = 2 + i$: $z \mapsto z \frac{(-1 + 2i + z^2)^2}{(-i + (2+i)z^2)^2}$
      (`weierstrassP_normalizedSquare_two_add_I_mul`),
    - $\alpha = 1 + \omega$: $z \mapsto \frac{z^3 + \sqrt{2}}{3\omega z^2}$
      (`weierstrassP_normalizedHex_one_add_omega_mul`).
  - Regular $n$-gon Schwarz–Christoffel hypergeometric map
    $\mathfrak{sc}_n(z) = z \cdot {}_2F_1(1/n, 2/n; 1 + 1/n; z^n)$ (`schwarzChristoffelPoly`),
    dihedral symmetry, unit convergence radius, derivative $(1 - z^n)^{-2/n}$ on the open unit
    disk (`hasDerivAt_schwarzChristoffelPoly`), and radial path integral identity
    (`integral_schwarzChristoffelPoly`).
  - Sample-interpolation matrix `rationalInterpMatrix` and one-dimensional kernel uniqueness
    (`eq_smul_of_mem_ker_rationalInterpMatrix`, `finrank_ker_rationalInterpMatrix_eq_one`) for
    coprime degree-$n$ rational functions sampled at $\ge 2n + 1$ distinct points.
- [`Schottky.lean`](Papers/arxiv_1605_01396/Schottky.lean) (`Papers.arxiv_1605_01396.Schottky` — Section *"Schottky
  groups"*):
  - Two-generator Schottky disk configurations `SchottkyGeneratorPair` on $\widehat{\mathbb{C}}$
    and ping-pong freeness (`schottky_injective_freeGroup_lift`,
    `schottky_injective_freeGroup_lift_psl`, `SchottkyGeneratorPair.schottkySubgroupEquivFreeGroup`).
  - Explicit round-disk non-vacuity witness `concreteSchottkyPair`.
  - Fundamental domain `schottkyBlackRegion`, single-step map `schottkyStep`, escape-time pullback
    `schottkyEscapePullback`, group-orbit invariance (`schottkyImage_step_invariant`,
    `schottkyEscapePullback_freeGroup_smul`), and reduced-word tile disjointness
    (`disjoint_freeGroup_smul_schottkyBlackRegion`).
  - Single-generator Schottky reduction to the straight Droste annulus
    (`compl_singleSchottkyDisks_eq_openDrosteAnnulus`,
    `drosteSingleSchottkyEscapePullback_eq_straightDrostePullback`).
