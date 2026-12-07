# A Survey on Dual-Quaternions (`arXiv:2303.14765v1`)

This directory contains a `sorry`-free Lean 4 formalization of the mathematical content of Benjamin
Kenwright's survey *A Survey on Dual-Quaternions* (`arXiv:2303.14765v1`, 2023-03-26), verified in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled source `paper.tex` of Benjamin
Kenwright, *A Survey on Dual-Quaternions*, `arXiv:2303.14765v1` (2023-03-26).

### 1. Typographical Subscript in Dual-Quaternion Addition (`paper.tex`, line 463)

- **Source location**: Section 2.1 ("Dual-Quaternion Operations", third bullet,
  `paper.tex:463`), `arXiv:2303.14765v1`:
  $$\zeta_1 + \zeta_2 = q_{r1} + q_{r1} + (q_{d1} + q_{d2})\varepsilon.$$
- **Note**: The primal component repeats $q_{r1} + q_{r1}$ instead of $q_{r1} + q_{r2}$. For
  example, on the unit dual quaternions $\zeta_1 = i \in \mathrm{U}(\mathbb{H}[\mathbb{R}[\varepsilon]])$
  and $\zeta_2 = 1 \in \mathrm{U}(\mathbb{H}[\mathbb{R}[\varepsilon]])$, the primal part of
  $\zeta_1 + \zeta_2$ is $1 + i$, whereas $q_{r1} + q_{r1} = 2i$.
- **Counterexample & amended statement in Lean**:
  - Counterexample on `unitary ℍ[ℝ[ε]]`:
    `Papers.arxiv_2303_14765.erratum_dualQuat_add_primal_typo`
    ([`Algebra.lean`](Papers/arxiv_2303_14765/Algebra.lean)).
  - Amended identity:
    `Papers.arxiv_2303_14765.dualQuatMk_add`
    (`dualQuatMk qr₁ qd₁ + dualQuatMk qr₂ qd₂ = dualQuatMk (qr₁ + qr₂) (qd₁ + qd₂)`).

### 2. Typographical Operator in Dual-Quaternion Multiplication (`paper.tex`, line 465)

- **Source location**: Section 2.1 ("Dual-Quaternion Operations", fourth bullet,
  `paper.tex:465`), `arXiv:2303.14765v1`:
  $$\zeta_1 \zeta_2 = q_{r1} + q_{r2} + (q_{r1} q_{d2} + q_{d1} q_{r2})\varepsilon.$$
- **Note**: The primal component writes the sum $q_{r1} + q_{r2}$ instead of the quaternion
  product $q_{r1} q_{r2}$. For example, at $\zeta_1 = \zeta_2 = 1 \in
  \mathrm{U}(\mathbb{H}[\mathbb{R}[\varepsilon]])$, the product $\zeta_1 \zeta_2 = 1$ has primal
  part $1 \cdot 1 = 1$, whereas $q_{r1} + q_{r2} = 2$.
- **Counterexample & amended statement in Lean**:
  - Counterexample on `unitary ℍ[ℝ[ε]]`:
    `Papers.arxiv_2303_14765.erratum_dualQuat_mul_primal_typo`
    ([`Algebra.lean`](Papers/arxiv_2303_14765/Algebra.lean)).
  - Amended identity:
    `Papers.arxiv_2303_14765.dualQuatMk_mul`
    (`dualQuatMk qr₁ qd₁ * dualQuatMk qr₂ qd₂ = dualQuatMk (qr₁ * qr₂) (qr₁ * qd₂ + qd₁ * qr₂)`).

### 3. Omitted Square Root (or Square) in Dual-Quaternion Magnitude (`paper.tex`, line 469)

- **Source location**: Section 2.1 ("Dual-Quaternion Operations", sixth bullet,
  `paper.tex:469`), `arXiv:2303.14765v1`:
  $$\|\zeta\| = \zeta \zeta^*.$$
- **Note**: Just above (`paper.tex:447`), quaternion magnitude is defined with a square root
  as $\|q\| = \sqrt{s^2 + \|\vec{v}\|^2}$, whereas `paper.tex:469` writes $\|\zeta\| = \zeta \zeta^*$
  without a square on the left-hand side ($\|\zeta\|^2 = \zeta \zeta^*$) or a dual-number square
  root on the right-hand side ($\|\zeta\| = \sqrt{\zeta \zeta^*} = \|q_r\| + \varepsilon
  \frac{\langle q_r, q_d \rangle}{\|q_r\|}$). At the real quaternion $\zeta = 2 + 0\varepsilon$,
  $\|2\| = 2$, whereas $\zeta \zeta^* = 4$ (and dividing $\zeta$ by $4$ gives $\frac{1}{2} \notin
  \mathrm{U}(\mathbb{H}[\mathbb{R}[\varepsilon]])$ rather than a unit dual quaternion).
- **Counterexample & amended statements in Lean**:
  - Counterexample on `ℍ[ℝ[ε]]`:
    `Papers.arxiv_2303_14765.erratum_dualQuat_magnitude_missing_sqrt`
    ([`Algebra.lean`](Papers/arxiv_2303_14765/Algebra.lean)).
  - Repaired dual magnitude and squared-norm identities:
    `Papers.arxiv_2303_14765.dualNorm`, `Papers.arxiv_2303_14765.dualNorm_sq`, and
    `Papers.arxiv_2303_14765.normSq_dualQuatMk`.

### 4. Missing Dual-Conjugate Sign Flip in Point Transformation (`paper.tex`, lines 485–490)

- **Source location**: Section 2.2 ("Dual-Quaternion Vector Transformation", second
  numbered display, `paper.tex:485-490`), `arXiv:2303.14765v1`:
  $$p' = \hat{\zeta}\, p\, \hat{\zeta}^{-1}, \qquad p = (1, 0, 0, 0) + \varepsilon(0, v_x, v_y, v_z).$$
- **Note**: For a unit dual quaternion $\hat{\zeta} = q_r + \varepsilon q_d$ satisfying
  Study's quadric $\|q_r\| = 1$ and $\langle q_r, q_d \rangle = 0$, the multiplicative inverse
  equals the quaternion conjugate $\hat{\zeta}^{-1} = \hat{\zeta}^* = q_r^* + \varepsilon q_d^*$
  (`val_inv_unitary_dualQuat`). Evaluating the untwisted product $\hat{\zeta}\, p\, \hat{\zeta}^{-1}$
  on $p = 1 + \varepsilon v$ gives
  $$(q_r + \varepsilon q_d)(1 + \varepsilon v)(q_r^* + \varepsilon q_d^*)
    = 1 + \varepsilon\bigl(q_r v q_r^* + q_r q_d^* + q_d q_r^*\bigr)
    = 1 + \varepsilon(q_r v q_r^*)$$
  because $q_d q_r^* = \frac{1}{2} t$ is a pure quaternion satisfying $(q_d q_r^*)^* = -q_d q_r^*$,
  so $q_r q_d^* + q_d q_r^* = 0$. Thus $\hat{\zeta}\, p\, \hat{\zeta}^{-1}$ cancels the translation
  vector $t = 2 q_d q_r^*$ completely (whereas free direction vectors $d = \varepsilon v$ do
  transform by $\hat{\zeta}\, d\, \hat{\zeta}^{-1} = \varepsilon(q_r v q_r^*)$; see
  `mul_dirDualQuat_mul_inv`). Transforming an affine 3D point $p = 1 + \varepsilon v$ by both
  rotation and translation requires the combined (screw) conjugate
  $\overline{\hat{\zeta}}^* = q_r^* - \varepsilon q_d^*$ (`combinedConj`) on the right:
  $$\hat{\zeta}\, p\, \overline{\hat{\zeta}}^*
    = 1 + \varepsilon\bigl(q_r v q_r^* + 2 q_d q_r^*\bigr).$$
- **Counterexample & amended statement in Lean**:
  - Untwisted cancellation identity and concrete pure-translation counterexample on
    `unitary ℍ[ℝ[ε]]`:
    `Papers.arxiv_2303_14765.mul_pointDualQuat_mul_inv` and
    `Papers.arxiv_2303_14765.erratum_point_transform_inv_drops_translation`
    ([`Algebra.lean`](Papers/arxiv_2303_14765/Algebra.lean)).
  - Repaired rigid point transformation law:
    `Papers.arxiv_2303_14765.mul_pointDualQuat_mul_combinedConj`
    (`ζ.val * pointDualQuat v * combinedConj ζ.val = pointDualQuat (transformPoint ζ v)`).

## Source & Attribution

- **Title**: *A Survey on Dual-Quaternions*
- **Author(s)**: Benjamin Kenwright
- **Copyright**: Copyright © 2023 Benjamin Kenwright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.14765 (formalized version: `arXiv:2303.14765v1`,
  2023-03-26; `arXiv math.OC (2023)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

`arXiv:2303.14765v1` combines a self-contained mathematical exposition of dual quaternions, Plücker
and screw coordinates, dual-angle powers, and rigid-motion interpolation (Section 2 and Section
3.2.1) with a literature review, bibliometric timeline plots, and discussion of engineering
applications across computer vision, kinematics, graphics, and security (Sections 1, 2.3, 3.1,
3.2.2, 3.3, 4, and 5). Those narrative and bibliometric sections contain no formal mathematical
theorems and are outside the scope of formalization. Every mathematical definition, algebraic
identity, coordinate conversion, interpolation formula, and geometric claim in Section 2 and Section
3.2.1 is formalized under standard Lean axioms over Mathlib's real quaternions `ℍ[ℝ]`
(`Quaternion ℝ`), dual numbers `ℝ[ε]` (`DualNumber ℝ`), dual quaternions `ℍ[ℝ[ε]]`
(`Quaternion (DualNumber ℝ)`), and three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`,
inside `namespace Papers.arxiv_2303_14765`:

1. **Quaternion & dual-quaternion algebra (`Algebra.lean`)**:
   four-scalar (`linearIsometryEquivTuple_mkVec`), scalar–vector (`quatScalarVecEquiv`), and
   eight-scalar (`dualQuatEightScalarEquiv`) decompositions; all eight quaternion operations including Grassmann's inner/cross-product
   multiplication formula (`mkVec_mul_mkVec_cross3`); dual-quaternion primal/dual projections and
   constructor (`primalPart`, `dualPart`, `dualQuatMk`), Study's quadric characterization of unit
   dual quaternions (`mem_unitary_dualQuat_iff`), and the dual magnitude (`dualNorm`).
2. **Rigid-body `SE(3)` transformations & non-rigid limitations (`Algebra.lean`)**:
   unit inverse equals conjugate (`inv_eq_star_of_norm_eq_one`, `val_inv_unitary_dualQuat`),
   combined (screw) conjugation (`combinedConj`), the semidirect bijection `rigidDualQuatEquiv`
   between `unitary ℍ[ℝ] × EuclideanSpace ℝ (Fin 3)` and `unitary ℍ[ℝ[ε]]`, twisted point
   conjugation (`mul_pointDualQuat_mul_combinedConj`), antipodal sign ambiguity
   (`transformPoint_neg`), Euclidean distance and cross-product preservation
   (`isometry_transformPoint`, `cross3_transformPoint_sub`), and impossibility of non-isometric
   uniform scaling (`not_exists_unitDualQuat_scale`) and shear (`not_exists_unitDualQuat_shear`).
3. **Plücker line coordinates, screw parameters, & Mozzi–Chasles action (`Screw.lean`)**:
   Plücker line coordinates `(l, p × l)` (`pluckerMoment`, `pluckerCoords`, `IsUnitPluckerLine`),
   line shift invariance (`pluckerMoment_eq_iff`), canonical closest point to the origin
   (`pluckerOriginFoot`), screw parameters `ScrewParams`, mutual conversion formulas
   (`screwToDualQuat`, `dualQuatToScrew`) inducing the bijection `screwRotEquiv` on principal
   rotational unit dual quaternions, unconditional canonical screw extraction (`canonicalScrew`)
   covering pure translations and `±1`, and the Mozzi–Chasles geometric screw-axis action
   (`transformPoint_screwToUnitaryDualQuat`, `transformPoint_screw_axis_shift`).
4. **Dual polar form, real powers, ScLERP, & DLB (`Sclerp.lean`)**:
   dual angles and first-order dual trigonometry (`dualAngle`, `dualCos`, `dualSin`), unit
   dual-vectors (`dualVec`, `dualVec_sq_eq_neg_one_iff`), the dual polar form `\label{eq:dqpow}`
   (`dualPolarForm`, `screwToDualQuat_eq_dualPolarForm`, `eq_dualPolarForm_canonicalScrew`), real
   powers of unit dual quaternions (`unitDualQuatPow`) with one-parameter subgroup laws, Screw
   Linear Interpolation (`sclerp`) together with left rigid-frame invariance (`sclerp_mul_left`),
   constant screw velocity (`sclerp_step`), specialization to Euclidean linear interpolation on
   translations (`sclerp_pure_translation`) and classical `Metric.slerp` on pure rotations
   (`primalPart_slerp_pure_rotation_eq_slerp`), normalized Dual-Quaternion Linear Blending (`dlb`,
   `dlb_mem_unitary`), and a non-degenerate off-origin helical midpoint benchmark
   (`sclerp_helical_midpoint_benchmark`).

Four typographical and sign discrepancies in Section 2.1 and Section 2.2 of `arXiv:2303.14765v1`
are documented with explicit dual-quaternion counterexamples and amended theorems in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Display (`paper.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Figure 1 (`figdualquatlayout.tex`) & Eq. (1) | [`Algebra.lean`](Papers/arxiv_2303_14765/Algebra.lean) | `quatScalarVecEquiv`, `linearIsometryEquivTuple_mkVec`, `dualQuatEightScalarEquiv` |
| §2.1 Quaternion & Dual-Quaternion Operations | [`Algebra.lean`](Papers/arxiv_2303_14765/Algebra.lean) | `cross3`, `mkVec_mul_mkVec_cross3`, `quat_inner_eq_coords`, `quat_norm_mkVec`, `primalPart`, `dualPart`, `dualQuatMk`, `dualQuatMk_add`, `dualQuatMk_mul`, `star_dualQuatMk`, `normSq_dualQuatMk`, `mem_unitary_dualQuat_iff`, `dualNorm` |
| §2.2 Dual-Quaternion Vector Transformation (Eq. 2) | [`Algebra.lean`](Papers/arxiv_2303_14765/Algebra.lean) | `val_inv_unitary_dualQuat`, `combinedConj`, `pointDualQuat`, `dirDualQuat`, `rigidDualQuatEquiv`, `transformPoint`, `mul_pointDualQuat_mul_combinedConj`, `mul_pointDualQuat_mul_inv`, `mul_dirDualQuat_mul_inv`, `transformPoint_neg` |
| §2.2 Plücker Coordinates & Screw Conversions (Eqs. 3–5) | [`Screw.lean`](Papers/arxiv_2303_14765/Screw.lean) | `pluckerMoment`, `pluckerCoords`, `IsUnitPluckerLine`, `pluckerOriginFoot`, `ScrewParams`, `screwToDualQuat`, `dualQuatToScrew`, `screwRotEquiv`, `canonicalScrew`, `transformPoint_screwToUnitaryDualQuat`, `screw_helical_benchmark` |
| §2.2 Dual-Quaternion Power, ScLERP & DLB (Eqs. 6–8) | [`Sclerp.lean`](Papers/arxiv_2303_14765/Sclerp.lean) | `dualAngle`, `dualCos`, `dualSin`, `dualVec`, `dualPolarForm`, `screwToDualQuat_eq_dualPolarForm`, `unitDualQuatPow`, `val_unitDualQuatPow_eq_dualPolarForm`, `sclerp`, `sclerp_mul_left`, `sclerp_pure_translation`, `primalPart_slerp_pure_rotation_eq_slerp`, `dlb`, `dlb_mem_unitary`, `sclerp_helical_midpoint_benchmark` |
| §3.2.1 Dual-Quaternions' Limitations (Rigidity) | [`Algebra.lean`](Papers/arxiv_2303_14765/Algebra.lean) | `isometry_transformPoint`, `cross3_transformPoint_sub`, `not_exists_unitDualQuat_scale`, `not_exists_unitDualQuat_shear` |
| §1, §2.3, §3.1, §3.2.2, §3.3, §4, §5 (Survey Prose & Bibliometrics) | — | Narrative literature review, timeline charts, and runtime commentary (no formal theorems) |
| Root umbrella module | [`../arxiv-2303.14765.lean`](Papers/arxiv_2303_14765/) | Re-exports `Algebra`, `Screw`, and `Sclerp` |
