# Kustaanheimo–Stiefel Transformation with an Arbitrary Defining Vector (`arXiv:1701.02147v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of S. Breiter and K. Langner, *Kustaanheimo-Stiefel transformation with an arbitrary defining vector* (`arXiv:1701.02147v1`, `main.tex`).

## Formalization Notes

Paper: Slawomir Breiter and Krzysztof Langner, *"Kustaanheimo-Stiefel transformation with an arbitrary defining vector"*, [arXiv:1701.02147v1](https://arxiv.org/abs/1701.02147v1) (submitted `2017-01-09`, metadata updated `2017-01-20`, DOI `10.1007/s10569-017-9754-z`).

All references below refer to the compiled text of `main.tex` (`arXiv:1701.02147v1`) prior to `\end{document}`. Under the paper's standing conventions ($r > 0$, $\alpha > 0$, $\|\mathbf{c}\| = 1$, Poisson bracket $\{q, H\} = +\partial H/\partial p$, $\{p, H\} = -\partial H/\partial q$), five statements in the source text exhibit statement discrepancies that are resolved explicitly in Lean.

---

### 1. Scalar component $X_0$ for a defining quaternion with $c_0 \neq 0$ (Eq. (51), line 595)

* **Source location**: `main.tex`, Section 3.2.1, Eq. (51), lines 593–596:
  $$X_0 = \frac{(\bar{\mathbf{v}} \wedge \bar{\mathbf{V}}) \cdot \mathbf{c}}{2 r} = 0, \qquad \text{"valid regardless of } c_0\text{."}$$
* **Note**: While the inner product $(\bar{\mathbf{v}} \wedge \bar{\mathbf{V}}) \cdot \mathbf{c} = \vec{J} \cdot \vec{c}$ is indeed independent of $c_0$ (`Papers.arxiv_1701_02147.ksBilinear_eq_inner_quatWedge_mkVec`, because $\bar{\mathbf{v}} \wedge \bar{\mathbf{V}}$ is a pure quaternion), the scalar part of $\frac{1}{2 r} \mathbf{V} \mathbf{c} \bar{\mathbf{v}}$ for $\mathbf{c} = (c_0, \vec{c})$ is
  $$\frac{c_0 \, (\mathbf{v} \cdot \mathbf{V}) + \vec{J} \cdot \vec{c}}{2 r},$$
  so the additional term $c_0 (\mathbf{v} \cdot \mathbf{V}) / (2 r)$ vanishes identically only under the paper's standing choice $c_0 = 0$ (line 441), or when $\mathbf{v} \cdot \mathbf{V} = 0$.
* **Lean counterexample**: `Papers.arxiv_1701_02147.re_momentum_mkVec_ne_ksBilinear_counterexample` ([CanonicalExtension.lean](Papers/arxiv_1701_02147/CanonicalExtension.lean)), with unit defining quaternion $\mathbf{c}_q = (\frac{3}{5}, \frac{4}{5}\vec{e}_1)$, $\alpha = 1$, $\mathbf{v} = 1$, $\mathbf{V} = 1$, giving scalar part $\frac{3}{10} \neq 0 = \frac{(\bar{\mathbf{v}} \wedge \bar{\mathbf{V}}) \cdot \mathbf{c}_q}{2 r}$.
* **Formalized statement**: `Papers.arxiv_1701_02147.re_inv_two_ksRadius_smul_mul_mkVec_mul_star` (general $c_0$) and `Papers.arxiv_1701_02147.re_ksMomentumQuat` ($c_0 = 0$).

---

### 2. Antipodal scalar SKS momentum $V_{0\mathrm{s}}$ at $\hat{\vec{x}} = -\vec{c}$ (prose after Eq. (55), line 639)

* **Source location**: `main.tex`, Section 3.2.1, lines 638–642 (immediately following Eq. (55)):
  > whereas for $\hat{\vec{x}} = -\vec{c}$, the scalar part of $\mathbf{V}$ is $V_{0\mathrm{s}} = 0$.
* **Note**: At $\hat{\vec{x}} = -\vec{c}$, the inversion rule Eq. (43) (line 529) selects $\mathbf{v}_{\mathrm{s}} = \sqrt{\alpha r}\,(0, \vec{n})$ with any unit vector $\vec{n}$ satisfying $\vec{n} \cdot \vec{x} = 0$ (equivalently $\vec{n} \cdot \vec{c} = 0$). Substituting $v_0 = 0$ and $\vec{v}_{\mathrm{s}} = \sqrt{\alpha r}\,\vec{n}$ into $V_0 = 2 (v_0 \vec{c} + \vec{v} \times \vec{c}) \cdot \vec{X} / \alpha$ yields
  $$V_{0\mathrm{s}} = 2 \sqrt{\frac{r}{\alpha}}\, (\vec{n} \times \vec{c}) \cdot \vec{X}.$$
  Since $\|\vec{n}\| = \|\vec{c}\| = 1$ and $\vec{n} \perp \vec{c}$, the vector $\vec{n} \times \vec{c}$ has unit norm, so $V_{0\mathrm{s}} = 0$ if and only if $(\vec{n} \times \vec{c}) \cdot \vec{X} = 0$ (e.g., when $\vec{X} \in \mathrm{span}(\vec{n}, \vec{c})$). For general $\vec{X}$ not orthogonal to $\vec{n} \times \vec{c}$, $V_{0\mathrm{s}} \neq 0$.
* **Lean counterexample**: `Papers.arxiv_1701_02147.re_ksMomentumInv_ksInvAntipodal_ne_zero_counterexample` ([CanonicalExtension.lean](Papers/arxiv_1701_02147/CanonicalExtension.lean)), with $\alpha = 1$, $\vec{c} = \vec{e}_3$, $\vec{x} = -\vec{e}_3$, $\vec{n} = \vec{e}_1$, and $\vec{X} = \vec{e}_2$, yielding $V_{0\mathrm{s}} = -2 \neq 0$.
* **Formalized statement**: `Papers.arxiv_1701_02147.re_ksMomentumInv_ksInvAntipodal` and `Papers.arxiv_1701_02147.re_ksMomentumInv_ksInvAntipodal_eq_zero_iff`.

---

### 3. Sign of Hamilton's equation for $(V^\ast)'$ (Eq. (73), line 757)

* **Source location**: `main.tex`, Section 4.1, Eqs. (72)–(73), lines 756–758 (system following Eqs. (66)–(68)):
  $$(v^\ast)' = \{v^\ast, \mathcal{K}\} = \frac{4 r}{\alpha}, \qquad (V^\ast)' = \{V^\ast, \mathcal{K}\} = \frac{\partial \mathcal{P}}{\partial v^\ast}.$$
* **Note**: In the extended canonical coordinates $((v_0, \ldots, v_3, v^\ast), (V_0, \ldots, V_3, V^\ast))$ matching the preceding equations $\mathbf{v}' = \{\mathbf{v}, \mathcal{K}\} = +\nabla_{\mathbf{V}} \mathcal{K}$ (Eq. (70)), $\mathbf{V}' = \{\mathbf{V}, \mathcal{K}\} = -\nabla_{\mathbf{v}} \mathcal{K}$ (Eq. (71)), and $(v^\ast)' = +\partial \mathcal{K}/\partial V^\ast$ (Eq. (72)), the conjugate momentum equation Eq. (73) is
  $$(V^\ast)' = \{V^\ast, \mathcal{K}\} = -\frac{\partial \mathcal{K}}{\partial v^\ast} = -\frac{\partial \mathcal{P}}{\partial v^\ast},$$
  with a minus sign (note also that the standard energy conservation relation $(V^\ast)' = -E' = -\partial \mathcal{P}/\partial v^\ast$ confirms the minus sign when $V^\ast = -\mathcal{H}^\star$).
* **Lean counterexample**: `Papers.arxiv_1701_02147.vstarMom_sign_counterexample` ([HamiltonianInvariants.lean](Papers/arxiv_1701_02147/HamiltonianInvariants.lean)), taking $\mathcal{P}((v, V), (v^\ast, V^\ast)) = v^\ast$, $\alpha = 1$, $\mu = 1$ at $((1, 0), (0, 1))$, giving $\{V^\ast, \mathcal{K}\} = -1 \neq 1 = \partial \mathcal{P}/\partial v^\ast$.
* **Formalized statement**: `Papers.arxiv_1701_02147.vstarMom_poissonBracket_ksExtHam` and `Papers.arxiv_1701_02147.hamiltonianVectorField_ksExtH0_add`.

---

### 4. Sign of $(\vec{J} \cdot \vec{c})^2 / (2 \alpha r)$ in the KS Laplace vector (Eq. (88), line 892)

* **Source location**: `main.tex`, Section 4.2.2, Eq. (88), lines 890–894:
  $$\mu \vec{e} = \frac{1}{2 r} \left[ \left( \left( \frac{\mathbf{V} \cdot \mathbf{V}}{2} - \frac{2 \mu}{\alpha} + \frac{(\vec{J} \cdot \vec{c})^2}{2 \alpha r} \right) \mathbf{v} - \frac{\mathbf{v} \cdot \mathbf{V}}{2} \mathbf{V} \right) \mathbf{c} \bar{\mathbf{v}} \right]^\natural.$$
* **Note**: Substituting Eq. (61), $\vec{X} \cdot \vec{X} = \frac{\alpha}{4 r} \mathbf{V} \cdot \mathbf{V} - \frac{(\vec{J} \cdot \vec{c})^2}{4 r^2}$, into $(\vec{X} \cdot \vec{X} - \mu r^{-1}) \vec{x} - (\vec{x} \cdot \vec{X}) \vec{X}$ with $\alpha \mathbf{x} = \mathbf{v} \mathbf{c} \bar{\mathbf{v}}$ and $2 r \mathbf{X} = \mathbf{V} \mathbf{c} \bar{\mathbf{v}}$ preserves the negative sign on the bilinear correction, yielding $-\frac{(\vec{J} \cdot \vec{c})^2}{2 \alpha r}$ inside the coefficient of $\mathbf{v}$. On the physical constraint manifold $\vec{J} \cdot \vec{c} = 0$, both expressions agree; off-manifold ($\vec{J} \cdot \vec{c} \neq 0$), the printed `+` sign differs. (Notice that the companion Fradkin-matrix formula Eq. (89) on line 898 is exact for all $(\mathbf{v}, \mathbf{V})$ without assuming $\vec{J} \cdot \vec{c} = 0$.)
* **Lean counterexample**: `Papers.arxiv_1701_02147.keplerLaplaceVec_ks_paper_sign_counterexample` ([KeplerInvariants.lean](Papers/arxiv_1701_02147/KeplerInvariants.lean)), at $\alpha = 1$, $\mu = 1$, $\vec{c} = \vec{e}_1$, $\mathbf{v} = 1$, $\mathbf{V} = (0, \vec{e}_1)$, where $\vec{J} \cdot \vec{c} = -1 \neq 0$ and the true Laplace vector is $-\vec{e}_1$ whereas Eq. (88) as printed evaluates to $-\frac{1}{2} \vec{e}_1$.
* **Formalized statement**: `Papers.arxiv_1701_02147.keplerLaplaceVec_ks_repaired`.

---

### 5. Sign of $\vec{x} \cdot \vec{c}$ in the modified rotating-frame perturbation (Eq. (97), line 988)

* **Source location**: `main.tex`, Section 5.2, Eq. (97), lines 987–990:
  $$\mathcal{P}_{\mathrm{m}} = \mathcal{P} - \frac{2 \Omega}{\alpha} \left( \vec{x} \cdot \vec{c} + r \right) \vec{J} \cdot \vec{c}.$$
* **Note**: Combining Eq. (84), $\vec{G} \cdot \vec{c} = \frac{1}{2} (\mathbf{v} \wedge \mathbf{V})^\natural \cdot \vec{c} + \frac{\vec{J} \cdot \vec{c}}{2 r} (\vec{x} \cdot \vec{c})$, with $(\mathbf{v} \wedge \mathbf{V})^\natural + \vec{J} = 2 (\vec{v} \times \vec{V})$ gives
  $$\mathcal{P} = -\frac{4 r \Omega}{\alpha} \vec{G} \cdot \vec{c} = -\frac{4 r \Omega}{\alpha} H + \frac{2 \Omega}{\alpha} (r - \vec{x} \cdot \vec{c}) (\vec{J} \cdot \vec{c}),$$
  where $H = (\vec{v} \times \vec{V}) \cdot \vec{c}$. Subtracting $\frac{2 \Omega}{\alpha} (r - \vec{x} \cdot \vec{c}) (\vec{J} \cdot \vec{c})$ yields Eq. (98), $\mathcal{P}_{\mathrm{m}} = -\frac{4 r}{\alpha} \Omega H$, whereas subtracting $(r + \vec{x} \cdot \vec{c})$ adds a spurious $-\frac{4 \Omega}{\alpha} (\vec{x} \cdot \vec{c}) (\vec{J} \cdot \vec{c})$ residual whenever $(\vec{x} \cdot \vec{c}) (\vec{J} \cdot \vec{c}) \neq 0$.
* **Lean counterexample**: `Papers.arxiv_1701_02147.rotPerturb_paper_sign_counterexample` ([RotatingFrame.lean](Papers/arxiv_1701_02147/RotatingFrame.lean)), at $\alpha = 1$, $\Omega = 1$, $\vec{c} = \vec{e}_1$, $\mathbf{v} = 1$, $\mathbf{V} = (0, \vec{e}_1)$, where $\mathcal{P} = \mathcal{P}_{\mathrm{m}} = 0$ yet $\mathcal{P} - \frac{2 \Omega}{\alpha} (\vec{x} \cdot \vec{c} + r) (\vec{J} \cdot \vec{c}) = 4 \neq 0$.
* **Formalized statement**: `Papers.arxiv_1701_02147.rotPerturbMod_eq_sub_repaired` and `Papers.arxiv_1701_02147.rotPerturbMod_eq_sub_ksBilinear`.

## Source & Attribution

- **Title**: *Kustaanheimo-Stiefel transformation with an arbitrary defining vector*
- **Author(s)**: Slawomir Breiter and Krzysztof Langner (Astronomical Observatory Institute, Faculty of Physics, Adam Mickiewicz University)
- **Source**: [https://arxiv.org/abs/1701.02147v1](https://arxiv.org/abs/1701.02147v1) (`arXiv:1701.02147v1`, submitted `2017-01-09`, metadata updated `2017-01-20`, `main.tex`); DOI: [10.1007/s10569-017-9754-z](https://doi.org/10.1007/s10569-017-9754-z); Journal: *Celestial Mechanics and Dynamical Astronomy* (math-ph)
- **Copyright**: Copyright © 2017 Slawomir Breiter and Krzysztof Langner (retained by the authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers.arxiv_1701_02147.*`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, equations, and proofs were translated into Lean 4 declarations with machine-checked proofs (and statement discrepancies recorded in `## Formalization Notes`). Original LaTeX source files are not redistributed in the formalized modules. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Scope & Foundations

- **Module root**: `Papers.arxiv_1701_02147.*` (six submodules exporting all declarations in `namespace Papers.arxiv_1701_02147`).
- **Axiom footprint**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across every declaration in `Papers.arxiv_1701_02147.*`, with zero `sorry`s, zero external axioms, and zero open-conjecture assumptions.
- **Canonical carriers**: All constructions operate directly on `ℍ` (`Quaternion ℝ`), `EuclideanSpace ℝ (Fin 3)`, `PaperLib.Algebra.Quaternion.{SpatialRotation,AttitudeRotation}`, and `TauCeti`'s symplectic, Pauli, and cross-product foundations (`TauCeti.pauli`, `TauCeti.crossProductMatrix`, `TauCeti.stdSymplecticForm`, `TauCeti.SymplecticForm.extended`).
- **Formalization notes**: Five statement discrepancies in `arXiv:1701.02147v1` (`main.tex`, lines 595, 639, 757, 892, and 988) are refuted by explicit Lean counterexamples and replaced by their exact amended statements; see `## Formalization Notes`.

## Section-to-Module Mapping

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`QuaternionAlgebra.lean`](Papers/arxiv_1701_02147/QuaternionAlgebra.lean) | §2 (lines 134–420) | `ksPauliMatrix`, `det_ksPauliMatrix`, `spinorOuterProd`, `ksSpinorForward`, `ksSpinorRadius`, `ksSpinorForward_mul_exp`, `spinorOfKS1`, `ks1Forward`, `ksLMatrix`, `ksLMatrix_mulVec_self`, `ksLMatrix_transpose_mul_self`, `spinorBilinear`, `ks1Bilinear`, `hasDerivAt_deriv_ksSpinorForward_comp_of_oscillator`, `spinorKepler_circular_witness`, `inner_star_mul_cycle`, `quatWedge`, `quatWedge_mul_left`, `antiInvolute`, `depritOfVivarelli`, `depritOfVivarelli_mul_e1_mul_star`, `ofLp_rotateVec`, `rotateVec_inv_sqrt_smul_depritOfVivarelli_e1`, `rotateVec_normalized_saha_ks3` |
| [`PointTransformation.lean`](Papers/arxiv_1701_02147/PointTransformation.lean) | §3.1 (lines 422–562) | `ksForwardQuat`, `ksForward`, `re_mul_mkVec_mul_star`, `vecPart_mul_mkVec_mul_star`, `smul_ofLp_ksForward_eq_rotMatrix_mulVec`, `smul_ksForward_eq_vector`, `smul_ksForward_eq_wedge`, `ksFiberQuat`, `mul_ksFiberQuat_eq_mkVec`, `ksForward_mul_ksFiberQuat`, `exists_eq_mul_ksFiberQuat_of_ksForward_eq`, `ksRadius`, `norm_ksForward`, `rotMatrix_inv_norm_smul_mem_SO3`, `inv_norm_smul_ksForward`, `re_arcQuat_of_norm_eq_one`, `vecPart_arcQuat_of_norm_eq_one`, `ksInv`, `ksForward_ksInv`, `ksInvAntipodal`, `ksForward_ksInvAntipodal`, `sksVec`, `sksGaugeQuat`, `vecPart_mul_sksGaugeQuat_eq_sksVec`, `ksForward_benchmark_witness`, `ksInvAntipodal_benchmark_witness` |
| [`CanonicalExtension.lean`](Papers/arxiv_1701_02147/CanonicalExtension.lean) | §3.2 (lines 563–665) | `ksMomentumQuat`, `ksMomentum`, `ksMomentum_eq_wedge`, `ksMomentum_eq_vector`, `ksBilinearQuat`, `ksBilinearVec`, `ksBilinear`, `ksBilinear_eq_inner_mul`, `ksBilinear_depritOfVivarelli_e1`, `re_eq_of_ksBilinear_eq_zero`, `re_inv_two_ksRadius_smul_mul_mkVec_mul_star`, `re_momentum_mkVec_ne_ksBilinear_counterexample`, `ksMomentumInv`, `ksMomentum_ksMomentumInv`, `ksBilinear_ksMomentumInv`, `ksMomentumInv_ksMomentum`, `ksForwardDeriv`, `inner_ksMomentum_ksForwardDeriv`, `ksMomentumFDeriv`, `stdSymplecticForm_ksMapDeriv_of_ksBilinear_eq_zero`, `ksMomentumInv_ofVec_sksVec_eq_mul_sksGaugeQuat`, `re_ksMomentumInv_ksInvAntipodal`, `re_ksMomentumInv_ksInvAntipodal_ne_zero_counterexample`, `ksCanonical_benchmark_witness` |
| [`HamiltonianInvariants.lean`](Papers/arxiv_1701_02147/HamiltonianInvariants.lean) | §§4.1, 4.2.1, 4.3 (lines 669–824, 922–948) | `ksKeplerHam0`, `ksPerturbedHam0`, `inner_ksMomentum_self`, `ksTransformedKeplerH0`, `hamiltonianVectorField_ksBilinear`, `poissonBracket_ksBilinear_ksForward`, `poissonBracket_ksBilinear_ksMomentum`, `poissonBracket_ksBilinear_comp_ksMap`, `ksExtH0`, `ksExtPert`, `ksExtHam`, `ksExtHamBeta`, `ksExtHam_eq_zero_iff`, `ksFreq0`, `hamiltonianVectorField_ksExtH0_add`, `hamiltonianVectorField_ksExtHam`, `vstarMom_poissonBracket_ksExtHam`, `vstarMom_sign_counterexample`, `vstarMom_eq_of_indep`, `ksBilinear_eq_of_transformed_pert`, `oscEnergy0`, `fradkinTensor`, `angMomTensor`, `hamiltonianVectorField_fradkinTensor`, `hamiltonianVectorField_angMomTensor`, `vecPart_quatWedge_eq_angMomTensor`, `fiberModHam`, `ksFiberFlow_solves_fiberModHam`, `poissonBracket_comp_ksMap_fiberModHam` |
| [`KeplerInvariants.lean`](Papers/arxiv_1701_02147/KeplerInvariants.lean) | §4.2.2 (lines 826–921) | `keplerAngMom`, `quatWedge_ksForwardQuat_ksMomentumQuat`, `keplerAngMom_eq_wedge`, `keplerAngMom_eq_angMomTensor`, `keplerLaplaceVec`, `keplerLaplaceVec_eq_cross`, `inner_ksForward_ksMomentum`, `keplerLaplaceVec_ks_repaired`, `keplerLaplaceVec_ks_paper_sign_counterexample`, `fradkinLaplaceMatrix`, `fradkinLaplaceMatrix_zero_zero_eq`, `fradkinLaplaceMatrix_eq_rotMatrix`, `ksMomentumQuat_mul_ksForwardQuat_mul_star`, `keplerLaplaceVec_eq_fradkinLaplaceMatrix`, `ksHamiltonianInvariants_benchmark_witness` |
| [`RotatingFrame.lean`](Papers/arxiv_1701_02147/RotatingFrame.lean) | §5 & §6 (lines 951–1117) | `rotFrameQuat`, `rotFrameMap`, `stdSymplecticForm_rotFrameMap`, `rotFrameRemainder`, `hasDerivAt_rotFrameMap_hamiltonianVectorField`, `keplerCartesianHamiltonian`, `rotPerturbRaw`, `rotAngularInvariant`, `rotPerturbMod`, `rotPerturbMod_eq_sub_repaired`, `rotPerturbRaw_eq_keplerAngMom`, `rotPerturbMod_eq_sub_ksBilinear`, `rotPerturb_paper_sign_counterexample`, `rotKSHamiltonian`, `rotFreq`, `hamiltonianVectorField_rotKSHamiltonian`, `poissonBracket_rotAngularInvariant_rotKSHamiltonian`, `rotCrossMatrix`, `hasDerivAt_rotMatrix_rotFrameQuat`, `rotKSSolQuat`, `hasDerivAt_rotKSSolQuat_extended`, `rotKSSolQuat_e3_imK`, `unit_conj_eq_iff_ks1`, `rotKS_benchmark_witness` |

## Verification Commands

```bash
lake build --no-ansi -q Papers.arxiv_1701_02147.RotatingFrame
lake exe runLinter --no-build Papers.arxiv_1701_02147.QuaternionAlgebra Papers.arxiv_1701_02147.PointTransformation Papers.arxiv_1701_02147.CanonicalExtension Papers.arxiv_1701_02147.HamiltonianInvariants Papers.arxiv_1701_02147.KeplerInvariants Papers.arxiv_1701_02147.RotatingFrame
lake exe axioms --module Papers.arxiv_1701_02147.RotatingFrame
```
