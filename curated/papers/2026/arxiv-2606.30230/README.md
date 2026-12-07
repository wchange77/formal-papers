# `arXiv:2606.30230` — A Distributionally Robust Framework for Learned Reconstructions in Inverse Problems

Formalization in Lean 4 (`v4.36.0`, `module` system, standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`) of the theoretical results in Sections 2–5 and
Appendices B–C of:

> **Floor van Maarschalkerwaart, Subhadip Mukherjee, Christoph Brune, and Marcello Carioni**,
> *A Distributionally Robust Framework for Learned Reconstructions in Inverse Problems*
> (`arXiv:2606.30230`, June 2026; `main.tex`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *A Distributionally Robust Framework for Learned Reconstructions in Inverse Problems*
- **Author(s)**: Floor van Maarschalkerwaart, Subhadip Mukherjee, Christoph Brune, Marcello Carioni
- **Copyright**: Copyright © 2026 Floor van Maarschalkerwaart, Subhadip Mukherjee, Christoph Brune, Marcello Carioni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.30230 (`arXiv:2606.30230`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All mathematical definitions, lemmas, propositions, theorems, corollaries,
  examples, and structural remarks in Sections 2–5 and Appendices B–C of `arXiv:2606.30230`
  (`Sections/{Model,Strong_duality,Duality_proof,Proofs_sec3,Regularization,App_conditional_wass,Comparison_methods}.tex`).
- **Out of scope**:
  - The non-compact / semicontinuous duality extension noted without proof in the
    strong-duality remark (`Sections/Strong_duality.tex`, lines 74–76; its compact
    Euclidean subset specialization is formalized in `RegularizationBounds.lean`).
  - Empirical Sinkhorn DRO training algorithms, neural network architectures, and numerical
    experiments in Section 6 (`Sections/Applications.tex`) and Appendix A
    (`Sections/Additional_ex.tex`).

## Module Architecture (`6` Submodules + Umbrella)

- Umbrella: `Papers/arxiv-2606.30230.lean`
1. `Papers/arxiv-2606.30230/Defs.lean`: Kernel pushforward `kernelPushforward`, admissible kernel
   family `IsKernelInFamily`, structured W-DRO ambiguity ball `structuredWdroBall`, primal value
   `structuredWdroPrimal` / `structuredWdroPrimalReal`, the four perturbation families
   (`xPerturbFamily`, `yPerturbFamily`, `condYGivenXFamily`, `condXGivenYFamily`), stochastic
   forward-operator kernel `condYGivenXKernel`, and additive Gaussian / Poisson noise sets with
   non-convexity and non-weak*-closedness proofs.
2. `Papers/arxiv-2606.30230/WeakDuality.lean`: Dual feasible set `dualFeasibleSet`, dual
   objective `structuredWdroDualObj` / `structuredWdroDualReal`, weak duality
   (`structuredWdroPrimal_le_structuredWdroDual`), Fenchel domain `strongDualityDomainB` with
   nonempty interior, decomposition set `dualDecompSet`, convex value `dualValueTheta`, and
   support-function divergence for non-positive functionals and signed measures.
3. `Papers/arxiv-2606.30230/StrongDuality.lean`: Joint composition-product family
   `kernelCompProdSet` with weak* closedness and compactness (`isClosed_kernelCompProdSet`),
   general strong duality (`structuredWdroPrimalReal_eq_structuredWdroDualReal`), primal
   attainment (`exists_mem_structuredWdroBall_expectedKernelLoss_eq`), and intended-domain
   non-vacuity witness `nondegenerate_strongDuality_witness`.
4. `Papers/arxiv-2606.30230/DualRepresentations.lean`: Explicit finite-dimensional dual
   representations for $P(S)$ (`structuredWdroPrimalReal_univ_eq_sInf`), $P(Y|X)$
   (`structuredWdroPrimalReal_condYGivenX_eq_sInf`), $P(X|Y)$
   (`structuredWdroPrimalReal_condXGivenY_eq_sInf`), and $P(X)$
   (`structuredWdroPrimalReal_xPerturb_eq_sInf`, deriving weak* continuity of $\mu_{Y|X}$ from
   weak* closedness via `continuous_kernel_of_isClosed_xPerturbFamily`), Dirac convex-hull
   saturation (`eq_univ_of_isClosed_convex_dirac_mem`), $P(Y|X)$ marginal characterization
   (`exists_condYGivenXKernel_kernelPushforward_eq`), and non-vacuity witnesses.
5. `Papers/arxiv-2606.30230/ConditionalWasserstein.lean`: Conditional cost `condTransportCostYX`,
   joint and conditional Wasserstein distances `condWassersteinJoint` / `condWasserstein`,
   measurable optimal coupling selection, conditional Wasserstein equivalence
   (`condWassersteinJoint_lt_top_iff`, `condWassersteinJoint_eq_condWasserstein`), strict
   inequality $W < W_{\mathrm{cond}}$ witness (`exists_transportCost_lt_condWasserstein`), and
   Section 5 comparison gap, diagonal forward operator, and Tikhonov deconvolution multiplier
   bounds.
6. `Papers/arxiv-2606.30230/RegularizationBounds.lean`: Explicit quadratic worst-case risk bounds
   for $P(S)$, $P(Y|X)$, Blanchet–Kang–Murthy conditional cost $c_{Y|X}$, and $P(X|Y)$ on both
   $\mathbb{R}^n \times \mathbb{R}^m$ and compact Euclidean subsets, together with the
   non-degenerate witness `nondegenerate_regularizationBounds_witness`.

## Source Correspondence

| Source item | Location | Formalized declarations | Module |
|:--- |:--- |:--- |:--- |
| Kernel pushforward & $\Omega_{K,c,\varepsilon}$ | `Model.tex:3–18` | `kernelPushforward`, `IsKernelInFamily`, `structuredWdroBall` | `Defs.lean` |
| Structured W-DRO primal (Definition 2.1) | `Model.tex:25–39` | `expectedKernelLoss`, `structuredWdroPrimal`, `structuredWdroPrimalReal` | `Defs.lean` |
| Perturbation classes & forward operator (Section 2.1) | `Model.tex:41–82` | `xPerturbFamily`, `yPerturbFamily`, `condYGivenXFamily`, `condXGivenYFamily`, `condYGivenXKernel` | `Defs.lean` |
| Full $P(Y \mid X)$ marginal property | `Model.tex:65` | `exists_condYGivenXKernel_kernelPushforward_eq` | `DualRepresentations.lean` |
| Gaussian & Poisson noise models (Example 2.1) | `Model.tex:85–95` | `gaussianNoiseCondSet`, `not_convex_gaussianNoiseCondSet`, `not_isClosed_gaussianNoiseCondSet`, `poissonNoiseCondSet`, `not_convex_poissonNoiseCondSet`, `not_isClosed_poissonNoiseCondSet` | `Defs.lean` |
| Dual feasible set $\Delta_{G,\ell,c}$ & objective $J$ | `Strong_duality.tex:15–18`, `Duality_proof.tex:10–14` | `dualFeasibleSet`, `structuredWdroDualObj`, `structuredWdroDualReal`, `structuredWdroDual` | `WeakDuality.lean` |
| Weak duality (Proposition 3.1) | `Strong_duality.tex:42–62` | `structuredWdroPrimal_le_structuredWdroDual`, `structuredWdroPrimalReal_le_structuredWdroDualReal` | `WeakDuality.lean` |
| Domain $B$, $D(g)$, $\Theta$, Fenchel lemmas | `Duality_proof.tex:20–109, 198–212` | `strongDualityDomainB`, `exists_mem_interior_strongDualityDomainB`, `dualDecompSet`, `dualValueTheta`, `iInf_coe_strongDual_apply_strongDualityDomainB_eq_bot` | `WeakDuality.lean` |
| Weak* closedness of $\Omega_K$ (Lemma B.3) | `Duality_proof.tex:145–187` | `kernelCompProdSet`, `convexComb_mem_kernelCompProdSet`, `isClosed_kernelCompProdSet`, `isCompact_kernelCompProdSet` | `StrongDuality.lean` |
| General strong duality (Theorem 3.1) | `Strong_duality.tex:66–71`, `Duality_proof.tex:238–321` | `exists_mem_structuredWdroBall_expectedKernelLoss_eq`, `structuredWdroPrimalReal_eq_structuredWdroDualReal`, `structuredWdroPrimal_eq_structuredWdroDual` | `StrongDuality.lean` |
| Explicit dual for $P(S)$ (Theorem 3.2) | `Strong_duality.tex:82–88`, `Proofs_sec3.tex:1–32` | `structuredWdroPrimalReal_univ_eq_sInf`, `structuredWdroPrimalReal_univ_eq_sInf_of_diag_zero` | `DualRepresentations.lean` |
| Explicit dual for $P(Y \mid X)$ (Theorem 3.3) | `Strong_duality.tex:120–161` | `mem_condYGivenXFamily_iff_exists_markovKernel`, `structuredWdroPrimalReal_condYGivenX_eq_sInf` | `DualRepresentations.lean` |
| Explicit dual for $P(X)$ (Theorem 3.4) | `Strong_duality.tex:163–170`, `Proofs_sec3.tex:34–73` | `continuous_kernel_of_isClosed_xPerturbFamily`, `structuredWdroPrimalReal_xPerturb_eq_sInf`, `structuredWdroPrimalReal_xPerturb_eq_sInf_of_continuous` | `DualRepresentations.lean` |
| Dirac convex-hull saturation remark | `Strong_duality.tex:174` | `eq_univ_of_isClosed_convex_dirac_mem` | `DualRepresentations.lean` |
| Explicit bound for $P(S)$ (Theorem 4.1) | `Regularization.tex:7–28` | `quadLoss_sub_mul_jointCost_le`, `sInf_lambda_mul_add_div`, `structuredWdroPrimalReal_joint_le`, `sInf_structuredWdroPrimalReal_joint_le`, `*_euclideanSubset` | `RegularizationBounds.lean` |
| Explicit bound for $P(Y \mid X)$ (Theorem 4.2) | `Regularization.tex:56–90` | `quadLoss_sub_mul_condYXCost_le`, `structuredWdroPrimalReal_condYX_le`, `sInf_structuredWdroPrimalReal_condYX_le`, `*_euclideanSubset` | `RegularizationBounds.lean` |
| Conditional cost $c_{Y \mid X}$ equivalence | `Regularization.tex:120–127` | `bkmCondWdroBall`, `bkmCondWdroBall_eq_structuredWdroBall`, `bkm_condCost_primal_le`, `sInf_bkm_condCost_primal_le`, `*_euclideanSubset` | `RegularizationBounds.lean` |
| Conditional Wasserstein equivalence (Corollary 1) | `Regularization.tex:131–142`, `App_conditional_wass.tex:1–24` | `condTransportCostYX`, `condWassersteinJoint_lt_top_iff`, `condWassersteinJoint_eq_condWasserstein`, `*_euclideanSubset` | `ConditionalWasserstein.lean` |
| Ordering $W \le W_{\mathrm{cond}}$ & strict witness | `Regularization.tex:145` | `transportCost_sq_le_condWasserstein`, `exists_transportCost_lt_condWasserstein` | `ConditionalWasserstein.lean` |
| Explicit dual & bound for $P(X \mid Y)$ | `Regularization.tex:154–160` | `structuredWdroPrimalReal_condXGivenY_eq_sInf`, `quadLoss_sub_mul_condXYCost_le`, `structuredWdroPrimalReal_condXY_le`, `sInf_structuredWdroPrimalReal_condXY_le` | `DualRepresentations.lean`, `RegularizationBounds.lean` |
| Gap comparison, diagonal operator, Tikhonov bound (Section 5) | `Comparison_methods.tex:1–30` | `jointVsCondGap`, `condRiskBound_le_jointRiskBound`, `condRiskBound_lt_jointRiskBound`, `antitoneOn_jointVsCondGap_*`, `tendsto_jointVsCondGap_atTop`, `diagOp`, `diagInv`, `norm_diagInv`, `tikhonovMultiplier_le` | `ConditionalWasserstein.lean` |
