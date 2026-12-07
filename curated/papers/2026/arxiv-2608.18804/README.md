# Formalization of `arXiv:2608.18804v1`

## Source & Attribution

- **Title**: *Simple Verification and Implementation of Observer Error Dynamics Linearization: A Pascal's Triangle--Hessian Matrix Criterion*
- **Author(s)**: Xu Haotian, Xinquan Shao, Liu Shuai
- **Copyright**: Copyright © 2026 Xu Haotian, Xinquan Shao, Liu Shuai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18804 (`arXiv:2608.18804v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, and examples compiled in
`FMCF_arXiv.tex` (`arXiv:2608.18804v1`) are formalized inside
`namespace Papers.arxiv_2608_18804` using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero additional axioms or megatheorems. In particular, the local commuting-frame
rectification theorem cited in Appendix B (`VectorField.exists_commutingFrameRectification` in
`PaperLib/Geometry/Manifold/CommutingFrameRectification.lean`) is proved unconditionally from
the Frobenius theorem and inverse function theorem.

Four localized statement discrepancies in `arXiv:2608.18804v1` are repaired in the main theorems and
documented with compiling formal counterexamples under `## Formalization Notes` below
(`FMCF_arXiv.tex:663`, `798–800`, `888–890`, and `1128`).

- **Section 2 & Appendix A (`Defs.lean`, `GeneralSystemOCF.lean`)**: Lie derivatives,
  observability codistribution full-rank condition, Observer Canonical Form (OCF), and Lemma 1
  (`lem:ocf`).
- **Section 3.1–3.2 (`SingleOutputOperators.lean`, `SingleOutputMain.lean`,
  `SingleOutputOcf.lean`)**: Single-output Pascal--Hessian condition (`def:PH`), total derivative
  operator calculus (Lemmas 2 and 3, `lem-1` and `lem-D`), explicit path-integral generators
  `B_0, \dots, B_{n-1}` (`eq:B0`, `eq:Br`), Theorem 1 (`thm:PH`), and explicit global and local
  FMS-to-OCF diffeomorphisms and vector-field pushforwards.
- **Section 3.3 & Appendix B (`LieBracketEquiv.lean`, `GeneralSystemOCF.lean`)**: Theorem 4
  (`thm:Lie_PH_equiv`, pairwise commuting Lie brackets `[\tau_i, \tau_j] = 0` iff Pascal--Hessian),
  Lemma 5 (`lem:straightening`), and Theorem 2 (`thm:gene`, OCF transformability iff local
  observability coordinate transformation yields a Pascal--Hessian observer form).
- **Section 4 & Appendix C (`MultiOutputOperators.lean`, `MultiOutputMain.lean`,
  `MultiOutputOcf.lean`, `MultiOutputPoincare.lean`, `MultiOutputLocalFms.lean`,
  `MultiOutputLieBracket.lean`, `MultiOutputLieBracketEquiv.lean`, `MultiOutputObsChart.lean`,
  `MultiOutputGeneralOCF.lean`)**: Multi-output equal-observability-index (`n = \omega v`) total
  derivative calculus (Lemma 4, `lem:D-multi`), Poincaré-lemma gradient criterion and full Theorem 3
  (`thm:PHm`, `FMS-MO` iff `PH:MO` iff `IsTransformableToMultiOCF`), Kronecker-structured
  multi-output OCF pushforward, multi-output Lie-bracket commuting-frame equivalence, and repaired
  Appendix C OCF equivalence (`lem_multi_ocf_iff_observability_and_commuting`, `app3`).
- **Section 5 (`ExamplesSingle.lean`, `ExamplesMulti.lean`, `ExamplesMultiOcf.lean`,
  `ErrataCounterexamples.lean`)**: Fourth-order single-output numerical example including the exact
  recursive Lie-bracket frame `τ₁, ..., τ₄` and error-dynamics cancellation (Section 5.1),
  sixth-order three-output spacecraft relative motion system in ROCS coordinates with smooth
  FMS realization on regular orbital subdomains, Kronecker OCF pushforward, and specialization of
  Theorem 3 and Appendix C (Section 5.2), plus compiling counterexamples and repaired uniqueness
  witnesses for all four localized source notes below.

## Module Map

- `Papers/arxiv_2608_18804.lean`: root export module for the formalization.
- `Papers/arxiv_2608_18804/Defs.lean`: core coordinate, Lie-derivative, operator, OCF, and
  Pascal--Hessian definitions (`namespace Papers.arxiv_2608_18804`).
- `Papers/arxiv_2608_18804/SingleOutputOperators.lean`: Lemmas 2–3 (`iterTotalDeriv_depends_on_prefix`,
  `partialCoord_iterTotalDeriv`), binomial Hessian identities, and smoothness of integral generators.
- `Papers/arxiv_2608_18804/SingleOutputMain.lean`: Theorem 1 (`thm_pascalHessian_iff_fullyMeasured`)
  and explicit integral decomposition (`pascalHessian_decomposition_eq`).
- `Papers/arxiv_2608_18804/SingleOutputOcf.lean`: explicit inverse (`fmsToOcfInvCoord`), global
  and local FMS-to-OCF diffeomorphisms (`fmsToOcfHomeomorph`, `exists_fmsToOcfLocalHomeomorph`),
  and OCF pushforward (`fmsToOcf_pushforward_eq`).
- `Papers/arxiv_2608_18804/LieBracketEquiv.lean`: Theorem 4 (`thm_lieBracket_commute_iff_pascalHessian`).
- `Papers/arxiv_2608_18804/GeneralSystemOCF.lean`: local observability chart
  (`exists_obsTransform_chart`), Lemma 1 (`lem_ocf_iff_observability_and_commuting`), and
  Theorem 2 (`thm_general_system_ocf_iff_pascalHessian`).
- `Papers/arxiv_2608_18804/MultiOutputOperators.lean`: multi-output section/projection calculus,
  Lemma 4 (`partialCoord_iterMultiTotalDeriv`, `secondPartialCoord_iterMultiTotalDeriv`), and
  necessity direction of Theorem 3 (`satisfiesMultiPascalHessian_of_fms`).
- `Papers/arxiv_2608_18804/MultiOutputMain.lean`: multi-output path-integral generators `B_{k,r}`,
  curl-free Poincaré identity, and `FMS-MO` ↔ `PH:MO` equivalence in Theorem 3
  (`thm_multiPascalHessian_iff_multiFullyMeasured`).
- `Papers/arxiv_2608_18804/MultiOutputOcf.lean`: Appendix C multi-output FMS-to-OCF coordinate
  transformation and Kronecker OCF pushforward (`multiFmsToOcf_transform`,
  `exists_multiFmsToOcfLocalHomeomorph`, `thm_multiPascalHessian_ocf_transform`).
- `Papers/arxiv_2608_18804/MultiOutputPoincare.lean`: ball-local Poincaré gradient lemma
  (`exists_gradient_ball_of_curlFree`) and local `ContDiffOn` Lemma 4
  (`partialCoord_iterMultiTotalDeriv_on`).
- `Papers/arxiv_2608_18804/MultiOutputLocalFms.lean`: ball-local multi-output FMS decomposition
  (`exists_local_multi_fms_decomposition_of_pascalHessian`) without intersecting the canonical section.
- `Papers/arxiv_2608_18804/MultiOutputLieBracket.lean`: multi-output recursive Lie-bracket vector
  fields (`multiObserverTauVec`, `multiGeneralTauVec`), repaired `n × n` linear system uniqueness
  (`multiGeneralTauVec_zero_spec`, `multiGeneralTauVec_zero_unique`), linear independence, and
  forward commuting-bracket proof.
- `Papers/arxiv_2608_18804/MultiOutputLieBracketEquiv.lean`: multi-output observer Lie-bracket
  commuting-frame equivalence (`thm_multiObserver_lieBracket_commute_iff_pascalHessian`).
- `Papers/arxiv_2608_18804/MultiOutputObsChart.lean`: local multi-output observability chart
  (`exists_multiObsTransform_chart`), conjugation to observer form, `multiGeneralTauVec` pushforward,
  Kronecker OCF triangularity, and frame pullback (`multi_pullback_ocf_frame_eq_observerTauVec`).
- `Papers/arxiv_2608_18804/MultiOutputGeneralOCF.lean`: repaired Appendix C OCF equivalence
  (`lem_multi_ocf_iff_observability_and_commuting`), full Theorem 3 OCF characterization
  (`thm_multiObserver_ocf_iff_pascalHessian`, `thm_multiPascalHessian_iff_fms_and_ocf`), and
  general multi-output Pascal--Hessian OCF criterion (`thm_general_multi_system_ocf_iff_pascalHessian`).
- `Papers/arxiv_2608_18804/ExamplesSingle.lean`: Section 5.1 fourth-order single-output example
  (Hessian, Pascal--Hessian verification, `B_r`, OCF diffeomorphism, recursive frame
  `observerTauVec`, `exampleSingle_observer_error_dynamics`, and
  `erratum_exampleSingleTau_counterexample`).
- `Papers/arxiv_2608_18804/ExamplesMulti.lean`: Section 5.2 spacecraft relative motion dynamics,
  regular orbital domains, `SatisfiesMultiPascalHessian`, exact Coriolis generators `B_{k,r}`,
  and FMS decomposition (`spacecraftP_fms_decomposition`).
- `Papers/arxiv_2608_18804/ExamplesMultiOcf.lean`: Section 5.2 smooth FMS realization
  (`spacecraftP_isFullyMeasured_safe`, `spacecraftP_isFullyMeasured_star`), Kronecker OCF
  pushforward (`spacecraftP_kroneckerOcf_pushforward`), Theorem 3 / Appendix C specialization
  (`spacecraftP_star_thm3_and_ocf`), and `multiOcf_observer_error_dynamics`.
- `Papers/arxiv_2608_18804/ErrataCounterexamples.lean`: compiling counterexamples and repaired
  witnesses for Section 4 (`erratum_printedBlockStart_counterexample`), Section 5.2
  (`erratum_spacecraftB1_counterexample`), and Appendix C
  (`erratum_appC_sameIndexComm_counterexample`, `erratum_appC_sameIndexComm_not_multiOCF`,
  `erratum_appC_underdeterminedTau_counterexample`, `erratum_appC_repaired_tau_unique`).
- `PaperLib/Geometry/Manifold/CommutingFrameRectification.lean`: reusable local simultaneous
  flow-box theorem (`VectorField.exists_commutingFrameRectification`), constant-frame case, and
  sharpness counterexamples.

## Formalization Notes

Four localized statement discrepancies in the compiled source preprint
`FMCF_arXiv.tex` (`arXiv:2608.18804v1`) are repairable and
accompanied by compiling counterexamples proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2608_18804/`.

### 1. Block-start index formula in Section 4 (`FMCF_arXiv.tex:663`, `arXiv:2608.18804v1`)

- **Printed statement**: For a multi-output system of dimension $n = \omega v$ with $\omega$
  outputs each having observability index $v$, the coordinate transformation
  $x_{s_i + j} = L_f^j h_i(\chi)$ ($i = 1, \dots, \omega$, $j = 0, \dots, v - 1$) is printed with
  $s_i = (v - 1) i + 1$.
- **Discrepancy**: Setting $v = 3$ and $\omega = 3$ ($n = 9$), the printed formula gives
  $s_1 = (3 - 1) \cdot 1 + 1 = 3 \neq 1$ and $s_2 = (3 - 1) \cdot 2 + 1 = 5$. Thus the first
  coordinate block $\{x_3, x_4, x_5\}$ overlaps the second block starting at $x_5$, leaves
  $x_1, x_2$ unindexed, and disagrees with the paper's own calculation at `FMCF_arXiv.tex:709`
  (where $i = 5, v = 3$ gives $a(5) = \lceil 5/3 \rceil = 2$ and $\hat{i} = 5 - s_{a(5)} = 1$,
  requiring $s_2 = 4$) and Figure `moyanghui.pdf` (partitioning $9 \times 9$ blocks at $1, 4, 7$).
- **Repair**: Use $s_i = v(i - 1) + 1$ ($i = 1, \dots, \omega$), or `multiBlockStart v a = v * a` in
  0-based indexing (`Defs.lean`), matching both `FMCF_arXiv.tex:709` and the Section 5.2 system
  ($v = 2, \omega = 3$).
- **Formal counterexample**: `Papers.arxiv_2608_18804.paperPrintedBlockStart` and
  `Papers.arxiv_2608_18804.erratum_printedBlockStart_counterexample` in
  `ErrataCounterexamples.lean`.

### 2. Frobenius vector fields $\tau_3, \tau_4$ in Section 5.1 (`FMCF_arXiv.tex:798–800`, `arXiv:2608.18804v1`)

- **Printed statement**: For $\dot{x} = f_p(x) = \mathrm{col}\{x_2, x_3, x_4, p(x)\}$ with
  $p(x) = x_1 x_3 + x_1 x_4 + x_2^2 + 3 x_2 x_3 + x_1^3$ and $h(x) = x_1$, the recursion
  $\tau_{k+1} = [\tau_k, f_p]$ from $\tau_1 = \mathrm{col}\{0, 0, 0, 1\}$ is printed as
  $\tau_3 = \mathrm{col}\{0, 0, x_1, x_1 + 2 x_2 + x_1^2\}$ and
  $\tau_4 = \mathrm{col}\{0, 0, x_1 + x_2 + x_1^2, 2 x_1^2 + 3 x_1 x_2 + x_1^3 - x_2 - 2 x_3\}$.
- **Discrepancy**: By $[\tau_k, f_p] = D f_p \cdot \tau_k - D\tau_k \cdot f_p$
  (`FMCF_arXiv.tex:215`), $\tau_3 = \mathrm{col}\{0, 1, x_1, x_1 + 2 x_2 + x_1^2\}$ has second
  component $1 \neq 0$, and
  $\tau_4 = \mathrm{col}\{1, x_1, x_1 + x_2 + x_1^2, 2 x_1^2 + 3 x_1 x_2 + x_1^3 + x_2 + x_3\}$ has
  first two components $1, x_1$ and $+x_2 + x_3$ in the fourth coordinate. Because the printed
  $\tau_1, \dots, \tau_4$ all vanish in their first two coordinates, they are everywhere linearly
  dependent on $\mathbb{R}^4$.
- **Repair**: Use the exact recursive vectors `observerTauVec_exampleSingleP_two` and
  `observerTauVec_exampleSingleP_three`, which commute pairwise (`exampleSingleP_tau_commute`) and
  are everywhere linearly independent (`exampleSingleP_tau_linearIndependent`).
- **Formal counterexample**: `Papers.arxiv_2608_18804.paperPrintedExampleSingleTau` and
  `Papers.arxiv_2608_18804.erratum_exampleSingleTau_counterexample` in `ExamplesSingle.lean`.

### 3. Coriolis injection terms $B_{k,1}(y)$ in Section 5.2 (`FMCF_arXiv.tex:888–890`, `arXiv:2608.18804v1`)

- **Printed statement**: For the sixth-order, three-output spacecraft relative motion system
  $p_k(\rho, v) = -\frac{1}{m}(\mathbf{C}(\omega_n) v)_k - \frac{1}{m}\mathbf{N}_k(\rho, \omega_n, R_e)$
  with $\omega_n = \sqrt{GM / R_e^3} > 0$, $m > 0$, and output $y = \rho$, the text states
  $B_{k,1}(y) = 0$ and $\alpha_{k,1} = B_{k,1}(y) = 0$ for all $k = 1, 2, 3$.
- **Discrepancy**: By Theorem 3 (`FMCF_arXiv.tex:717`),
  $B_{k,1}(y) = \sum_{j=1}^3 \int_0^{y_j} \frac{\partial p_k}{\partial v_j}(\mathbf{y}_j, 0)\,\mathrm{d}s$.
  From the Coriolis matrix $\mathbf{C}(\omega_n)$ (`FMCF_arXiv.tex:859–863`),
  $\frac{\partial p_1}{\partial v_2} = \frac{2\omega_n}{m} > 0$ and
  $\frac{\partial p_2}{\partial v_1} = -\frac{2\omega_n}{m} < 0$, yielding
  $B_{1,1}(y) = \frac{2\omega_n}{m} y_2 \neq 0$ ($y_2 \neq 0$),
  $B_{2,1}(y) = -\frac{2\omega_n}{m} y_1 \neq 0$ ($y_1 \neq 0$), and $B_{3,1}(y) = 0$. No
  representation $p_1(x) = B_{1,0}(\rho)$ with $B_{k,1} = 0$ can hold on
  `spacecraftOrbitalDomain R_e`.
- **Repair**: Retain $\alpha_{1,1}(y) = \frac{2\omega_n}{m} y_2$,
  $\alpha_{2,1}(y) = -\frac{2\omega_n}{m} y_1$, and $\alpha_{3,1}(y) = 0$
  (`multiPascalHessianB_spacecraftP_one_{zero,one,two}` in `ExamplesMulti.lean`), together with the
  FMS-to-OCF shift $z_{k,1} = v_k - B_{k,1}(\rho)$ (`spacecraftFmsToOcfCoord` in
  `ExamplesMultiOcf.lean`), satisfying `spacecraftP_kroneckerOcf_pushforward`.
- **Formal counterexample**: `Papers.arxiv_2608_18804.erratum_spacecraftB1_counterexample` in
  `ErrataCounterexamples.lean`.

### 4. Multi-output OCF conditions in Appendix C (`FMCF_arXiv.tex:1128`, `arXiv:2608.18804v1`)

- **Printed statement**: For a $\omega$-output system of dimension $n = \omega v$ with equal
  observability index $v$, line 1128 states that OCF transformability is equivalent to full
  observability rank together with $[\tau_{ik}, \tau_{jk}] = 0$ for all $i, j = 1, \dots, \omega$
  and $k = 1, \dots, v$, where $\tau_{i1}$ solves
  $\langle \mathrm{d}L_f^\ell h_i(\chi), \tau_{i1} \rangle = \delta_{\ell, v-1}$.
- **Discrepancy**: Two indices are omitted in line 1128:
  1. Restricting involutivity to equal second indices $[\tau_{ik}, \tau_{jk}] = 0$ omits
     cross-level brackets $[\tau_{ik}, \tau_{jm}] = 0$ ($k \neq m$). For $\omega = 1, v = 2, n = 2$
     with $f_p(\chi) = [\chi_2, \chi_2^2]^\top$ and $h(\chi) = \chi_1$, full observability rank
     holds everywhere and $[\tau_{1k}, \tau_{1k}] = 0$ trivially, yet
     $[\tau_{11}, \tau_{12}] = [0, 2]^\top \neq 0$, $\partial_2^2 p = 2 \neq 0$, and the system is
     not transformable into single- or multi-output OCF.
  2. Writing $\langle \mathrm{d}L_f^\ell h_i(\chi), \tau_{i1} \rangle = \delta_{\ell, v-1}$ without
     cross-channel orthogonality against $\mathrm{d}L_f^\ell h_m(\chi)$ ($m \neq i$) leaves
     $\tau_{i1}$ underdetermined when $\omega \ge 2$: for $\omega = 2, v = 1, n = 2$ with $f = 0$
     and $h_i(\chi) = \chi_i$, the single-channel equation admits
     $\tau_{11}'(\chi) = [1, \chi_2]^\top$, which fails to commute with $\tau_{21}(\chi) = [0, 1]^\top$.
- **Repair**: Require pairwise commutativity $[\tau_{ik}, \tau_{jm}] = 0$ across all
  $i, j = 1, \dots, \omega$ and $k, m = 1, \dots, v$, with $\tau_{i1}$ uniquely determined by the
  full $n \times n$ linear system
  $\langle \mathrm{d}L_f^\ell h_m(\chi), \tau_{i1} \rangle = \delta_{m, i}\,\delta_{\ell, v-1}$
  ($m = 1, \dots, \omega$, $\ell = 0, \dots, v - 1$), formalized in `multiGeneralTauVec_zero_spec`,
  `multiGeneralTauVec_zero_unique` (`MultiOutputLieBracket.lean`), and
  `lem_multi_ocf_iff_observability_and_commuting`, `thm_multiObserver_ocf_iff_pascalHessian`
  (`MultiOutputGeneralOCF.lean`).
- **Formal counterexamples**: `Papers.arxiv_2608_18804.erratum_appC_sameIndexComm_counterexample`,
  `Papers.arxiv_2608_18804.erratum_appC_sameIndexComm_not_multiOCF`,
  `Papers.arxiv_2608_18804.erratum_appC_underdeterminedTau_counterexample`, and
  `Papers.arxiv_2608_18804.erratum_appC_repaired_tau_unique` in `ErrataCounterexamples.lean`.
