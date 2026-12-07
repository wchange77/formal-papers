# Formalization of arXiv:2404.06849 — *Higher Order Lipschitz Sandwich Theorems*

- **Paper**: Terry Lyons and Andrew D. McLeod, *Higher Order Lipschitz Sandwich Theorems* ([arXiv:2404.06849](https://arxiv.org/abs/2404.06849))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv-2404.06849.lean` (`Papers.arxiv_2404_06849`)
- **Layer architecture**: Built directly on `Mathlib` (Layer 1), `TauCeti` (Layer 2), and `PaperLib` (Layer 3), reusing `PiTensorProduct`, `Seminorm.Pre`, `TensorPower.mulEquiv`, `Metric.IsCover`, `Metric.coveringNumber`, `Metric.packingNumber`, `EuclideanSpace.volume_ball`, and `PaperLib.LinearAlgebra.PiTensorProduct.Submultiplicativity`.

## Formalization Notes

None.

All definitions, lemmas, propositions, theorems, and corollaries in `main.tex` (*Higher Order Lipschitz Sandwich Theorems*, Terry Lyons and Andrew D. McLeod) are mathematically true as stated and are formalized at full strength (in fact generalizing several results by omitting unused completeness and closedness assumptions).

### Editorial / Proof-Step Typographical Notes (Non-Mathematical)

The following minor clerical typos occur inside informal proofs or remarks in `main.tex` and require no repair hypotheses in any theorem statement:

1. **Remarks 4.4 (lines 2162–2165) and 4.8 (lines 2505–2508)**: The narrative writes *"Choose distinct points $x_1, \ldots, x_m \in [0, 1]^d$. Then ... $[0, 1]^d \subset \bigcup_{j=1}^m \overline{B}^d(x_j, \delta_0)$"*, meaning there *exist* at most $m$ points forming a $\delta_0$-cover (e.g., any minimal cover of size $N \le m$), not arbitrary distinct points. The formalized theorems `SteinJet.lipschitz_sandwich_unitCube_explicit` and `SteinJet.pointwise_lipschitz_sandwich_unitCube_explicit` state the valid existential conclusion.
2. **Section 3 & Section 4 minor index/label typos**:
   - Remark 3.3 (line 1532): writes $\phi_{[q]}$ instead of $\varphi_{[q]}$.
   - Remark 3.12 (line 1830): cross-references Theorem 3.8 instead of Theorem 3.11.
   - Remark 3.15 (line 1885) and Remark 4.6 (line 2378): write $\mathcal{L}(V^{\otimes l}; W)$ instead of $\mathcal{L}(V^{\otimes j}; W)$.
   - Corollary 4.5 (lines 2352 and 2615): writes $\mathcal{L}(V^{\otimes s}; W)$ instead of $\mathcal{L}(V^{\otimes i}; W)$.
   - Remark 4.8 (line 2541): writes $\psi^{(0)}, \ldots, \psi^{(k)}$ instead of $\psi^{(0)}, \ldots, \psi^{(l)}$.
3. **Section 6 proof typos**:
   - Eq. (6.11) (line 3459): writes upper limit $n - l$ instead of $m - l$.
   - Eq. (6.19) (line 3727): writes $\frac{1}{(k - j)!}$ instead of $\frac{1}{j!}$.
4. **Section 7 proof typos**:
   - Proof of Lemma 7.1: line 4239 writes $F^{(s)}(p)$ instead of $F^{(l+s)}(p)$; line 4283 writes $\mathrm{dist}(x, p)^\rho$ instead of $\mathrm{dist}(x, p)^{\rho - l}$.
   - Lines 4374–4395 (proof of Lemma 7.2): write $x \in \Sigma$ and $\mathrm{dist}(x, p)$ instead of $x \in \Gamma$ and $\mathrm{dist}(x, z)$.
   - Lines 5023, 5228, 5257, 5306, 5318 (proof of Lemma 7.3): line 5023 writes $\overline{B}_V(p, \delta)$ instead of $\overline{B}_V(z, \delta)$; line 5257 cites condition `(IV)` instead of `(V)`; and lines 5228, 5306, 5318 have minor summation upper-index off-by-one typos (`t - 1` / `t` vs `t - 2` / `t - 1`), while the $\mathbf{X}_t(\delta)$ formula and recurrence are exact. In addition, at the boundary case $\theta = q + 1$, the bound follows directly from Claim 7.5 without invoking Lemma 7.2 (which requires $\theta < q + 1$).
5. **Section 9 & Section 10 proof typos**:
   - Section 9 (line 6007): writes upper limit $k - (q + 1)$ instead of $k - (q + 1) - 1$ in the $\mathcal{E}$ upper-bound estimate; the resulting geometric-series bound holds unchanged.
   - Section 10 Claim 10.1: line 6365 writes $(y - x)^{\otimes j}$ for $(y - x)^{\otimes s}$; line 6399 omits $\frac{1}{s!}$; line 6562 writes $\mathcal{L}(V^{\otimes l}; W)$ for $\mathcal{L}(V^{\otimes (l+s)}; W)$; line 6574 writes $F^{(l+u+s)}(z_j)$ for $F^{(l+u+s)}(z_i)$; line 6706 writes $\hat{R}^\varphi_l$ for $\hat{R}^F_l$.

## Source & Attribution

- **Title**: *Higher Order Lipschitz Sandwich Theorems*
- **Author(s)**: Terry Lyons, Andrew D. McLeod
- **Copyright**: Copyright © 2024 Terry Lyons, Andrew D. McLeod (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06849 (`arXiv:2404.06849`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Highlights

1. **Natural generality beyond Banach spaces and closed subsets**:
   - Admissible tensor norms, symmetric continuous linear maps, Stein–Whitney `Lip(γ, S, W)` jets, remainder estimates, Lipschitz nesting, local bounds, and all three Lipschitz Sandwich Theorems (Pointwise, Single-Point, and Global) are formalized on arbitrary real normed spaces `V, W` (without `[CompleteSpace]`) and arbitrary subsets `S : Set V` (without `IsClosed S` or `S.Nonempty` where unused).
   - Remainder estimates and Lipschitz nesting handle both bounded and unbounded domains cleanly via `Metric.ediam` and `Bornology.IsBounded`, avoiding Mathlib's `Metric.diam = 0` default on unbounded sets.
2. **Canonical Layer 1–3 carriers & complete APIs**:
   - Tensor powers use `⨂[ℝ]^n V` with degree-`n` seminormed carriers `(ν n).Pre` (`Seminorm.Pre`), avoiding typeclass diamonds with Mathlib's projective seminorm.
   - Compact-set corollaries and Euclidean `[0, 1]^d` volume bounds build directly on Mathlib's `Metric.coveringNumber`, `Metric.packingNumber`, `Metric.minimalCover`, and `EuclideanSpace.volume_ball`.
   - Every major theorem, sharpness remark, and counterexample is backed by explicit witnesses, including a joint-hypothesis non-vacuity witness on `[0, 1]^2` with the Hilbert tensor-power norm (`SteinJet.lipschitz_sandwich_unitCube_witness`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Abstract (lines 487–499) | `LipschitzSandwich.lean` | `SteinJet.lipschitz_sandwich_abstract_coincide` |
| Sec. 2, Def. 2.1, Eqs. (2.1)–(2.7) (lines 842–1008) | `AdmissibleTensorNorm.lean` | `TensorPower.IsAdmissibleNorm`, `TensorPower.projectiveSeminorm`, `TensorPower.injectiveSeminorm`, `TensorPower.hilbertSeminorm`, `TensorPower.IsAdmissibleNorm.injectiveSeminorm_le`, `TensorPower.IsAdmissibleNorm.le_projectiveSeminorm` |
| Sec. 2, Eq. (2.11) (lines 1009–1130) | `SymmetricCLM.lean` | `ContinuousLinearMap.IsSymmetricTensorPower`, `TensorPower.SymmetricCLM`, `TensorPower.SymmetricCLM.norm_eq_sSup_unit_sphere` |
| Sec. 2, Def. 2.2, Eqs. (2.8)–(2.14) (lines 1013–1372) | `SteinJetCore.lean`, `SteinLip.lean`, `SteinJet.lean` | `SteinJet`, `SteinJet.taylorRemainder`, `SteinJet.proposalPoly`, `SteinJet.IsSteinLipWith`, `SteinJet.IsSteinLip`, `SteinJet.steinLipNorm`, `SteinLipSpace`, `SteinJet.continuous_evalZero`, `SteinJet.hasFDerivAt_of_mem_interior`, `SteinJet.norm_proposalPoly_sub_le` |
| Sec. 3 & 10, Thm. 3.1 (Lipschitz Sandwich Theorem) & Rmks. 3.3, 3.4 | `LipschitzPatching.lean`, `LipschitzSandwich.lean` | `SteinJet.patchingTheta`, `SteinJet.patchingEps0`, `SteinJet.steinLipNorm_trunc_le_of_local_cover`, `SteinJet.sandwichDelta0`, `SteinJet.sandwichEps0`, `SteinJet.lipschitz_sandwich_of_constants`, `SteinJet.lipschitz_sandwich`, `SteinJet.lipschitz_sandwich_self`, `SteinJet.lipschitz_sandwich_zero_right` |
| Sec. 3 & 9, Thm. 3.8 (Single-Point Lipschitz Sandwich Theorem) & Rmk. 3.10 | `SinglePointSandwich.lean` | `SteinJet.singlePointDelta0`, `SteinJet.single_point_lipschitz_sandwich_of_delta0`, `SteinJet.single_point_lipschitz_sandwich`, `SteinJet.single_point_lipschitz_sandwich_zero_right` |
| Sec. 3 & 8, Thm. 3.11 (Pointwise Lipschitz Sandwich Theorem) & Rmks. 3.14–3.16 | `PointwiseSandwich.lean` | `SteinJet.pointwiseDelta0`, `SteinJet.pointwiseDelta0_le_one`, `SteinJet.pointwiseDelta0_antitone`, `SteinJet.pointwise_lipschitz_sandwich`, `SteinJet.pointwise_lipschitz_sandwich_self`, `SteinJet.pointwise_lipschitz_sandwich_zero_right` |
| Sec. 3 & 10, Sharpness Counterexamples (Rmks. 3.5, 3.6, 3.7, Sec. 10 patching failure) | `CounterexamplesAndCovering.lean` | `SteinJet.pointwise_close_not_implies_steinLipNorm_close`, `SteinJet.lipschitz_sandwich_false_at_eq_order`, `SteinJet.lipschitz_sandwich_false_with_fixed_eps0`, `SteinJet.local_steinLipNorm_not_patch_global` |
| Sec. 4, Cor. 4.1, Cor. 4.5, Rmks. 4.4 & 4.8 | `CounterexamplesAndCovering.lean`, `PointwiseSandwich.lean`, `LipschitzSandwich.lean` | `SteinJet.unitCube_packingNumber_le`, `SteinJet.unitCube_coveringNumber_le`, `SteinJet.lipschitz_sandwich_compact`, `SteinJet.pointwise_lipschitz_sandwich_compact`, `SteinJet.lipschitz_sandwich_unitCube_explicit`, `SteinJet.pointwise_lipschitz_sandwich_unitCube_explicit` |
| Sec. 5, Lemma 5.1 (Remainder Term Estimates) | `RemainderEstimates.lean` | `SteinJet.remConstG`, `SteinJet.remConstH`, `SteinJet.norm_taylorRemainder_div_rpow_le_min_diam_remConstG`, `SteinJet.norm_taylorRemainder_trunc_div_rpow_le_min_diam_remConstH` |
| Sec. 6, Lemma 6.1 (Lipschitz Nesting) & Section 6 sharpness examples | `LipschitzNesting.lean` | `SteinJet.isSteinLip_trunc`, `SteinJet.steinLipNorm_le_nestingConstSameOrder`, `SteinJet.steinLipNorm_trunc_le_min_C1_C2`, `SteinJet.steinLipNorm_trunc_le_one_add_exp`, `SteinJet.nesting_sameOrder_sharp_example`, `SteinJet.nesting_lowerOrder_sharp_example` |
| Sec. 7, Lemmas 7.1, 7.2, 7.3 | `PointwiseEstimates.lean`, `LocalLipschitzBounds.lean` | `SteinJet.norm_taylorRemainder_le_dist_add`, `SteinJet.norm_deriv_le_growth_bound`, `SteinJet.steinLipNorm_restrict_closedBall_le`, `SteinJet.localBoundSeq`, `SteinJet.localBoundCalE`, `SteinJet.localBoundDeltaStar`, `SteinJet.steinLipNorm_trunc_restrict_closedBall_le_localBoundSeq_final`, `SteinJet.steinLipNorm_trunc_restrict_closedBall_le_of_zero`, `SteinJet.steinLipNorm_trunc_restrict_closedBall_le_calE` |

## Module Breakdown

| Module (`Papers/arxiv-2404.06849/...`) | Lines |
|:--- | ---: |
| `AdmissibleTensorNorm.lean` | 1,424 |
| `SymmetricCLM.lean` | 489 |
| `SteinJetCore.lean` | 569 |
| `SteinLip.lean` | 596 |
| `SteinJet.lean` | 787 |
| `RemainderEstimates.lean` | 651 |
| `LipschitzNesting.lean` | 854 |
| `PointwiseEstimates.lean` | 358 |
| `PointwiseSandwich.lean` | 363 |
| `LocalLipschitzBounds.lean` | 1,007 |
| `SinglePointSandwich.lean` | 544 |
| `LipschitzPatching.lean` | 608 |
| `CounterexamplesAndCovering.lean` | 646 |
| `LipschitzSandwich.lean` | 781 |
| Root umbrella `Papers/arxiv-2404.06849.lean` | 136 |
| **Total** | **9,813** |
