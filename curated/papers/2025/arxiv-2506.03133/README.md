# PoLAR: Polar-Decomposed Low-Rank Adapter Representation (`arXiv:2506.03133v1`)

Formalization in Lean 4 (`v4.36.0`, `module` system) of Kai Lion, Liang Zhang, Bingcong Li, and Niao He, *PoLAR: Polar-Decomposed Low-Rank Adapter Representation* (`arXiv:2506.03133v1`), inside `namespace Papers.arxiv_2506_03133`.

## Formalization Notes

This note records two mathematical discrepancies identified and repaired during the Lean 4 formalization of Kai Lion, Liang Zhang, Bingcong Li, and Niao He, *PoLAR: Polar-Decomposed Low-Rank Adapter Representation* (`arXiv:2506.03133v1`), together with minor proof-exposition slips handled in the formalization.

---

### 1. Reverse-Index Pairing in Orthogonal Complement Singular Values (`lemma.apdx.sin-cos`)

- **Source location**: `appendix/useful_facts_v1.tex:30-32, 50` (`\label{lemma.apdx.sin-cos}`, `arXiv:2506.03133v1`).
- **Compiled statement**: For $\mathbf{X} \in \mathsf{St}(m, r)$, $\mathbf{U} \in \mathsf{St}(m, r_A)$ with $r_A \le r$, and orthogonal complement $\mathbf{U}_\perp \in \mathbb{R}^{m \times (m - r_A)}$, setting $\mathbf{\Phi} = \mathbf{U}^\top \mathbf{X}$ and $\mathbf{\Omega} = \mathbf{U}_\perp^\top \mathbf{X}$, the lemma states that $\sigma_i^2(\mathbf{\Phi}) + \sigma_i^2(\mathbf{\Omega}) = 1$ holds for all $i \in \{1, 2, \ldots, r\}$ under decreasing singular-value ordering $\sigma_1 \ge \sigma_2 \ge \cdots \ge \sigma_r$ (`main.tex:138`).
- **Issue**: From $\mathbf{\Phi}^\top \mathbf{\Phi} + \mathbf{\Omega}^\top \mathbf{\Omega} = \mathbf{I}_r$, the matrices $\mathbf{\Phi}^\top \mathbf{\Phi}$ and $\mathbf{\Omega}^\top \mathbf{\Omega} = \mathbf{I}_r - \mathbf{\Phi}^\top \mathbf{\Phi}$ share eigenspaces, so the eigenvalues of $\mathbf{\Omega}^\top \mathbf{\Omega}$ are $1 - \sigma_i^2(\mathbf{\Phi})$. Because $x \mapsto 1 - x$ reverses order, sorting both spectra in nonincreasing order pairs $\sigma_i^2(\mathbf{\Phi})$ with $\sigma_{r + 1 - i}^2(\mathbf{\Omega})$ rather than $\sigma_i^2(\mathbf{\Omega})$ (in $0$-based indexing `k : Fin r`, $\sigma_k(\mathbf{\Phi})^2 + \sigma_{r - 1 - k}(\mathbf{\Omega})^2 = 1$).
- **Counterexample (`Papers.arxiv_2506_03133.erratum_sinCos_same_index_counterexample`)**: Take $m = 4$, $r = 2$, $r_A = 1$, $\mathbf{U} = [\mathbf{e}_0]$, $\mathbf{U}_\perp = [\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3]$, and $\mathbf{X} = [\mathbf{e}_0, \mathbf{e}_1]$. All hypotheses of `lemma.apdx.sin-cos` hold ($\mathbf{X} \in \mathsf{St}(4, 2)$, $\mathbf{U} \in \mathsf{St}(4, 1)$, $\mathbf{U}_\perp \in \mathsf{St}(4, 3)$, $\mathbf{U}\mathbf{U}^\top + \mathbf{U}_\perp\mathbf{U}_\perp^\top = \mathbf{I}_4$), yet $\sigma_0(\mathbf{\Phi}) = 1$ and $\sigma_0(\mathbf{\Omega}) = 1$, giving $\sigma_0(\mathbf{\Phi})^2 + \sigma_0(\mathbf{\Omega})^2 = 2 \neq 1$ and $\sigma_1(\mathbf{\Phi})^2 + \sigma_1(\mathbf{\Omega})^2 = 0 \neq 1$.
- **Adjusted formulation & downstream proofs**: Proved in `Papers.arxiv_2506_03133.singularValue_sq_add_compl_rev_eq_one` (`Papers/arxiv_2506_03133/MatrixFacts.lean`):
  $$\sigma_k(\mathbf{\Phi})^2 + \sigma_{r - 1 - k}(\mathbf{\Omega})^2 = 1 \quad \forall k \in \{0, \ldots, r - 1\}.$$
  Applying this repaired reverse-index identity at $k = r_A - 1$ (where $r - 1 - (r_A - 1) = r - r_A$) establishes all downstream misalignment monotonicity and convergence results (`asymPhi_minSingularValue_sq_mono_step`, `asymPsi_minSingularValue_sq_mono_step`, `symPhi_singularValue_sq_mono_step`, `thm.convergence`, and `thm.sym-op`).

---

### 2. Target Matrix Sign in Whitened-Data MSE Equivalence (`appdx:whitened-data`)

- **Source location**: `appendix/useful_facts_v1.tex:167-169` (`\label{appdx:whitened-data}`, `arXiv:2506.03133v1`).
- **Compiled statement**: For whitened feature matrix $\mathbf{D} \in \mathbb{R}^{n \times N}$ ($\mathbf{D}\mathbf{D}^\top = \mathbf{I}_n$), labels $\mathbf{A} \in \mathbb{R}^{m \times N}$, pretrained weight $\mathbf{W}_0 \in \mathbb{R}^{m \times n}$, and $\mathbf{\Lambda} = \mathbf{A}\mathbf{D}^\top$, line 167 correctly obtains
  $$L(\mathbf{X}, \mathbf{Y}) = \|(\mathbf{W}_0 + \mathbf{X}\mathbf{Y}^\top) - \mathbf{\Lambda}\|_{\mathsf{F}}^2 + c, \quad c = -\operatorname{Tr}(\mathbf{\Lambda}\mathbf{\Lambda}^\top) + \operatorname{Tr}(\mathbf{A}\mathbf{A}^\top),$$
  but lines 168–169 rewrite this as $\|\mathbf{X}\mathbf{Y}^\top - \mathbf{\Lambda}'\|_{\mathsf{F}}^2 + c$ with $\mathbf{\Lambda}' := \mathbf{W}_0 - \mathbf{\Lambda}$.
- **Issue**: Rearranging $(\mathbf{W}_0 + \mathbf{X}\mathbf{Y}^\top) - \mathbf{\Lambda} = \mathbf{X}\mathbf{Y}^\top - (\mathbf{\Lambda} - \mathbf{W}_0)$ shows that the target matrix is $\mathbf{\Lambda}' = \mathbf{\Lambda} - \mathbf{W}_0 = \mathbf{A}\mathbf{D}^\top - \mathbf{W}_0$, not $\mathbf{W}_0 - \mathbf{\Lambda}$.
- **Counterexample (`Papers.arxiv_2506_03133.erratum_whitenedData_sign_counterexample`)**: Taking $m = n = N = r = 1$ with $\mathbf{D} = [1]$, $\mathbf{W}_0 = [1]$, $\mathbf{X} = [1]$, $\mathbf{Y} = [1]$, and $\mathbf{A} = [0]$ satisfies $\mathbf{D}\mathbf{D}^\top = \mathbf{I}_1$, $\mathbf{\Lambda} = [0]$, $c = 0$, and $\mathbf{\Lambda}'_{\text{paper}} = \mathbf{W}_0 - \mathbf{\Lambda} = [1]$, yielding $\|(\mathbf{W}_0 + \mathbf{X}\mathbf{Y}^\top)\mathbf{D} - \mathbf{A}\|_{\mathsf{F}}^2 = 4 \neq 0 = \|\mathbf{X}\mathbf{Y}^\top - \mathbf{\Lambda}'_{\text{paper}}\|_{\mathsf{F}}^2 + c$.
- **Formalization**: Proved for both LoRA (`Papers.arxiv_2506_03133.whitenedLoRA_mse_eq_mf`) and PoLAR (`Papers.arxiv_2506_03133.whitenedPoLAR_mse_eq_mf`) with $\mathbf{\Lambda}' = \mathbf{A}\mathbf{D}^\top - \mathbf{W}_0$.

---

### 3. Minor Proof-Exposition Slips Handled in Formalization

1. **Implicit learning-rate nonnegativity (`0 ≤ η`)**: `main.tex:267` (`lem:increasing-alignment`), `appendix/proofs-asymmetric-mf.tex:104, 149` (`lemma.alignment-ascent`, `lemma.alignment-ascent-psi`), and `appendix/proofs-symmetric-mf.tex:110` (`lemma.alignment-ascent-sym`) write $\eta < 1$ with nonnegativity $0 \le \eta$ implicit from $\eta$ being a learning rate; we include `0 ≤ η` explicitly.
2. **Dimension condition typo in `lemma.residual-psi` proof**: `appendix/proofs-asymmetric-mf.tex:240` writes $2r_A \le m$ in the proof of `lemma.residual-psi` where the statement (`line 222`) correctly assumes $r_A \le n / 2$ ($2r_A \le n$).
3. **Symbol typo in `lemma.residual-sym` proof**: `appendix/proofs-symmetric-mf.tex:168` writes $\sigma_{r_B}^2(\mathbf{\Omega}_t)$ where Section C defines the orthogonal-complement projection as $\mathbf{\Psi}_t := \mathbf{U}_\perp^\top \mathbf{X}_t$ (`line 150`).

## Source & Attribution

- **Title**: *PoLAR: Polar-Decomposed Low-Rank Adapter Representation*
- **Author(s)**: Kai Lion, Liang Zhang, Bingcong Li, Niao He
- **Copyright**: Copyright © 2025 Kai Lion, Liang Zhang, Bingcong Li, Niao He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03133 (`arXiv:2506.03133v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Inventory

| Module | Contents & Scope |
|:--- |:--- |
| `Papers/arxiv_2506_03133.lean` | Top-level umbrella module re-exporting all seven formalization modules |
| `Papers/arxiv_2506_03133/Defs.lean` | Stable rank, row-direction normalization, Eq. `(1)` SVD expansion, Definition 1 (`def:polar`), PoLAR parameterization (`eq.polar-para`), Algorithm 1 (`alg.rgd`), Algorithm 3 (`alg.rgd-sym`), and Section 3 landing field (`eq.landing-field`, `alg:landing-lora`) |
| `Papers/arxiv_2506_03133/MatrixFacts.lean` | Appendix A matrix inequalities (`apdx.lemma.inverse`, `lemma.apdx.trace-lower-bound`, `apdx.lemma.aux888`), principal-angle singular value identity (`app:pabs`), repaired reverse-index sine–cosine identity (`lemma.apdx.sin-cos`) with counterexample, and repaired whitened-data MSE equivalence (`appdx:whitened-data`) with counterexample |
| `Papers/arxiv_2506_03133/GaussianStiefel.lean` | Polar projection measurability & `O(m)`-equivariance, Chikuse Stiefel Haar uniformity (`lemma.unitform-st`), Gaussian singular value tails (`lemma.largest-sigma`, `lemma.smallest-sigma`), and initial alignment probability bounds (`lemma.phi0`, `lemma.psi0`, `lemma.initialization`, `lemma.initialization-sym`) |
| `Papers/arxiv_2506_03133/AsymmetricDynamics.lean` | Appendix B.1–B.2, B.4–B.5: Euclidean vs. Riemannian gradients, Stiefel manifold preservation, Gram dynamics (`eq.apdx.ub-GG`, `eq.phiphi`, `eq.apdx.ub-FF`, `eq.psipsi`), increasing alignment (`lem:increasing-alignment`, `lemma.alignment-ascent`, `lemma.alignment-ascent-psi`), and non-increasing misalignment (`lemma.residual`, `lemma.residual-psi`) |
| `Papers/arxiv_2506_03133/SymmetricDynamics.lean` | Appendix C.1–C.2.4: symmetric RGD Stiefel invariance, canonical gradient equivalence, Gram dynamics (`eq.apdx.ub-GG-sym`, `eq.phiphi-sym`), alignment ascent (`lemma.alignment-ascent-sym`), and misalignment monotonicity (`lemma.residual-sym`) |
| `Papers/arxiv_2506_03133/AsymmetricConvergence.lean` | Appendix B.6–B.8 & Theorem 1: three-phase trace convergence (`lemma.phi-converge`, `lemma.psi-converge`), objective residual bound (`lemma.required-acc`), global last-iterate convergence (`thm.convergence`), and joint non-vacuity witness (`asymRGD_joint_hypotheses_inhabited`) |
| `Papers/arxiv_2506_03133/SymmetricConvergence.lean` | Appendix C.2.5 & Theorem 2: symmetric three-phase convergence lemma, objective bound lemma, global convergence (`thm.sym-op`), and joint non-vacuity witness (`symRGD_joint_hypotheses_inhabited`) |

## Paper-to-Lean Correspondence

### Main Text (`main.tex`)

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2506_03133.*`) |
|:--- |:--- |:--- |
| Skew-symmetric part `Skew(M)` | `main.tex:139` | `skewPart`, `transpose_skewPart` |
| Stiefel manifold `St(m, r)` & PSD cone | `main.tex:139-140` | `Matrix.stiefelMatrixSet`, `Matrix.PosSemidef` |
| Stable rank `sr(ΔW)` | `main.tex:85, 164` | `stableRank`, `stableRank_eq_frobenius_sq_div_l2_opNorm_sq`, `one_le_stableRank`, `stableRank_le_rank` |
| Normalized neuron rows & pairwise distance | `main.tex:167-172` | `rowVec`, `unitRowDir`, `pairwiseRowDist`, `pairwiseRowDist_mem_Icc` |
| Eq. `(1)` (`eq.low-directional-diversity`) | `main.tex:171-173` | `unitRowDir_eq_svd_sum`, `unitRowDir_eq_sign_col_of_rank_one` |
| Definition 1 (`def:polar`) | `main.tex:186-191` | `exists_polarDecomposition_of_le`, `exists_polarFactorization_pair` |
| Eq. `(2)` (`eq.polar-para`) | `main.tex:199-201` | `polarUpdate` |
| Eqs. `(3)–(4)` (`eq.asym-bm`, `eq.asym-r`) | `main.tex:212-240` | `asymBMObj`, `asymPolarObj` |
| Algorithm 1 (`alg.rgd`) & Eqs. `(5a)–(5c)` | `main.tex:218-261` | `AsymRGDState`, `asymTheta`, `asymE`, `asymF`, `polarRetractStep`, `asymRGDStep`, `asymRGDIter` |
| Lemma 1 (`lem:increasing-alignment`) | `main.tex:266-273` | `asymPhi_asymPsi_trace_mono_step` |
| Theorem 1 (`thm.convergence`) | `main.tex:277-280` | `asymRGD_convergence_of_init`, `asymRGD_convergence_of_init_exists`, `asymRGD_global_convergence_stiefelHaarProb`, `asymRGD_global_convergence_stiefelHaarProb_exists`, `asymRGD_joint_hypotheses_inhabited` |
| Eq. `(6)` (`eq.landing-field`) & orthogonality | `main.tex:361-366` | `landingPsi`, `infeasibilityPenalty`, `infeasibilityGrad`, `hasFDerivAt_infeasibilityPenalty`, `landingField`, `inner_landingPsi_mul_infeasibilityGrad`, `landingPsi_mul_eq_half_stiefelCanonicalGrad` |
| Algorithm 2 (`alg:landing-lora`) | `main.tex:343-356` | `landingLoRAStep` |

### Appendices (`appendix/useful_facts_v1.tex`, `proofs-asymmetric-mf.tex`, `proofs-symmetric-mf.tex`)

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2506_03133.*`) |
|:--- |:--- |:--- |
| Principal angles & singular values (`app:pabs`) | `appendix/useful_facts_v1.tex:8-18` | `principalCosines_range_eq_singularValue` |
| Lemma (`apdx.lemma.inverse`) | `appendix/useful_facts_v1.tex:23-28` | `inv_one_add_ge_one_sub` |
| Lemma (`lemma.apdx.sin-cos`, repaired) | `appendix/useful_facts_v1.tex:30-51` | `gram_add_compl_eq_one`, `singularValue_sq_add_compl_rev_eq_one`, `erratum_sinCos_same_index_counterexample` |
| Lemma (`lemma.apdx.trace-lower-bound`) | `appendix/useful_facts_v1.tex:53-65` | `trace_diagonal_mul_hermitian_mul_ge` |
| Lemma (`apdx.lemma.aux888`) | `appendix/useful_facts_v1.tex:70-84` | `minPosSingularValue_mul_ge`, `minPosSingularValue_mul_ge_of_rank_eq`, `minEigenvalue_quad_sandwich_ge` |
| Lemma (`lemma.unitform-st`, Chikuse Thm 2.2.1) | `appendix/useful_facts_v1.tex:87-89` | `polarProj`, `map_polarProj_stdGaussianMatrix_eq_stiefelHaarProb`, `map_polarFactor_stdGaussianMatrix_eq_stiefelHaarProb` |
| Lemma (`lemma.largest-sigma`) | `appendix/useful_facts_v1.tex:92-97` | `stdGaussianMatrix_real_singularValue_zero_le` |
| Lemma (`lemma.smallest-sigma`) | `appendix/useful_facts_v1.tex:100-105` | `stdGaussianMatrix_real_singularValue_min_le_three_pow`, `stdGaussianMatrix_real_singularValue_min_le_exists` |
| Lemmas (`lemma.phi0`, `lemma.psi0`) | `appendix/useful_facts_v1.tex:107-145` | `stiefelHaarProb_real_singularValue_transpose_mul_ge`, `stiefelHaarProb_real_singularValue_transpose_mul_ge_exists`, `stiefelHaarProb_real_singularValue_psi_ge` |
| Whitened-data equivalence (`appdx:whitened-data`, repaired) | `appendix/useful_facts_v1.tex:147-170` | `whitenedLoRA_mse_eq_mf`, `whitenedPoLAR_mse_eq_mf`, `erratum_whitenedData_sign_counterexample` |
| Sec B.1–B.2 Riemannian grad & Gram dynamics | `appendix/proofs-asymmetric-mf.tex:5-78` | `euclidGradX_eq_asymE`, `euclidGradY_eq_asymF`, `asymRGDIter_mem_stiefel`, `asymE_gram_singularValue_zero_le`, `asymPhi_mul_transpose_step_eq`, `asymF_gram_singularValue_zero_le`, `asymPsi_mul_transpose_step_eq` |
| Lemma (`lemma.initialization`) | `appendix/proofs-asymmetric-mf.tex:86-95` | `asymmetric_initialization_stiefelHaarProb`, `asymmetric_initialization_stdGaussianMatrix`, `asymmetric_initialization_exists` |
| Lemmas (`lemma.alignment-ascent`, `lemma.alignment-ascent-psi`) | `appendix/proofs-asymmetric-mf.tex:103-185` | `asymPhi_trace_mono_step`, `asymPsi_trace_mono_step` |
| Lemmas (`lemma.residual`, `lemma.residual-psi`) | `appendix/proofs-asymmetric-mf.tex:196-241` | `asymOmega_mul_transpose_antitone_step`, `asymPhi_minSingularValue_sq_mono_step`, `asymOmegaTilde_mul_transpose_antitone_step`, `asymPsi_minSingularValue_sq_mono_step` |
| Lemmas (`lemma.phi-converge`, `lemma.psi-converge`) | `appendix/proofs-asymmetric-mf.tex:247-386` | `asymPhi_one_sub_trace_le_of_init`, `asymPhi_one_sub_trace_le_exists`, `asymPsi_one_sub_trace_le_of_init`, `asymPsi_one_sub_trace_le_exists` |
| Lemma (`lemma.required-acc`) | `appendix/proofs-asymmetric-mf.tex:391-419` | `frobenius_norm_sq_polarUpdate_sub_le`, `asymPolarObj_le_one_sub_trace_add` |
| Algorithm 3 (`alg.rgd-sym`) & Eq. (`eq.sym-r`) | `appendix/proofs-symmetric-mf.tex:10-51` | `symPolarObj`, `SymRGDState`, `symTheta`, `symG`, `symRGDStep`, `symRGDIter`, `symRGDIter_mem_stiefel` |
| Theorem 2 (`thm.sym-op`) | `appendix/proofs-symmetric-mf.tex:57-59` | `symRGD_convergence_of_init`, `symRGD_global_convergence_stiefelHaarProb`, `symRGD_global_convergence_stiefelHaarProb_exists`, `symRGD_joint_hypotheses_inhabited` |
| Sec C.2.1 Symmetric Gram dynamics | `appendix/proofs-symmetric-mf.tex:67-90` | `symG_transpose_mul_symG_singularValue_zero_le`, `symPhi_step_mul_transpose_eq` |
| Lemma (`lemma.initialization-sym`) | `appendix/proofs-symmetric-mf.tex:96-105` | `symmetric_initialization_stiefelHaarProb`, `symmetric_initialization_stdGaussianMatrix`, `symmetric_initialization_exists` |
| Lemma (`lemma.alignment-ascent-sym`) | `appendix/proofs-symmetric-mf.tex:109-143` | `symPhi_trace_mono_step` |
| Lemma (`lemma.residual-sym`) | `appendix/proofs-symmetric-mf.tex:149-169` | `symPsi_step_mul_transpose_le`, `symPhi_singularValue_sq_mono_step` |
| Sec C.2.5 Symmetric convergence & objective lemmas | `appendix/proofs-symmetric-mf.tex:174-268` | `symPhi_one_sub_trace_le_of_init`, `symPhi_one_sub_trace_le_exists`, `symPolarObj_le_two_mul_one_sub_phi_trace`, `symPolarObj_le_two_mul_of_one_sub_phi_trace_le` |

## Formalization Context

- **Empirical & experimental sections**: Section 4 (`sec.num`) and Appendix D (`appdx:additional-exps`, `app:experimental-setup`) report empirical evaluations of LLM fine-tuning (DeBERTa-v3, Llama-2-7B, Gemma-2-2B, Gemma-3-12B/27B) and GPU kernel microbenchmarks rather than mathematical claims; all mathematical definitions, equations, algorithms, lemmas, and theorems across Sections 1–3 and Appendices A–C are formalized.
- **Repaired formalization notes**: Two minor mathematical discrepancies in Appendix A of `arXiv:2506.03133v1` (the singular-value index ordering in `lemma.apdx.sin-cos` and a sign flip in the whitened-data target matrix in `appdx:whitened-data`) were identified, proved false via explicit counterexamples under standard Lean axioms, and repaired so that all downstream results hold unconditionally; see [Formalization Notes](#formalization-notes).
