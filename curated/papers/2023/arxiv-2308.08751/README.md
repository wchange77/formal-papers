# Formalization of *Ensemble Kalman Filters with Resampling* (`arXiv:2308.08751v1`)

Formalization in Lean 4 (`v4.36.0`, `module` system) of Omar Al-Ghattas, Jiajun Bao, and Daniel Sanz-Alonso, *"Ensemble Kalman Filters with Resampling"*, `arXiv:2308.08751v1` (`eess.SY`), DOI `10.1137/23M1594935`.

## Overview

The paper analyzes the Resampled Ensemble Kalman Filter ($\mathsf{REnKF}$), which resamples the analysis ensemble at each assimilation cycle from a Gaussian distribution parameterized by the empirical analysis mean and covariance, and establishes non-asymptotic, dimension-free $L^q$ error bounds against the exact Kalman filter over finitely many assimilation cycles in terms of the effective dimensions $r_2(\Sigma^{(0)})$, $r_2(\Xi)$, and $r_2(\Gamma)$ relative to ensemble size $N$.

This formalization covers all definitions, algorithms, auxiliary lemmas, main multi-step theorems, remarks, and evaluation metrics in `main.tex` (Sections 1–5 and Appendix A):

- **Main Theorem (`renkf_multistep_bounds`, Theorem 3.1):** For linear Gaussian dynamics $u^{(j+1)} = A u^{(j)} + \xi^{(j+1)}$ ($\Xi \succeq 0$) and linear observations $y^{(j+1)} = H u^{(j+1)} + \eta^{(j+1)}$ ($\Gamma \succ 0$) with initial covariance $\Sigma^{(0)} \succ 0$ and ensemble size $N \ge \max(r_2(\Sigma^{(0)}), r_2(\Xi), r_2(\Gamma))$, every $j \ge 1$ and $q \ge 1$ satisfy:
  $$\bigl\|\|\widehat{\mu}^{(j)} - \mu^{(j)}\|_2\bigr\|_{L^q} \le c_1 \max\Bigl(\sqrt{\tfrac{r_2(\Sigma^{(0)})}{N}}, \sqrt{\tfrac{r_2(\Xi)}{N}}, \sqrt{\tfrac{r_2(\Gamma)}{N}}\Bigr),$$
  $$\bigl\|\|\widehat{\Sigma}^{(j)} - \Sigma^{(j)}\|_{\mathrm{op}}\bigr\|_{L^q} \le c_2 \max\Bigl(\sqrt{\tfrac{r_2(\Sigma^{(0)})}{N}}, \sqrt{\tfrac{r_2(\Xi)}{N}}, \sqrt{\tfrac{r_2(\Gamma)}{N}}\Bigr),$$
  where $c_1, c_2$ depend solely on $\|\Sigma^{(0)}\|_{\mathrm{op}}, \|A\|_{\mathrm{op}}, \|H\|_{\mathrm{op}}, \|\Gamma^{-1}\|_{\mathrm{op}}, \|\Gamma\|_{\mathrm{op}}, \|\Xi\|_{\mathrm{op}}, q, j$ (and for $c_1$, the innovation norms $\{\|y^{(\ell)} - H m^{(\ell)}\|_2\}_{\ell=1}^j$), with zero dependence on ambient state or observation dimensions $d, k$.
- **Deterministic Square-Root Variant (`renkf_squareRoot_multistep_bounds`, `renkf_squareRoot_zero_noise_bounds`, Remark 2, Eq. (3.12)):** Proves that for deterministic square-root $\mathsf{REnKF}$ ($\phi = 0$), the $L^q$ mean and covariance error bounds hold under the weaker condition $N \ge \max(r_2(\Sigma^{(0)}), r_2(\Xi))$ with rate $\max\bigl(\sqrt{r_2(\Sigma^{(0)})/N}, \sqrt{r_2(\Xi)/N}\bigr)$ and constants independent of both $\|\Gamma\|_{\mathrm{op}}$ and $r_2(\Gamma)$, together with the deterministic dynamics ($\Xi = 0$) specialization.
- **Process Construction & Non-Vacuity (`IsREnKFProcess`, `exists_isREnKFProcess`, `exists_nonvacuous_renkfProcess_witness`):** Constructs canonical perturbed-observation ($\phi = 1$) and square-root ($\phi = 0$) $\mathsf{REnKF}$ Markov processes via Ionescu–Tulcea (`ProbabilityTheory.Kernel.trajMeasure`) and proves joint standing-hypothesis non-vacuity.
- **Formalization note:** During formalization of Section 5 (Eq. (5.1), `main.tex:567, 945`), we identified that the intermediate inductive covariance-trace bound $\|\mathrm{Tr}(\widehat{\Sigma}^{(j-1)})\|_q \le c_3 \, r_2(\Sigma^{(0)})$ omits the additive $\Xi$ noise trace term $\mathrm{Tr}(\Xi) = \|\Xi\|_{\mathrm{op}} r_2(\Xi)$. We formalize both the adjusted formulation `renkf_covtrace_repaired_bound` using $\max(r_2(\Sigma^{(0)}), r_2(\Xi))$ (preserving Theorem 3.1 and Remark 2 verbatim) and a standard-Lean-axioms disproof `errata_eq_covtracebound_counterexample`. See `## Formalization Notes` for full details.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2308_08751` (`Papers/arxiv-2308.08751.lean`) | Root module re-exporting all 11 components |
| `Papers.arxiv_2308_08751.KalmanOperators` | Effective dimension $r_2(Q)$, Kalman gain/mean/covariance operators, operator continuity (Lemma B.1), trace bounds (Lemma B.6), Kalman covariance norm bounds (Lemma 5.1) |
| `Papers.arxiv_2308_08751.EnsembleUpdates` | Sample statistics, $\mathsf{EnKF}$ / $\mathsf{REnKF}$ updates (Algorithms 1–2, Table 1, Remark 1), offset trace/norm bounds (Lemma 5.2), Section 4 / Appendix A evaluation metrics |
| `Papers.arxiv_2308_08751.LpConcentration` | $L^q$ Kalman operator continuity (Lemma B.2, Lemma B.3), sub-Gaussian norm tail (Theorem B.4), Gaussian mean & trace $L^q$ bounds (Lemma B.9, Lemma B.8) |
| `Papers.arxiv_2308_08751.GaussianSampleCov` | Gaussian sample covariance $L^q$ expectation/concentration bounds (Theorem B.5) |
| `Papers.arxiv_2308_08751.SampleCovarianceBounds` | Centered sample covariance and cross-covariance $L^q$ bounds (Lemma B.7) |
| `Papers.arxiv_2308_08751.REnKFProcess` | Resampling Markov kernel, `IsREnKFProcess`, Ionescu–Tulcea existence witness, fiberwise disintegration transfer |
| `Papers.arxiv_2308_08751.OneStepFiberBounds` | One-step fiberwise and process-lifted $L^q$ bounds, initial step law, exact trace expectation of standard Gaussian sample covariance |
| `Papers.arxiv_2308_08751.RecursiveConstants` | Recursive dimension-free constants `renkfStepConsts`, `renkfPoMeanConst`, `renkfPoCovConst`, `renkfSqRtMeanConst`, `renkfSqRtCovConst` |
| `Papers.arxiv_2308_08751.UnifiedStepBounds` | One-step multi-error propagation lemmas across forecast and analysis iterates |
| `Papers.arxiv_2308_08751.UnifiedInduction` | Unified non-cyclic strong induction across $\phi \in \{0, 1\}$ |
| `Papers.arxiv_2308_08751.MultiStepBounds` | Main Theorem 3.1 (`renkf_multistep_bounds`), Remark 2 (`renkf_squareRoot_multistep_bounds`, `renkf_squareRoot_zero_noise_bounds`), covariance-trace repair (`renkf_covtrace_repaired_bound`), counterexample (`errata_eq_covtracebound_counterexample`), and non-vacuity witness (`exists_nonvacuous_renkfProcess_witness`) |

## Formalization Notes

**Paper:** Omar Al-Ghattas, Jiajun Bao, Daniel Sanz-Alonso, *"Ensemble Kalman Filters with Resampling"*, `arXiv:2308.08751v1` (`eess.SY`), DOI `10.1137/23M1594935`.

### Summary

- **Minor Amendable Discrepancies:** 1 discrepancy noted (Eq. (5.1)), accompanied by a counterexample under standard Lean axioms, and formalized in amended form with all downstream proofs.
- **Invalid Key Results:** None.

---

### Missing Process-Noise Effective Dimension Term in Eq. (5.1) (`main.tex:567, 945`)

### Location in Compiled Source
- `main.tex`, Section 5, Eq. (5.1) (line 567) and Section 5.3.1 ("Controlling $\|\mathrm{Tr}(\widehat{C}^{(j-1)})\|_q$", lines 940–1008, specifically lines 943–945).

### Statement in the Source Paper
In Section 5 (`main.tex:567`), the inductive covariance-trace bound is stated as:
$$\|\mathrm{Tr}(\widehat{\Sigma}^{(j-1)})\|_q \le c_3 \, r_2(\Sigma^{(0)})$$
for all $j = 1, 2, \dots$ and $q \ge 1$, where $c_3 = c_3(\|\Sigma^{(0)}\|, \|A\|, \|H\|, \|\Gamma^{-1}\|, \|\Gamma\|, \|\Xi\|, q, j)$ depends only on the operator norms of the covariance matrices (not on $r_2(\Xi)$ or ambient dimension $d$).

In Section 5.3 (`main.tex:943–945`), when computing $\mathbb{E}[\widehat{C}^{(j-1)} \mid \widehat{\mu}^{(j-2)}, \widehat{\Sigma}^{(j-2)}]$ where $\widehat{C}^{(j-1)}$ is the sample covariance of $\widehat{u}_n^{(j-1)} = A u_n^{(j-2)} + \xi_n^{(j-1)}$, the proof writes:
$$\mathbb{E}\bigl[A S^{(j-2)} A^\top + \widehat{\Xi}^{(j-1)} + A \widehat{C}^{(j-1)}_{u\xi} + \widehat{C}^{(j-1)}_{\xi u} A^\top \bigm| \widehat{\mu}^{(j-2)}, \widehat{\Sigma}^{(j-2)}\bigr] = A \widehat{\Sigma}^{(j-2)} A^\top,$$
omitting the nonzero expectation $\mathbb{E}[\widehat{\Xi}^{(j-1)} \mid \widehat{\mu}^{(j-2)}, \widehat{\Sigma}^{(j-2)}] = \Xi$ of the Bessel-corrected sample covariance of $\xi_n^{(j-1)} \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \Xi)$. Consequently, $\mathrm{Tr}(\Xi) = \|\Xi\|_{\mathrm{op}} \, r_2(\Xi)$ is dropped from the upper bound.

### Counterexample (`Papers.arxiv_2308_08751.errata_eq_covtracebound_counterexample`)
Consider $\mathsf{REnKF}$ ($\phi = 1$) on $\mathbb{R}^D$ ($k = D \ge 2$) with ensemble size $N = D$ and parameters:
- $A = 0_{D \times D}$, $H = 0_{D \times D}$,
- $\Gamma = I_D$, $\Xi = I_D$,
- $\Sigma^{(0)} = \mathrm{diag}(1, D^{-1}, \dots, D^{-1}) \succ 0$, $\mu^{(0)} = 0$, $y^{(j)} = 0$.

All standing hypotheses of Theorem 3.1 hold:
- $\|\Sigma^{(0)}\|_{\mathrm{op}} = 1$, $\|A\|_{\mathrm{op}} = 0$, $\|H\|_{\mathrm{op}} = 0$, $\|\Gamma^{-1}\|_{\mathrm{op}} = 1$, $\|\Gamma\|_{\mathrm{op}} = 1$, $\|\Xi\|_{\mathrm{op}} = 1$,
- $r_2(\Sigma^{(0)}) = \frac{1 + (D - 1) D^{-1}}{1} = 2 - \frac{1}{D} \le 2$,
- $N = D \ge \max(r_2(\Sigma^{(0)}), r_2(\Xi), r_2(\Gamma)) = D$.

At step $j = 2$ ($j - 1 = 1$), since $H = 0$ and $A = 0$, $\widehat{\Sigma}^{(1)} = \widehat{C}^{(1)}$ is the sample covariance of $N = D$ i.i.d. $\mathcal{N}(0, I_D)$ vectors, which satisfies $\mathbb{E}[\mathrm{Tr}(\widehat{\Sigma}^{(1)})] = D$. Thus for $q = 1$:
$$\|\mathrm{Tr}(\widehat{\Sigma}^{(1)})\|_1 = D \not\le c_3(1, 0, 0, 1, 1, 1, 1, 2) \cdot r_2(\Sigma^{(0)}) \le 2 \, c_3(1, 0, 0, 1, 1, 1, 1, 2)$$
whenever $D > 2 \, c_3(1, 0, 0, 1, 1, 1, 1, 2)$.

This counterexample is formally proved under **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv-2308.08751/MultiStepBounds.lean` as `Papers.arxiv_2308_08751.errata_eq_covtracebound_counterexample`.

### Adjusted formulation (`Papers.arxiv_2308_08751.renkf_covtrace_repaired_bound`)
Replacing $r_2(\Sigma^{(0)})$ on the right-hand side of Eq. (5.1) by $\max\bigl(r_2(\Sigma^{(0)}), r_2(\Xi)\bigr)$ (note $r_2(\Xi) = 0$ when $\Xi = 0$, so the bound reduces identically to $c_3 \, r_2(\Sigma^{(0)})$ when process noise vanishes):
$$\|\mathrm{Tr}(\widehat{\Sigma}^{(j)})\|_q \le c_3\bigl(\|\Sigma^{(0)}\|, \|A\|, \|H\|, \|\Gamma^{-1}\|, \|\Gamma\|, \|\Xi\|, q, j\bigr) \cdot \max\bigl(r_2(\Sigma^{(0)}), r_2(\Xi)\bigr)$$
holds for all $j \ge 0$ and $q \ge 1$. Because all subsequent steps of the strong induction in Theorem 3.1 and Remark 2 multiply trace bounds by $\sqrt{\max(r_2(\Sigma^{(0)}), r_2(\Xi)) / N}$, the headline bounds Eq. (3.10), Eq. (3.11), and Eq. (3.12) hold verbatim without modification.

## Source & Attribution

- **Title**: *Ensemble Kalman Filters with Resampling*
- **Author(s)**: Omar Al Ghattas, Jiajun Bao, Daniel Sanz-Alonso
- **Copyright**: Copyright © 2023 Omar Al Ghattas, Jiajun Bao, Daniel Sanz-Alonso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.08751 (`arXiv:2308.08751v1`); DOI: https://doi.org/10.1137/23M1594935; arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
