# Maximal Leakage of Masked Implementations Using Mrs. Gerber's Lemma for Min-Entropy

Lean 4 formalization of Julien Béguinot, Yi Liu, Olivier Rioul, Wei Cheng, and Sylvain Guilley,
*Maximal Leakage of Masked Implementations Using Mrs. Gerber's Lemma for Min-Entropy*
(`arXiv:2305.06276v1`).

## Formalization Notes

This file records mathematical discrepancies identified during the formalization of
Julien Béguinot, Yi Liu, Olivier Rioul, Wei Cheng, and Sylvain Guilley,
*Maximal Leakage of Masked Implementations Using Mrs. Gerber's Lemma for Min-Entropy*
(`arXiv:2305.06276v1`), together with formally verified counterexamples and adjusted formulations in
`Papers/arxiv_2305_06276/RefinedGerber.lean`. All downstream results in the paper (Theorem 10
and Corollary 1) operate in the repaired high-entropy regime $k = M - 1$ and hold unconditionally.

### 1. Appendix Lemma 6 (Convolution Majorization Lemma, `appendix.tex:144-162`, `arXiv:2305.06276v1`)

- **Compiled statement**: If independent $\mathcal{G}$-valued random variables $X_0, X_1$ have
  pmfs up to permutation $(q, \ldots, q, 1 - kq, 0, \ldots, 0)$ and
  $(p, \ldots, p, 1 - kp, 0, \ldots, 0)$, then the pmf of $X_0 \oplus X_1$ is majorized by
  $(r, \ldots, r, 1 - kr, 0, \ldots, 0)$ where $r = p + q - (k + 1)pq$.
- **Note**: For general $2 \le k \le M - 2$, the majorization fails when $\mathcal{G}$
  contains a subgroup $H$ of order $k$. Placing the $k$ weights $p$ (resp. $q$) on $H$ concentrates
  $k$ convolution entries of size at least $kpq$, which exceeds $r = p + q - (k+1)pq$ when $p, q$
  are close to $1/k$. In addition, `appendix.tex:161` writes $(k-2)pq + p(1-kq) + q(1-kp)$ where
  the identity $p + q - (k+1)pq$ requires $(k-1)pq + p(1-kq) + q(1-kp)$.
- **Formal counterexample** (`Papers.arxiv_2305_06276.lemma6_convolution_counterexample`):
  On $\mathcal{G} = \mathbb{Z}_4$ ($M = 4$) with $k = 2$ and $p = q = 9/20$ (mass $9/20$ at
  $0$ and $2$, mass $1/10$ at $1$, mass $0$ at $3$), the convolution $p_0 * p_0$ has top two
  entries $83/200 = 0.415$ and $81/200 = 0.405$ (sum $0.82$), whereas $r = 117/400 = 0.2925$ and
  $1 - 2r = 83/200 = 0.415$ have top-two sum $0.7075 < 0.82$.
- **Formalization**:
  - `Papers.arxiv_2305_06276.lemma6_convolution_subgroup_coset_eq`: Holds with exact equality
    when $X_0$ and $X_1$ are supported on cosets of a subgroup $H \le \mathcal{G}$ of order
    $k + 1$.
  - `Papers.arxiv_2305_06276.lemma6_convolution_highEntropy_eq`: Holds with exact equality in
    any finite abelian group for $k = M - 1$ (taking $H = \mathcal{G}$).
  - `Papers.arxiv_2305_06276.lemma6_convolution_k_eq_one`: Majorization holds unconditionally in
    any finite abelian group of order $M \ge 2$ when $k = 1$.

### 2. Theorem 9 (Refined Extension to $d+1$ Summands, `main.tex:528-539`, `arXiv:2305.06276v1`)

- **Compiled statement**: With $p_i = \exp(-H_\infty(X_i))$ ordered $p_0 \le \cdots \le p_d$,
  $k = \lfloor p_0^{-1} \rfloor$, and $r = \max\{i \mid p_i \le 1/k\}$,
  $$H_\infty(X) \ge -\log\left(\frac{1}{k+1} + \frac{c_r}{k+1}\prod_{j=0}^r ((k+1)p_j - 1)\right)$$
  where $c_r = 1$ for even $r$ and $c_r = k$ for odd $r$.
- **Note**:
  1. For $2 \le k \le M - 2$, the bound fails for both even and odd $r$ due to the failure of
     Appendix Lemma 6 above.
  2. At the uniform boundary $p_i = 1/M$ ($k = \lfloor M \rfloor = M$), the bound also fails for
     even $r \ge 2$ because $\frac{1}{M+1} + \frac{1}{M+1} M^{-(r+1)} < \frac{1}{M}$.
- **Formal counterexamples**:
  - `Papers.arxiv_2305_06276.thm9_refined_extension_counterexample_even`: On $\mathbb{Z}_4$ with
    $d = r = 2$ (even), $k = 2$, and three i.i.d. shares with pmf $(9/20, 1/10, 9/20, 0)$, the sum
    has $\mathbb{P}(X = 0) = 189/500 = 0.378 > 8343/24000 = 0.347625$.
  - `Papers.arxiv_2305_06276.thm9_refined_extension_counterexample_odd`: On $\mathbb{Z}_4$ with
    $d = r = 3$ (odd), $k = 2$, and four i.i.d. copies of the same pmf,
    $\mathbb{P}(X = 0) = 7049/20000 = 0.35245 > 27467/80000 = 0.3433375$.
  - `Papers.arxiv_2305_06276.thm9_refined_extension_counterexample_uniform`: On $\mathbb{Z}_2$
    with $d = r = 2$ (even) and uniform shares ($p_i = 1/2$, $k = 2$),
    $\max \mathbb{P}(X = \cdot) = 1/2 > 3/8$.
- **Adjusted formulation** (preserving all downstream results):
  - `Papers.arxiv_2305_06276.thm9_refined_extension_highEntropy` and
    `Papers.arxiv_2305_06276.thm9_refined_extension_highEntropy_prefix`: Setting $k = M - 1$
    (the high-entropy regime $\frac{1}{M} \le p_i \le \frac{1}{M-1}$), the inequality holds in
    every finite abelian group $\mathcal{G}$ of order $M \ge 2$ (and in fact holds for all
    $p_i \in [1/M, 1]$ with $k = M - 1$, becoming sharp in the high-entropy regime).
  - `Papers.arxiv_2305_06276.thm9_refined_extension_subgroup_coset`: For general $k$, the
    inequality holds whenever the first $r + 1$ shares are supported on cosets of a subgroup
    $H \le \mathcal{G}$ of order $k + 1$.
  - `Papers.arxiv_2305_06276.thm9_refined_extension_cond_highEntropy`: Conditional extension
    in the high-entropy regime $k = M - 1$, directly supporting Theorem 10 and Corollary 1.

### 3. Minor Editorial Notes

- **Equation (84) (`appendix.tex:286`)**: The intermediate inequality in the proof of
  Proposition 2 omits the factor $1/2$ in the denominator, writing $\frac{M^2 \log(e)}{M-1}$
  instead of $\frac{M^2 \log(e)}{2(M-1)}$; the factor $2$ is restored in Equation (87) at
  `appendix.tex:300`, so Proposition 2 itself is unaffected.
- **Corollary 1 (`main.tex:574-578`)**: The approximation
  $\frac{\exp(m I_\infty(X;\mathbf{Y}))}{M} \approx \frac{1}{M} + \frac{m C_d}{M}\prod_{i=0}^d I_\infty(X_i; Y_i)$
  uses the base-$e$ exponential $\exp$ alongside the base-$2$ constant $C_d$ from Theorem 10.
  In nats ($\log = \ln$), the exact coefficient is $m c_d / M$ with $c_d = 1$ (even $d$) or
  $M - 1$ (odd $d$); in bits ($\log = \log_2$, exponential $2^{(\cdot)}$), the exact coefficient
  is $m (\ln 2) C_d / M$. Both exact expansions (as well as the looser base-$e$ upper bound
  $\exp(m I_\infty^{\mathrm{bit}}) / M$) are formalized in `Asymptotics.lean`.

## Source & Attribution

- **Title**: *Maximal Leakage of Masked Implementations Using Mrs. Gerber's Lemma for Min-Entropy*
- **Author(s)**: Julien Béguinot, Yi Liu, Olivier Rioul, Wei Cheng, Sylvain Guilley
- **Copyright**: Copyright © 2023 Julien Béguinot, Yi Liu, Olivier Rioul, Wei Cheng, Sylvain Guilley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.06276 (`arXiv:2305.06276v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Summary

- **Axioms**: Every theorem in this formalization is proved under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
  axioms/megatheorems.
- **Canonical carriers**: Reuses `PMF`, `Measure`, `ProbabilityTheory.Kernel`, `Real.binEntropy`,
  `Real.logb`, and `Monovary`/`Antivary` rearrangement inequalities from `Mathlib`, together with
  `InformationTheory.{pmfRenyiEntropy, pmfMinEntropy, pmfShannonEntropy, renyiDiv, sibsonMutualInfo}`,
  `TauCeti.{MajorizedBy, decSort, prefixSum}`, and `SchurConvex.SchurConvexOn` from `PaperLib`.
- **Formalization notes and repairs**: Formal counterexamples and adjusted formulations for Appendix Lemma 6 and
  Theorem 9 (which fail for general $2 \le k \le M - 2$ but hold sharply in the high-entropy
  regime $k = M - 1$ and on subgroup cosets of order $k + 1$, preserving all downstream results
  including Theorem 10 and Corollary 1) are proved in `RefinedGerber.lean` and documented in
  `## Formalization Notes`.
- **Numerical figures**: Appendices H and I (`figs. 2–6`) provide numerical plots illustrating the
  proved inequalities and toy example; the underlying mathematical toy-example identity
  ($I(X_i; Y_i) = I_\infty(X_i; Y_i) = \log\frac{M}{M-1}$) is formalized in `Comparison.lean`.

## Module Map

All declarations live in `namespace Papers.arxiv_2305_06276` and are re-exported by
`Papers/arxiv_2305_06276.lean`.

| Module | Contents |
|---|---|
| `Papers/arxiv_2305_06276/Defs.lean` | Section 2 definitions ($\alpha$-norm, $\alpha$-pairing, min-entropy, Arimoto conditional entropy, MAP success probability, Sibson & conditional $\alpha$-information, max-information, binary $\alpha$/$\infty$-divergence, group PMF convolution, Mrs. Gerber bounds, asymptotic constants) and bridges to `PaperLib` carriers. |
| `Papers/arxiv_2305_06276/FanoLinearBound.lean` | Section 2.3 identities, Theorem 1 (Generalized Fano inequality for $\alpha$), Lemmas 1–2 (pointwise limit & dominated convergence interchange, Appendices B–C), Proposition 1 (conditional max-information), Theorem 2 (Fano equality at $\alpha = \infty$), Theorem 3 (Linear bound via DPI & i.i.d. additivity), and Remarks 1–2. |
| `Papers/arxiv_2305_06276/Majorization.lean` | Appendix A majorization bridge (`TauCeti.MajorizedBy`, `SchurConvex.SchurConvexOn`), Appendix Lemma 3 (Schur-convex linear combinations via Abel summation), Appendix Lemma 4 (min-entropy majorization bounds), Appendix Lemma 5 (rearrangement inequality), and group-convolution extremal inner product. |
| `Papers/arxiv_2305_06276/BinaryGerber.lean` | Theorem 4 (Wyner–Ziv Mrs. Gerber's lemma for Shannon entropy on $\mathbb{Z}_2$, proved from scratch via convexity of $u \mapsto h(h^{-1}(u) \star p)$) and Theorem 5 (Hirche's exact equality for binary min-entropy). |
| `Papers/arxiv_2305_06276/GroupGerber.lean` | Analytic 3-affine minimum representation, concavity/Jensen, and interval-preservation remark for `gerberBound`; Theorem 6 (two-summand min-entropy Mrs. Gerber's lemma in any finite abelian group, unconditional, conditional, and tightness); Theorem 7 (extension to $d+1$ summands, Appendix D). |
| `Papers/arxiv_2305_06276/RefinedGerber.lean` | Counterexamples to literal Appendix Lemma 6 and Theorem 9 (`ZMod 4` for even and odd $r$, plus uniform `ZMod 2` boundary), adjusted formulations on subgroup cosets of order $k+1$, $k = M - 1$, and $k = 1$, and the conditional high-entropy extension for $k = M - 1$. |
| `Papers/arxiv_2305_06276/Asymptotics.lean` | Theorem 8 (high-noise asymptotic with $C_d = (M-1)^d (\ln 2)^d$, Appendix E), Theorem 10 (refined Taylor expansion with $C_d = (\ln 2)^d$ / $(M-1)(\ln 2)^d$), constant comparison, and Corollary 1 (exact exponential and asymptotic bounds on $\mathbb{P}_s$ in nats and bits). |
| `Papers/arxiv_2305_06276/Comparison.lean` | Classical Shannon Fano linear bound, exact second-order Taylor expansion of binary entropy at $1/M$, $\chi^2$-convolution submultiplicativity on finite abelian groups, Proposition 2 (comparison bound with $A_d = \sqrt{M-1}(2\ln 2)^{(d+1)/2} M^{-1}$, both general high-noise and unconditional $\mathbb{Z}_2$ via Theorem 4), and the Section 4.3 toy example. |
| `Papers/arxiv_2305_06276.lean` | Umbrella module importing all eight submodules. |

## Claim-to-Theorem Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2305_06276.*`) |
|---|---|---|
| Definitions 1–7 | `main.tex:191-254` | `alphaNorm`, `alphaPairing`, `minEntropy`, `arimotoCondEntropy`, `mapSuccessProb`, `condMinEntropy`, `sibsonInfoDensity`, `maxInfo`, `maxInfoDiscrete`, `condSibsonInfoVar`, `condSibsonInfoDensity`, `condMaxInfo`, `minEntropy_eq_toReal_pmfMinEntropy`, `sibsonInfoDensity_eq_sibsonMutualInfo` |
| Theorem 1 (Generalized Fano) | `main.tex:264-272` | `thm1_generalizedFano_var`, `thm1_generalizedFano_density` |
| Theorem 2 (Fano at $\alpha=\infty$) | `main.tex:276-286` | `thm2_fano_equality_infty`, `tendsto_binaryRenyiDiv_eq_binaryMaxDiv` |
| Proposition 1 ($I_\infty(X;Y\|Z)$) | `main.tex:288-293` | `prop1_condMaxInfo_limit` |
| Lemma 1 (Pointwise limit) | `main.tex:296-301`, `app:62-88` | `lemma1_pointwise_limit`, `lemma1_rpow_sum_limit` |
| Lemma 2 (Limit interchange) | `main.tex:303-307`, `app:89-97` | `lemma2_limit_interchange` |
| Theorem 3 (Linear bound) | `main.tex:330-357` | `thm3_linear_bound`, `sibsonInfoDensity_dpi`, `maxInfo_dpi`, `sibsonInfoDensity_iid`, `maxInfo_iid` |
| Remarks 1 & 2 | `main.tex:359-369` | `condSibsonInfoDensity_dpi`, `maxInfo_le_maxInfo_with_side` |
| Theorem 4 (Wyner–Ziv MGL) | `main.tex:379-385` | `thm4_wynerZiv_mgl` |
| Theorem 5 (Hirche min-entropy MGL) | `main.tex:390-397` | `thm5_hirche_minEntropy_mgl` |
| Theorem 6 (Group min-entropy MGL) | `main.tex:400-417` | `thm6_gerber_minEntropy_uncond`, `thm6_gerber_minEntropy_cond`, `thm6_gerber_minEntropy_tight`, `gerberBound_log_mem_Icc` |
| Theorem 7 ($d+1$ summands) | `main.tex:499-505`, `app:99-119` | `thm7_extended_gerber_cond`, `thm7_extended_gerber_cond_of_le_inv` |
| Theorem 8 (High-noise asymptotic) | `main.tex:511-518`, `app:121-139` | `thm8_highNoise_nonasymptotic_bits`, `thm8_highNoise_asymptotic`, `thm8_highNoise_asymptotic_eps` |
| Theorem 9 (Refined extension) | `main.tex:528-539`, `app:164-261` | Counterexamples: `thm9_refined_extension_counterexample_even`, `_odd`, `_uniform`; Repairs: `thm9_refined_extension_highEntropy`, `_subgroup_coset`, `_cond_highEntropy` (see `## Formalization Notes`) |
| Theorem 10 (Refined Taylor) | `main.tex:551-567` | `thm10_refined_nonasymptotic_bits`, `thm10_taylor_refined`, `thm10_taylor_refined_of_highNoise` |
| Corollary 1 (Bound on $\mathbb{P}_s$) | `main.tex:574-578` | `cor1_bound_ps_exp`, `cor1_bound_ps_asymptotic_nats`, `cor1_bound_ps_asymptotic_bits`, `cor1_masked_attack_success_bound` |
| Proposition 2 (Comparison bound) | `main.tex:580-588`, `app:263-308` | `shannon_fano_linear_bound`, `fanoGapBits_isLittleO`, `shannon_fano_asymptotic_sqrt`, `prop2_cosade_comparison`, `prop2_cosade_comparison_zmod2` |
| Toy example ($Y_i \neq X_i$) | `main.tex:601` | `toyExample_mutualInfo_eq_maxInfo` |
| Appendix Lemmas 3–5 | `appendix.tex:27-59` | `lemma3_schurConvex_linear_comb`, `lemma4_majorization_lower`, `lemma4_majorization_upper`, `lemma5_rearrangement` |
| Appendix Lemma 6 (Convolution) | `appendix.tex:144-162` | Counterexample: `lemma6_convolution_counterexample`; Repairs: `lemma6_convolution_subgroup_coset_eq`, `lemma6_convolution_highEntropy_eq`, `lemma6_convolution_k_eq_one` (see `## Formalization Notes`) |
