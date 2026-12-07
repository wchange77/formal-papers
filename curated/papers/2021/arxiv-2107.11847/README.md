# Low-Bandwidth Recovery of Linear Functions of Reed–Solomon-Encoded Data (`arXiv:2107.11847v1`)

Lean 4 formalization of the mathematical definitions, remarks, lemmas, propositions, theorems,
corollaries, and lower bounds of Noah Shutty and Mary Wootters, *Low-bandwidth recovery of linear
functions of Reed-Solomon-encoded data* (`arXiv:2107.11847v1`, ITCS 2022, LIPIcs vol. 215,
Art. 117).

## Formalization Notes

The notes below record statement discrepancies, boundary conditions, and literature notes encountered
while formalizing Noah Shutty and Mary Wootters, *Low-bandwidth recovery of linear functions of
Reed-Solomon-encoded data* (`arXiv:2107.11847v1`, ITCS 2022, LIPIcs vol. 215, Art. 117). Every
counterexample and boundary witness referenced below is proved under standard Lean axioms in
`Papers.arxiv_2107_11847.MDSCorollaries`.

---

### 1. Circular-Shift Exponent Modulus in Remark 6 (`framework.tex:29`, `arXiv:2107.11847v1`)

- **Source statement (`framework.tex:25–30`, `arXiv:2107.11847v1`)**: Writing
  $x \in \{0, 1, \ldots, Q - 1\}$ in base $q$ ($Q = q^t$) as $x = \sum_{b=0}^{t-1} x_b q^b$ with
  $x_b \in \{0, \ldots, q - 1\}$, Remark 6 states
  $$\sigma_i(x) = \left\{ \sum_{b=0}^{t-1} x_b q^{b + i \bmod t - 1} \right\}.$$
- **Note**: Because $q^t \equiv 1 \pmod{Q - 1}$ and the base-$q$ expansion has $t$ digit
  positions $b \in \{0, \ldots, t - 1\}$, multiplying by $q^i$ modulo $Q - 1$ cyclically shifts
  digit positions modulo $t$, not modulo $t - 1$. For example, when $q = 2$, $t = 3$ ($Q = 8$),
  $i = 2$, and $x = 1 = 1 \cdot 2^0$, we have $x q^i \bmod^* (Q - 1) = 4 \bmod^* 7 = 4$, whereas
  reducing the exponent modulo $t - 1 = 2$ (under either $(b + i) \bmod (t - 1)$ or
  $b + (i \bmod (t - 1))$) gives $1 \cdot 2^0 = 1 \neq 4$.
- **Formalization & Lean witness**: `Papers.arxiv_2107_11847.modStar_mul_pow_eq_baseExpansion_shift`
  proves the circular-shift formula with exponent `(b + i) % t` for all $q \ge 2$, $t \ge 1$, and
  $x < q^t$, and `Papers.arxiv_2107_11847.counterexample_rem_specialSigma_mod_pred` verifies the
  $q = 2, t = 3, i = 2, x = 1$ counterexample to the $t - 1$ modulus.

---

### 2. Boundary Inequality `j_min ≤ d` vs. `j_min < d` in Definition 8 (`framework.tex:35`, `arXiv:2107.11847v1`)

- **Source statement (`framework.tex:35` and `proofs.tex:13–24`, `arXiv:2107.11847v1`)**:
  Definition 8 requires $j_{\min} < d$, while the discussion and proof of Theorem 12
  (`intro.tex:106`, `proofs.tex:13–24`) highlight the binary extension instance
  $q = 2$, $t = 2$, $Q = 4$, $k = 1$ (rate $1/4$, downloading $1$ bit per node) using
  $$d = \lfloor q / 2 \rfloor q^{t-1} = 2, \qquad j_{\min} = \lfloor q / 2 \rfloor q^{t-2} + 1 = 2, \qquad j_{\max} = Q - k = 3.$$
- **Note**: At $q = 2, t = 2, Q = 4, k = 1$, $j_{\min} = 2 = d$, which does not satisfy the
  strict inequality $j_{\min} < d$ in `framework.tex:35`, even though all three items of
  Definition 8, Lemma 10, and Theorem 11 hold verbatim under
  $j_{\min} \le d$ (giving $\ell_{\max} = \min\{k - 1, d - j_{\min}\} = 0$).
- **Formalization & Lean witness**: `Papers.arxiv_2107_11847.IsGoodTuple` uses `jMin ≤ d`, so
  both `rateHalf_isGoodTuple` and `rateHalf_nonvacuous_q2_t2` include the paper's $q = 2, t = 2,
  Q = 4, k = 1$ rate-$1/4$ scheme directly; `Papers.arxiv_2107_11847.counterexample_def_good_strict_jMin_lt_d`
  records $j_{\min} = d = 2$ at $q = 2, t = 2$.

---

### 3. Integer Dimension Bound `k ≤ (1 - ε) n` and `ε < 1` in Theorem 3 (`intro.tex:90–96`, `arXiv:2107.11847v1`)

- **Source statement (`intro.tex:90–96`, `arXiv:2107.11847v1`)**: Theorem 3 fixes real
  parameters $\varepsilon > \gamma > 0$, lets $n = Q = q^t$ ($t \ge 2$) for any prime power
  $q \ge q_0 = \Theta(1 / (\varepsilon - \gamma))$, and writes *"let $k = (1 - \varepsilon) n$"* for
  the dimension of the Reed–Solomon code $\mathcal{C} : \mathbb{F}^k \to \mathbb{F}^n$.
- **Note**: For general real $\varepsilon \in (0, 1)$ and prime powers $q \ge q_0$, the real
  product $(1 - \varepsilon) q^t$ need not be an integer (for example, when $\varepsilon = 1/3$,
  $\gamma = 1/6$, $q = 29$, and $t = 2$, $(1 - \varepsilon) n = 1682 / 3 \notin \mathbb{Z}$), and
  positive target code rate $1 - \varepsilon > 0$ requires $\varepsilon < 1$. In the detailed
  Theorem 13 (`proofs.tex:74`), the authors write the intended integer condition
  $k \le (1 - \varepsilon) Q$.
- **Formalization & Lean witness**: `Papers.arxiv_2107_11847.exists_evaluationScheme_informal`
  assumes `0 < γ < ε < 1`, exhibits universal constants `c₁ = 4, c₂ = 6, C = 8` with
  `c₁ / (ε - γ) ≤ q₀ ≤ c₂ / (ε - γ)`, and quantifies over all integer dimensions `k : ℕ` satisfying
  `(k : ℝ) ≤ (1 - ε) * n` (consistent with `exists_evaluationScheme_rateHalf` and
  `exists_faultTolerantEvaluationScheme_main`);
  `Papers.arxiv_2107_11847.counterexample_thm_informal_noninteger_k` verifies that
  $(1 - 1/3) \cdot 29^2$ has no integer solution $k \in \mathbb{N}$.

---

### 4. Boundary Condition `k < n` in Observation 18 (`lb.tex:15–21`, `arXiv:2107.11847v1`)

- **Source statement (`lb.tex:15–21`, `arXiv:2107.11847v1`)**: For $\mathbb{F} = \mathbb{F}_Q$
  ($Q = q^t$) and a non-maximal MDS code $\mathcal{C} : \mathbb{F}^k \to \mathbb{F}^n$, Observation 18
  states that any linear evaluation scheme over $\mathbb{B} = \mathbb{F}_q$ for all
  linear functions $\mathbb{F}^k \to \mathbb{F}$ has bandwidth
  $$b \ge \max\left\{ k + t - 1,\; t \left(\frac{n}{n - k + 1}\right),\; n \log_q\left(\frac{n}{n - k + 1}\right) \right\}.$$
- **Note**: At the extreme full-rate dimension $k = n$ when $n > Q$ (e.g., $k = n = 5$,
  $Q = 4$, $q = 2$, $t = 2$), the trivial $[5, 5, 1]_4$ identity code generated by $G = I_5$ is MDS
  and non-maximal (extending by the all-ones column to the $[6, 5, 2]_4$ single-parity-check MDS
  code). Downloading every node symbol in full uses $b = n t = 10$ bits, whereas the third branch
  gives $n \log_q(n / (n - k + 1)) = 5 \log_2 5 > 10$ because $n = k = 5 > Q = 4$ violates the dual
  MDS arc bound $k \le Q - 1$ available only when $k < n$. (Note that $k \ge 1$ holds automatically
  from `TauCeti.IsMDS`, since the $0$-dimensional code $\bot$ is not MDS.)
- **Formalization & Lean witness**:
  `Papers.arxiv_2107_11847.observation_nonmax_lb_symbolCost`, `observation_nonmax_lb`, and
  `observation_nonmax_lb_bandwidth` include the hypothesis `k < Fintype.card ι` (deriving `1 ≤ k`
  internally from `IsMDS`); `Papers.arxiv_2107_11847.counterexample_obs_nonmax_lb_k_eq_n`
  establishes the $k = n = 5$ counterexample over $\mathbb{F}_4 / \mathbb{F}_2$.

---

### 5. MDS Covering-Radius Conjecture and `k = 1` Edge Case in Corollary 20 (`lb.tex:37–62`, `arXiv:2107.11847v1`)

- **Source statement (`lb.tex:37–62`, `arXiv:2107.11847v1`)**: Corollary 20 states that for
  any MDS code $\mathcal{C} : \mathbb{F}^k \to \mathbb{F}^n$ over $\mathbb{F} = \mathbb{F}_Q$
  ($Q = q^t$) with $n > k + 1$, any linear evaluation scheme for $\mathcal{P} = \mathbb{F}^k$ over
  $\mathbb{B} = \mathbb{F}_q$ has bandwidth $b \ge n \log_q(n / (n - k + 3))$. Its proof invokes:
  1. $r(C) \ge n - k - 1$ for every $[n, k]_Q$ MDS code (`lb.tex:48–51`, citing Bartoli, Giulietti,
     and Platoni, 2015), applied to $C^\perp$ to obtain $r(C^\perp) \ge k - 1$, and
  2. $n \le 2 Q$ for every MDS code with $n > k + 1$ (`lb.tex:61`, citing Ball's Lemmas 1.2 and
     1.3).
- **Note**:
  1. **Failure of $r(C) \ge n - k - 1$ and $n \le 2 Q$ at dimension $1$ (or codimension $1$)**:
     Ball's Lemma 1.2 ($Q \ge n - k + 1$) requires $k \ge 2$ (and fails on the $[5, 1, 5]_2$ binary
     repetition code over $\mathbb{F}_2$, where $Q = 2 < 5 - 1 + 1 = 5$), whereas Ball's Lemma 1.3
     ($Q \ge k + 1$ when $n > k + 1$) holds on $[5, 1, 5]_2$ ($2 \ge 2$) and requires $n - k \ge 2$
     (dually failing on the $[5, 4, 2]_2$ parity-check dual, where $Q = 2 < 4 + 1 = 5$).
     For the $[5, 1, 5]_2$ binary repetition code over $\mathbb{F}_2$ ($Q = 2, n = 5, k = 1$), $C$
     is MDS with $n > k + 1$, yet $r(C) = 2 < n - k - 1 = 3$ and $n = 5 > 2 Q = 4$ (and dually its
     $[5, 4, 2]_2$ parity-check dual has $k' = 4, n = 5 > 2 Q$, $r((C^\perp)^\perp) = 2 < k' - 1 = 3$).
     Note that when $k \le 1$ and $k + 2 \le n$, the corollary's final inequality
     $n \log_q(n / (n - k + 3)) < 0 \le b$ still holds trivially because $\log_q(n / (n - k + 3)) < 0$.
  2. **Open status of $r(C) \ge n - k - 1$ for general MDS codes ($k \ge 4$, $n - k \ge 4$)**:
     Daniele Bartoli, Massimo Giulietti, and Irene Platoni (*On the covering radius of MDS codes*,
     *IEEE Transactions on Information Theory*, 61(2):801–811, 2015; online 2014) prove
     $r(C) \ge n - k - 1$ for codimension $n - k \le 3$ (which dualizes to $r(C^\perp) \ge k - 1$
     for $k \le 3$), while the general bound $r(C) \ge n - k - 1$ for arbitrary $[n, k]_Q$ MDS
     codes with $2 \le k \le n - 2$ remains an open conjecture when $k \ge 4$ and $n - k \ge 4$.
     For Generalized Reed–Solomon and Reed–Solomon codes (`TauCeti.grsCode`,
     `TauCeti.reedSolomonCode`), the exact dual covering radius $r(C^\perp) = k \ge k - 1$ holds
     unconditionally.
- **Formalization & Lean witnesses**:
  - `PaperLib/InformationTheory/Coding/MDSCoveringRadius.lean` proves $r(C^\perp) = k$ for
    Reed–Solomon codes (`InformationTheory.coveringRadius_euclideanDual_reedSolomonCode`), proves
    the unconditional MDS cases $n - k \le 3$ and $k = 2$ (hence $r(C^\perp) \ge k - 1$ for
    $k \le 3$ or $n = k + 2$), proves $n \le 2 Q$ for $2 \le k \le n - 2$
    (`TauCeti.IsMDS.card_le_two_mul_card_field`), and defines the open conjecture
    `InformationTheory.MdsCoveringRadiusLowerBoundConjecture`.
  - `Papers.arxiv_2107_11847.MDSCorollaries` proves `corollary_lb_rs` unconditionally for all
    Reed–Solomon codes (`k + 2 ≤ n`), `corollary_lb_mds_unconditional` unconditionally for general
    MDS codes with `n = k + 2 ∨ k ≤ 3`, `corollary_lb_mds_of_conjecture` conditionally on
    `InformationTheory.MdsCoveringRadiusLowerBoundConjecture` for arbitrary MDS codes, and
    `counterexample_mds_covering_and_length_at_k_one` for the $[5, 1, 5]_2$ binary repetition code.

---

### 6. Strict Erasure Budget in Remark 8 (`proofs.tex:89–94`, `arXiv:2107.11847v1`)

- **Source statement (`proofs.tex:89–94`, `arXiv:2107.11847v1`)**: Remark 8 states that the
  scheme of Theorem 13 can be used for shorter Reed–Solomon codes with $n < Q$ as long as
  $Q - n \le \gamma Q$, and that *"In total, the number of failed or nonexistent nodes can be at most $\gamma Q$."*
- **Note**: Because Theorem 13 requires the failure set $\mathcal{I}_{\mathrm{ext}}$ of the
  full-length $[Q, k]$ Reed–Solomon code to satisfy $|\mathcal{I}_{\mathrm{ext}}| < \gamma Q$
  strictly (used in Claim 16), treating the $Q - n$ omitted evaluation points together with the
  failed nodes $\mathcal{I}$ as $\mathcal{I}_{\mathrm{ext}}$ requires the strict inequality
  $(Q - n) + |\mathcal{I}| < \gamma Q$.
- **Formalization**: `Papers.arxiv_2107_11847.exists_faultTolerantEvaluationScheme_shortened`
  requires `(((Fintype.card B ^ Module.finrank B F - Fintype.card ι) + I.card : ℕ) : ℝ) < γ * Q`,
  matching Theorem 13.

---

### 7. Minor Typographical Notes (Formalized Directly Without Signature Changes)

- **`prelim.tex:56, 59, 71` (proof of Proposition 5)**: writes basis elements
  $\beta_\ell^{(i)}$ and *"contact symbol $i$"* where node index $j$ ($\beta_\ell^{(j)}$, symbol
  $j$) is meant.
- **`proofs.tex:62` (end of proof of Theorem 12)**: writes $n \lfloor \log q \rfloor$ in the
  concluding sentence where Theorem 12 (`proofs.tex:8`) and Theorem 11
  give $n \lceil \log_2 q \rceil$.
- **`proofs.tex:142` (proof of Claim 15)**: writes *"For all $q \le r \le s$"* as a typographical
  slip for *"For all $1 \le r \le s$"*.
- **`proofs.tex:216–235` (proof of Claim 16)**: when $d^{(r+1)} \le j_{\max}^{(r+1)}$,
  $\ell_{\min}^{(r+1)} = \max\{0, d^{(r+1)} - j_{\max}^{(r+1)}\} = 0$, so the inductive interval
  $[\ell_{\min}^{(r)}, \ell_{\min}^{(r+1)} - 1]$ is empty and one directly sets
  $\mathbf{p}^{(r)} = \mathbf{0}$ and $v^{(r)}(X) = 0$ rather than interpolating
  $d^{(r)} - \ell_{\min}^{(r+1)} - j_{\min}^{(r)} + 1$ coefficients (handled in
  `exists_consistent_decomposition`).

## Source & Attribution

- **Title**: *Low-bandwidth recovery of linear functions of Reed-Solomon-encoded data*
- **Author(s)**: Noah Shutty, Mary Wootters
- **Copyright**: Copyright © 2021 Noah Shutty, Mary Wootters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11847 (`arXiv:2107.11847v1`); DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.117; ITCS 2022, LIPIcs vol. 215, Art. 117
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2107.11847v1` (latest and only version on arXiv).
- **Open-conjecture disclosure (Corollary 20, Appendix A)**: Every main theorem and compiled remark in
  Sections 1–5 (Theorem 3, Remark 3, Remark 4, Proposition 5,
  Lemma 6, Lemma 10, Theorem 11, Theorem 12, Claim 14, Claim 15,
  Claim 16, Theorem 13, and Remark 8 at `proofs.tex:89-94`) as well as Appendix A's
  Fact 17, Observation 18, Proposition 19, the Reed–Solomon specialization of Corollary 20
  (`corollary_lb_rs`), and the general MDS cases `n = k + 2` or `k ≤ 3` of Corollary 20
  (`corollary_lb_mds_unconditional`) are proved unconditionally under standard Lean
  axioms. For arbitrary `[n, k]` MDS codes in the open regime `k ≥ 4` and `n - k ≥ 4`, the paper's
  proof of Corollary 20 (`lb.tex:48–51`) invokes `r(C) ≥ n - k - 1` citing Bartoli,
  Giulietti, and Platoni (2015), where `r(C) ≥ n - k - 1` for general MDS codes beyond codimension
  `≤ 3` is an open conjecture (`InformationTheory.MdsCoveringRadiusLowerBoundConjecture`); we
  therefore formalize the arbitrary-MDS statement conditionally on
  `InformationTheory.MdsCoveringRadiusLowerBoundConjecture` in `corollary_lb_mds_of_conjecture`
  alongside the unconditional Reed–Solomon and small-dimension/codimension theorems (see
  `## Formalization Notes` Item 5).

## Module Layout

All paper declarations live inside `namespace Papers.arxiv_2107_11847` across the seven modules under
`Papers/arxiv_2107_11847/`:

- `PaperLib/InformationTheory/Coding/MDSCoveringRadius.lean`: reusable MDS length and
  covering-radius bounds (`TauCeti.IsMDS.card_sub_finrank_add_one_le_card_field`,
  `TauCeti.IsMDS.card_le_two_mul_card_field`,
  `TauCeti.IsMDS.coveringRadius_ge_card_sub_finrank_sub_one_of_sub_le_three`,
  `TauCeti.IsMDS.coveringRadius_ge_card_sub_finrank_sub_one_of_finrank_eq_two`), exact covering
  radii of Generalized Reed–Solomon and dual Reed–Solomon codes
  (`InformationTheory.coveringRadius_grsCode`,
  `InformationTheory.coveringRadius_reedSolomonCode`,
  `InformationTheory.coveringRadius_euclideanDual_reedSolomonCode`), and the open
  Bartoli–Giulietti–Platoni covering-radius conjecture
  `InformationTheory.MdsCoveringRadiusLowerBoundConjecture`.
- `Papers/arxiv_2107_11847/Basic.lean`: bit-level evaluation schemes and erasure tolerance
  (`EvaluationScheme`, `EvaluationScheme.HasBandwidth`, `EvaluationScheme.ToleratesFailures`,
  `HasEvaluationScheme`, `HasFaultTolerantEvaluationScheme`, Definition 1), the Reed–Solomon encoder
  (`reedSolomonEncode`, Definition 2) bridged to `TauCeti.reedSolomonCode` and `TauCeti.grsVandermonde`,
  and field-trace orthogonal complements (`traceOrtho`, `wordTraceOrtho`,
  `wordTraceOrtho_linearCode`).
- `Papers/arxiv_2107_11847/LinearSchemes.lean`: linear evaluation schemes over subfields
  (`IsLinearEvaluationSchemeFor`, `ProvidesLinearEvaluationScheme`, `linearSchemeBandwidth`,
  Definition 4), reduction to bit-level evaluation schemes (Proposition 5), the
  trace-orthogonal dual characterization (Lemma 6), the `k = 0` scheme
  (`hasFaultTolerantEvaluationScheme_zero_dim`), systematic quadratic recovery (`systematicRSEncode`,
  `hasFaultTolerantEvaluationScheme_sum_sq_systematicRS`, Remark 3), and simultaneous `t`-way
  subfield batch packing (`subfieldBatchPack`, `hasFaultTolerantEvaluationScheme_subfieldBatch`,
  `exists_batch_recovery_subfieldBatch`, Remark 4).
- `Papers/arxiv_2107_11847/RSFramework.lean`: vanishing polynomials and Frobenius degree sets
  (`vanishingPoly`, `degSet`, `sigma`, Definition 7, Remark 5, Remark 6), good
  tuples (`IsGoodTuple`, `ellMin`, `ellMax`, Definition 8), consistent polynomials (`IsConsistent`,
  `defaultConsistentPoly`, Definition 9), the trace-residue parity lemma (Lemma 10),
  and the Main Framework Theorem (Theorem 11).
- `Papers/arxiv_2107_11847/MainScheme.lean`: the rate-`≤ 1/2` scheme (Theorem 12) and the
  multi-window erasure-tolerant scheme approaching the Singleton bound (Claim 14, Claim 15,
  Claim 16, Theorem 13).
- `Papers/arxiv_2107_11847/AsymptoticAndShortened.lean`: the shortened Reed–Solomon remark
  (`exists_faultTolerantEvaluationScheme_shortened`, Remark 8, `proofs.tex:89-94`), the simplified asymptotic
  theorem with universal constants (`exists_evaluationScheme_informal`, Theorem 3), and
  concrete non-vacuity witnesses on `𝔽_4 / 𝔽_2` (`rateHalf_nonvacuous_q2_t2`), `𝔽_9 / 𝔽_3`
  (`mainScheme_nonvacuous_q3_t2`), and `𝔽_{49} / 𝔽_7` at rate `28 / 49 > 1 / 2` with `|I| = 6`
  failures (`mainScheme_nonvacuous_highRate_q7_t2`).
- `Papers/arxiv_2107_11847/LowerBounds.lean`: non-maximality of Reed–Solomon codes
  (`IsMaximalMDSMatrix`, `not_isMaximalMDSMatrix_rs`, Fact 17), the general linear-code
  bandwidth lower bound (`proposition_lb`, `proposition_lb_bandwidth`, Proposition 19), and the
  symbol-cost and bit-bandwidth three-branch lower bounds for non-maximal MDS codes
  (`observation_nonmax_lb_symbolCost`, `observation_nonmax_lb`, `observation_nonmax_lb_bandwidth`,
  Observation 18).
- `Papers/arxiv_2107_11847/MDSCorollaries.lean`: MDS and Reed–Solomon covering-radius bandwidth
  lower bounds (`corollary_lb_rs`, `corollary_lb_mds_of_conjecture`,
  `corollary_lb_mds_unconditional`, Corollary 20) and boundary counterexamples documented in
  `## Formalization Notes`.

## Source-to-Lean Fidelity Table

| Source item (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Definition 1 (`intro.tex:22-38`) | `EvaluationScheme`, `EvaluationScheme.HasBandwidth`, `EvaluationScheme.ToleratesFailures`, `HasEvaluationScheme`, `HasFaultTolerantEvaluationScheme` | Code `C : M → (ι → F)` over finite coordinate index `[Fintype ι]`, function family `ℱ : Set (M → F)`, bandwidth `b : ℝ` with `0 ≤ b`, and erasure set `I : Set ι` match the source (generalizing message domain `F^k` to arbitrary `M`). | Packages per-node bit lengths `bits f j : ℕ`, local maps `localEnc f j : F → (Fin (bits f j) → Bool)`, decoder `decode f : (Fin (∑ j, bits f j) → Bool) → F` recovering `f x` from `C x`, total bit bound `∑ j, bits f j ≤ b`, and `bits f j = 0` for `j ∈ I`. | `bitsPiEquiv`, `Finset.univ` | Instantiated by `rateHalf_nonvacuous_q2_t2` and `mainScheme_nonvacuous_highRate_q7_t2`; `0 ≤ b` enforced explicitly in `HasEvaluationScheme` and `HasFaultTolerantEvaluationScheme`. | `GENERALIZES` |
| Definition 2 (`intro.tex:73-79`) | `reedSolomonEncode`, `reedSolomonEncode_apply`, `range_reedSolomonEncode`, `reedSolomonEncode_eq_mulVec_transpose`, `injective_reedSolomonEncode` | Field `[Field F]`, finite evaluation index `[Fintype ι]`, evaluation points `α : ι → F`, dimension `k : ℕ` (with `Function.Injective α` and `k ≤ Fintype.card ι` for injectivity). | Linear map `(Fin k → F) →ₗ[F] (ι → F)` evaluating `∑ r : Fin k, f r * α j ^ (r : ℕ)` with range equal to `TauCeti.reedSolomonCode α k` and matrix `(TauCeti.grsVandermonde α 1 k)ᵀ`. | `TauCeti.reedSolomonCode`, `TauCeti.grsVandermonde` | Direct interoperability with `TauCeti.reedSolomonCode` proved in `range_reedSolomonEncode`; instantiated on `𝔽_4`, `𝔽_9`, and `𝔽_{49}`. | `FAITHFUL` |
| Theorem 3 (`intro.tex:90-96`) | `exists_evaluationScheme_informal` | Universal big-`O`/`Θ` constants `c₁, c₂, C > 0` quantified outside `∀ {ε γ : ℝ}, 0 < γ → γ < ε → ε < 1`; inner universal quantification over `[Field B] [Fintype B] [Field F] [Algebra B F] [Fintype ι]`, `Function.Bijective α`, `q₀ ≤ Fintype.card B`, `2 ≤ Module.finrank B F`, integer dimension `k : ℕ` with `(k : ℝ) ≤ (1 - ε) * n` (repairing non-integer `k = (1 - ε) n`; see `## Formalization Notes` Item 3), and `I : Finset ι` with `(I.card : ℝ) < γ * n`. | Exhibits universal `c₁ = 4, c₂ = 6, C = 8` and `q₀ = ⌈4 / (ε - γ)⌉₊ + 1 ≥ 2` satisfying `c₁ / (ε - γ) ≤ q₀ ≤ c₂ / (ε - γ)` (`q₀ = Θ(1 / (ε - γ))`) and giving `HasFaultTolerantEvaluationScheme` with bandwidth `C * (n * log_2 q / (ε - γ))`. | `HasFaultTolerantEvaluationScheme`, `reedSolomonEncode`, `linearFunctionFamily`, `Real.logb` | `0 < γ < ε < 1` ensures `0 < 1 - ε` (non-vacuous positive rate `k ≥ 1` for large `n`) and `0 < ε - γ < 1`; `q ≥ q₀ ≥ 2` guards `Real.logb 2 q`. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Remark 3 (`intro.tex:117-119`) | `systematicRSEncode`, `systematicRSEncode_apply_node`, `hasFaultTolerantEvaluationScheme_sum_sq_systematicRS`, `hasEvaluationScheme_sum_sq_systematicRS` | Field `[Field F]`, `[Fintype ι]`, injective `α : ι → F`, systematic embedding `κ : Fin k ↪ ι`, and an evaluation scheme on `reedSolomonEncode α (2 * k - 1)` for `linearFunctionFamily Set.univ`. | Defines the systematic `[n, k]` Reed–Solomon encoder via `Lagrange.interpolate` and proves that local coordinate squaring `c_j ↦ c_j^2` yields an evaluation scheme of the same bandwidth `b` and failure tolerance `I` for `{x ↦ ∑ r, x r ^ 2}`. | `Lagrange.interpolate`, `reedSolomonEncode`, `HasFaultTolerantEvaluationScheme` | `2 * k - 1` guarded by handling `k = 0` separately (`0`-bit scheme) and `k ≥ 1` (`deg(f^2) ≤ 2k - 2 < 2k - 1`). | `FAITHFUL` |
| Remark 4 (`intro.tex:121-129`) | `subfieldBatchPack`, `subfieldBatchPack_dotProduct`, `repr_subfieldBatchPack_dotProduct`, `hasFaultTolerantEvaluationScheme_subfieldBatch`, `exists_batch_recovery_subfieldBatch` | Extension `[Field B] [Field F] [Algebra B F]`, `[Fintype ι] [Fintype τ]`, `B`-basis `ζ : Module.Basis τ B F`, and fault-tolerant scheme on `C : (Fin k → F) → (ι → F)` of bandwidth `b`. | Packs `t = |τ|` vectors `y : τ → Fin k → B` into `x = subfieldBatchPack ζ y`, proves `x ⬝ᵥ (algebraMap B F ∘ c) = ∑ i, (y i ⬝ᵥ c) • ζ i`, induces a `b`-bit scheme for `{y ↦ ∑ i, (y i ⬝ᵥ c) • ζ i}`, and proves a single `≤ b`-bit download simultaneously decodes the entire tuple `fun i : τ ↦ y i ⬝ᵥ c` (`exists_batch_recovery_subfieldBatch`). | `Module.Basis`, `HasFaultTolerantEvaluationScheme`, `linearFunctionFamily`, `bitsPiEquiv` | Captures simultaneous `t`-way amortization in a single `b`-bit download over arbitrary field extensions `F / B`. | `FAITHFUL` |
| Trace orthogonality (`prelim1.tex:18-23`) | `traceOrtho`, `wordTraceOrtho`, `wordTraceBilin`, `wordTraceOrtho_pi`, `wordTraceOrtho_wordTraceOrtho`, `wordTraceOrtho_inf`, `wordTraceOrtho_linearCode` | Extension `[Field B] [Field F] [Algebra B F]` (`[Finite F]` and `[Fintype ι]` on double-orthogonal and intersection-sum identities, matching finite fields `𝔽_Q / 𝔽_q`). | Defines `V^{⊥_B}` and `𝒱^{⊥_B}` via `Algebra.trace B F`, proves `(Π_j V_j)^{⊥_B} = Π_j V_j^{⊥_B}`, `(𝒱^{⊥_B})^{⊥_B} = 𝒱`, `(𝒜 ∩ ℬ)^{⊥_B} = 𝒜^{⊥_B} + ℬ^{⊥_B}`, and `C^{⊥_B} = C^⊥` for `F`-linear codes `C`. | `Algebra.trace`, `Algebra.traceForm`, `Submodule.euclideanDual`, `TauCeti.LinearCode` | Built directly on Mathlib's `Algebra.trace` and `Submodule.euclideanDual`; exercised throughout `LinearSchemes.lean` and `RSFramework.lean`. | `FAITHFUL` |
| Definition 4 (`prelim.tex:3-23`) | `linearEncode`, `IsLinearEvaluationSchemeFor`, `linearSchemeSymbolCost`, `linearSchemeBandwidth`, `ProvidesLinearEvaluationScheme`, `LinearSchemeToleratesFailures` | Subfield extension `[Field B] [Fintype B] [Field F] [Algebra B F]`, `[Fintype ι]`, generator matrix `G : Matrix (Fin k) ι F`, `B`-basis `ζ : Module.Basis τ B F`, target set `P : Set (Fin k → F)`, subspace assignment `φ`, bandwidth `b : ℝ`, and failure set `I : Set ι`. | Captures `∃ w, G *ᵥ w = p ∧ ∀ i, ζ i • w ∈ C^⊥ + Π_j V_j` (equivalent to `∀ w, G *ᵥ w = p → ...` under `LinearIndependent F G.row` via `isLinearEvaluationSchemeFor_iff_forall_mulVec_eq`), bandwidth `(∑ j, dim_B V_j) * Nat.clog 2 |B| = (∑ j, dim_B V_j) * ⌈log_2 |B|⌉₊`, and `V_j = ⊥` for `j ∈ I`. | `Matrix.generatedBy`, `Submodule.euclideanDual`, `Submodule.pi`, `Nat.clog`, `Real.logb` | Equivalence between `Nat.clog 2 |B|` and `⌈Real.logb 2 |B|⌉₊` proved in `linearSchemeBandwidth_eq_sum_mul_ceil_logb`; basis independence proved in `isLinearEvaluationSchemeFor_iff_forall_scalar`. | `FAITHFUL` |
| Proposition 5 (`prelim.tex:26-30`) | `faultTolerantEvaluationScheme_of_providesLinearEvaluationScheme`, `evaluationScheme_of_providesLinearEvaluationScheme` | Finite extension `[Field B] [Fintype B] [Field F] [Finite F] [Algebra B F]`, `[Fintype ι]`, full-row-rank `hG : LinearIndependent F G.row`, basis `ζ : Module.Basis τ B F`, and `hφ : ProvidesLinearEvaluationScheme B G ζ P φ b` (plus `LinearSchemeToleratesFailures P φ I` for the erasure-tolerant form). | Produces `HasFaultTolerantEvaluationScheme (linearEncode G) (linearFunctionFamily P) b I` (and `HasEvaluationScheme` for `I = ∅`) by packing trace evaluations over `B` into `Nat.clog 2 |B|` bits per `B`-symbol. | `ProvidesLinearEvaluationScheme`, `LinearSchemeToleratesFailures`, `HasFaultTolerantEvaluationScheme`, `linearEncode`, `linearFunctionFamily` | Derives `Finite τ` internally via `Module.Finite.finite_basis ζ`; exercised directly in `exists_evaluationScheme_rateHalf` and `exists_faultTolerantEvaluationScheme_main`. | `FAITHFUL` |
| Lemma 6 (`prelim.tex:75-82`) | `forall_smul_mem_euclideanDual_sup_pi_iff`, `isLinearEvaluationSchemeFor_iff_mem_euclideanDual_span_inter` | Finite fields `[Field B] [Field F] [Finite F] [Algebra B F]`, `[Fintype ι]`, code `C : LinearCode F ι`, `B`-subspaces `V : ι → Submodule B F`, `B`-basis `ζ : Module.Basis τ B F`, and `w : ι → F`. | Proves `(∀ i, ζ i • w ∈ C^⊥ + Π_j V_j) ↔ w ∈ (span_F (C ∩ Π_j V_j^{⊥_B}))^⊥`, and specializes to `G.generatedBy`. | `TauCeti.LinearCode`, `Submodule.euclideanDual`, `Submodule.span`, `traceOrtho` | Stated directly on `TauCeti.LinearCode` and `Submodule.euclideanDual`; used directly in Theorem 11. | `FAITHFUL` |
| Definition 7, Remark 5 (`framework.tex:5-18`) | `vanishingPoly`, `degSet`, `sigma`, `sigma_zero_of_lt` | Field `[Field F]`, `[Fintype ι]`, evaluation map `α : ι → F`, integers `q i j : ℕ`, with `hj : j < Fintype.card ι` for `sigma_zero_of_lt`. | Defines `p_A(X) = ∏ j, (X - α j)`, `degSet f = f.support`, `σ_i(j) = degSet (X^{j q^i} %ₘ p_A)`, and proves `σ_0(j) = {j}` for `j < |ι|`. | `Polynomial.modByMonic`, `Polynomial.support` | Monicity `monic_vanishingPoly` ensures `Polynomial.modByMonic` is exact Euclidean remainder of degree `< |ι|`, never triggering monic-division junk values. | `FAITHFUL` |
| Remark 6 (`framework.tex:20-31`) | `modStar`, `vanishingPoly_eq_X_pow_sub_X`, `sigma_of_bijective`, `modStar_mul_pow_eq_baseExpansion_shift` | Finite field `[Field F] [Fintype F]`, `[Fintype ι]`, `hα : Function.Bijective α` for `p_A(X) = X^Q - X` and `σ_i(j) = {j q^i mod* (Q - 1)}`; `2 ≤ q`, `1 ≤ t`, `x < q^t` for the base-`q` circular shift. | Proves `vanishingPoly α = X^{|F|} - X`, `sigma α q i j = {modStar (j * q^i) (|F| - 1)}`, and `modStar (x * q^i) (q^t - 1) = ∑ b ∈ range t, ((x / q^b) % q) * q^((b + i) % t)` (repairing `(b + i) mod (t - 1)` to `(b + i) mod t`; see `## Formalization Notes` Item 1). | `modStar`, `vanishingPoly`, `sigma` | `q ≥ 2, t ≥ 1` ensures `q^t - 1 ≥ 1` and `t ≥ 1`, guarding `%` and `-`; source `(t - 1)` typo disproved by `counterexample_rem_specialSigma_mod_pred`. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Definition 8, Definition 9 (`framework.tex:33-58`) | `IsGoodTuple`, `ellMin`, `ellMax`, `IsConsistent`, `defaultConsistentPoly`, `isConsistent_defaultConsistentPoly` | Extension `[Field B] [Fintype B] [Field F] [Algebra B F]`, `[Fintype ι]`, `α : ι → F`, `k jMin jMax d : ℕ` with `jMin ≤ d` relaxing `jMin < d` (`## Formalization Notes` Item 2). | Encodes all positivity, range, Frobenius-exclusion, and `σ_0`-membership conditions of Definition 8, defines `ellMin = d - jMax` (`= max(0, d - jMax)` in `ℕ`) and `ellMax = min (k - 1) (d - jMin)`, defines `IsConsistent`, and proves consistency of `defaultConsistentPoly`. | `sigma`, `Polynomial.coeff` | `Nat` subtraction in `ellMin` matches `max(0, d - jMax)` identically; `jMax + k - 1` guarded wherever `1 ≤ k`; `jMin = d = 2` boundary witness proved in `counterexample_def_good_strict_jMin_lt_d`. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Lemma 10 (`framework.tex:60-72`) | `forall_mem_traceOrtho_imp_dotProduct_eq_zero` | Finite fields `[Field B] [Fintype B] [Field F] [Finite F] [Algebra B F]`, `[Fintype ι]`, `hα : Function.Injective α`, `1 ≤ k`, `hgood : IsGoodTuple B F α k jMin jMax d`, `p : Fin k → F` supported in `[ellMin, ellMax]`, and `hv : IsConsistent k jMin jMax d p v`. | Choosing `V_j = span_B {v(α_j)}` (`dim_B V_j ≤ 1`, `V_j = ⊥` when `v(α_j) = 0`), proves that any `g : Fin k → F` whose Reed–Solomon evaluation satisfies `∀ j, (reedSolomonEncode α k g) j ∈ (V_j)^{⊥_B}` has `g ⬝ᵥ p = 0`. | `IsGoodTuple`, `IsConsistent`, `reedSolomonEncode`, `traceOrtho`, `Submodule.span` | Instantiated via Theorem 11 in both `exists_evaluationScheme_rateHalf` and `exists_faultTolerantEvaluationScheme_main`. | `FAITHFUL` |
| Theorem 11 (`framework.tex:76-91`) | `exists_faultTolerantLinearEvaluationScheme_of_isGoodTuple`, `exists_linearEvaluationScheme_of_isGoodTuple` | Finite fields `[Field B] [Fintype B] [Field F] [Finite F] [Algebra B F]`, `[Fintype ι]`, `hα : Function.Injective α`, `ζ : Module.Basis τ B F`, `1 ≤ k ≤ |ι|`, `hgood : IsGoodTuple B F α k jMin jMax d`, `P` supported in `[ellMin, ellMax]`, and consistent family `v : (Fin k → F) → F[X]` on `P`. | Produces `φ` satisfying `ProvidesLinearEvaluationScheme` on `grsVandermonde α 1 k` with bandwidth `(|ι| - |I|) * Nat.clog 2 |B|` tolerating `I = {j | ∀ p ∈ P, (v p).eval (α j) = 0}` (and `|ι| * Nat.clog 2 |B|` via `defaultConsistentPoly`). | `IsGoodTuple`, `IsConsistent`, `ProvidesLinearEvaluationScheme`, `LinearSchemeToleratesFailures`, `TauCeti.grsVandermonde` | `I.ncard ≤ Fintype.card ι` ensures `(|ι| - |I| : ℕ)` equals exact integer subtraction; directly powers Section 5. | `FAITHFUL` |
| Theorem 12 (`proofs.tex:4-9`) | `rateHalf_isGoodTuple`, `exists_evaluationScheme_rateHalf` | Finite fields `[Field B] [Fintype B] [Field F] [Algebra B F]`, `[Fintype ι]`, `hα : Function.Bijective α` (`n = Q = q^t`), `ht : 2 ≤ Module.finrank B F`, and `(k : ℝ) ≤ Q * (⌊q/2⌋ / q) * (1 - 1/q)` (with zero extra `1 ≤ k` binder). | Proves `HasEvaluationScheme (reedSolomonEncode α k) (linearFunctionFamily Set.univ) (n * Nat.clog 2 q)`. | `HasEvaluationScheme`, `reedSolomonEncode`, `linearFunctionFamily`, `Nat.clog` | Jointly inhabited on `𝔽_4 / 𝔽_2` (`q = 2, t = 2, Q = 4, k = 1, b = 4`) in `rateHalf_nonvacuous_q2_t2`; `k = 0` handled via `hasFaultTolerantEvaluationScheme_zero_dim`. | `FAITHFUL` |
| Claim 14 (`proofs.tex:101-104`) | `delta_ge_useful` | `q : ℕ` with `2 ≤ q`, reals `ε γ δ : ℝ` with `γ + 1 / q ≤ δ` and `δ ≤ ε`. | Proves `(1 - ε) / (q - 1) + γ / (1 - 1 / q) ≤ δ`. | Real division on `ℝ` | `2 ≤ q` ensures `q > 0`, `q - 1 > 0`, and `1 - 1 / q > 0`, avoiding `/ 0`. | `FAITHFUL` |
| Claim 15 (`proofs.tex:118-128`) | `mainScheme_isGoodTuple` | Bijective `α : ι → F`, `2 ≤ Module.finrank B F`, `0 < γ`, `γ + 1 / q ≤ δ`, `δ < ε`, `(ε - δ) * q = (m : ℝ)`, `1 ≤ k`, `(k : ℝ) ≤ Q * (1 - ε)`, and largest integer `s` with `s < 1 / (ε - δ) ≤ s + 1`. | Proves `(jMin r, jMax r, d r)` is good for all `r < s`, `d 0 ≤ jMax 0`, `(k - 1) + Q * γ ≤ d (s - 1) - jMin (s - 1)`, and `Q * γ - 1 ≤ (d r - jMin r) - ((d (r + 1) : ℝ) - (jMax (r + 1) : ℝ))` for `r + 1 < s` (casting `d (r + 1) - jMax (r + 1)` in `ℝ` so negative values are not truncated). | `IsGoodTuple` | `jMin r ≤ d r`, `k ≤ Q`, `1 ≤ k`, and `1 ≤ s` proved before casting `ℕ` differences to `ℝ`; inhabited on `𝔽_{49} / 𝔽_7` (`q = 7, t = 2, k = 28`). | `FAITHFUL` |
| Claim 16 (`proofs.tex:197-207`) | `exists_consistent_decomposition` | Same parameters as `mainScheme_isGoodTuple` (`[Finite ι]`, avoiding unused `[Fintype ι]`), `I : Finset ι` with `(I.card : ℝ) < γ * Q`, and `p : Fin k → F`. | Constructs `pSeq : Fin s → (Fin k → F)` and `vSeq : Fin s → F[X]` such that each `pSeq r` has support in `[ellMin_r, ellMax_r]`, `IsConsistent ... (pSeq r) (vSeq r)`, `(vSeq r).eval (α i) = 0` for all `i ∈ I`, and `∑ r, pSeq r = p`. | `ellMin`, `ellMax`, `IsConsistent`, `Lagrange.interpolate` | Uses `Lagrange.interpolate` over `I.filter (α · ≠ 0)` with factor `X^(jMin r)` handling `0 ∈ α '' I`, and sets `pSeq r = 0, vSeq r = 0` when `d (r + 1) ≤ jMax (r + 1)`. | `FAITHFUL` |
| Theorem 13 (`proofs.tex:68-82`) | `exists_faultTolerantEvaluationScheme_main` | Finite fields `[Field B] [Fintype B] [Field F] [Algebra B F]`, `[Fintype ι]`, `hα : Function.Bijective α` (`n = Q = q^t`), `2 ≤ Module.finrank B F`, `0 < γ`, `γ + 1 / q ≤ δ`, `δ < ε`, `(ε - δ) * q = (m : ℝ)`, `(k : ℝ) ≤ Q * (1 - ε)` (zero extra `1 ≤ k` binder), and `I : Finset ι` with `(I.card : ℝ) < γ * Q`. | Proves `HasFaultTolerantEvaluationScheme (reedSolomonEncode α k) (linearFunctionFamily Set.univ) ((n - I.card) * (1 / (ε - δ)) * Nat.clog 2 q) I`. | `HasFaultTolerantEvaluationScheme`, `reedSolomonEncode`, `linearFunctionFamily`, `Nat.clog` | Jointly inhabited in the high-rate, multi-window, non-empty erasure regime on `B = ZMod 7`, `F = GaloisField 7 2` (`n = 49, k = 28 > 49/2, |I| = 6, b = 903`) in `mainScheme_nonvacuous_highRate_q7_t2` (as well as `mainScheme_nonvacuous_q3_t2`); `ε - δ > 0` guards `1 / (ε - δ)`. | `FAITHFUL` |
| Remark 8 (`proofs.tex:89-94`) | `exists_faultTolerantEvaluationScheme_shortened` | Finite fields `[Field B] [Fintype B] [Field F] [Finite F] [Algebra B F]`, `[Fintype ι]`, injective `α : ι → F` (`n ≤ Q = q^t`), `2 ≤ Module.finrank B F`, `0 < γ`, `γ + 1 / q ≤ δ < ε`, `(ε - δ) * q = (m : ℝ)`, `(k : ℝ) ≤ Q * (1 - ε)`, and `I : Finset ι` with `(Q - n) + I.card < γ * Q` (strict `<` matching Theorem 13; see `## Formalization Notes` Item 6). | Treats `F \ range α` as `Q - n` failed nodes in the full-length `[Q, k]` RS code to obtain `HasFaultTolerantEvaluationScheme` on `reedSolomonEncode α k` with bandwidth `(n - I.card) * (1 / (ε - δ)) * Nat.clog 2 q` tolerating `I`. | `HasFaultTolerantEvaluationScheme`, `reedSolomonEncode`, `linearFunctionFamily`, `Nat.clog` | `n ≤ Q` proved from `Function.Injective α` so `Q - n` has no `ℕ` underflow and `Q - ((Q - n) + |I|) = n - |I|`. | `SOURCE_REPAIRED` (see `## Formalization Notes`) |
| Fact 17 (`lb.tex:3-7`) | `IsMaximalMDSMatrix`, `isMaximalMDSMatrix_iff`, `not_isMaximalMDSMatrix_rs` | Finite field `[Field F] [Fintype F] [DecidableEq F]`, `[Fintype ι]`, `hα : Function.Injective α`, `1 ≤ k ≤ |ι|`. | Proves `¬ IsMaximalMDSMatrix (grsVandermonde α 1 k)`, extending by a fresh point in `F` when `|ι| < |F|` and by column `(0, ..., 0, 1)ᵀ` (doubly-extended RS code) when `|ι| = |F|`. | `TauCeti.IsMDS`, `TauCeti.grsVandermonde`, `Matrix.generatedBy` | Covers both `n < Q` and `n = Q` cases on canonical `TauCeti.grsVandermonde` and `TauCeti.IsMDS`. | `FAITHFUL` |
| Observation 18 (`lb.tex:15-21`) | `observation_nonmax_lb_symbolCost`, `observation_nonmax_lb`, `observation_nonmax_lb_bandwidth` | Finite extension `[Field B] [Fintype B] [Field F] [Finite F] [Algebra B F] [DecidableEq F]`, `[Fintype ι]`, `k < |ι|` (repairing omitted boundary guard `k = n`; see `## Formalization Notes` Item 4), full-row-rank `hli : LinearIndependent F G.row`, `hMDS : IsMDS G.generatedBy` (which implies `1 ≤ k`), `¬ IsMaximalMDSMatrix G`, and `ProvidesLinearEvaluationScheme B G ζ Set.univ φ b` (or per-functional `IsLinearEvaluationSchemeFor` for symbol cost). | Proves `max (max (k + t - 1) (t * n / (n - k + 1))) (n * log_q (n / (n - k + 1))) ≤ b` (and `≤ linearSchemeSymbolCost (φ g)` for some `g`). | `TauCeti.IsMDS`, `IsMaximalMDSMatrix`, `ProvidesLinearEvaluationScheme`, `linearSchemeSymbolCost`, `Real.logb` | `1 ≤ k` derived internally from `hMDS.ne_bot`; `k < n` ensures `n - k + 1 ≥ 2 > 0` and `k < Q` (via dual MDS arc bound), with disproof at `k = n = 5` in `counterexample_obs_nonmax_lb_k_eq_n`. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Proposition 19 (`lb.tex:26-34`) | `proposition_lb`, `proposition_lb_bandwidth` | Finite extension `[Field B] [Fintype B] [Field F] [Fintype F] [Algebra B F] [DecidableEq F]`, `[Fintype ι]`, `IsLinearEvaluationSchemeFor B G ζ p V`, `G *ᵥ w = p`, and `∀ y ∈ G.generatedBy^⊥, dStar ≤ hammingDist w y` (zero redundant `[Finite τ]`). | Proves `n * log_q (1 / (1 - (1 - 1/Q) * dStar / n)) ≤ ∑ j, dim_B (V j) ≤ linearSchemeBandwidth B V`. | `IsLinearEvaluationSchemeFor`, `Submodule.euclideanDual`, `hammingDist`, `Real.logb` | Handles `n = 0` (`0 ≤ 0`) and proves `1 - (1 - 1/Q) * dStar / n ≥ 1/Q > 0` for `n ≥ 1` (`dStar ≤ n`), guarding `/ 0` and `Real.logb`. | `FAITHFUL` |
| Corollary 20 (`lb.tex:37-41`) | `corollary_lb_rs`, `corollary_lb_mds_of_conjecture`, `corollary_lb_mds_unconditional` | Finite extension `[Field B] [Fintype B] [Field F] [Finite F] [Algebra B F]`, `[Fintype ι]`, `k + 2 ≤ n`, `ProvidesLinearEvaluationScheme B G ζ Set.univ φ b` (zero extra `1 ≤ k` or `[Finite τ]` binders): unconditional for Reed–Solomon codes (`corollary_lb_rs`), unconditional for MDS codes with `n = k + 2 ∨ k ≤ 3` (`corollary_lb_mds_unconditional`), and conditional on `InformationTheory.MdsCoveringRadiusLowerBoundConjecture` for general MDS codes (`corollary_lb_mds_of_conjecture`; see `## Formalization Notes` Item 5). | Proves `n * log_q (n / (n - k + 3)) ≤ b`. | `TauCeti.IsMDS`, `TauCeti.coveringRadius`, `InformationTheory.MdsCoveringRadiusLowerBoundConjecture`, `ProvidesLinearEvaluationScheme` | `k + 2 ≤ n` ensures `n - k + 3 ≥ 5 > 0` and exact `ℕ` subtraction; `[5, 1, 5]_2` counterexample to the proof's unrestricted `r(C) ≥ n - k - 1` and `n ≤ 2Q` assertions formalized in `counterexample_mds_covering_and_length_at_k_one`. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
