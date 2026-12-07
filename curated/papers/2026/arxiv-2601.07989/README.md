# Formalization of `arXiv:2601.07989v1`: Distributed Detection under Stringent Resource Constraints

## Source & Attribution

- **Title**: *Distributed Detection under Stringent Resource Constraints*
- **Author(s)**: Abdelaziz Bounhar, Mireille Sarkiss, Michèle Wigger
- **Copyright**: Copyright © 2026 Abdelaziz Bounhar, Mireille Sarkiss, Michèle Wigger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.07989 (`arXiv:2601.07989v1`); arXiv cs.IT (2026), compiled LaTeX source in `ResourceLimited_Detection_v5.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`, module system) formalization of every compiled definition, theorem, remark, and corollary in `ResourceLimited_Detection_v5.tex` (`arXiv:2601.07989v1`), proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or open-conjecture hypotheses.

Reusable background machinery built on top of `Mathlib` and `TauCeti` (Hamming thickenings and Marton's blowing-up lemma, non-asymptotic/asymptotic/randomized Stein converses, strong typicality, and type-class exponential bounds) resides in shared `PaperLib` modules, while all paper-specific definitions, coding schemes, converse arguments, errata counterexamples, and main theorems live under `namespace Papers.arxiv_2601_07989`.

*Numbering note*: In `ResourceLimited_Detection_v5.tex`, the `corollary` environment shares the `theorem` counter, so the compiled sequence of main results is **Theorem 1**, **Corollary 2**, **Theorem 3**, and **Theorem 4** (along with Definitions 1–2 and Remarks 1–2). The Lean identifiers `corollary1_when_comm_never_helps` and `corollary1_testing_against_independence` correspond to compiled **Corollary 2**.

## Results Formalized

| Source item (`arXiv:2601.07989v1`) | Lean 4 declaration(s) | Module |
| :--- | :--- | :--- |
| Sec. II.A & Def. 1 (Eqs. (8a)–(8b)) | `DetectionScheme`, `typeIError`, `typeIIError`, `IsRateAchieved`, `IsSublinearSeq`, `IsSublinAchievable`, `steinExponentSublin` | [`Defs.lean`](Papers/arxiv_2601_07989/Defs.lean) |
| Sec. II.B Thm. 1 (Eqs. (9a)–(11)) + Apps. A–B | `zeroRate_detection_scheme_converse`, `sublin_case1_converse`, `sublin_case1_achievable`, `thm_sublinear_case1`, `sublin_case2_converse_general`, `sublin_case2_achievable_general`, `thm_sublinear_case2_general`, `thm_sublinear_case2`, `thm_sublinear` | [`ZeroRateConverse.lean`](Papers/arxiv_2601_07989/ZeroRateConverse.lean), [`SublinearUses.lean`](Papers/arxiv_2601_07989/SublinearUses.lean) |
| Sec. II.B Remark 1 (finite `k ≥ 1`) | `remark1_finite_k_case1`, `remark1_finite_k_case2` | [`SublinearUses.lean`](Papers/arxiv_2601_07989/SublinearUses.lean) |
| Sec. II.B Remark 2 (Case 2 without `supp(P) ⊆ supp(Q)`) | `remark2_no_support` | [`SublinearUses.lean`](Papers/arxiv_2601_07989/SublinearUses.lean) |
| Sec. II.B Corollary 2 (Eqs. (12)–(13)) | `exponentE1_eq_klDiv_snd_iff`, `corollary1_when_comm_never_helps`, `corollary1_testing_against_independence` | [`SublinearUses.lean`](Papers/arxiv_2601_07989/SublinearUses.lean) |
| Sec. III & Def. 2, Thm. 3 (Eq. (23)) + App. C / Fig. 3 | `IsZeroCostFn`, `IsSublinearCostSeq`, `SatisfiesASCost`, `steinExponentStrCost`, `padDetectionScheme`, `strCost_case1_achievable`, `strCost_case1_converse`, `thm_resources_case1`, `strCost_case2_achievable_general`, `strCost_case2_converse`, `thm_resources_case2`, `thm_resources` | [`Defs.lean`](Papers/arxiv_2601_07989/Defs.lean), [`SublinearCost.lean`](Papers/arxiv_2601_07989/SublinearCost.lean) |
| Sec. IV setup, `E₁`, `E₂`, `E₃` (Eqs. (25a)–(25c)), Thm. 4 (Eqs. (26)–(28)) + Apps. D–E | `expectedCost`, `steinExponentExpCostH0`, `steinExponentExpCostBoth`, `exponentE1`, `exponentE2`, `exponentE3`, `exists_fin_two_detection_witness`, `expCostH0_le_exponentE1`, `expCostBoth_case2_le_exponentE3`, `expCostH0_case2_le_exponentE2`, `expCostH0_case2_achievable`, `expCostBoth_case2_achievable`, `thm_expected_case1`, `thm_expected_case2_H0`, `thm_expected_case2_both`, `thm_expected` | [`Defs.lean`](Papers/arxiv_2601_07989/Defs.lean), [`ExpectedCostConverse.lean`](Papers/arxiv_2601_07989/ExpectedCostConverse.lean), [`ExpectedCostAchievability.lean`](Papers/arxiv_2601_07989/ExpectedCostAchievability.lean), [`ExpectedCost.lean`](Papers/arxiv_2601_07989/ExpectedCost.lean) |
| Compiled-source discrepancy witnesses | `erratum_step64_counterexample`, `erratum_Dn_bound_counterexample`, `erratum_allQU_counterexample`, `erratum_kprime_cost_min_counterexample`, `erratum_f2_zero_support_counterexample` | [`ErrataCounterexamples.lean`](Papers/arxiv_2601_07989/ErrataCounterexamples.lean) |

## File Map & Entrypoint

- Entrypoint umbrella: [`../arxiv_2601_07989.lean`](Papers/arxiv_2601_07989/) (`import Papers.arxiv_2601_07989`)
- Core definitions & witness: [`Defs.lean`](Papers/arxiv_2601_07989/Defs.lean)
- Zero-rate converse: [`ZeroRateConverse.lean`](Papers/arxiv_2601_07989/ZeroRateConverse.lean)
- Theorem 1, Remarks 1–2, Corollary 2: [`SublinearUses.lean`](Papers/arxiv_2601_07989/SublinearUses.lean)
- Theorem 3 (almost-sure sublinear block cost): [`SublinearCost.lean`](Papers/arxiv_2601_07989/SublinearCost.lean)
- Theorem 4 converses: [`ExpectedCostConverse.lean`](Papers/arxiv_2601_07989/ExpectedCostConverse.lean)
- Theorem 4 Case 2 achievability: [`ExpectedCostAchievability.lean`](Papers/arxiv_2601_07989/ExpectedCostAchievability.lean)
- Theorem 4 assembly: [`ExpectedCost.lean`](Papers/arxiv_2601_07989/ExpectedCost.lean)
- Errata counterexamples & detailed notes: [`ErrataCounterexamples.lean`](Papers/arxiv_2601_07989/ErrataCounterexamples.lean), [Formalization Notes](#formalization-notes)

## Formalization Notes

This note records mathematical discrepancies verified in the compiled LaTeX source of
`arXiv:2601.07989v1` (`ResourceLimited_Detection_v5.tex`,
Abdelaziz Bounhar, Mireille Sarkiss, and Michèle Wigger, *Distributed Detection under Stringent
Resource Constraints*) while authoring the Lean 4 formalization. The main theorems themselves
(Theorems 1, 3, and 4, Remarks 1–2, and Corollary 2) are true as stated; every item below concerns
proof or auxiliary intermediate claims in `arXiv:2601.07989v1`, each witnessed by a compiled
genuine-carrier counterexample in
[`ErrataCounterexamples.lean`](Papers/arxiv_2601_07989/ErrataCounterexamples.lean) and repaired in the formalization.

---

### 1. Achievable padding blocklength in the proof of Theorem 3 (`c_min` vs `c_max`)

- **Compiled source location**: `ResourceLimited_Detection_v5.tex`, Section III, proof of
  Theorem 3, line 425.
- **Discrepancy**: The proof defines the number of channel uses as
  `k'(n) = C_n / \min_{x \neq 0} c(x)`. When the cost function `c : \mathcal{X} \to \mathbb{R}_{\ge 0}`
  is non-constant on nonzero inputs (with `\min_{x \neq 0} c(x) < \max_x c(x)`), using
  `k'(n)` channel uses and transmitting an arbitrary input symbol `x_0` or `x_1` on those
  `k'(n)` coordinates can produce total block cost exceeding `C_n`, violating the almost-sure
  constraint `\sum_{i=1}^n c(X_i) \le C_n` (Eq. (21)).
- **Counterexample**:
  [`erratum_kprime_cost_min_counterexample`](Papers/arxiv_2601_07989/ErrataCounterexamples.lean) exhibits `X = Fin 3`,
  `c(x) = x`, `C_n = \sqrt{n} + 1` (`C_{16} = 5`), and `x \in (\mathrm{Fin}\ 3)^{16}` of
  Hamming weight `5 \le C_{16} / \min_{x \neq 0} c(x) = 5` with `blockCost c x = 10 > 5 = C_{16}`.
- **Repair**: [`strCost_case1_achievable`](Papers/arxiv_2601_07989/SublinearCost.lean) replaces `\min_{x \neq 0} c(x)` with
  `maxCost c = \max_{x \in \mathcal{X}} c(x)` (`k_{\text{use}}(n) = \min(\lfloor C_n / \max_x c(x) \rfloor, n)`),
  which still grows to `\infty` sublinearly in `n` while guaranteeing
  `\sum_{i=1}^n c(X_i) \le k_{\text{use}}(n) \max_x c(x) \le C_n` almost surely.

---

### 2. Support assumption and Theorem 4 Case 1 converse routing in Appendix E.1

- **Compiled source location**: `ResourceLimited_Detection_v5.tex`, Section IV, proof of
  Theorem 4, line 482, and Appendix E.1, lines 952–956 (the `F_U = Q_U` change-of-measure lower
  bound).
- **Discrepancy**: Two related issues occur in this argument:
  1. Line 952 asserts for `F_U = Q_U` that
     `\Pr[U^n \in \tilde{\mathcal{U}}^n \cap \mathcal{T}^{(n)}_{\mu_n/2}(Q_U) \mid \mathcal{H}=0] \ge 2^{-n(D(Q_U \| P_U) + o(1))}`
     (treating `D(Q_U \| P_U)` as finite), whereas the paper's standing assumptions only require
     `Q_{UV}(u, v) > 0` for all `(u, v)` (`P_U` need not have full support). When `P_U(u_0) = 0` for
     some `u_0 \in \mathcal{U}`, `D(Q_U \| P_U) = +\infty` and the true probability is `0` for all
     `n \ge 1` and `\mu \in (0, 1)`.
  2. Line 482 routes the Case 1 (Eq. (26)) converse to Appendix E, whose construction
     implicitly relies on the fully-connected bound `\gamma_Q > 0` (which fails in Case 1).
- **Counterexample**:
  [`erratum_f2_zero_support_counterexample`](Papers/arxiv_2601_07989/ErrataCounterexamples.lean) constructs
  `P = PMF.pure (0, 0)`, `Q = PMF.uniformFintype (Fin 2 \times Fin 2)` (`Q > 0`), and binary
  symmetric channel `BSC(1/4)` (`\neg \mathrm{HasZeroErrorInputPair}\ \Gamma`), and proves that
  `\Pr_{P_U^n}[U^n \in \mathcal{T}^{(n)}_{\mu/2}(Q_U)] = 0` for every `n \ge 1` and
  `\mu \in (0, 1)`.
- **Repair**: [`expCostH0_le_exponentE1`](Papers/arxiv_2601_07989/ExpectedCostConverse.lean) proves the `E_1` converse in
  both Case 1 and Case 2 directly via [`subexp_highProb_factor_converse`](Papers/arxiv_2601_07989/ZeroRateConverse.lean)
  (using only `1 - P_U^n(\tilde{\mathcal{U}}^n) \to 0` and subexponential codeword counts), and
  [`expCostBoth_case2_le_exponentE3`](Papers/arxiv_2601_07989/ExpectedCostConverse.lean) works directly with a
  minimizer `\mu_{UV}` of `E_3` (where `\mu_U = Q_U`, `\mu_V = P_V`, and
  `D(\mu_{UV} \| Q_{UV}) < \infty`) rather than changing measure through `P_U^n` as in
  Appendix E.1.

---

### 3. Typical-set intersection fraction in Appendix E under `H = 1` expected cost

- **Compiled source location**: `ResourceLimited_Detection_v5.tex`, Appendix E, lines 919–922
  (the typical-set cardinality-ratio step).
- **Discrepancy**: From `\Pr[U^n \in \mathcal{T}^{(n)}_{\mu_n/2}(Q_U) \cap \tilde{\mathcal{U}}^n \mid \mathcal{H}=1] \to 1`,
  line 921 claims that the cardinality ratio
  `|\mathcal{T}^{(n)}_{\mu_n/2}(Q_U) \cap \tilde{\mathcal{U}}^n| / |\mathcal{T}^{(n)}_{\mu_n/2}(Q_U)| \to 1`,
  reasoning that sequences in `\mathcal{T}^{(n)}_{\mu_n/2}(Q_U)` have approximately equal
  probability. However, for non-uniform `Q_U` with `\mu_n n \to \infty`, typical empirical
  frequencies near `Q_U` can differ in per-sequence probability by exponential factors
  `2^{\Theta(n \mu_n)}`, so an asymptotically full-measure subset `\mathcal{T}^{(n)}_{\mu_n/4}(Q_U)`
  under `Q_U^n` can occupy a vanishing fraction of the larger combinatorial shell
  `\mathcal{T}^{(n)}_{\mu_n/2}(Q_U)`.
- **Counterexample**:
  [`erratum_allQU_counterexample`](Papers/arxiv_2601_07989/ErrataCounterexamples.lean) takes `Q_U = Bernoulli(2/3)`
  (more precisely `(1/3, 2/3)` on `Fin 2`), `c(x) = 1_{x \neq 0}`, `C_n = 16(\sqrt{n} + 1)`, and
  `enc(n)(u) = 0^n` on `\mathcal{T}^{(n)}_{\mu_n/4}(Q_U)` and `1^n` outside (with
  `\mu_n = (\lfloor n^{1/4} \rfloor + 1)^{-1}`), and proves both
  `\mathbb{E}_{Q_U^n}[blockCost c (enc(n))] \le C_n`,
  `Q_U^n(\mathcal{T}^{(n)}_{\mu_n/2}(Q_U) \cap \tilde{\mathcal{U}}^n) \to 1`, and
  `|\mathcal{T}^{(n)}_{\mu_n/2}(Q_U) \cap \tilde{\mathcal{U}}^n| / |\mathcal{T}^{(n)}_{\mu_n/2}(Q_U)| \to 0`.
- **Repair**: [`expCostBoth_case2_le_exponentE3`](Papers/arxiv_2601_07989/ExpectedCostConverse.lean) avoids that
  cardinality-ratio step altogether; instead it applies
  [`expCostH0_le_exponentE1`](Papers/arxiv_2601_07989/ExpectedCostConverse.lean) and directly uses
  `\Pr_{Q_U^n}[\tilde{\mathcal{U}}^n] \to 1` (`\mu_U = Q_U`) together with
  `\Pr_{\mu^n}[\mathcal{T}^{(n)}_{\mu_n}(\mu)] \to 1`.

---

### 4. Markov union bound for `\mathcal{D}_n` in Appendix E.2

- **Compiled source location**: `ResourceLimited_Detection_v5.tex`, Appendix E.2, line 1137
  (the lower bound on `\Delta_n`), referenced on line 1195.
- **Discrepancy**: For `\eta \in (0, 1 - \epsilon)` and `\Pr[\hat{\mathcal{H}} = 1 \mid \mathcal{H} = 0] = \alpha_n \le \epsilon`,
  Markov's inequality applied to `1 - \Pr[(V^n, Y^n) \in \mathcal{A}_n \mid U^n, V^n]` gives
  `\Pr[\Pr[(V^n, Y^n) \in \mathcal{A}_n \mid U^n, V^n] < \eta] \le \alpha_n / (1 - \eta) \le \epsilon / (1 - \eta)`,
  not `(1 - \epsilon) / \eta`. For every `\eta \in (0, 1 - \epsilon)`, `(1 - \epsilon) / \eta > 1`,
  making the lower bound
  `1 - \frac{C_n}{c_{\min} k'(n)} - \frac{|\mathcal{V}|}{4\mu_n^2 n} - \frac{1 - \epsilon}{\eta}`
  strictly negative for every `n`, so it cannot bound `\Delta_n` away from `0` on line 1195.
- **Counterexample**:
  [`erratum_Dn_bound_counterexample`](Papers/arxiv_2601_07989/ErrataCounterexamples.lean) gives an explicit `Fin 2`
  detection scheme at `n = 65536` (`\epsilon = 1/2`, `\eta = 1/4 < 1 - \epsilon`, `\alpha_n = 0`)
  where the printed bound in Appendix E.2 is strictly negative while the corrected
  Markov bound `1 - \dots - \alpha_n / (1 - \eta)` is strictly positive.
- **Repair**: [`expCostH0_case2_le_exponentE2`](Papers/arxiv_2601_07989/ExpectedCostConverse.lean) proves the corrected
  Markov bound `1 - \dots - \alpha_n / (1 - \eta)` in `expCostH0_D_set_mass_lb` and fixes
  `\eta = (1 - \epsilon') / 2` (for `\epsilon < \epsilon' < 1`) so `\alpha_n / (1 - \eta) < 1 - \eta`.

---

### 5. Exponent sign on `\gamma_{\min}` in the blowing-up upper bound in Appendix E.2

- **Compiled source location**: `ResourceLimited_Detection_v5.tex`, Appendix E.2, lines 1165–1166
  (the blowing-up upper bound) and lines 1184, 1187 (the resulting logarithmic error term).
- **Discrepancy**: In the blowing-up upper bound on `Q(Y^n \in \hat{\mathcal{A}}^{\ell_n}(V^n))`,
  lines 1165–1166 print a factor `\gamma_{\min}^{\ell_n}` (`\le 1`), which gives the reversed
  inequality: upper-bounding a single flip's probability increase requires `\gamma_{\min}^{-\ell_n}`
  (`(\gamma_{\min}^{-1})^{\ell_n} \ge 1`). Equivalently, lines 1184 and 1187 print
  `+\frac{\ell_n}{n}\log(\gamma_{\min} \cdot |\mathcal{Y}|)` instead of
  `+\frac{\ell_n}{n}\log(|\mathcal{Y}| / \gamma_{\min})`.
- **Counterexample**:
  [`erratum_step64_counterexample`](Papers/arxiv_2601_07989/ErrataCounterexamples.lean) constructs `Q = \mathrm{Unif}(\mathrm{Fin}\ 2 \times \mathrm{Fin}\ 2)`,
  `BSC(1/4)` (`\gamma_{\min} = 1/4`), blocklength `n = 4`, radius `\ell = 1`, and a decoder
  accepting `(1, 1, 1, 1)`, showing
  `\beta_4 \exp(4 h_b(1/4)) |\mathcal{Y}|^1 \gamma_{\min}^1 = 1/54 < 13/256 = Q(Y^4 \in \hat{\mathcal{A}}^1(V^4))`.
- **Repair**: [`expCostH0_case2_le_exponentE2`](Papers/arxiv_2601_07989/ExpectedCostConverse.lean) uses the corrected
  blowing-up inequality `pi_hammingThickening_le_of_support` with factor `\gamma_{\min}^{-\ell_n}`
  and vanishing error term `(\ell_n / n) \log(|\mathcal{Y}| / \gamma_{\min}) \to 0`.
