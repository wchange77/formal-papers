# Lean 4 Formalization of `arXiv:2407.06386`

> **Case-2 Formalization Notice (Formal Disproofs of Main Claims & Omitted Dependents)**
>
> Upon formalizing *A Kalman filter for linear systems driven by time-space Brownian sheet* (`arXiv:2407.06386v1`, dated 2024-07-08; `main.tex`), all well-posed Section 2–7.1 definitions, canonical two-parameter Brownian sheet and Wiener integral constructions, Goursat kernel theory, observation-span representation, and exact closed-form constant-signal filter are formally proved in Lean 4, while the main multi-parameter innovation, representation, Kalman filter, and Riccati equations claimed in Sections 3–7.2 are **not valid as stated** under the paper's own standing hypotheses.
>
> Accordingly, this development:
> 1. Formally establishes all sound definitions, structural lemmas, and positive results (plus repairs of minor 1-off indexing typos) in `Papers.arxiv_2407_06386` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound` — zero extra axioms, zero imported megatheorems).
> 2. Formally proves public, `sorry`-free counterexample theorems (`Papers.arxiv_2407_06386.refute_*`) strictly under **standard Lean axioms** and the paper's standing hypotheses (together with the standing non-vacuity theorem [`Papers.arxiv_2407_06386.exists_nondegenerate_filteringNoiseSystem_and_coeff`](Papers/arxiv_2407_06386/SignalRefutations.lean)).
> 3. **Omits** conditional proofs of strictly dependent broken downstream results (no `(hFalse : ...) → MainThm` wrappers), as itemized in [`## Refuted Key Results`](#refuted-key-results) and [Formalization Notes](#formalization-notes).

## Formalization Notes

All items below refer strictly to the compiled text of `main.tex` (`arXiv:2407.06386v1`, dated 2024-07-08; up to `\end{document}` at line 697). Non-compiled `%`-comments (such as lines 548–552) are excluded. Every counterexample and disproof cited below is formally verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on genuine `IsFilteringNoiseSystem` and `FilteringCoeff` instances, whose non-vacuity is established by `Papers.arxiv_2407_06386.exists_nondegenerate_filteringNoiseSystem_and_coeff` (`SignalRefutations.lean`).

---

### A. Minor Statement, Indexing, and Notational Discrepancies (Amended in Lean)

### 1. One-off indexing shift in `J_n` (Eq. (3.5), `main.tex:288,302`) and Eq. (3.7) (`main.tex:334`), and continuity assumption in Lemma 3.1(i)
- **Compiled text**: `main.tex:288, 302, 334` defines `J_n h(t, x)` and writes Eq. (3.7) with `n + 1` nested integrals `(∫_0^{u_1} ... ∫_0^{u_n} h(u_1) ... h(u_{n+1}) du_1 ... du_n) du_{n+1}` at index `n ≥ 0`. At `n = 0`, this gives `∫_0^{(t,x)} h(u_1) du_1`, which vanishes at `(0, 0)`, so `y_0 ∑_{n=0}^∞ J_n h(t, x)` satisfies `y(0, 0) = 0 ≠ y_0` rather than the initial/boundary condition `y(0, x) = y(t, 0) = y_0` in Eq. (3.1) (`main.tex:280`).
- **Formal counterexample**: `Papers.arxiv_2407_06386.not_solves_pde_iteratedKernelShifted` (`SignalKernel.lean`) shows that for `h ≡ 1` and `y_0 = 1`, the shifted series equals `I_0(2√(tx)) - 1`, violating `y(1, 1) = 1 + ∫_{[0,1]^2} y`.
- **Formalization**: `iteratedKernel` (`SignalKernel.lean`) shifts the indexing so `J_0 = 1` on `ζ ≤ z` and `J_{n+1} h(ζ; z) = ∫_ζ^z h(u) J_n h(ζ; u) du`. Under this indexing, the integral form of Lemma 3.1(i) (`riemannKernel_integral_eq`, `pde_integral_eq_unique`), Remark 3.2 (`iteratedKernel_mul_sep` in `KernelSeparability.lean`), and Eq. (3.7) (`integral_signalL2_eq_riemannKernel` in `FilteringSystem.lean`) hold for bounded measurable `h` (respectively `F`). For the pointwise classical mixed partial derivative `∂_t ∂_x y(t, x) = h(t, x) y(t, x)` on `(0, ∞)^2` in Lemma 3.1(i) (`Eq. (3.1)`–`Eq. (3.2)`), `deriv_deriv_riemannKernel` (`SignalKernelPDE.lean`) strengthens bounded measurable `h` to `Continuous h`.

### 2. Arbitrary observation boundary `U_0 ∈ ℝ` vs `\mathbb{E}[Y_0]` (Eq. (2.4), `main.tex:211` vs `173, 586`)
- **Compiled text**: Unlike the 1-parameter model (`U(0) = \mathbb{E}[X_0]`, `main.tex:173`) and Section 7.1 (`U_0 = \mathbb{E}[\theta]`, `main.tex:586`), Eq. (2.4) (`main.tex:211`) specifies an arbitrary deterministic constant `U_0 ∈ \mathbb{R}`.
- **Formal consequence**: Under the literal standing assumption `U_0 ∈ \mathbb{R}`, `Papers.arxiv_2407_06386.integral_innovationL2_eq_U₀` (`InnovationSpan.lean`) proves `\mathbb{E}[N(z)] = U_0`, while `Papers.arxiv_2407_06386.integral_innovationL2_eq_zero` proves `\mathbb{E}[N(z)] = 0` when `U_0 = 0`, and `Papers.arxiv_2407_06386.refute_innovation_mean_4_2_ii` (`FilterRefutations.lean`) exhibits the counterexample with `U_0 = 1` where `\mathbb{E}[N(1, 1)] = 1 ≠ 0` (even though `Y_0 ~ N(0, 1)` so `\mathbb{E}[Y_0] = 0`).

### 3. Minor typographical slips and section numbering note
- `main.tex:207`: extraneous closing parenthesis `Y(0,x))` and `main.tex:214`: `independent pf` (`of`).
- `main.tex:240`: `f(\zeta)` written for `F(\zeta)`.
- `main.tex:340`: `Y_0^2` written for `\mathbb{E}[Y_0]^2` (line `338`) prior to differentiation; deterministic `Y_0` or differentiation eliminates the difference.
- `main.tex:374` (Eq. (4.3)): `D(z) U(dz)` written instead of `D(z) B_2(dz)` (compare Eq. (4.4) at line `395`).
- `main.tex:381`: Since `\newtheorem{remark}[theorem]{Remark}` (`main.tex:39`) shares the `theorem` counter with `\newtheorem{lemma}[theorem]{Lemma}`, the second lemma of Section 4 (`main.tex:381`) renders in compiled output as **Lemma 4.3** (after Lemma 4.1 at `358` and Remark 4.2 at `377`). In Lean, declarations and docstrings in `InnovationSpan.lean` and `FilterRefutations.lean` refer to its items using `_4_2_` (indexing the second lemma of Section 4).
- `main.tex:446`: `z=(t,z)` written for `z=(t,x)`.
- `main.tex:555` (Eq. (6.12) proof line): stray exponent `(\sum_{n=0}^{\infty} J_n F((s,a); z)^n)^2` in the intermediate step before line `558`.
- `main.tex:608` (Eq. (7.2)): `U(0,t)=0` written for `U(t,0)=0`.

---

### B. Statements with Counterexamples Under the Stated Hypotheses

The following compiled theorems and equations fail under all standing Section 2 hypotheses (`IsFilteringNoiseSystem` and `FilteringCoeff`) for concrete Gaussian systems on `[0, ∞)²`. Fundamentally, unlike the 1-parameter total order on `[0, ∞)`, the coordinatewise partial order on `ℝ≥0 × ℝ≥0` allows past corners `(s, a) ≰ (s', a')` to be mutually incomparable (e.g., `s < s'` with `a > a'`), so neither the Darboux/Goursat SPDE nor the 2-parameter observation projection retains the Markov/semigroup or orthogonal-increment structure of the 1-parameter Kalman–Bucy filter.

### 1. Section 3 Lemma 3.1(ii) (Eq. (3.4), `main.tex:291-304`) & Section 6 residual factorization (`main.tex:454-456`)
- **Compiled claim**: For `z ≥ ζ`, `Y(z) = Y(ζ) ∑_{n=0}^∞ J_n F(ζ; z) + (dB_1-integrals from ζ to z)` (Eq. (3.4)), used in Section 6 (`main.tex:454-456`) to conclude `\mathbb{E}[Y(z)\widetilde{Y}(ζ)] = ∑_{n=0}^∞ J_n F(ζ; z) \mathbb{E}[\widetilde{Y}(ζ)^2]`.
- **Note**: Even when `C ≡ 0`, the two-parameter Darboux integral over `[0, t] × [0, x]` splits into `[0, s] × [0, a]`, `[s, t] × [0, a]`, `[0, s] × [a, x]`, and `[s, t] × [a, x]`; the boundary strips along `{s} × [a, x]` and `[s, t] × {a}` contribute non-trivial terms to `Y(t, x)` that are omitted by the one-parameter factor `Y(ζ) ∑_{n=0}^∞ J_n F(ζ; z)`.
- **Lean refutations (`SignalRefutations.lean`)**: For `Y_0 ~ N(0, 1)` and `F ≡ 1, C ≡ 0, G = D = 1, U_0 = 0`, at `ζ = (1, 1)` and `z = (2, 2)`:
  - `Papers.arxiv_2407_06386.refute_signal_semigroup_2_10` proves that for *every* `X ∈ closedLinearSpanOfLp hN.sheet₁.toL2`, `signalL2 hN coeff (2, 2) ≠ riemannKernel coeff.F (1, 1) (2, 2) • signalL2 hN coeff (1, 1) + X` (comparing `⟨Y_0, ·⟩` yields `R(0; 2, 2) ≥ 9 > (73/32)² ≥ R(1, 1; 2, 2) R(0; 1, 1)`).
  - `Papers.arxiv_2407_06386.refute_signal_semigroup_inner_454` proves `signalL2 hN coeff (1, 1) - bestFilterL2 hN coeff (1, 1) ≠ 0` and `⟪signalL2 hN coeff (2, 2), Y(1, 1) - Ŷ(1, 1)⟫ ≠ R(1, 1; 2, 2) ‖Y(1, 1) - Ŷ(1, 1)‖²`.

### 2. Section 3 second-moment PDE (Eq. (3.8), `main.tex:346-354`)
- **Compiled claim**: Line `353` replaces `\mathbb{E}[Y(s, x) Y(t, a)]` from line `351` with `\mathbb{E}[Y^2(s, a)]` inside `∫_0^t ∫_0^x F(s, x) F(t, a) \mathbb{E}[Y^2(s, a)] ds da`.
- **Note**: Because `(s, x)` and `(t, a)` lie above `(s, a)`, `\mathbb{E}[Y(s, x) Y(t, a)]` strictly exceeds `\mathbb{E}[Y^2(s, a)]` for `Y_0 ~ N(0, 1)` and `F ≡ 1, C ≡ 0` (also missing covariance contributions in the mixed derivative).
- **Lean refutation (`SignalRefutations.lean`)**: `Papers.arxiv_2407_06386.refute_secondMoment_pde_2_14a` computes `∂_t ∂_x \mathbb{E}[Y^2(t, x)]` at `(1, 1)` via `deriv_deriv_riemannKernel_sq` (`≥ 2 y(1,1)² + 9/2`), whereas the claimed integral on `[0, 1]²` is `≤ 151/81 < 9/2`.

### 3. Section 4 Lemma 4.3(iii)–(vi) (Eq. (4.4), `main.tex:388-401`) and unconditioned (ii) (`main.tex:386`)
- **Compiled claim**: For `N(z) = U(z) - ∫_0^z G(ζ)\widehat{Y}(ζ) dζ` and `M(dz) = D(z)^{-1} N(dz)` (Eq. (4.4)), Lemma 4.3 asserts `(ii)` `\mathbb{E}[N(z)] = 0`, `(iii)` `\mathbb{E}[N^2(z)] = ∫_0^z D^2(ζ) dζ`, `(iv)` orthogonal and independent increments of `N`, `(v)` `\mathbb{E}[M(s, a) M(s', a')] = min(s, s') min(a, a')`, and `(vi)` `M` is a Brownian sheet.
- **Note**:
  - Even when `U_0 = 0`, `N(z) = ∫_0^z G(ζ)(Y(ζ) - \widehat{Y}(ζ)) dζ + ∫_0^z D(ζ) B_2(dζ)`. The drift residual `Y(ζ) - \widehat{Y}(ζ)` is orthogonal only to `{U(w) : w ≤ ζ}`, not to `B_2(ζ')` for `ζ' ≤ z` when `ζ' ≱ ζ` or to future/shifted increments when integrating `Ŷ` over `[0, z]`. For a constant signal `Y_0 ~ N(0, 1/8)` with `F = C = 0, G = D = 1, U_0 = 0`, exact computation gives `M(z) = N(z) = (∫_{(0,z]} (1 + v s a)^{-1} dsd a) Y_0 + B_2(z) - ∫_{(0,z]} v(1 + v s a)^{-1} B_2(s, a) dsd a`.
- **Lean refutations (`FilterRefutations.lean`)**:
  - `Papers.arxiv_2407_06386.refute_innovation_mean_4_2_ii` (`U_0 = 1`, `Y_0 ~ N(0, 1)`): `\mathbb{E}[N(1, 1)] = 1 ≠ 0`.
  - `Papers.arxiv_2407_06386.refute_innovation_variance_4_2_iii` (`U_0 = 0`, `Y_0 ~ N(0, 1/8)`): `1 + 47/1296 ≤ \mathbb{E}[N(1, 1)^2] ≠ 1 = ∫_{(0,(1,1)]} D^2`.
  - `Papers.arxiv_2407_06386.refute_normalizedInnovation_cov_4_2_v` (`U_0 = 0`, `Y_0 ~ N(0, 1/8)`): `1 + 47/1296 ≤ \mathbb{E}[M(1, 1)^2] ≠ 1`.
  - `Papers.arxiv_2407_06386.refute_normalizedInnovation_isBrownianSheet_4_2_vi`: `¬ IsTwoParamBrownianSheet (normalizedInnovationProc hN coeff) P`.
  - `Papers.arxiv_2407_06386.refute_innovation_orthIncrements_4_2_iv` (`U_0 = 0`, `Y_0 ~ N(0, 1/8)`): `19/720 ≤ ⟪N(1, 1), N(2, 1) - N(1, 1)⟫_ℝ ≠ 0`.
  - `Papers.arxiv_2407_06386.refute_innovation_indepIncrements_4_2_iv`: `¬ IndepFun (N(1, 1)) (N(2, 1) - N(1, 1)) P`.

### 4. Section 5 Lemma 5.1 (`main.tex:407-412`) & Section 6 Eq. (6.1), Eq. (6.3) (`main.tex:465-475`)
- **Compiled claim**: `\widehat{Y}(z) = \mathbb{E}[Y(z)] + ∫_0^z (∂^2 / ∂s ∂a) \mathbb{E}[Y(z) M(s, a)] M(ds, da)`.
- **Note**: The proof relies on `M` being a Brownian sheet so that stochastic integrals against `M` satisfy the Wiener–Itô isometry. Because `M` is not a Brownian sheet (and `N(dz)` contains a drift in `Y_0` and `B_2` itself), the formula fails even for a constant standard Gaussian signal.
- **Lean refutation (`FilterRefutations.lean`)**: For `Y_0 ~ N(0, 1)` and `constSignalCoeff 0`, `Papers.arxiv_2407_06386.refute_filter_representation_4_1` computes the exact mixed partial `g(s, a) = (1 + s a)^{-1}` on `(0, ∞)^2` and proves that both equivalent interpretations of `\mathbb{E}[Y(1, 1)] + ∫_0^{(1,1)} g(ζ) M(dζ)` fail to equal `bestFilterL2 hN coeff (1, 1)` (testing against `Y_0` gives `1/2` vs `≥ 7/12`).

### 5. Section 6 Theorem 6.1 (`main.tex:481-516`), Remark 6.2 (`572-575`), and Section 7.1 Theorem 7.1 (`main.tex:589-598`)
- **Compiled claims**: Theorem 6.1 claims that `\widehat{Y}(z)` satisfies the stochastic integral equation Eq. (6.4) (`489-492`) and its differential form (`495-499`), and that `S(z) = \mathbb{E}[(Y(z) - \widehat{Y}(z))^2]` solves the Riccati PDE Eq. (6.5)–Eq. (6.6) (`504-514`). Theorem 7.1 specializes this to constant `θ` (`F = C = 0, G = D = 1`), claiming `d\widehat{Y}(z) = -S(z)\widehat{Y}(z) dz + S(z) U(dz)` and `dS(z) = S^2(z) dz` with `S(t, 0) = S(0, x) = Var(θ)`.
- **Exact truth (`ConstantSignalFilter.lean`)**: For `constSignalCoeff U_0` and `v = Var(Y_0)`, the true optimal filter is purely pointwise:
  $$\widehat{Y}(t, x) = \frac{v(U(t, x) - U_0) + \mathbb{E}[Y_0]}{1 + v t x}, \qquad S_{\mathrm{true}}(t, x) = \frac{v}{1 + v t x}$$
  (`bestFilterL2_constSignal`, `bestFilterL2_constSignal_error_sq`). Unlike 1-parameter time, the mixed partial derivative of `S_true(t, x)` at `v = 1` is `∂_t ∂_x ((1 + t x)^{-1}) = (t x - 1) / (1 + t x)^3 < (1 + t x)^{-2} = S_{\mathrm{true}}^2(t, x)` for all `t, x ≥ 0` (`deriv_deriv_inv_one_add_mul_one_lt_sq`).
- **Lean refutations (`FilterRefutations.lean`)**: For `Y_0 ~ N(0, 1)` and `constSignalCoeff 0`:
  - `Papers.arxiv_2407_06386.refute_kalman_filter_integral_5_1_and_7_1` proves `bestFilterL2` violates Eq. (6.4) and the §7.1 SDE at `(1, 1)`.
  - `Papers.arxiv_2407_06386.refute_constant_signal_sde_7_1_any_riccati` proves the §7.1 SDE at `(1, 1)` fails for *every* continuous solution `S` of the §7.1 Riccati integral equation `S(t, x) = 1 + ∫_{[0, t] × [0, x]} S^2`.
  - `Papers.arxiv_2407_06386.refute_riccati_pde_5_1_iii_and_7_1` proves `∂_t ∂_x S_{\mathrm{true}}(1, 1) = 0 ≠ 1/4 = S_{\mathrm{true}}(1, 1)^2`, refutes Eq. (6.5) (including `\Lambda(1, 1) = 0`), proves `∂_t ∂_x S_{\mathrm{true}}(t_0, x_0) < S_{\mathrm{true}}(t_0, x_0)^2` for all `t_0 > 0, x_0 > 0`, and proves `S_{\mathrm{true}}(1, 1) = 1/2 ≠ 1 + ∫_{[0, 1]^2} S_{\mathrm{true}}^2`.

### 6. Section 7.2 Theorem 7.2 (`main.tex:611-619`) & Remark 7.3 (`main.tex:620-622`)
- **Compiled claim**: For `Y(z) = B_1(z)` (`Y_0 = 0, F = 0, C = D = G = 1, U_0 = 0`), Theorem 7.2 claims `d\widehat{Y}(z) = -S(z)\widehat{Y}(z) dz + S(z) U(dz)` where `S` solves the Riccati equation `dS(z) = (1 + S^2(z)) dz` with zero boundary data.
- **Note**:
  1. Comparing with the suboptimal linear estimator `c U(1, 1)` (`c = 9/40`) shows `S_{\mathrm{true}}(1, 1) ≤ 151/160 < 1`, whereas any solution of `S(t, x) = ∫_{[0, t] × [0, x]} (1 + S^2)` satisfies `S(1, 1) ≥ 1`, and a mean-value-theorem bound shows no `(0, ∞)^2` twice-differentiable `S_{\mathrm{true}}` can satisfy `∂_t ∂_x S_{\mathrm{true}} = 1 + S_{\mathrm{true}}^2`.
  2. Conversely, on `[2, 7]^2`, projecting `B_1(s, a)` onto `{U(u, v) : u ≤ s, v ≤ a}` forces `S_{\mathrm{true}}(s, a) ≥ 3/2`, so testing the claimed SDE at `(7, 7)` against `B_1(7, 7)` gives `⟪\widehat{Y}(7, 7), B_1(7, 7)⟫ = ‖\widehat{Y}(7, 7)‖^2 ≤ 49 < 225/4 ≤ ∫_{[0, 7]^2} S_{\mathrm{true}}^2 = ⟪\mathrm{RHS}, B_1(7, 7)⟫`.
- **Lean refutations (`SignalRefutations.lean`)**:
  - `Papers.arxiv_2407_06386.refute_brownianSheet_riccati_7_2` (counterexample to both the integral form at `(1, 1)` and any `(0, ∞)^2` twice-differentiable PDE form).
  - `Papers.arxiv_2407_06386.refute_brownianSheet_sde_7_2` (counterexample to the filtering SDE at `(7, 7)`).

## Source & Attribution

- **Title**: *A Kalman filter for linear systems driven by time-space Brownian sheet*
- **Author(s)**: Nacira Agram, Bernt Øksendal, Frank Proske, Olena Tymoshenko
- **Copyright**: Copyright © 2024 Nacira Agram, Bernt Øksendal, Frank Proske, Olena Tymoshenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06386 (`arXiv:2407.06386v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Foundations & Scope

- **Canonical shared foundations reused**:
  - `PaperLib.Probability.BrownianMotion.BrownianSheet` (`Cube01 2`, `brownianSheetCov 2`, `IsBrownianSheet 2`)
  - `PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian` (`IsCovarianceKernel`, projective Gaussian laws)
  - `PaperLib.Probability.StochasticProcess.KolmogorovContinuity.{Brownian,Euclidean}` (`exists_measurable_locallyHolder_modification_pi_real`)
  - `TauCeti.Probability.Moments.Covariance`, and `Mathlib` Gaussian process, `Lp ℝ 2 P`, conditional expectation, and Bochner/interval integral libraries.
- **Figures / diagrams**: None (the compiled source contains zero `\includegraphics`, `tikzpicture`, or ancillary figure files).

## Refuted Key Results

Under the paper's standing Section 2 hypotheses (`IsFilteringNoiseSystem P Y₀ B₁ B₂` and `FilteringCoeff`, witnessed non-vacuously by `Papers.arxiv_2407_06386.exists_nondegenerate_filteringNoiseSystem_and_coeff`), the following compiled results from `main.tex` (`arXiv:2407.06386v1`) are formally refuted under standard Lean axioms (see [Formalization Notes](#formalization-notes) for mathematical details and exact counterexample constructions):

- **Section 3 Lemma 3.1(ii) (Eq. (3.4), `main.tex:291-304`) & Section 6 residual factorization (`main.tex:454-456`)**: refuted by `Papers.arxiv_2407_06386.refute_signal_semigroup_2_10` and `Papers.arxiv_2407_06386.refute_signal_semigroup_inner_454` (`SignalRefutations.lean`).
- **Section 3 second-moment PDE (Eq. (3.8), `main.tex:346-354`)**: refuted by `Papers.arxiv_2407_06386.refute_secondMoment_pde_2_14a` (`SignalRefutations.lean`).
- **Section 4 Lemma 4.3(ii) (`main.tex:386`)** *(note: `main.tex:39` shares the `theorem` counter between `lemma` and `remark`, so the second lemma of §4 prints as Lemma 4.3 after Lemma 4.1 [`358`] and Remark 4.2 [`377`]; Lean identifiers use `_4_2_` for this lemma)*: $\mathbb{E}[N(z)] = 0$ fails for general $U_0 \in \mathbb{R}$, refuted by `Papers.arxiv_2407_06386.refute_innovation_mean_4_2_ii` (`FilterRefutations.lean`; proved unconditionally when $U_0 = 0$ via `Papers.arxiv_2407_06386.integral_innovationL2_eq_zero`).
- **Section 4 Lemma 4.3(iii) (`main.tex:388`)**: $\mathbb{E}[N^2(z)] = \int_0^z D^2(\zeta)\,d\zeta$ fails even for $U_0 = 0$, refuted by `Papers.arxiv_2407_06386.refute_innovation_variance_4_2_iii` (`FilterRefutations.lean`).
- **Section 4 Lemma 4.3(iv) (`main.tex:390`)**: orthogonal and independent increments of $N$ fail even for $U_0 = 0$, refuted by `Papers.arxiv_2407_06386.refute_innovation_orthIncrements_4_2_iv` and `Papers.arxiv_2407_06386.refute_innovation_indepIncrements_4_2_iv` (`FilterRefutations.lean`).
- **Section 4 Lemma 4.3(v)–(vi) (Eq. (4.4), `main.tex:392-401`)**: Brownian-sheet covariance and Brownian-sheet property of $M$ fail, refuted by `Papers.arxiv_2407_06386.refute_normalizedInnovation_cov_4_2_v` and `Papers.arxiv_2407_06386.refute_normalizedInnovation_isBrownianSheet_4_2_vi` (`FilterRefutations.lean`).
- **Section 5 Lemma 5.1 (`main.tex:407-412`) & Section 6 Eq. (6.1), Eq. (6.3) (`main.tex:465-475`)**: $M$-integral representation of $\widehat{Y}(z)$ fails, refuted by `Papers.arxiv_2407_06386.refute_filter_representation_4_1` (`FilterRefutations.lean`).
- **Section 6 Theorem 6.1 (`main.tex:481-516`) parts (i)–(ii) (Eq. (6.4), differential form)**: refuted by `Papers.arxiv_2407_06386.refute_kalman_filter_integral_5_1_and_7_1` (`FilterRefutations.lean`).
- **Section 6 Theorem 6.1 (`main.tex:501-515`) part (iii) (Eq. (6.5) & Eq. (6.6)) & Remark 6.2 (`main.tex:572-575`)**: refuted by `Papers.arxiv_2407_06386.refute_riccati_pde_5_1_iii_and_7_1` (`FilterRefutations.lean`).
- **Section 7.1 Theorem 7.1 (`main.tex:589-598`, noisy observations of a constant)**: exact optimal filter `Papers.arxiv_2407_06386.bestFilterL2_constSignal` and variance $v / (1 + v t x)$ (`Papers.arxiv_2407_06386.bestFilterL2_constSignal_error_sq`) are proved in `ConstantSignalFilter.lean`, while the claimed filtering SDE is refuted both for $S_{\mathrm{true}}$ (`Papers.arxiv_2407_06386.refute_kalman_filter_integral_5_1_and_7_1`) and for any continuous Riccati solution $S = 1 + \int S^2$ (`Papers.arxiv_2407_06386.refute_constant_signal_sde_7_1_any_riccati` in `FilterRefutations.lean`), and the Riccati PDE $dS(z) = S^2(z)\,dz$ is refuted by `Papers.arxiv_2407_06386.refute_riccati_pde_5_1_iii_and_7_1` and `Papers.arxiv_2407_06386.deriv_deriv_inv_one_add_mul_one_lt_sq`.
- **Section 7.2 Theorem 7.2 (`main.tex:611-619`, noisy observations of a Brownian sheet) & Remark 7.3 (`main.tex:620-622`)**: Riccati equation $dS(z) = (1 + S^2(z))\,dz$ (integral and PDE forms) refuted by `Papers.arxiv_2407_06386.refute_brownianSheet_riccati_7_2`, and filtering SDE refuted at $(7, 7)$ by `Papers.arxiv_2407_06386.refute_brownianSheet_sde_7_2` (`SignalRefutations.lean`).

**Downstream results not formalized (depend on refuted claims above)**: Section 3 Lemma 3.1(ii) (Eq. (3.4), `main.tex:291-304`); Section 3 second-moment PDE (Eq. (3.8), `main.tex:346-354`); Section 4 Lemma 4.3(iii)–(vi) (Eq. (4.4), `main.tex:388-401`) and unconditioned Lemma 4.3(ii) when $U_0 \neq 0$ (`main.tex:386`); Section 5 Lemma 5.1 (`main.tex:407-412`); Section 6 Eq. (6.1), Eq. (6.3) (`main.tex:466-475`), Theorem 6.1 (`main.tex:481-516`) parts (i)–(iii) (Eq. (6.4), differential form, Eq. (6.5), Eq. (6.6)), and Remark 6.2 (`main.tex:572-575`); Section 7.1 Theorem 7.1 (`main.tex:589-598`) filtering SDE and Riccati PDE $dS(z) = S^2(z)\,dz$ (replaced by the exact closed-form filter `Papers.arxiv_2407_06386.bestFilterL2_constSignal` and variance `Papers.arxiv_2407_06386.bestFilterL2_constSignal_error_sq` in `ConstantSignalFilter.lean`); and Section 7.2 Theorem 7.2 (`main.tex:611-619`) filtering SDE and Riccati PDE $dS(z) = (1 + S^2(z))\,dz$, along with Remark 7.3 (`main.tex:620-622`).

## Module Architecture

Root export: [`Papers/arxiv-2407.06386.lean`](Papers/arxiv_2407_06386/) (`namespace Papers.arxiv_2407_06386`).

| Module | Lines | Summary of Contents |
|:--- |:--- |:--- |
| [`BrownianSheet.lean`](Papers/arxiv_2407_06386/BrownianSheet.lean) | 746 | Covariance kernel `twoParamSheetCov`, intrinsic `IsTwoParamBrownianSheet` with bridge `isBrownianSheet_cube01` to `IsBrownianSheet 2`, continuous realization `exists_continuous_twoParamBrownianSheet_on_law`, and `IsFilteringNoiseSystem` + `exists_continuous_filteringNoiseSystem`. |
| [`GaussianClosure.lean`](Papers/arxiv_2407_06386/GaussianClosure.lean) | 796 | `L²` closure of Gaussian processes (`hasGaussianLaw_of_tendsto_Lp`, `isGaussianProcess_of_mem_closedAffineSpan`), independence/orthogonality (`indepFun_sheetWiener_of_indep`), and Gaussian conditional expectation (`condExp_eq_orthogonalProjection_closedAffineSpan`). |
| [`WienerIntegral.lean`](Papers/arxiv_2407_06386/WienerIntegral.lean) | 1056 | `posQuadMeasure`, planar rectangle density, isometric linear Wiener integral `sheetWienerLI`, localized `sheetWienerInt`, linearity, continuity in `z`, isometry, and mean-zero Gaussianity. |
| [`SignalKernel.lean`](Papers/arxiv_2407_06386/SignalKernel.lean) | 713 | Repaired `iteratedKernel`, counterexample `not_solves_pde_iteratedKernelShifted` for the 1-off Eq. (3.5) typo, and Goursat integral equation `riemannKernel_integral_eq`. |
| [`SignalKernelPDE.lean`](Papers/arxiv_2407_06386/SignalKernelPDE.lean) | 615 | Continuity (`continuousOn_riemannKernel`), Gronwall uniqueness (`pde_integral_eq_unique`), mixed-partial PDE (`deriv_deriv_riemannKernel`), and constant-coefficient Bessel series (`riemannKernel_eq_bessel_const_one`). |
| [`KernelSeparability.lean`](Papers/arxiv_2407_06386/KernelSeparability.lean) | 535 | Separable-kernel factorization `iteratedKernel_mul_sep` (`main.tex:318-323`), mixed-partial product rule `mixedPartial_mul` (Eq. (6.10)), and `deriv_deriv_riemannKernel_sq` (Eq. (6.11)). |
| [`FilteringSystem.lean`](Papers/arxiv_2407_06386/FilteringSystem.lean) | 1372 | `FilteringCoeff`, Picard `L²`-solution `signalL2` and uniqueness (`signalL2_unique`), observation `obsL2`, joint Gaussianity (`isGaussianProcess_signal_obs`, Lemma 2.1), `bestFilterL2` & `condExp_signal_eq_bestFilterL2` (Lemma 2.2), Eq. (6.7) (`bestFilterL2_error_sq_eq`), and Eq. (3.7) (`integral_signalL2_eq_riemannKernel`). |
| [`ObservationSpan.lean`](Papers/arxiv_2407_06386/ObservationSpan.lean) | 1013 | `sheetRectLpSubmodule`, continuous observation Wiener integral `obsWienerLI` / `obsWienerInt`, coercivity, uniqueness (`obsWienerInt_const_add_eq_iff`), and §4 Span Lemma `mem_obsSpanSubmodule_iff`. |
| [`InnovationSpan.lean`](Papers/arxiv_2407_06386/InnovationSpan.lean) | 1035 | Continuity of `bestFilterL2` (`continuous_bestFilterL2`, Remark 4.2), projection characterization, `innovationL2` (Eq. (4.2)/Eq. (4.3)), `normalizedInnovationL2` (Eq. (4.4)), Gaussianity (`isGaussianProcess_innovationL2`, `isGaussianProcess_normalizedInnovationL2`), and exact means (`integral_innovationL2_eq_U₀`, `integral_innovationL2_eq_zero`, `integral_normalizedInnovationL2_eq_zero`). |
| [`ConstantSignalFilter.lean`](Papers/arxiv_2407_06386/ConstantSignalFilter.lean) | 496 | §7.1 setup `constSignalCoeff`, `signalL2_constSignal`, `obsL2_constSignal`, closed-form optimal filter `bestFilterL2_constSignal`, exact variance `bestFilterL2_constSignal_error_sq` (`v / (1 + v t x)`), and `deriv_deriv_inv_one_add_mul_one_lt_sq`. |
| [`SignalRefutations.lean`](Papers/arxiv_2407_06386/SignalRefutations.lean) | 1406 | Standing non-vacuity (`exists_nondegenerate_filteringNoiseSystem_and_coeff`) and Case-2 refutations of Eq. (3.4) (`refute_signal_semigroup_2_10`), `main.tex:454-456` (`refute_signal_semigroup_inner_454`), Eq. (3.8) (`refute_secondMoment_pde_2_14a`), and §7.2 (`refute_brownianSheet_riccati_7_2`, `refute_brownianSheet_sde_7_2`). |
| [`FilterRefutations.lean`](Papers/arxiv_2407_06386/FilterRefutations.lean) | 1431 | Case-2 refutations of §4 Lemma 4.3(ii)–(vi) (`refute_innovation_*`, `refute_normalizedInnovation_*`), §5 Lemma 5.1 (`refute_filter_representation_4_1`), §6 Theorem 6.1 & §7.1 filtering SDE (`refute_kalman_filter_integral_5_1_and_7_1`, `refute_constant_signal_sde_7_1_any_riccati`), and §6 Eq. (6.5) & §7.1 Riccati PDE (`refute_riccati_pde_5_1_iii_and_7_1`). |

## Source-to-Lean Fidelity Summary

| Source item (`main.tex:line`) | Lean 4 realization | Status |
|:--- |:--- |:--- |
| §2 Eq. (2.3)–Eq. (2.6) (`200-220`) | `twoParamSheetCov`, `IsTwoParamBrownianSheet`, `IsFilteringNoiseSystem`, `FilteringCoeff`, `signalL2`, `obsL2`, `signalL2_eq`, `signalL2_unique` | Sound & formalized |
| §2.1 Lemma 2.1 (`234-236`) | `isGaussianProcess_signal_obs`, `isGaussianProcess_signal`, `isGaussianProcess_obs` | Sound & formalized |
| §2.1 Lemma 2.2 (`255-258`) | `obsSpanSubmodule`, `obsFiltr`, `bestFilterL2`, `condExp_signal_eq_bestFilterL2` | Sound & formalized |
| §3 Lemma 3.1(i), Eq. (3.1)–Eq. (3.5) (`275-289`) | `not_solves_pde_iteratedKernelShifted`, `iteratedKernel`, `riemannKernel`, `deriv_deriv_riemannKernel`, `pde_integral_eq_unique` | 1-off indexing repaired; `Continuous h` in `deriv_deriv_riemannKernel` (`## Formalization Notes`) |
| §3 Lemma 3.1(ii), Eq. (3.4) (`290-304`) | `refute_signal_semigroup_2_10` | Refuted (Case 2) |
| §3 Remark 3.2 (`318-323`) | `iteratedKernel_mul_sep` | Sound on repaired `iteratedKernel` |
| §3 Eq. (3.7) (`334`) | `integral_signalL2_eq_riemannKernel` | 1-off indexing repaired (`## Formalization Notes`) |
| §3 Eq. (3.8) (`346-354`) | `refute_secondMoment_pde_2_14a` | Refuted (Case 2) |
| §4 Lemma 4.1 (`358-363`) | `obsWienerLI`, `obsWienerInt`, `mem_obsSpanSubmodule_iff` | Sound & formalized |
| §4 Eq. (4.2), Eq. (4.3) (`370-375`), Remark 4.2 (`377-379`) | `innovationL2`, `continuous_bestFilterL2`, `continuous_innovationL2` | Sound & formalized (typo `D(z) U(dz)` noted) |
| §4 Lemma 4.3(i) (`384`) | `isGaussianProcess_innovationL2` | Sound & formalized |
| §4 Lemma 4.3(ii) (`386`) | `integral_innovationL2_eq_U₀`, `integral_innovationL2_eq_zero`, `refute_innovation_mean_4_2_ii` | Sound for `U₀ = 0`; refuted for general `U₀ ≠ 0` |
| §4 Lemma 4.3(iii)–(vi), Eq. (4.4) (`388-401`) | `normalizedInnovationL2`, `refute_innovation_variance_4_2_iii`, `refute_innovation_orthIncrements_4_2_iv`, `refute_innovation_indepIncrements_4_2_iv`, `refute_normalizedInnovation_cov_4_2_v`, `refute_normalizedInnovation_isBrownianSheet_4_2_vi` | Refuted (Case 2) |
| §5 Lemma 5.1 (`407-412`) | `refute_filter_representation_4_1` | Refuted (Case 2) |
| §6 proof Eq. (6.7), Eq. (6.10), Eq. (6.11) (`520,538-547`) | `bestFilterL2_error_sq_eq`, `mixedPartial_mul`, `deriv_deriv_riemannKernel_sq` | Sound sub-identities formalized |
| §6 `454-456`, Eq. (6.1), Eq. (6.3), Theorem 6.1, Remark 6.2 (`450-575`) | `refute_signal_semigroup_inner_454`, `refute_filter_representation_4_1`, `refute_kalman_filter_integral_5_1_and_7_1`, `refute_riccati_pde_5_1_iii_and_7_1` | Refuted (Case 2) |
| §7.1 Exact constant signal & Theorem 7.1 (`579-598`) | `bestFilterL2_constSignal`, `bestFilterL2_constSignal_error_sq`, `deriv_deriv_inv_one_add_mul_one_lt_sq`, `refute_kalman_filter_integral_5_1_and_7_1`, `refute_constant_signal_sde_7_1_any_riccati`, `refute_riccati_pde_5_1_iii_and_7_1` | Exact filter proved; §7.1 SDE & Riccati PDE refuted (Case 2) |
| §7.2 Theorem 7.2 & Remark 7.3 (`601-622`) | `refute_brownianSheet_riccati_7_2`, `refute_brownianSheet_sde_7_2` | Refuted (Case 2) |

## Verification

All modules build cleanly with zero `sorry`, zero warnings, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system` and `lake exe axioms` on `Papers.arxiv_2407_06386` and all submodules.
