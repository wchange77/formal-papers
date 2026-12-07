# Explicit Runge–Kutta Methods with Multiquadric and Inverse Multiquadric Radial Basis Functions (`arXiv:2507.14474v2`)

Formalization in Lean 4 of Shipra Mahata and Samala Rathan, *Explicit Runge-Kutta Methods with Multiquadric and Inverse Multiquadric Radial Basis Functions* (`arXiv:2507.14474v2`, `IJCMmanuscript.tex`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and placed inside `namespace Papers.arxiv_2507_14474`.

## Source & Attribution

- **Title**: *Explicit Runge-Kutta Methods with Multiquadric and Inverse Multiquadric Radial Basis Functions*
- **Author(s)**: Shipra Mahata, Samala Rathan
- **Copyright**: Copyright © 2025 Shipra Mahata, Samala Rathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14474 (`arXiv:2507.14474v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Notes

- **Canonical carriers reused**: Classical explicit Butcher tableaus (`ButcherTableau`, `ButcherTableau.IsNodeConsistent`, `ButcherTableau.IsExplicit`, `ButcherTableau.IsOrderOne`, `ButcherTableau.IsOrderTwo`, `ButcherTableau.IsOrderThree`, `ButcherTableau.IsOrderFour`, `ButcherTableau.explicitStep`, `heunTableau`, `rk4ClassicalTableau`, `gronwallEnvelope`, `ButcherTableau.stabilityFunction`) and complex stability-region definitions (`Dahlquist.stabilityRegion`, `Dahlquist.expTaylorPoly`, `Dahlquist.isBounded_stabilityRegion_expTaylorPoly`, `Dahlquist.not_isAStableAmplification_expTaylorPoly`, `Dahlquist.IsAStableAmplification`) from `PaperLib.NumericalAnalysis.TimeIntegration.{RungeKutta,AlgebraicStability,ExplicitHeun,SDIRK,DeferredCorrection,SymplecticPartitionedRK.StageOrder}`, 4×4 determinants from `TauCeti.LinearAlgebra.Matrix.Determinant.FinFour`, principal complex square roots from `TauCeti.Analysis.Complex.Sqrt`, and Mathlib calculus, Taylor expansion, asymptotics, and special-function APIs.
- **Formalized mathematical scope**:
  - **Section 2**: Classical 2-stage 2nd-order and 3-stage 3rd-order explicit RK schemes, Butcher order conditions, Families I–III, Kutta's and Ralston's 3rd-order tableaus, and Shu–Osher-style rewritten stage equivalences.
  - **Section 3**: Two-stage MQ-RK2 / IMQ-RK2 and three-stage MQ-RK3 / IMQ-RK3 methods, zero-shape classical reductions, optimal state-dependent shape parameter formulas (fixing Family I, `k₃`, and Ralston `c₃` typos in the source), quadratic/cubic annihilation identities, and rigorous Taylor local truncation error theorems ($\mathcal{O}(h^3)$ residual for 2-stage methods; $\mathcal{O}(h^4)$ residual for MQ-RK3 Cases I–III and IMQ-RK3 Cases I–IV).
  - **Section 4 (Theorems 4.1–4.4)**: Uniform compact-box Taylor bounds, one-step Lipschitz estimates, discrete Grönwall error propagation, global $\mathcal{O}(h^2)$ bounds for mesh counts $N \ge N_0$ ensuring positive stage radicands $1 + \sigma_k c_k^2 h^2 \ge 1/2$, and convergence as $N \to \infty$ under bounded shape parameters and classical Butcher order conditions (together with repaired Grönwall constants correcting the divergent suprema and invalid $1 / \sqrt{\dots} \le 1$ bound in the preprint proofs).
  - **Section 5**: Classical RK2 (`heunTableau`), RK3 (any 3-stage explicit order-3 tableau), and RK4 (`rk4ClassicalTableau` from `SymplecticPartitionedRK.StageOrder`) stability polynomials identified with `Dahlquist.expTaylorPoly`, boundedness and non-$A$-stability of classical `Dahlquist.stabilityRegion`s, complex `ℂ → ℂ` linear stability functions for MQ-RK2/3 and IMQ-RK2/3, guarded real linear-ODE step identities, optimal linear-ODE shape evaluations, $\mathcal{O}(\|z\|^5)$ fourth-order complex Maclaurin expansions, real-axis `Dahlquist.stabilityRegion` intervals and exterior/imaginary instability proofs for all two- and three-stage RBF schemes, and counterexamples to Figure 1 stability-region containment claims across Figures 1(a), 1(b), and 1(d).
  - **Section 6**: Analytical verification of the benchmark ODEs in Examples 6.1–6.5: exact derivatives, monotonicity, optimal shape formulas, uniform shape bounds, and local truncation instantiations (Examples 6.1–6.3); componentwise system extensions (`componentwiseMQRK2Step`, `componentwiseIMQRK2Step`, `componentwiseRKGridIterate`) and linear-system ODE verification, global Lipschitz continuity, and printed-exponent refutation (Example 6.4); Duffing Hamiltonian conservation (`duffingHamiltonian_const_of_ode`), unconditional exact-solution boundedness (`duffing_exact_bounded`), `k = 0` harmonic-oscillator witness (`duffing_k_zero_witness`), and classical RK2 linear-oscillator amplification explaining Figure 2 (`duffing_rk2_linear_oscillator_unstable`, Example 6.5); plus joint non-vacuous instantiations of Theorems 4.1–4.4 on linear decay.
- **Empirical / numerical outputs outside formal scope**: The floating-point MATLAB R2022A simulations reported in Tables 1–10 (specific floating-point error tables and empirical convergence rates) and full 2D graphical contour/trajectory renderings of Figures 1–2 are numerical outputs rather than formal mathematical theorems; the analytical properties of all five benchmark ODEs, exact complex stability functions, real/imaginary/off-axis stability-region bounds, Hamiltonian conservation/boundedness, and discrepancy counterexamples are formalized instead.

## Module Map

- [Papers/arxiv_2507_14474.lean](Papers/arxiv_2507_14474/) — Root module re-exporting the 12 formalization modules.
- [Defs.lean](Papers/arxiv_2507_14474/Defs.lean) — Classical RK2/RK3 tableaus, Families I–III, MQ/IMQ-RK2/3 one-step maps, rewritten forms, and uniform grid iteration.
- [OrderConditions.lean](Papers/arxiv_2507_14474/OrderConditions.lean) — Order conditions, rewritten-form equivalences, zero-shape reductions, optimal shape formulas, and annihilation identities.
- [TaylorExpansion.lean](Papers/arxiv_2507_14474/TaylorExpansion.lean) — Bivariate ODE derivative recursion and Taylor remainder lemmas up to order four for radial stage curves.
- [LocalTruncation.lean](Papers/arxiv_2507_14474/LocalTruncation.lean) — Local truncation error theorems for MQ-RK2, IMQ-RK2, MQ-RK3 (Cases I–III), and IMQ-RK3 (Cases I–IV).
- [Convergence.lean](Papers/arxiv_2507_14474/Convergence.lean) — Discrete Grönwall error bounds and one-step Lipschitz stability for MQ-RK2/3 and IMQ-RK2/3.
- [UniformTaylor.lean](Papers/arxiv_2507_14474/UniformTaylor.lean) — Compact-interval ODE regularity bootstrap and uniform bivariate Taylor remainder estimates.
- [UniformTruncation.lean](Papers/arxiv_2507_14474/UniformTruncation.lean) — Uniform $\mathcal{O}(h^2)$ local truncation bounds for perturbed two- and three-stage explicit RK schemes.
- [UniformConvergence.lean](Papers/arxiv_2507_14474/UniformConvergence.lean) — Unconditional global $\mathcal{O}(h^2)$ bounds and convergence proofs for Theorems 4.1–4.4.
- [Stability.lean](Papers/arxiv_2507_14474/Stability.lean) — Classical RK2/RK3/RK4 `Dahlquist.stabilityRegion` analysis (`expTaylorPoly`, reusing `rk4ClassicalTableau` from `SymplecticPartitionedRK.StageOrder`), plus complex MQ-RK2/IMQ-RK2 stability functions, Maclaurin bounds, real intervals, and Figures 1(a)–(b) counterexamples.
- [ThreeStageStability.lean](Papers/arxiv_2507_14474/ThreeStageStability.lean) — Complex MQ-RK3/IMQ-RK3 stability functions, guarded linear-ODE identities, optimal linear shapes, $\mathcal{O}(\|z\|^5)$ Maclaurin expansions, real stability bounds, and the Figure 1(d) `z = -3` counterexample.
- [Examples.lean](Papers/arxiv_2507_14474/Examples.lean) — Analytical verification of Examples 6.1–6.5, componentwise system steps, Duffing Hamiltonian conservation/boundedness, and joint non-vacuous global convergence witnesses.
- [Errata.lean](Papers/arxiv_2507_14474/Errata.lean) — Compiling counterexamples for source discrepancies in `IJCMmanuscript.tex` documented in [Formalization Notes](#formalization-notes).
- [Formalization Notes](#formalization-notes) — Detailed list of source statement discrepancies, compiling counterexamples, and formalized corrections.

## Formalization Notes

This section records mathematical discrepancies identified in the compiled LaTeX source (`IJCMmanuscript.tex`, `arXiv:2507.14474v2`) during formal verification, together with compiling Lean counterexamples in `Papers.arxiv_2507_14474` (`Errata.lean`, `Stability.lean`, `ThreeStageStability.lean`, and `Examples.lean`) and the corrected statements used in the formalization.

### 1. Three-Stage Third-Order Family I Tableau (`IJCMmanuscript.tex` lines 288–290)

- **Source statement**: Section 2 Family I prints $a_{31} = \frac{c_3(3c_3 - 3c_2^2 - c_3)}{c_2(2 - 3c_2)}$ and $b_1 = \frac{-3c_3 + 6c_2 c_3 + 2 - 3c_3}{6c_2 c_3}$.
- **Discrepancy**: The numerator of $a_{31}$ has $3c_3$ in place of $3c_2$, and the numerator of $b_1$ repeats $-3c_3$ in place of $-3c_2 - 3c_3$. At $c_2 = 1/3$, $c_3 = 5/6$, both node consistency $a_{31} + a_{32} = c_3$ and weight consistency $b_1 + b_2 + b_3 = 1$ fail.
- **Counterexample**: `erratum_familyI_printed_not_nodeConsistent` (`Errata.lean`).
- **Correction**: `rk3FamilyITableau` (`Defs.lean`) uses $a_{31} = \frac{c_3(3c_2 - 3c_2^2 - c_3)}{c_2(2 - 3c_2)}$ and $b_1 = \frac{6c_2 c_3 - 3c_2 - 3c_3 + 2}{6c_2 c_3}$, proved node-consistent and third-order in `rk3FamilyITableau_isOrderThree` (`OrderConditions.lean`).

### 2. Rewritten Two-Stage MQ-RK2 Form (`IJCMmanuscript.tex` lines 347–349)

- **Source statement**: Section 3.1(a) prints the rewritten two-stage MQ-RK2 step as
  $$v_{n+1} = v_n\left(1 - \frac{b_1}{a_{21} h}\right) + v^{(1)} \frac{b_1}{\sqrt{1 + \epsilon_n^2 a_{21}^2 h^2}} + f(t_n + c_2 h, v^{(1)}) b_2 h.$$
- **Discrepancy**: Divides $b_1 / a_{21}$ erroneously by $h$ in the $v_n$ term while omitting $1 / a_{21}$ in the $v^{(1)}$ term, disagreeing with `mqRK2Step` even at $f \equiv 0$, $\sigma = 0$, $v_n = 1$, $h = 1/2$.
- **Counterexample**: `erratum_mqRK2_rewritten_printed_ne` (`Errata.lean`).
- **Correction**: `mqRK2RewrittenStep` (`Defs.lean`) uses $v_n (1 - b_1 / a_{21}) + \frac{b_1 v^{(1)}}{a_{21} s_1} + b_2 h f(t_n + c_2 h, v^{(1)})$, proved equivalent in `mqRK2RewrittenStep_eq` (`OrderConditions.lean`).

### 3. IMQ-RK2 Stage `k₂` and Rewritten Form Omitting `a₂₁` (`IJCMmanuscript.tex` lines 378, 386–388, 397)

- **Source statement**: Section 3.1(b) omits $a_{21}$ multiplying $h k_1$ in $k_2$ (Equation (3.4), line 378) and in $v^{(1)}$ and the $v_n, v^{(1)}$ denominators of the rewritten form (lines 386–388), despite including $a_{21}$ in the truncation expansion (line 395), the optimal shape condition (lines 401, 415), and the augmented Butcher tableau (lines 413–418). (In addition, line 397 omits the factor $1 / 6$ on $(f_t + f_u f) f_u$ inside the $h^2$ local truncation term, while lines 401 and 415 already give the correct negative optimal shape parameter $\epsilon_n^2 = -(f_t + f f_u) / u_n$.)
- **Discrepancy**: Without $a_{21}$, the method reduces to using $1$ instead of $a_{21} = 2/3$ in the $O(h)$ inner increment, violating the second-order condition $a_{21} b_2 = 1/2$ and losing even second-order accuracy on $u' = u$, $u(0) = 1$, $\sigma = 0$ (where $(e^h - v_{\mathrm{printed}}(h)) / h^2 \to -1/4 \ne 0$). The printed rewritten form also omits $a_{21}$ and mismatches the step formula.
- **Counterexample**: `erratum_imqRK2_printed_missing_a21_order_loss` (`Errata.lean`).
- **Correction**: `imqRK2Step` and `imqRK2RewrittenStep` (`Defs.lean`) retain $a_{21}$ multiplying $h k_1$, proved equivalent in `imqRK2RewrittenStep_eq` (`OrderConditions.lean`), and `imqRK2_quadratic_annihilation` / `norm_imqRK2Step_local_error_le` verify the exact $1/6$ cancellation at $\sigma = -(f_t + f f_u) / u_n$.

### 4. Three-Stage MQ-RK3 `k₃` Factor and Rewritten Form (`IJCMmanuscript.tex` lines 430, 438–447)

- **Source statement**: Section 3.2(a) Equation (3.7) (line 430) writes $\sqrt{1 + \epsilon_{n3}^2 a_{21}^2 h^2}$ inside $k_3$, and lines 438–447 print a rewritten three-stage expression with mismatched stage scaling, misplaced $h$ factors, and missing $h$ on $b_3 f$.
- **Discrepancy**: The Taylor cancellation condition $b_2 c_2^2 \epsilon_{n2}^2 + b_3 c_3^2 \epsilon_{n3}^2 = 0$ (line 475) and the convergence analysis (line 752) require $\sqrt{1 + \epsilon_{n3}^2 c_3^2 h^2}$ in $k_3$; substituting $a_{21}^2$ violates shape coupling in Case I ($\sigma_2 = 3, \sigma_3 = -3/5$). The printed rewritten form fails to agree with `mqRK3Step` even at $f \equiv 0$, $\sigma = 0$. (In Case I at line 496, the denominator also contains a stray $z$ before $v f f_{uu}$.)
- **Counterexample**: `erratum_mqRK3_c3_and_rewritten_printed_ne` (`Errata.lean`).
- **Correction**: `mqRK3Step` and `mqRK3RewrittenStep` (`Defs.lean`), proved equivalent in `mqRK3RewrittenStep_eq` (`OrderConditions.lean`).

### 5. Contradictory `c₃ = 1` Assignment in Ralston Cases (`IJCMmanuscript.tex` lines 538–539, 654–655)

- **Source statement**: In both MQ-RK3 Case III (lines 536–542) and IMQ-RK3 Case IV (lines 652–658), the text prints $a_{32} = c_3 = 3/4$ followed immediately by $c_3 = 1$.
- **Discrepancy**: Setting $c_3 = 1$ with $a_{31} = 0$, $a_{32} = 3/4$, $b_1 = 2/9$, $b_2 = 1/3$, $b_3 = 4/9$ violates both row-sum consistency ($a_{31} + a_{32} = 3/4 \ne 1$) and the second/third-order Butcher conditions ($b_2 c_2 + b_3 c_3 = 11/18 \ne 1/2$). The Case III/IV optimal shape and stability formulas in the paper themselves use $c_3 = 3/4$ (Ralston's third-order tableau).
- **Counterexample**: `erratum_ralston_c3_one_fails_order` (`Errata.lean`).
- **Correction**: `rk3RalstonTableau` (`Defs.lean`) uses $c_3 = 3/4$, proved third-order in `rk3RalstonTableau_isOrderThree` (`OrderConditions.lean`).

### 6. Divergent Discrete Grönwall Constants in Theorems 4.1–4.2 (`IJCMmanuscript.tex` lines 716–719, 723–728, 793–796, 800–805)

- **Source statement**: The proofs of Theorems 4.1 and 4.2 define
  $$\mathcal{C}_2 = \sup_{\substack{0 < h \le b-a \\ n = 0, \dots, N-1}} \frac{\sqrt{1 + \epsilon_{n2}^2 c_2^2 h^2}}{h}, \qquad \mathcal{C}_3 = \sup_{\substack{0 < h \le b-a \\ n = 0, \dots, N-1}} \frac{b_2 L \sqrt{1 + \epsilon_{n2}^2 c_2^2 h^2} + b_3 L (1 + h L)\sqrt{1 + \epsilon_{n3}^2 c_3^2 h^2}}{h}.$$
  (In addition, lines 723–728 and 800–805 write $\sum_{m=j}^{n-1} \varphi_m \le \dots \le e^{(L + C_2)(b-a)}$ where the discrete Grönwall amplification factor is a product $\prod_{m=j}^{n-1} \phi_m$, not a sum.)
- **Discrepancy**: Because the numerators approach $1$ (resp. $(b_2 + b_3) L$) as $h \to 0^+$, dividing by $h$ makes both suprema diverge to $+\infty$, invalidating the uniform exponential bound $e^{(L + \mathcal{C})(b-a)}$.
- **Counterexample**: `erratum_gronwall_sup_unbounded` (`Errata.lean`).
- **Correction**: `Convergence.lean` (`mqRK2Step_sub_le`, `mqRK3Step_sub_le`) avoids dividing by $h$ by retaining the outer step-size factor $h$ multiplying $b_2 |k_2(x) - k_2(y)|$ (and $b_3 |k_3(x) - k_3(y)|$) and bounding $h \le b - a$ inside the stage estimates, yielding $h$-independent Lipschitz rates `mqRK2LipschitzRate` and `mqRK3LipschitzRate` with amplification factor $1 + h \Lambda \le e^{h \Lambda}$; the $|\sqrt{1 + \sigma c^2 h^2} - 1| = \mathcal{O}(h^2)$ bound in `UniformConvergence.lean` is used for the local truncation perturbation.

### 7. Invalid Inequality $1 / \sqrt{1 + \epsilon_{n2}^2 c_2^2 h^2} \le 1$ in Theorem 4.3 (`IJCMmanuscript.tex` line 858)

- **Source statement**: The proof of Theorem 4.3 bounds $\frac{1}{\sqrt{1 + \epsilon_{n2}^2 c_2^2 h^2}} \le 1$.
- **Discrepancy**: For IMQ-RK2 on standard decay problems (such as Example 6.1 and $u' = -u$), the optimal shape parameter satisfies $\epsilon_{n2}^2 < 0$, making $0 < 1 + \epsilon_{n2}^2 c_2^2 h^2 < 1$ and hence $1 / \sqrt{1 + \epsilon_{n2}^2 c_2^2 h^2} > 1$ for all small $h > 0$.
- **Counterexample**: `erratum_imqRK2_inv_sqrt_gt_one_of_neg_sigma` (`Errata.lean`).
- **Correction**: `UniformConvergence.lean` bounds $|1 / \sqrt{1 + \sigma c^2 h^2} - 1| = \mathcal{O}(h^2)$ uniformly for $|\sigma| \le M_\sigma$ and sufficiently fine steps $N \ge N_0$, proving unconditional convergence in `theorem_4_3_imqRK2_order_two` and `theorem_4_4_imqRK3_order_two`.

### 8. Printed Stability Expressions for MQ-RK2, MQ-RK3, and IMQ-RK3 (`IJCMmanuscript.tex` lines 1006, 1011–1021, 1030–1059)

- **Source statements**:
  1. Line 1006 states the MQ-RK2 stability function as the polynomial $R(z) = 1 + z + \frac{z^2}{2} + \frac{z^3}{6} + \frac{z^4}{9}$.
  2. Lines 1011–1021 print three stability expressions for MQ-RK3 Cases I–III containing misplaced factors of $1 + z a_{21}$, sign/coefficient typos, and duplicated terms in Case III.
  3. Lines 1030–1059 print four stability expressions for IMQ-RK3 Cases I–IV containing sign errors ($\sqrt{1 - 4z^2/15}$ vs. $\sqrt{1 + 4z^2/15}$ in IV), misplaced $z$ factors (giving $7/6 \ne 1$ at $z = 0$ in Case III), and $c_3$ typos.
- **Discrepancy**: The quartic at line 1006 is only the fourth-order Maclaurin polynomial of the true algebraic-irrational stability function `mqRK2StabilityFunction` (`mqRK2StabilityFunction_taylor_bound`) and disagrees with it numerically (e.g., at $z = 1$). Every printed MQ-RK3 Cases I–III and IMQ-RK3 Cases I–IV expression disagrees with the exact linear-ODE amplification factor of the corresponding scheme.
- **Counterexamples**: `erratum_mqRK2_stability_poly_ne`, `erratum_mqRK3_printed_stability_polys_ne`, and `erratum_imqRK3_printed_stability_polys_ne` (`Errata.lean`).
- **Correction**: `Stability.lean` and `ThreeStageStability.lean` define the exact complex functions `mqRK2StabilityFunction`, `mqRK3CaseIStabilityFunction`..`mqRK3CaseIIIStabilityFunction`, and `imqRK3CaseIStabilityFunction`..`imqRK3CaseIVStabilityFunction` (`ℂ → ℂ`), prove each matches the corresponding scheme applied to $u' = \lambda u$ on its positive-radicand domain, and establish fourth-order accuracy $R(z) - (1 + z + z^2/2 + z^3/6 + z^4/24) = \mathcal{O}(\|z\|^5)$ as $z \to 0$ in $\mathbb{C}$.

### 9. Stability Region Claims in Section 5 Discussion (`IJCMmanuscript.tex` line 1061, Figures 1(a), 1(b), 1(d))

- **Source statement**: Line 1061 states regarding Figure 1(a) that "both the stability regions [of RK2 and IMQ-RK2] are in the negative real axis" and claims generally across Figures 1(a)–(d) that "In each case, it is evident that the stability region for the classical Runge-Kutta method is larger than all enhanced Runge-Kutta methods."
- **Discrepancy**: Both claims fail in $\mathbb{C}$ (and in one case even on $\mathbb{R}_{<0}$):
  1. **Figure 1(a) (`IMQ-RK2` vs. `RK2`, `imq_rk2_stabilitya.eps`)**: Both stability regions are subsets of $\mathbb{C}$ extending off the real axis, and classical RK2 (`heunTableau`) does not contain `IMQ-RK2`: at $z = i$, `IMQ-RK2` is strictly stable ($|R_{\mathrm{IMQ2}}(i)| < 1$) whereas $|R_{\mathrm{RK2}}(i)| = |1/2 + i| > 1$.
  2. **Figure 1(b) (`MQ-RK2` vs. `RK2`, `mq_rk2_stability-2.eps`)**: Along the imaginary axis at $z = \frac{13}{10} i$ (where the principal-branch radicand $1 + 4 z^2 / 9 = 56/225 > 0$), exact complex `MQ-RK2` satisfies $|R_{\mathrm{MQ2}}(\frac{13}{10}i)| \le 1$ while $|R_{\mathrm{RK2}}(\frac{13}{10}i)| > 1$; likewise, the printed quartic `mqRK2StabilityPoly` satisfies $|R_{\mathrm{poly}}(-1/5 + \frac{13}{10} i)| \le 1 < |R_{\mathrm{RK2}}(-1/5 + \frac{13}{10} i)|$.
  3. **Figure 1(d) (`MQ-RK3 Case II` vs. `RK3`, `MQ_Stability.eps`)**: Even along the negative real axis itself, at $z = -3$ both radial factors have positive radicands ($1 + (-3)^2/3 = 4 > 0$ and $1 - (-3)^2/12 = 1/4 > 0$), giving $R_{\mathrm{MQ3,II}}(-3) = -3/4 \in [-1, 1]$ whereas $R_{\mathrm{RK3}}(-3) = -2 \notin [-1, 1]$.
- **Counterexamples**: `imqRK2_imag_unit_mem_stabilityRegion`, `mqRK2_imag_stable_not_rk2`, `mqRK2StabilityPoly_off_axis_stable_not_rk2` (`Stability.lean`), `mqRK3CaseII_stable_at_minus_three_not_rk3` (`ThreeStageStability.lean`), and `erratum_stability_region_not_contained` (`Errata.lean`). (By contrast, along the negative real axis for two-stage methods, `mqRK2_real_stability_subset_rk2` and `imqRK2_real_stability_subset_rk2` show both real stability intervals lie strictly inside $(-2, 0]$.)

### 10. Printed Exact Solution Typo in Example 6.4 (`IJCMmanuscript.tex` line 1341)

- **Source statement**: Example 6.4 prints $u_1(t) = (1 - 2t) e^{2t}$, $u_2(t) = (\frac{1}{3} - 2t) e^{-2t} - \frac{1}{3} e^t$ for the system $u_1' = e^t - 5 u_1 + 3 u_2$, $u_2' = -3 u_1 + u_2$ with $u_1(0) = 1$, $u_2(0) = 0$.
- **Discrepancy**: The exponent in $u_1(t)$ omits the negative sign: $(1 - 2t) e^{2t}$ has derivative $0$ at $t = 0$, whereas the ODE gives $u_1'(0) = e^0 - 5(1) + 3(0) = -4 \ne 0$.
- **Counterexample**: `example64_printed_sol_ne` (`Examples.lean`).
- **Correction**: `example64Sol` (`Examples.lean`) uses $u_1(t) = (1 - 2t) e^{-2t}$, proved to satisfy the initial data (`example64Sol_zero`) and the exact ODE (`example64Sol_hasDerivAt`).

### 11. Duffing Exact-Solution Non-Blowup and Elliptic Argument Typo in Example 6.5 (`IJCMmanuscript.tex` line 1377, Figure 2 `rk2.eps`)

- **Source statement**: Example 6.5 writes the analytic solution of $q'' + \omega^2 q = k^2 (2 q^3 - q)$ ($0 \le k < \omega$, $q(0) = 0$, $q'(0) = \omega$) as $q(t) = \mathrm{sn}(\omega, k / \omega)$ and states regarding Figure 2 that "it is clearly visible that the exact solution blow up over time whereas, the approximate solution computed by MQ-RK2 and IMQ-RK2 method damp over time."
- **Discrepancy**: First, $\mathrm{sn}(\omega, k / \omega)$ omits the time variable $t$ (no constant function satisfies $q'(0) = \omega \ne 0$). Second, as Figure 2 (`rk2.eps`) itself displays, the exact Duffing solution (blue curve) oscillates with bounded amplitude $|q(t)| \le 1$, whereas it is the classical **RK2** numerical trajectory (red curve) that blows up: the system preserves the Hamiltonian $H(p, q) = \frac{1}{2} p^2 + \frac{1}{2}(\omega^2 + k^2) q^2 - \frac{1}{2} k^2 q^4 = \frac{1}{2} \omega^2$, which restricts $|q(t)| \le 1$ and $|p(t)| \le \omega$ for all $t \ge 0$ when $0 \le k < \omega$, while at $\omega = 10$, $h = 0.05$ the linearized RK2 amplification factor at $z = i \omega h = \frac{1}{2} i$ has $|R_{\mathrm{RK2}}(\frac{1}{2} i)|^2 = 65/64 > 1$ (`(65/64)^200 > 20` over 400 steps to $t = 20$).
- **Counterexamples & Verification**: `duffingHamiltonian_const_of_ode`, `duffing_exact_bounded`, `duffing_k_zero_witness`, `duffing_rk2_linear_oscillator_unstable`, and `example65_const_sn_not_sol` (`Examples.lean`).
