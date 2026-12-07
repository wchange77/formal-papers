# Modified Singly-Runge–Kutta-TASE Methods (`arXiv:2407.01785v1`)

Lean 4 formalization of the mathematical theory, order conditions, linear stability analysis, and
order-2 / order-3 method constructions of Calvo, Montijano, and Rández (`arXiv:2407.01785v1`).

## Formalization Notes

The notes below record minor typographical discrepancies, non-denominator algebraic degeneracy cases,
and Table 3 / Figure 1 numerical notes observed while formalizing
`Modified-SINGLY_TASE.tex` (`arXiv:2407.01785v1`, M. Calvo,
J. I. Montijano, and L. Rández, *Modified Singly-Runge–Kutta-TASE Methods for the Numerical
Solution of Stiff Differential Equations*) in Lean 4 inside `namespace Papers.arxiv_2407_01785`.

---

### 1. Auxiliary Sub-Stage Recursion in Section 2 (`arXiv:2407.01785v1`, `line 272`)

- **Source text (`Modified-SINGLY_TASE.tex`, Section 2, `lines 269–285`)**: Introducing the auxiliary
  vectors $w_j := (I - h \alpha W)^{-j} F_i$ for a single Singly-TASE stage evaluation, `line 272`
  writes the recurrence as $w_j = (I - h \alpha W) w_{j-1}$ ($j = 1, \dots, r$). The immediately
  following derivation (`lines 278–285`) uses the intended linear solve
  $(I - h \alpha W) w_j = w_{j-1}$, i.e., $w_j - h \alpha W w_j = w_{j-1}$. (Display steps on
  `lines 280, 283, 297, 300, 310–311` also contain minor intermediate subscript/summand slips that do
  not affect the final block matrices $\hat A, \Gamma, \hat b$ on `lines 317–348`.)
- **Formalization note**: `singlyTasePowers` (`EquivalenceAndStability.lean`) defines
  $w_j = ((I - h \alpha W)^{-1})^j v$ and proves the implicit recurrence
  $(I - h \alpha W) w_{j+1} = w_j$ (`mulVec_singlyTasePowers_succ`), leading to exact stage and step
  equivalence with the paper's final $(s r)$-stage singly $W$-tableau (`toSinglyWTableau_step_eq`).
  `singlyTase_naive_forward_recursion_ne` confirms on a 1D non-zero scalar system ($h = 1,
  \alpha = 1, W = -1, F_1 = 1$) that the forward product $(I - h \alpha W) w_0 = 2$ differs from
  $(I - h \alpha W)^{-1} w_0 = 1 / 2$.

---

### 2. Row-2 Vector Factor in Table 2 (`arXiv:2407.01785v1`, `line 410`)

- **Source text (`Modified-SINGLY_TASE.tex`, Section 3, Table 2, `line 410`)**: In Table 2 (order
  conditions up to order 4 when $W = f_y(t_n, y_n)$ is the exact Jacobian), the unique order-2
  condition is printed as $\hat b^T (\Gamma + \hat A) c = 1 / 2$, whereas summing the two order-2
  $W$-method equations $\hat b^T \hat c = 1 / 2$ (with $\hat c = \hat A \mathbf{1}$) and
  $\hat b^T \Gamma \mathbf{1} = 0$ from row 2 of Table 1 (`line 387`) yields the classical
  Steihaug–Wolfbrandt / Hairer–Wanner condition $\hat b^T (\Gamma + \hat A) \mathbf{1} = 1 / 2$.
- **Formalization note**: `SinglyWTableau.IsRosenbrockOrderTwo` (`OrderConditions.lean`) uses the
  standard identity $\hat b^T (\Gamma + \hat A) \mathbf{1} = 1 / 2$, under which every explicit
  order-2 $W$-method satisfies `IsRosenbrockOrderTwo` (`IsWOrderTwo.isRosenbrockOrderTwo`).
  `srktaseTwoCounterexample` (`srktaseTwoCounterexample_isWOrderTwo`,
  `srktaseTwoCounterexample_literal_table2_lhs_eq_zero`,
  `exists_msrktase_order_two_not_table2_literal_cond`) exhibits the well-formed, row-normalized
  second-order Singly-RKTASE2 method ($s = 2, r = 2, c_2 = 2 / 3, \alpha = 2$), for which
  $\hat b^T (\Gamma + \hat A) \mathbf{1} = 1 / 2$ while $\hat b^T (\Gamma + \hat A) \hat c = 0 \ne
  1 / 2$.

---

### 3. Odd-$r$ Binomial Sign in the Proof of the Order-$(r + 1)$ Barrier (`arXiv:2407.01785v1`, `line 435`)

- **Source text (`Modified-SINGLY_TASE.tex`, Section 3, `lines 429–436`)**: In the proof that a
  Modified Singly-RKTASE method cannot reach order $r + 1$, `line 435` expands
  $\hat b^T (\Gamma - \alpha I)^r \mathbf{1}$ using $\hat b^T \mathbf{1} = 1$ and the tall-tree
  order conditions $\hat b^T \Gamma^k \mathbf{1} = 0$ ($1 \le k \le r$), writing
  $\hat b^T (\Gamma - \alpha I)^r \mathbf{1} = \alpha^r$ (nonzero if $\alpha \ne 0$).
- **Formalization note**: By the binomial expansion, $\hat b^T (\Gamma - \alpha I)^r \mathbf{1} =
  (-\alpha)^r$ (`ModifiedSinglyRKTaseTableau.dotProduct_bHat_gammaMat_sub_alpha_pow_one`), which
  differs in sign from $\alpha^r$ when $r$ is odd: `exists_singlyW_order_two_odd_sign_ne`
  (`OrderConditions.lean`) exhibits an explicit second-order ($r + 1 = 2$, $r = 1$) `SinglyWTableau 2`
  with $\alpha = 1 > 0$ satisfying $\hat b^T (\Gamma - \alpha I)^1 \mathbf{1} = -1 \ne 1 = \alpha^1$.
  Since $(-\alpha)^r \ne 0$ whenever $\alpha \ne 0$ (matching the standing $\alpha > 0$ assumption of
  Eq. (7) and `line 435`'s condition $\alpha \ne 0$), the impossibility theorem holds unchanged
  (`not_tallTree_order_succ_r` states `hα : M.alpha ≠ 0` explicitly, with hypothesis sharpness at
  $\alpha = 0$ recorded in `exists_alpha_zero_isWOrderTwo_one`).

---

### 4. Two-Stage RK2 Weight Typo, $C_3(\alpha)$ Monotonicity Direction, and Table 3 `MSRKTASE2` Value in Section 4.1 (`arXiv:2407.01785v1`, `lines 448, 480–481, 500`)

- **RK2 weight formula (`line 448`)**: For a 2-stage explicit RK2 method ($s = 2$, nodes $0, c_2$),
  `line 448` prints $b_2 = \frac{2 - 3 c_3}{6 c_2 (c_2 - c_3)}$ (carrying over an undefined third
  node $c_3$ from the 3-stage formula) instead of $b_2 = \frac{1}{2 c_2}$, which is used throughout
  the subsequent derivations (`lines 454–493`). `rkTwoStageOrderTwo` (`OrderTwoMethods.lean`) uses
  $b_2 = 1 / (2 c_2)$ under the denominator guard $c_2 \ne 0$, and
  `rkTwoStage_literal_line448_weight_eq_iff` / `rkTwoStage_literal_line448_weight_ne` characterize
  when the `line 448` expression disagrees with $1 / (2 c_2)$ (e.g. at $c_2 = 1, c_3 = 0$).
- **Monotonicity direction of $C_3(\alpha)$ (`lines 480–481`)**: On `lines 480–481`, the prose states
  that along the preferred `+` $L$-stability branch ($c_2 = 2 / 3$), the error norm $C_3$ is a
  monotonically decreasing function of $\alpha$, while immediately selecting $\alpha = 0.32$ near the
  *lower* endpoint of the $A$-stability interval $[0.3117, 3.257]$ in order to make $C_3$ small. In
  fact, $\alpha \mapsto C_3(\alpha)$ is strictly **increasing** on $(0, \infty)$: both
  $\alpha \beta_{12}^+(\alpha)$ and $\alpha (\alpha + \alpha \beta_{12}^+(\alpha))$ are positive and
  strictly increasing for $\alpha > 0$. This is formalized in
  `msrktase2LFamily_errorNormC3_strictMonoOn` and `not_antitoneOn_msrktase2LFamily_errorNormC3`.
- **Table 3 `MSRKTASE2` $C_3$ entry (`line 500`)**: Defining $C_3$ via the four
  squared $\Gamma$-dependent third-order $W$-residuals printed on `lines 471–473`,
  `SinglyWTableau.errorNormC3` evaluates at `msrktase2` ($c_2 = 2 / 3, \alpha = 0.32$) to
  $C_3 \approx 0.329766$ (`msrktase2_errorNormC3_approx`, `msrktase2_errorNormC3_ne_table3`). Table 3
  (`line 500`) lists `0.212866`, which matches the three-term Euclidean norm obtained when omitting
  $(\hat b^T \hat A \Gamma \mathbf{1})^2 = \alpha^2 / 4$ (`msrktase2_reducedErrorNormC3_approx`),
  whereas the `SRKTASE2` row (`line 498`, `4.00347` $= \sqrt{577} / 6$) includes all four terms
  (`srktase2_errorNormC3_approx`).

---

### 5. Non-Denominator $c_3 = 1$ Degeneracy, $D_4$ Summand Count, Figure 1 Stability Sector of `MSRKTASE3a`, and `line 624` Parameters of `MSRKTASE3b` in Section 4.2 (`arXiv:2407.01785v1`, `lines 504, 521–540, 571, 616, 624`)

- **Non-denominator degeneracy at $c_3 = 1$ (`lines 521–540, 571`)**: Beyond standard nonzero
  guards on denominators appearing in the RK3 and $\beta_{ij}$ formulas ($c_2 \ne 0$, $c_3 \ne 0$,
  $c_2 \ne c_3$, $c_2 \ne 2 / 3$, and $b_1 \propto 2 - 3 c_3 + c_2 (-3 + 6 c_3) \ne 0$), uniquely
  solving the four third-order $\Gamma$-equations for $(\beta_{12}, \beta_{13}, \beta_{23}, \beta_{33})$
  and recovering $\beta_{22} = \beta_{32} = -3$ from $C_{45} = C_{46} = 0$ (`line 571`) require the
  additional condition $c_3 \ne 1$. At $(c_2, c_3, \alpha) = (1 / 2, 1, 1)$ — where $\alpha > 0$ and
  every printed denominator is nonzero — the $\Gamma$-system admits infinitely many solutions
  (`msrktase3Raw_one_half_one_not_unique`) and $C_{45} = C_{46} = 0$ holds with $\beta_{32} \ne -3$
  (`msrktase3Family_one_half_one_c45_c46_zero` in `OrderThreeMethods.lean`).
- **Summand count in $D_4$ (`line 616`)**: On `line 616`, the fourth-order Rosenbrock error norm is
  printed as $D_4 = (D_{41}^2 + \cdots + D_{45}^2)^{1/2}$, whereas row 4 of Table 2 (`lines 415–419`)
  consists of four equations. `SinglyWTableau.errorNormD4` sums the squares of those four residuals
  $D_{41}, \dots, D_{44}$, reproducing the exact Table 3 values (`srktase3_errorNorms`,
  `msrktase3a_errorNorms`, `msrktase3b_properties`).
- **Stability sector of `MSRKTASE3a` in Table 3 (`line 504`) and Figure 1**:
  For `MSRKTASE3a` ($c_2 = 1 / 2, c_3 = 3 / 4, \alpha = 0.54, \beta_{22} = -6.1$ on `lines 504, 608`,
  and $\hat R(\infty) = 0$ giving $\beta_{32} \approx -2.75034$), Table 3 lists $\theta = 88.23^\circ$,
  which corresponds to the minimum ray angle of the small inner unstable lobe ($|\mathrm{Im}\, z|
  \le 2$) visible in the zoomed origin plot on the right of Figure 1 (`estab2.pdf`). In the global
  stability plot on the left of Figure 1 (`estab1.pdf`), however, the outer unstable lobe extends
  further into the left half-plane away from the origin (`|arg(-z₀)| = arctan(10) < 84.3° < 88.23°`
  with $|\hat R(z_0)| > 1$ at $z_0 = -1 / 2 + 5 i$,
  `msrktase3a_not_isAStable_and_not_isAThetaStable_table3`). The true global maximal stability
  half-angle is $\approx 80.81^\circ$: `OrderThreeStability.lean` proves global
  $L(80.80^\circ)$-stability of `msrktase3a` (`msrktase3a_isLThetaStable_repaired`, plus
  $A(80.80^\circ)$-stability of `msrktase3aRounded`) alongside sharpness refuting
  $A(80.82^\circ)$-stability at $z_1 = -221 / 250 + (547 / 100) i$ (`not_msrktase3a_isAThetaStable_8082`).
- **Displayed parameters of `MSRKTASE3b` (`line 624` vs. Table 3 `line 506`)**: After imposing
  $D_{41} = 0$, $\beta_{22} = -3 - \frac{1}{3 \alpha^2} + 8 \alpha$ (`line 620`), and
  $\hat R(\infty) = 0$ (`lines 618–622`), `line 624` displays $\alpha = 0.56$ alongside
  $\beta_{22} = -6.1, \beta_{32} = -2.75034$ (repeated from `MSRKTASE3a` on `line 608`). Evaluating
  those repeated parameters at $\alpha = 0.56$ (`msrktase3bLiteral`) gives $D_{41} \ne 0$,
  $\hat R(\infty) \ne 0$, $C_4 \approx 0.219 < 0.25$ ($|C_4 - 0.3968| > 1 / 10$), and
  $D_4 \approx 0.254 > 0.25$ ($|D_4 - 0.0035| > 1 / 5$, `msrktase3bLiteral_discrepancy`). Evaluating
  the Section 4.2 formulas $\beta_{22} = -3 - \frac{1}{3 \alpha^2} + 8 \alpha = 6131 / 14700 \approx
  0.417075$ and $\hat R(\infty) = 0$ ($\beta_{32} \approx -8.033470$) at $\alpha = 0.56$
  (`msrktase3b`) satisfies $D_{41} = 0$ and $\hat R(\infty) = 0$, reproduces Table 3's reported
  `MSRKTASE3b` error norms $C_4 \approx 0.3968$ and $D_4 = 1 / 288 \approx 0.0035$
  (`msrktase3b_properties`), and satisfies Table 3's global $L(50.38^\circ)$-stability
  (`msrktase3b_isLThetaStable_table3`).

## Source & Attribution

- **Title**: *Modified Singly-Runge–Kutta-TASE Methods for the Numerical Solution of Stiff Differential Equations*
- **Author(s)**: M. Calvo, J. I. Montijano, L. Rández
- **Copyright**: Copyright © 2025 M. Calvo, J. I. Montijano, L. Rández (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.01785 (`arXiv:2407.01785`, formalized version `arXiv:2407.01785v1`); DOI: https://doi.org/10.1007/s10915-025-02813-4; Journal of Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All mathematical definitions, propositions, derivations, order conditions, stability
  criteria, local error-coefficient norms, and concrete method constructions in **Sections 1–4**,
  **Tables 1–3**, and **Figure 1** of `Modified-SINGLY_TASE.tex`
  (`arXiv:2407.01785v1`) are formalized. **Section 5** (*Numerical experiments*) consists solely of
  empirical CPU-time versus global-error efficiency plots on finite-difference test discretizations
  of 1D diffusion and 1D Burgers' equations and contains no mathematical theorems or propositions.
- **Shared Upstream Carriers**: Runge–Kutta tableaux, nonautonomous explicit stages/steps, Butcher
  order predicates, quadrature/stage order, and Runge–Kutta linear stability functions reuse
  `ButcherTableau` from `PaperLib.NumericalAnalysis.TimeIntegration.{AlgebraicStability,DeferredCorrection}`;
  matrix-valued Rosenbrock–Wanner stages and Neumann invertibility reuse
  `NumericalAnalysis.RosenbrockWannerTableau` from
  `PaperLib.NumericalAnalysis.TimeIntegration.RosenbrockWanner`.

## Mathematical Overview & Module Architecture

All declarations reside in `namespace Papers.arxiv_2407_01785` and are re-exported by
`Papers/arxiv_2407_01785.lean`:

1. **`Papers/arxiv_2407_01785/Defs.lean`** (*Sections 1–2: Carriers & Stability Definitions*)
   - TASE-stabilized vector fields `stabilizedField`, distinct-pole `rktaseOperator`, and
     single-pole `singlyTaseOperator`.
   - Modified Singly-RKTASE schemes (`ModifiedSinglyRKTaseTableau`) over finite-dimensional state
     spaces, together with stage/step maps (`stagesNonauto`, `stepNonauto`, `stages`, `step`) and
     structural predicates (`IsWellFormed`, `IsNormalizedBeta`, `IsSinglyRKTase`).
   - Steihaug–Wolfbrandt singly $W$-methods (`SinglyWTableau`), explicit block embedding
     `ModifiedSinglyRKTaseTableau.toSinglyWTableau` of an $s$-stage MSRKTASE method with $r$-term
     stage operators into an $(s r)$-stage singly $W$-method, rational stability function
     `stabilityFunction`, limit at infinity `stabilityLimitInf`, and $A$-, $L$-, $A(\theta)$-, and
     $L(\theta)$-stability predicates.

2. **`Papers/arxiv_2407_01785/EquivalenceAndStability.lean`** (*Sections 1–2: Order, Equivalence & Linear Stability*)
   - Local truncation order $O(h^{\min(p, q) + 1})$ (`explicitStepNonauto_stabilizedField_order_min`)
     for an explicit Runge–Kutta method of order $p$ paired with an order-$q$ TASE operator.
   - Impossibility of order $q \ge 2$ for a single rational factor $(I - h \alpha J)^{-1}$
     (`not_exists_rktaseOperator_const_pole_isBigO`), unique Vandermonde solvability of distinct-pole
     RKTASE weights (`existsUnique_rktase_beta`, `rktaseOperator_isBigO_of_vandermonde`), and
     uniqueness of the canonical binomial Singly-TASE weights $\beta_l = (-1)^{l - 1} \binom{p}{l}$
     (`singlyTaseOperator_canonical_isBigO`, `eq_canonicalSinglyTaseBeta_of_isBigO`,
     `isSinglyRKTase_of_stageOperator_order`).
   - Exact stage and one-step equivalence (`toSinglyWTableau_stages_stageSubIndex`,
     `toSinglyWTableau_step_eq`) between `ModifiedSinglyRKTaseTableau` and its $(s r)$-stage singly
     $W$-method on arbitrary dimension and stabilizing matrix $W$.
   - Nilpotent decomposition $\hat A + \Gamma = \alpha I + N$ with $N^{s r} = 0$, rational stability
     formula $\hat R(z) = 1 + z (1 - \alpha z)^{-1} \sum_{k=0}^{s r - 1} z^k (1 - \alpha z)^{-k}
     (\hat b^T N^k \mathbf{1})$ (`stabilityFunction_eq_nilpotent_sum`), cobounded limit
     $\lim_{|z| \to \infty} \hat R(z) = \hat R(\infty)$ (`tendsto_stabilityFunction_cobounded`), and
     Phragmén–Lindelöf imaginary-axis characterizations of $A$-, $L$-, and $A(\pi / 2)$-stability
     (`isAStable_iff_norm_imag_le_one`, `isLStable_iff_stabilityLimitInf_eq_zero`,
     `isAThetaStable_pi_div_two_of_norm_imag_lt_one`).

3. **`Papers/arxiv_2407_01785/OrderConditions.lean`** (*Section 3: Tables 1–2, Normalization & Order Barrier*)
   - Algebraic $W$-method order conditions (`IsWOrderOne`–`IsWOrderFour`, Table 1) and
     exact-Jacobian Rosenbrock order conditions (`IsRosenbrockOrderOne`–`IsRosenbrockOrderFour`,
     Table 2), together with their implication hierarchy.
   - Row-sum normalization `normalizeBeta`, preserving `toSinglyWTableau`, `stageOperator`,
     `stagesNonauto`, `stepNonauto`, and `step` identically (`normalizeBeta_toSinglyWTableau`,
     `normalizeBeta_stepNonauto`).
   - Equivalence of all $\Gamma$-free $W$-method order conditions up to order 4 with the Butcher
     order conditions of the underlying $s$-stage explicit Runge–Kutta tableau
     (`toSinglyWTableau_underlyingRKTableau_isOrderOne_iff`–`isOrderFour_iff`).
   - Nilpotency identity $(\Gamma - \alpha I)^r = 0$ (`gammaMat_sub_alpha_pow_eq_zero`), binomial
     evaluation $\hat b^T (\Gamma - \alpha I)^r \mathbf{1} = (-\alpha)^r$
     (`dotProduct_bHat_gammaMat_sub_alpha_pow_one`), and the general barrier showing no MSRKTASE
     method with $r$-term stage operators and $\alpha \ne 0$ can satisfy all order-$(r + 1)$
     $W$-method conditions (`not_tallTree_order_succ_r`, `not_toSinglyWTableau_isWOrderFour_three`).

4. **`Papers/arxiv_2407_01785/OrderTwoMethods.lean`** (*Section 4.1: Second-Order MSRKTASE Methods*)
   - One-parameter explicit RK2 family (`rkTwoStageOrderTwo`), exact characterization of second-order
     $W$-conditions (`msrktase2Raw_isWOrderTwo_iff`), closed-form $\hat R(\infty)$ and $L$-stable
     quadratic branches $\beta_{12}^{\pm}(\alpha)$ (`msrktase2OrderTwo_stabilityLimitInf_eq_zero_iff`).
   - Third-order $W$- and Rosenbrock error norms $C_3$ and $D_3$, strict domination of the `+`
     branch over the `-` branch (`msrktase2LFamily_errorNormC3_lt_minus`), strict increasingness of
     $\alpha \mapsto C_3(\alpha)$ on $(0, \infty)$ (`msrktase2LFamily_errorNormC3_strictMonoOn`), and
     proof that enforcing $D_3 = 0$ under $|\hat R(\infty)| \le 1$ (or $A$-stability, dropping
     $\hat R(\infty) = 0$) forces $\alpha > 7.6$ and $C_3 > 100$
     (`msrktase2OrderTwo_d3Zero_alpha_gt_and_errorNormC3_gt_hundred`,
     `msrktase2OrderTwo_d3Zero_of_isAStable`).
   - Certified $A$-, $L$-, and $L(\pi / 2)$-stability of `msrktase2LFamily α` across the entire
     interval $\alpha \in [0.3117, 3.257]$ (`msrktase2LFamily_isAStable`,
     `msrktase2LFamily_isLStable`, `msrktase2LFamily_isLThetaStable_pi_div_two`), plus exact Table 3
     stability and error-norm bounds comparing `msrktase2` ($c_2 = 2 / 3, \alpha = 0.32$) with
     `srktase2` ($c_2 = 2 / 3, \alpha = 2$).

5. **`Papers/arxiv_2407_01785/OrderThreeMethods.lean`** (*Section 4.2: Third-Order MSRKTASE Methods & Error Norms*)
   - Two-parameter explicit RK3 family (`rkThreeStageOrderThree`), unique solvability of the four
     third-order $\Gamma$-equations for $(\beta_{12}, \beta_{13}, \beta_{23}, \beta_{33})$ under
     $c_3 \ne 1$ and nonzero weight denominator (`msrktase3Raw_isWOrderThree_iff`), and recovery of
     stage-independent Singly-RKTASE3 iff $\beta_{22} = \beta_{32} = -3$
     (`msrktase3Family_isSinglyRKTase_iff`).
   - Proof that 6 of the 9 $\Gamma$-dependent fourth-order $W$-conditions (out of 13 total
     fourth-order $W$-conditions) vanish identically across `msrktase3Family`, closed-form formulas
     for all 7 remaining fourth-order residuals $C_{41}, \dots, C_{47}$, and verification that the
     near-optimal rational node pair $(c_2, c_3) = (1 / 2, 3 / 4)$ yields
     $\sqrt{C_{41}^2 + C_{42}^2 + C_{43}^2 + C_{44}^2} = \sqrt{145} / 288$
     (`msrktase3Family_half_three_quarters_c41_to_c44_norm`).
   - Rational stability function, $\hat R(\infty)$ with $a_0, a_1$ (`msrktase3Opt_stabilityLimitInf`),
     fourth-order Rosenbrock error norm $D_4$ and $D_{41} = 0$ locus
     (`msrktase3Opt_errorCoeffD41_eq_zero_iff`), and Table 3 error-norm bounds for `srktase3`,
     `msrktase3a` (exact and rounded $\beta_{32}$), and `msrktase3b`.

6. **`Papers/arxiv_2407_01785/OrderThreeStability.lean`** (*Section 4.2, Table 3 & Figure 1: Sector Stability of Order-3 Methods*)
   - Conjugate symmetry $\hat R(\bar z) = \overline{\hat R(z)}$ (`stabilityFunction_conj`) and a
     general horizontal-strip Phragmén–Lindelöf + maximum-modulus criterion reducing global
     $A(\theta)$- and $L(\theta)$-stability ($0 < \theta < \pi / 2$) to strict contraction along a
     single boundary ray $z = -t (1 + m i)$ with $m \ge \tan \theta$
     (`isAThetaStable_of_norm_ray_lt_one`, `isLThetaStable_of_norm_ray_lt_one`).
   - Certified global $A(88.99^\circ)$-stability of `srktase3` (`srktase3_isAThetaStable_table3`),
     global $L(80.80^\circ)$-stability of `msrktase3a` and $A(80.80^\circ)$-stability of
     `msrktase3aRounded` together with sharpness refuting $A(80.82^\circ)$-stability and Table 3's
     $88.23^\circ$ claim (`msrktase3a_isLThetaStable_repaired`,
     `msrktase3aRounded_isAThetaStable_repaired`, `not_msrktase3a_isAThetaStable_8082`,
     `msrktase3a_not_isAStable_and_not_isAThetaStable_table3`), global $L(50.38^\circ)$-stability
     of `msrktase3b` (`msrktase3b_isLThetaStable_table3`), and failure of $A$-stability for all
     three schemes (`srktase3_not_isAStable`, `msrktase3b_not_isAStable`).

## Source Notes

Minor typographical discrepancies, algebraic non-degeneracy conditions, and Table 3 / Figure 1
numerical notes encountered during formalization are documented with compiling Lean witnesses in
`## Formalization Notes`.
