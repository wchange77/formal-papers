# Secure Set-Based State Estimation under Adversarial Attacks on Sensors (`arXiv:2309.05075v4`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> M. Umar B. Niazi, Michelle S. Chong, Amr Alanwar, and Karl H. Johansson,
> *"Secure Set-based State Estimation for Safety-Critical Applications under Adversarial Attacks on Sensors"*,
> `arXiv:2309.05075v4` (`ACM Trans. Cyber-Phys. Syst.` 1, 1, January 2026; DOI: https://doi.org/10.1145/3837859).

## Formalization Notes

Source: M. Umar B. Niazi, Michelle S. Chong, Amr Alanwar, and Karl H. Johansson, *"Secure Set-based State Estimation for Safety-Critical Applications under Adversarial Attacks on Sensors"*, `arXiv:2309.05075v4` (`main_v3.tex`).

All items below concern compiled mathematical statements in `arXiv:2309.05075v4`; each is paired with a compiling counterexample on genuine LTI / zonotope carriers satisfying the paper's standing assumptions alongside the sharp amended theorem under standard Lean axioms.

### 1. Sign Direction in Reverse-Triangle Step of Theorem 3 (Section 5.2, eq. (14))

- **Compiled statement (Section 5.2, eq. (14))**: Theorem 3 states that if sensor $i$ is attacked at time $k$ and
  $$\|a_i(k)\| > \sqrt{m_i}\bigl[\mathrm{rad}(C_i \bar{\mathcal{X}}_{k\mid k-1}) + \mathrm{rad}(\mathcal{V}_i)\bigr] - \bigl\|C_i[x(k) - c_x(k\mid k-1)] + v_i(k) - c_{v_i}\bigr\|,$$
  then the measurement update satisfies $\hat{\mathcal{Z}}_k^i = \emptyset$, and the subsequent derivation deduces the deterministic bound $\|a_i(k)\| \le \sqrt{m_i}\,\mathrm{rad}(C_i \bar{\mathcal{X}}_{k\mid k-1}) - \|C_i[x(k) - c_x(k\mid k-1)]\|$ as necessary for $\hat{\mathcal{Z}}_k^i \ne \emptyset$.
- **Note**: In the proof, disjointness of $C_i \bar{\mathcal{X}}_{k\mid k-1}$ and $\mathcal{Y}_k^i$ holds when the center distance $D = \|C_i c_x(k\mid k-1) - [C_i x(k) + v_i(k) - c_{v_i} + a_i(k)]\|$ exceeds $R = \sqrt{m_i}[\mathrm{rad}(C_i \bar{\mathcal{X}}_{k\mid k-1}) + \mathrm{rad}(\mathcal{V}_i)]$. With $d = C_i[x(k) - c_x(k\mid k-1)] + v_i(k) - c_{v_i}$, the triangle inequality gives $D = \|d + a_i(k)\| \le \|d\| + \|a_i(k)\|$ and $D \ge \|a_i(k)\| - \|d\|$. Consequently, $D > R$ is guaranteed by $\|a_i(k)\| > R + \|d\|$ (with a $+$ sign rather than $-$); when $a_i(k)$ points opposite to $d$, $\|a_i(k)\| > R - \|d\|$ does not force $D > R$. Similarly, upper-bounding $\|d\| \le \|C_i[x(k) - c_x(k\mid k-1)]\| + \sqrt{m_i}\,\mathrm{rad}(\mathcal{V}_i)$ adds rather than cancels $\sqrt{m_i}\,\mathrm{rad}(\mathcal{V}_i)$.
- **Counterexample & adjusted formulation (`Papers/arxiv_2309_05075/InclusionAndDetection.lean`)**: `counterexample_thm3_minus_sign` exhibits a scalar 2-sensor LTI system satisfying `StandingAssumptions` (`n_x = 1`, `p = 2`, `q = 1`, `c_J = 1`, $\bar{\mathcal{X}}_{1\mid 0} = [-1, 1]$, $\mathcal{V}_i = [-1, 1]$, $x(1) = 1$, $v_0(1) = 1$, $a_0(1) = -1$) in which sensor `0` is attacked, $\|a_0(1)\| = 1 > 0 = \sqrt{1}(1 + 1) - |1 + 1|$, and $\|a_0(1)\| = 1 > 0 = \sqrt{1}\cdot 1 - |1|$, yet $\hat{\mathcal{Z}}_1^0 = [-1, 1] \cap [0, 2] = [0, 1] \ne \emptyset$. The adjusted formulations are proved in `measUpdateSet_eq_empty_of_attack_norm_gt`, `measUpdateSet_eq_empty_of_deterministic_attack_norm_gt`, and `attack_norm_le_of_measUpdateSet_nonempty`.

### 2. Sign Direction in Center-Norm Condition of Proposition 2 (Section 5.3, eq. (15))

- **Compiled statement (Section 5.3, eq. (15))**: Proposition 2 states that if
  $$\|c_{\mathcal{I}}^{h, \mathsf{A}_k}(k)\| > \sqrt{n_x}\bigl[\mathrm{rad}(\bar{\mathcal{I}}_k^{h, \mathsf{S}_k}) + \mathrm{rad}(\bar{\mathcal{I}}_k^{h, \mathsf{A}_k})\bigr] - \|c_{\mathcal{I}}^{h, \mathsf{S}_k}(k)\|,$$
  then $\mathcal{I}_k^h = \mathcal{I}_k^{h, \mathsf{S}_k} \cap \mathcal{I}_k^{h, \mathsf{A}_k} = \emptyset$.
- **Note**: Disjointness of $\bar{\mathcal{I}}_k^{h, \mathsf{S}_k}$ and $\bar{\mathcal{I}}_k^{h, \mathsf{A}_k}$ follows from $\|c_{\mathcal{I}}^{h, \mathsf{A}_k}(k) - c_{\mathcal{I}}^{h, \mathsf{S}_k}(k)\| > \sqrt{n_x}[\mathrm{rad}(\bar{\mathcal{I}}_k^{h, \mathsf{S}_k}) + \mathrm{rad}(\bar{\mathcal{I}}_k^{h, \mathsf{A}_k})]$. By the reverse triangle inequality $\|c_A - c_S\| \ge \|c_A\| - \|c_S\|$, the sufficient condition in terms of individual center norms requires $+ \|c_{\mathcal{I}}^{h, \mathsf{S}_k}(k)\|$ rather than $- \|c_{\mathcal{I}}^{h, \mathsf{S}_k}(k)\|$ (for instance, shifting both sets identically away from the origin increases $\|c_A\| + \|c_S\|$ without separating the sets).
- **Counterexample & adjusted formulation (`Papers/arxiv_2309_05075/InclusionAndDetection.lean`)**: `counterexample_prop2_minus_sign` exhibits a 3-sensor LTI system satisfying `StandingAssumptions` (`n_x = 1`, `p = 3`, `q = 1`, `c_J = 2`) where $\bar{\mathcal{I}}_1^{h, \mathsf{S}_1} = \bar{\mathcal{I}}_1^{h, \mathsf{A}_1} = [1, 3]$ (centers $2$, radii $1$), so $\|c_A\| = 2 > 0 = \sqrt{1}(1 + 1) - \|c_S\|$ while $\mathcal{I}_1^h = [1, 3] \ne \emptyset$. Both the center-difference criterion (`agreementSet_eq_empty_of_center_sub_norm_gt`) and the `+`-sign reverse-triangle criterion (`agreementSet_eq_empty_of_center_norm_gt`) are proved.

### 3. Euclidean vs. $\ell_\infty$ Dimension Factor $\sqrt{n_x}$ in Section 4.6 (eq. (10)–(11))

- **Compiled statement (Section 4.6, `S3E Algorithm vs. Point-based Methods`)**: Section 2 notes that because $\mathrm{rad}(\mathcal{Z}) = \sup_{p \in \mathcal{Z}} \|c_z - p\|_\infty$ is an $\ell_\infty$ half-width while $\|\cdot\|$ denotes the Euclidean $\ell_2$ norm, points $p \in \mathcal{Z} \subseteq \mathbb{R}^{n_x}$ satisfy $\|c_z - p\| \le \sqrt{n_x}\,\mathrm{rad}(\mathcal{Z})$. In Section 4.6 (following eq. (10)–(11)), however, the $\sqrt{n_x}$ factor is omitted in writing $\|\hat{c}_x(k) - x(k)\| \le \mathrm{rad}(\bar{\mathcal{X}}_k)$ for an overbounding zonotope $\bar{\mathcal{X}}_k = \langle \hat{c}_x(k), \hat{G}_x(k) \rangle$ of $\hat{\mathcal{X}}_k$.
- **Note**: In dimension $n_x \ge 2$, the $\ell_\infty$ error satisfies $\|\hat{c}_x(k) - x(k)\|_\infty \le \mathrm{rad}(\bar{\mathcal{X}}_k)$, whereas the Euclidean $\ell_2$ error satisfies the sharp bound $\|\hat{c}_x(k) - x(k)\| \le \sqrt{n_x}\,\mathrm{rad}(\bar{\mathcal{X}}_k)$.
- **Counterexample & adjusted formulation (`Papers/arxiv_2309_05075/InclusionAndDetection.lean`)**: `counterexample_overbounding_zonotope_unscaled_l2_bound` ($n_x = 2$, $\|\hat{c}_x(1) - x(1)\| = \sqrt{2} > 1 = \mathrm{rad}(\bar{\mathcal{X}}_1)$) certifies sharpness of the $\sqrt{n_x}$ factor proved in `overbounding_zonotope_error_bound`.

## Source & Attribution

- **Title**: *Secure Set-based State Estimation for Safety-Critical Applications under Adversarial Attacks on Sensors*
- **Author(s)**: M. Umar B. Niazi, Michelle S. Chong, Amr Alanwar, Karl H. Johansson
- **Copyright**: Copyright © 2026 M. Umar B. Niazi, Michelle S. Chong, Amr Alanwar, Karl H. Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.05075 (`arXiv:2309.05075v4`); DOI: https://doi.org/10.1145/3837859; M. Umar B. Niazi, Michelle S. Chong, Amr Alanwar, and Karl H. Johansson. 2026. Secure Set-based State Estimation for Safety-Critical Applications under Adversarial Attacks on Sensors. ACM Trans. Cyber-Phys. Syst. 1, 1 (January 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, assumptions, propositions, theorems, and remarks of `arXiv:2309.05075v4` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom megatheorems or open-conjecture hypotheses:

- **Shared geometric & control carriers**: Centered zonotopes $\langle c, G \rangle$, constrained zonotopes $\langle c, G, A, b \rangle$, closed-form generalized intersections $Z \cap_M Y$, $\ell_\infty$ hypercubes $\mathcal{H}(c, \Delta)$, and $\ell_\infty$ zonotope radii are formalized in `PaperLib/Geometry/Convex/ConstrainedZonotope.lean`; Kalman observability uses `Matrix.IsObservable` from `PaperLib.Optimization.Control.Controllability.Basic`; comparison functions $\mathcal{K}$, $\mathcal{K}_\infty$, and $\mathcal{KL}$ use `ODE.IsClassK`, `ODE.IsClassKInf`, and `ODE.IsClassKL` from `PaperLib.Analysis.ODE.ControlBarrier`.
- **State inclusion & S3E algorithm (Sections 2–4)**: Full LTI multi-sensor plant dynamics, safe/compromised sensor partitions, standing Assumption 1 (with bounded initial set $\mathcal{X}_0$), Algorithm 1, Theorem 1, Theorem 2, and Section 4.6 (`S3E Algorithm vs. Point-based Methods`) overbounding-zonotope error bounds.
- **Attack detection, identification, and filtering (Section 5)**: Proposition 1, Theorem 3 (eq. (14)) together with its deterministic and stealthy attack bounds, Proposition 2 (eq. (15)), and Algorithm 2 with Remarks 1 and 2.
- **Concrete 4-sensor benchmark & supplemental v1 stability results (Section 6.1 & supplemental)**: Concrete realizations of the Section 6.1 two-dimensional four-sensor LTI benchmark, leaving out only empirical CORA simulation plots and Section 6.2 numerical earthquake time-series plots. In addition, `Papers/arxiv_2309_05075/StabilityAndExamples.lean` retains as **supplemental** material the set-stability and point-based pruning results from `arXiv:2309.05075v1` (which were removed in `arXiv:2309.05075v4`), including `IsSetStableEstimate`, `IsSecurePointEstimator`, `IsStrictMinorityAttacked`, `modifiedEstimatedSet`, `modified_estimation_error_bounds`, and `counterexample_prop3_unscaled_l2_bound`.

Statement discrepancies identified during formalization (sign direction in the reverse-triangle steps of Theorem 3 and Proposition 2, and the $\sqrt{n_x}$ factor between $\ell_\infty$ zonotope radius and Euclidean $\ell_2$ norm in Section 4.6) are documented with compiling genuine-carrier counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2309_05075.lean`: Root re-export module for `Papers.arxiv_2309_05075`.
- `Papers/arxiv_2309_05075/Defs.lean`: LTI multi-sensor dynamics, attack sets, Assumption 1, and S3E set-based filtering operators.
- `Papers/arxiv_2309_05075/InclusionAndDetection.lean`: Theorems 1–3, Propositions 1–2, Algorithm 2, Remarks 1–2, Section 4.6 error bound, and corresponding counterexamples.
- `Papers/arxiv_2309_05075/StabilityAndExamples.lean`: Section 6.1 four-sensor LTI realizations, together with supplemental `arXiv:2309.05075v1` set-stability and point-based pruning results.
- `## Formalization Notes`: Formalization notes and compiling counterexamples for statement discrepancies in `arXiv:2309.05075v4`.
