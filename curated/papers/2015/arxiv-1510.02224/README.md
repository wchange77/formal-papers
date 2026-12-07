# Formalization of `arXiv:1510.02224`: *Linear Quaternion Differential Equations: Basic Theory and Fundamental Results*

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms: `propext`,
`Classical.choice`, `Quot.sound`) of Kit Ian Kou and Yong-Hui Xia, *Linear Quaternion Differential
Equations: Basic Theory and Fundamental Results* (`arXiv:1510.02224`).

## Formalization Notes

Formalization of Kit Ian Kou and Yong-Hui Xia, *Linear Quaternion Differential Equations: Basic
Theory and Fundamental Results* (`arXiv:1510.02224`,
`QDE1-2017-9-1-PRE.tex`).

### Statement Discrepancies (with Compiling Counterexamples)

1. **Spurious factor `1/2` in Definition 4.4, Eq. (4.3)** (`line 994`;
   compare `line 997`, Eq. (4.4) at `lines 1014-1023`, Remark 4.8
   at `line 1419`, and Section 5 at `lines 1983` and `2042`):
   - **Note**: Eq. (4.3) displays
     $W_{QDE}(t) = \mathrm{ddet}\,M(t) := \frac{1}{2}\mathrm{rdet}(M(t) M^+(t))$, whereas three
     lines later (`line 997`), in Eq. (4.4) (`lines 1014-1023`), in Remark 4.8
     (`line 1419`), and throughout Section 5 ($\mathrm{ddet}(E) = 1$,
     $\mathrm{ddet}(MQ) = \mathrm{ddet}(M)\mathrm{ddet}(Q)$) the double determinant is used without
     the `1/2` factor. With `1/2`, both multiplicativity and $\mathrm{ddet}(E) = 1$ fail (`1/2 ≠ 1`).
   - **Counterexample**: `half_quatDDet_one_ne_one` in
     [`WronskianAndSolutionModule.lean`](Papers/arxiv_1510_02224/WronskianAndSolutionModule.lean) proves
     `(1 / 2 : ℝ) * quatDDet (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ≠ 1`.
   - **Formalized statement**: `quatDDet M := (cayleyRDet (M * Mᴴ)).re` (`det_quatToComplex_fin_two`,
     `quatDDet_one`, `quatDDet_mul`), which agrees with Eq. (4.4), Remark 4.8,
     and all results of Sections 4–6.

2. **Missing chain-rule factor `q'(t)` in Remark 5.1, Eq. (5.2)**
   (`lines 1577-1583`; compare `line 1607`):
   - **Note**: Eq. (5.2) displays $[q^n(t)]' = n q^{n-1}(t)$ both for
     real-valued `q(t)` and for quaternion functions satisfying $q(t) q'(t) = q'(t) q(t)$, omitting
     the factor $q'(t)$.
   - **Counterexample**: `exists_real_quat_fun_deriv_pow_ne_missing_chain_factor` in
     [`QuaternionicSpectralTheory.lean`](Papers/arxiv_1510_02224/QuaternionicSpectralTheory.lean) exhibits the constant
     real-valued quaternion curve `q(t) = 1` at `n = 2`, `t = 0`: `(q t).im = 0`, `q 0` commutes
     with `deriv q 0 = 0`, and `deriv (fun s ↦ q s ^ 2) 0 = 0 ≠ (2 : ℕ) • q 0 ^ 1 = 2`.
   - **Formalized statement**: `hasDerivAt_quat_pow_of_commute` proves
     `HasDerivAt (fun u ↦ q u ^ n) (n • (q t ^ (n - 1) * q')) t` when `Commute (q t) q'`.

3. **Undefined shift parameter `s` in Theorem 5.13 IVP formula** (`line 2030`):
   - **Note**: For the initial value problem $x(t_0) = x^0$ of $\dot{x}(t) = A x(t)$,
     Theorem 5.13 displays $x(t) = \exp\{A(t - s)\} x^0$ using an unbound
     variable `s` in place of the initial time `t_0`. Whenever $s \neq t_0$ and $A x^0 \neq 0$,
     this violates the initial condition at $t = t_0$.
   - **Counterexample**: `exists_constQDE_ivp_ne_exp_sub_wrong_shift` in
     [`FundamentalMatrix.lean`](Papers/arxiv_1510_02224/FundamentalMatrix.lean) constructs `A = 1`, `t₀ = 0`, `s = 1`,
     `x₀ = ![1, 0]`, and solution `x t = NormedSpace.exp (t • 1) *ᵥ x₀` with `x 0 = x₀ ≠
     NormedSpace.exp ((0 - 1) • 1) *ᵥ x₀`.
   - **Formalized statement**: `eq_exp_sub_smul_mulVec_of_isLinearQDESol` proves
     `x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x₀` for all `t : ℝ`.

### Minor Proof Repairs and Typographical Formalization Notes

- **Proof of Proposition 4.6 (`line 1051`)**: The displayed expansion relies on
  Eq. (4.2) ($x_1 = x_2 \eta$), implicitly assuming $q_1 \neq 0$ in
  $x_1 q_1 + x_2 q_2 = 0$, and prints $|x_{11}(t)|^2 |\eta|^2 |x_{22}(t)|^2$ for
  $|x_{12}(t)|^2 |\eta|^2 |x_{22}(t)|^2$. The Lean proof
  `quatWronskian_eq_zero_of_areRightLinearlyDependentOn` handles arbitrary `q₁, q₂` without dividing
  by `q₁`.
- **Proof of Proposition 4.10 (`lines 1435-1444`)**: Pointwise singularity of $M(t)$
  provides a kernel vector $q(t)$ at each fixed $t$; obtaining a single constant $(q_1, q_2)$ across
  all of $I$ additionally requires IVP uniqueness (Theorem 3.1) applied to
  $y(t) = x_1(t) q_1 + x_2(t) q_2$ with $y(t_0) = 0$. Completed directly in
  `areRightLinearlyDependentOn_of_quatWronskian_eq_zero`.
- **Typographical slips formalized with intended mathematical meaning**:
  - Section 1 (`line 498`): $\dot{x}_1 = x_1$ printed for $\dot{x}_1 = x_2$ in the second-order
    reduction example (not part of the formal theorems).
  - Section 2 (`line 558`, `line 602`): `<q, h>` for `<q, q>` in $|q|$, and `dψ_{i2}/dt k` for
    `dψ_{i3}/dt k` in $\dot{\psi}_i$.
  - Section 4 (`lines 825, 843, 1451, 1526`): "right" for left linear combinations (`line 825`),
    $r_k$ for $r_n$ (`line 843`), "absolute value of the Wronskian" (`line 1451` in Theorem 4.11;
    $W_{QDE} \ge 0$ identically), and "dependent" for independent (`line 1526` in Theorem 4.12).
  - Section 5 (`lines 1777, 1790, 1813, 1856, 1969`): $\sum A^n / n!$ for $\sum (At)^n / n!$ in
    Proposition 5.4; $(x_1, x_2)^T$ for column matrix `[x₁ x₂]` in Definition 5.7
    and Example 1 (cf. `lines 1815-1820`); and `Eq. (5.5)` for `Eq. (3.1)` in Corollary 5.11.
  - Section 6 (`lines 2482, 2645, 2711`): `$q_1$ and $q_1$` for `$q_1$ and $q_2$` in Theorem 6.5;
    `Theorem 6.1` for `Theorem 6.5` and $(\phi_1, \phi_2)^T$ for column matrix in Example 3.

## Source & Attribution

- **Title**: *Linear Quaternion Differential Equations: Basic Theory and Fundamental Results*
- **Author(s)**: Kit Ian Kou, Yong-Hui Xia
- **Copyright**: Copyright © 2015 Kit Ian Kou, Yong-Hui Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1510.02224 (`arXiv:1510.02224`, updated 2017-09-07); arXiv math.CA (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, remark, and worked example
in Sections 2–6 of the compiled preprint `QDE1-2017-9-1-PRE.tex` is
formalized under `namespace Papers.arxiv_1510_02224` across the four modules
([`QuaternionPreliminaries.lean`](Papers/arxiv_1510_02224/QuaternionPreliminaries.lean),
[`WronskianAndSolutionModule.lean`](Papers/arxiv_1510_02224/WronskianAndSolutionModule.lean),
[`QuaternionicSpectralTheory.lean`](Papers/arxiv_1510_02224/QuaternionicSpectralTheory.lean), and
[`FundamentalMatrix.lean`](Papers/arxiv_1510_02224/FundamentalMatrix.lean)) with zero `sorry`s and standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 1 (motivational background and
engineering/physics survey) and Section 7 (summary discussion) contain narrative context with no
new formal theorems.

Mathematical discrepancies found during formalization—together with Lean counterexamples satisfying
all standing hypotheses and amended statements—are documented in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Source Section & Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 Quaternion Algebra, Norms, Calculus | [`QuaternionPreliminaries.lean`](Papers/arxiv_1510_02224/QuaternionPreliminaries.lean) | `quatI`, `quatJ`, `quatK`, `quatInner`, `hasDerivAt_quat_iff_components`, `quatMatrixIntervalIntegral`, `quatVecNorm1`, `quatMatNorm1`, `quatMatNorm1_mul_le`, `quatMatNorm1_pow_le` |
| §3 Convergence & Existence/Uniqueness (Thm 3.1) | [`QuaternionPreliminaries.lean`](Papers/arxiv_1510_02224/QuaternionPreliminaries.lean) | `tendstoUniformlyOn_quatVecFun_iff_components`, `tendstoUniformlyOn_tsum_quatVecFun_icc`, `IsLinearQDESolOn`, `IsIntervalLinearQDESol`, `existsUnique_intervalLinearQDESol_icc`, `existsUnique_linearQDESol` |
| §4 Modules, Wronskian, Liouville & Free Module (Rem 4.1, Lem 4.2, Def 4.3–4.4, Rem 4.5, Prop 4.6, Thm 4.7, Rem 4.8, Lem 4.9, Prop 4.10, Thm 4.11–4.12, Rem 4.13, $\mathbb{C}$-Counterexample) | [`WronskianAndSolutionModule.lean`](Papers/arxiv_1510_02224/WronskianAndSolutionModule.lean) | `submodule_directSum_tfae`, `AreRightLinearlyDependentOn`, `cayleyRDet`, `quatWronskianODE`, `exists_rightLinearlyDependent_quatWronskianODE_ne_zero`, `quatDDet`, `det_quatToComplex_fin_two`, `isUnit_iff_quatDDet_ne_zero`, `quatWronskian_eq_exp_integral_trace`, `areRightLinearlyDependentOn_iff_exists_quatWronskian_eq_zero`, `qdeSolutionSubmodule`, `finrank_qdeSolutionSubmodule`, `existsUnique_nonautonomous_1D_fundamental`, `finrank_qdeSolutionSubmodule1D`, `not_exists_complex_rightLinearComb_complexIncompleteExtraSol` |
| §5 Exponential Calculus (Rem 5.1, Prop 5.2, Rem 5.3, Prop 5.4–5.6) | [`QuaternionicSpectralTheory.lean`](Papers/arxiv_1510_02224/QuaternionicSpectralTheory.lean) | `exp_quat_eq_tsum`, `exp_quat_add_of_commute`, `exp_quat_euler`, `exp_quat_eq_one_iff`, `hasDerivAt_pow_noncomm`, `hasDerivAt_exp_quat_of_commute`, `tendstoUniformlyOn_expSeries_quatMatrix`, `exp_quatMatrix_add_of_commute`, `hasDerivAt_exp_quatMatrix_of_commute` |
| §5 Fundamental Matrices & Systems (Def 5.7, Rem 5.8, Thm 5.9–5.10, Cor 5.11–5.12, Thm 5.13–5.14, Ex. 1) | [`FundamentalMatrix.lean`](Papers/arxiv_1510_02224/FundamentalMatrix.lean) | `IsQDESolutionMatrixOn`, `IsFundamentalMatrixOn`, `IsNormalFundamentalMatrixOn`, `isQDESolutionMatrixOn_iff_hasDerivWithinAt`, `isFundamentalMatrixOn_iff_forall_quatDDet_ne_zero`, `existsUnique_eq_mulVec_of_isFundamentalMatrixOn`, `eqOn_mul_ringInverse_mulVec_of_isFundamentalMatrixOn`, `existsUnique_units_mul_eq_of_isFundamentalMatrixOn`, `isNormalFundamentalMatrix_exp_sub_smul`, `isNormalFundamentalMatrixOn_diagIntegralFundMatrix`, `ex1FundMatrix`, `isFundamentalMatrix_ex1FundMatrix` |
| §6.1 Diagonal & Jordan Exponential Algorithm (Thm 6.1–6.3, Ex. 2) | [`QuaternionicSpectralTheory.lean`](Papers/arxiv_1510_02224/QuaternionicSpectralTheory.lean), [`FundamentalMatrix.lean`](Papers/arxiv_1510_02224/FundamentalMatrix.lean) | `exp_smul_diagonal_quat`, `quatJordanBlockTwo`, `quatJordanBlock`, `exp_smul_quatJordanBlockTwo`, `exp_smul_quatJordanBlock`, `not_commute_diag_ij_quatSuperdiagShift`, `ex2FundMatrix`, `isFundamentalMatrix_ex2FundMatrix` |
| §6.2 Right Eigenvalues, Baker & Brenner Theory (Rem 6.4, Thm 6.5, Lem 6.6, Cor 6.7, Lem 6.8–6.11, Ex. 3) | [`QuaternionicSpectralTheory.lean`](Papers/arxiv_1510_02224/QuaternionicSpectralTheory.lean), [`FundamentalMatrix.lean`](Papers/arxiv_1510_02224/FundamentalMatrix.lean) | `hasDerivAt_rightEigenpair_exp`, `mem_rightEigenvalues_conj_quat`, `linearIndependent_rightEigenpairs_of_pairwise_not_similar`, `mem_rightEigenvalues_iff_of_isUpperTriangular`, `rightEigenvalues_eq_of_isQuatMatSimilar`, `exists_unitary_conjTranspose_mul_mul_isUpperTriangular`, `isFundamentalMatrix_rightEigenpairs_of_linearIndependent`, `isFundamentalMatrix_rightEigenpairs_of_not_isQuatSimilar`, `ex3FundMatrix`, `isFundamentalMatrix_ex3FundMatrix` |
