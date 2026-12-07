# Hypocoercivity for Linear ODEs and Strong Stability for Runge--Kutta Methods (`arXiv:2310.19758`)

Lean 4 formalization of Franz Achleitner, Anton Arnold, and Ansgar Jüngel, *Hypocoercivity for
Linear ODEs and Strong Stability for Runge--Kutta Methods*, `arXiv:2310.19758`
(`RK-kreta_arXiv.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled preprint
`RK-kreta_arXiv.tex` (*Hypocoercivity for Linear ODEs and Strong
Stability for Runge--Kutta Methods*, by Franz Achleitner, Anton Arnold, and Ansgar Jüngel,
`arXiv:2310.19758`) during formalization in Lean 4, together with explicit counterexamples and
amended statements proved under standard Lean axioms.

---

### 1. Inner-Product Norm Mismatch in Definition 2(b) and Proposition 3

#### Source Location
`RK-kreta_arXiv.tex`, Definition 2 (lines 241–248) and Proposition 3 (lines 267–273).

#### Issue
In Section 1 (Definition 1), semi-dissipativity ($\mathbf{L}_H =
(\mathbf{L} + \mathbf{L}^*)/2 \le 0$) and the hypocoercivity index $m_{HC}(\mathbf{L})$
($T_m = \sum_{j=0}^m \mathbf{L}_S^j \mathbf{L}_H (\mathbf{L}_S^*)^j < 0$) are defined with respect to
the standard Euclidean inner product $\langle \cdot, \cdot \rangle$. Section 2 then defines
$$\mathcal{L}_{AS}^m := \{\mathbf{L} \text{ is semi-dissipative and asymptotically stable} : m_{HC}(\mathbf{L}) \le m\},$$
and Definition 2(b) states that a Runge--Kutta scheme is *strongly stable w.r.t. $\mathcal{L}_0$* if
for every $\mathbf{L} \in \mathcal{L}_0$ and **every** positive definite Hermitian matrix
$\mathbf{P} > 0$ satisfying $\mathbf{L}^* \mathbf{P} + \mathbf{P} \mathbf{L} \le 0$, the discrete
solution satisfies $\|u^1\|_{\mathbf{P}} \le \|u^0\|_{\mathbf{P}}$ for all $u^0 \in \mathbb{C}^n$
and all sufficiently small time steps $\tau > 0$. Proposition 3 asserts that
all explicit Runge--Kutta schemes of order $p \in \mathbb{N}$ ($s \ge p$) are strongly stable
w.r.t. $\mathcal{L}_{AS}^m$ whenever $2m + 1 \le p$.

As stated with quantification over *arbitrary* $\mathbf{P} > 0$ satisfying
$\mathbf{L}^* \mathbf{P} + \mathbf{P} \mathbf{L} \le 0$ while $\mathcal{L}_{AS}^m$ uses the
Euclidean inner product, Proposition 3 does not hold even for $p = s = 1$ (forward Euler,
$R(z) = 1 + z$) and $m = 0$ ($2m + 1 = 1 \le p$).

#### Explicit Counterexample
Take $n = 2$, $p = s = 1$ (forward Euler, $R(z) = 1 + z$), $m = 0$, and
$$\mathbf{L} = \begin{pmatrix} -1 & 1 \\ 0 & -1 \end{pmatrix}, \qquad
  \mathbf{P} = \begin{pmatrix} 1 & 0 \\ 0 & 1/4 \end{pmatrix}, \qquad
  u^0 = \begin{pmatrix} 1 \\ 2 \end{pmatrix}.$$
1. $\mathbf{L}$ is dissipative (hence semi-dissipative and asymptotically stable with
   $m_{HC}(\mathbf{L}) = 0$, so $\mathbf{L} \in \mathcal{L}_{AS}^0$):
   $$-\mathbf{L}_H = \begin{pmatrix} 1 & -1/2 \\ -1/2 & 1 \end{pmatrix} > 0.$$
2. $\mathbf{P} > 0$ is Hermitian positive definite and satisfies the Lyapunov inequality
   $\mathbf{L}^* \mathbf{P} + \mathbf{P} \mathbf{L} \le 0$:
   $$\mathbf{L}^* \mathbf{P} + \mathbf{P} \mathbf{L}
     = \begin{pmatrix} -2 & 1 \\ 1 & -1/2 \end{pmatrix}
     = -\begin{pmatrix} 2 & -1 \\ -1 & 1/2 \end{pmatrix} \le 0.$$
3. However, $(\mathbf{L}^* \mathbf{P} + \mathbf{P} \mathbf{L}) u^0 = 0$ while
   $\mathbf{L} u^0 = (1, -2)^T \neq 0$, so for every $\tau \neq 0$:
   $$\|(\mathbf{I} + \tau \mathbf{L}) u^0\|_{\mathbf{P}}^2 - \|u^0\|_{\mathbf{P}}^2
     = \left( (1 + \tau)^2 + \frac{1}{4}(2 - 2\tau)^2 \right) - 2
     = 2\tau^2 > 0.$$
   Hence $\|u^1\|_{\mathbf{P}} > \|u^0\|_{\mathbf{P}}$ for every $\tau > 0$.

#### Amended Statement & Formalization
- Proposition 3 holds (and is proved in `Papers/arxiv-2310.19758/RungeKuttaStability.lean`) when
  either (i) the $\mathbf{P}$-norm in Definition 2(b) is the Euclidean norm $\mathbf{P} = \mathbf{I}$
  (`prop_lasm_euclidean`), or (ii) semi-dissipativity and the HC-index bound
  $m_{HC,\mathbf{P}}(\mathbf{L}) \le m$ are defined in the $\mathbf{P}$-inner product
  $\langle u, v \rangle_{\mathbf{P}} = \langle u, \mathbf{P} v \rangle$ via the
  $\mathbf{P}^{1/2}$-similarity transform
  $\widetilde{\mathbf{L}} = \mathbf{P}^{1/2} \mathbf{L} \mathbf{P}^{-1/2}$
  (`prop_lasm_p_adapted`).
- The formal counterexample (`prop_lasm_arbitrary_p_counterexample`) is formalized in
  `Papers/arxiv-2310.19758/RungeKuttaOrder.lean`, and the amended theorems
  (`prop_lasm_euclidean`, `prop_lasm_p_adapted`) are formalized in
  `Papers/arxiv-2310.19758/RungeKuttaStability.lean`.

## Source & Attribution

- **Title**: *Hypocoercivity for Linear ODEs and Strong Stability for Runge--Kutta Methods*
- **Author(s)**: Franz Achleitner, Anton Arnold, Ansgar Jüngel
- **Copyright**: Copyright © 2023 Franz Achleitner, Anton Arnold, Ansgar Jüngel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.19758 (`arXiv:2310.19758v1`, submitted 2023-10-30); arXiv `math.NA`, `cs.NA` (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2310_19758` and are exported via
`Papers/arxiv-2310.19758.lean`:

- **`Papers/arxiv-2310.19758/Hypocoercivity.lean`** — Section 1 definitions (the linear ODE
  system, Definition 1, and the Lyapunov inequality and monotonicity estimate):
  Hermitian/skew-Hermitian splitting, semi-dissipativity, hypocoercivity, asymptotic and Lyapunov
  stability, ODE flow monotonicity, binomial-Hermitian matrix identity, equivalence between
  asymptotic stability and finite hypocoercivity index $m_{HC}(\mathbf{L})$, dimension/rank index
  bounds, and kernel characterization `hasHCIndexLe_iff_ker_eq_bot`.
- **`Papers/arxiv-2310.19758/StaircaseMatrix.lean`** — The $N \times N$ staircase counterexample
  matrix $\mathbf{L}$, proof that $\mathbf{L}$ is semi-dissipative and asymptotically stable with
  maximal index $m_{HC}(\mathbf{L}) = N - 1$, and Appendix basis inner product identities.
- **`Papers/arxiv-2310.19758/HankelDeterminant.lean`** — Appendix determinant calculation:
  leading-order rational matrix $\mathbf{C}_m$, reduction to the Hilbert matrix determinant,
  strict negativity $\det \mathbf{C}_m < 0$ for all $m \ge 1$, and the explicit $m = 2$ ($p = 4$)
  evaluation $\det \mathbf{C}_2 = -1 / 216$.
- **`Papers/arxiv-2310.19758/ShortTimeDecayExpansion.lean`** — Short-time operator-norm decay
  converse (`isAsymptoticallyStable_of_shortTimeBound`), exponent uniqueness
  (`shortTimeBound_exponent_unique`), Taylor decay coefficients `decayCoeff`, and the $m_{HC} = 0$
  base case (`shortTimeBound_of_hasHCIndex_zero`).
- **`Papers/arxiv-2310.19758/ShortTimeDecay.lean`** — Filtered orthogonal subspace decomposition and
  compactness/homogeneity argument proving `shortTimeBound_of_hasHCIndex` and Proposition 1
  (`prop_ode_short`):
  $\|e^{t\mathbf{L}}\|_2 = 1 - c t^{2 m_{HC}(\mathbf{L}) + 1} + \mathcal{O}(t^{2 m_{HC}(\mathbf{L}) + 2})$
  as $t \to 0^+$.
- **`Papers/arxiv-2310.19758/RungeKuttaOrder.lean`** — Section 2 Runge--Kutta setup (explicit
  Runge--Kutta stages and stability function): complex Butcher tableaus `ComplexButcherTableau`,
  explicit stage recursion `rkStageVec`, single-step map `rkStepVec`, polynomial representation
  `rkStepVec_eq_aeval`, order characterization `HasOrder`, compatibility bridges with
  `ButcherTableau`, strong stability definitions (Definition 2), and the inner-product norm
  counterexample `prop_lasm_arbitrary_p_counterexample` (`## Formalization Notes` §1).
- **`Papers/arxiv-2310.19758/RungeKuttaStability.lean`** — Amended Proposition 3
  (`prop_lasm_euclidean` and `prop_lasm_p_adapted`), leading-order determinant asymptotic expansion
  for $\mathbf{M}(\tau) = \mathbf{I} - R(\tau\mathbf{L})^* R(\tau\mathbf{L})$ (Lemma 4:
  `lem_detM`, `lem_detM_four`), and Theorem 2 (`th_p4N`): explicit Runge--Kutta schemes of order
  $p \in 4\mathbb{N}$ with $s = p$ stages are not strongly stable.

## Scope & Notes

- Every mathematical definition, lemma, proposition, and theorem in
  `RK-kreta_arXiv.tex` (Sections 1–2 and Appendix) is formalized and
  verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- In Definition 2(b) and Proposition 3, quantifying over
  *arbitrary* $\mathbf{P} > 0$ satisfying $\mathbf{L}^* \mathbf{P} + \mathbf{P} \mathbf{L} \le 0$
  while defining $\mathcal{L}_{AS}^m$ in the Euclidean inner product fails already for forward Euler
  ($p = s = 1$, $m = 0$). Both the counterexample (`prop_lasm_arbitrary_p_counterexample`) and the
  repaired Euclidean and $\mathbf{P}$-adapted theorems (`prop_lasm_euclidean`,
  `prop_lasm_p_adapted`) are proved; see `## Formalization Notes`.
- The informal numerical floating-point observations at the end of Section 2
  (`RK-kreta_arXiv.tex:357–360`) are empirical remarks rather than mathematical claims and are
  outside the formal theorem scope.
