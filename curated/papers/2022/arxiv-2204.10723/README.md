# `arXiv:2204.10723` — Matrix-Scaled Consensus

`sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of the compiled mathematical core of:

> Minh Hoang Trinh, Dung Van Vu, Quoc Van Tran, and Hyo-Sung Ahn, *Matrix-Scaled Consensus*,
> [arXiv:2204.10723](https://arxiv.org/abs/2204.10723) (`arXiv:2204.10723v1`, 2022-04-22).

**Umbrella module**: `Papers.arxiv_2204_10723` (`Papers/arxiv_2204_10723.lean`)  
**Namespace**: `Papers.arxiv_2204_10723`  
**Build**: `lake build`

## Source & Attribution

- **Title**: *Matrix-Scaled Consensus*
- **Author(s)**: Minh Hoang Trinh, Dung Van Vu, Quoc Van Tran, Hyo-Sung Ahn
- **Source**: [https://arxiv.org/abs/2204.10723](https://arxiv.org/abs/2204.10723) (latest arXiv record: [`arXiv:2204.10723v1`](https://arxiv.org/abs/2204.10723v1), 2022-04-22)
- **Copyright**: Copyright © 2022 Minh Hoang Trinh, Dung Van Vu, Quoc Van Tran, Hyo-Sung Ahn (retained by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 without warranties and subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2204_10723.lean` and `Papers/arxiv_2204_10723/**/*.lean`, together with the general supporting library modules `PaperLib.Analysis.ODE.ComplexQuadratic` and `PaperLib.Analysis.ODE.SemisimpleFlow`) and accompanying [Formalization Notes](#formalization-notes) are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and statement discrepancies recorded in [Formalization Notes](#formalization-notes)). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Scope & Coverage

This formalization covers all compiled definitions, lemmas, and theorems in Sections 2–4 together
with the algebraic, definiteness, and spectral stability claims of Section 5 in
`generic-color.tex` (`arXiv:2204.10723v1`):

- **Excluded uncompiled TeX**: lines `333–395` of `generic-color.tex` are commented out with `%`
  in the source LaTeX and do not appear in the compiled preprint; they are omitted.
- **Simulation figures**: the external `.eps` figures (`G1.eps`, `msc_sim1*.eps`, `msc4_*.eps`,
  `mscd*.eps`, lines `327–332`, `406–449`) are not included in the staged archive, and the
  16-vertex graph and random initial states `x(0)` are unspecified in the TeX prose. Accordingly,
  numerical trajectory plots are not reproduced, while all Section 5 `SO(2)` and `SO(3)` rotation
  definiteness results and representative mixed-definiteness threshold, Hopf-boundary, and
  instability phenomena are proved analytically.

## Module Architecture

### Supporting Library Infrastructure (`PaperLib.Analysis.ODE`)

| Module | Lines | Mathematical Content |
| :--- | ---: | :--- |
| `PaperLib/Analysis/ODE/ComplexQuadratic.lean` | 363 | Complex Hurwitz stability (`Polynomial.IsComplexHurwitz`), Vieta root-pair invariant (`ODE.complexQuadratic_invariant_eq`), sharp Bilharz–Frank criterion (`ODE.forall_re_neg_of_complex_quadratic_iff`), real-damped specialization, Hopf boundary root, and sharpness witnesses. |
| `PaperLib/Analysis/ODE/SemisimpleFlow.lean` | 1,083 | Linear ODEs `x' = A *ᵥ x` with idempotent zero-eigenspace projection `P`: algebraic absorption, direct-sum characteristic polynomial splitting (`Matrix.charpoly_eq_X_pow_mul_of_idempotent`), Hurwitz stability of `A - P`, conservation of `P *ᵥ x`, exponential trajectory and `exp (t • A)` convergence, and sharpness examples. |

### Paper Modules (`Papers.arxiv_2204_10723`)

All declarations below are placed strictly inside `namespace Papers.arxiv_2204_10723`.

| Module | Lines | Source Section & Declarations |
| :--- | ---: | :--- |
| `Papers/arxiv_2204_10723/Preliminaries.lean` | 1,118 | **Section 2**: strictly accretive / negative definite matrices, `signDefinite`, `absMatrix`, `sign`/`|·|` transpose and inverse identities, repaired Lemma 1 (`complexQuadratic_hurwitz_iff`), `agentBlkDiag`, Kronecker Laplacian `G.lapMatrix ℝ ⊗ₖ 1`, consensus sets (`mscConsensusSet`, `mscDoubleConsensusSet`), `mscNormMatrixP`, `virtualConsensusPoint`, and `mscProj`. |
| `Papers/arxiv_2204_10723/SingleIntegrator.lean` | 1,326 | **Section 3**: consensus law (4)–(6) (`mscSingleRHS`, `mscSingleStateMatrix`, `mscTheta`), forward/inverse trajectory equivalence, Sylvester identity (7) (`sylvester_charpoly_mscTheta`, `sylvester_det_one_sub_mscTheta`), Lemma 2 (`mscTheta_spectral_multiplicity`), `xᵃ` invariance (`virtualConsensusPoint_singleIntegrator_eq_const`), and Theorem 1 via both `SemisimpleFlow` (`mscSingle_tendsto_of_semisimpleFlow`) and Lyapunov/Barbalat (`mscSingle_tendsto_of_barbalat`). |
| `Papers/arxiv_2204_10723/DoubleIntegrator.lean` | 1,088 | **Section 4 (compiled lines `242–326`)**: consensus law (12)–(15) (`mscDoubleRHS`, `mscDoubleMatrix`), characteristic polynomial composition (16) (`charpoly_mscDoubleMatrix_eq_comp`, `charpoly_mscDoubleMatrix_map_complex`), spectral damping equivalence (`re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix_iff`, sufficiency of (17) in `mscDouble_damping_of_min_re_gt_max_im_sq_div`), `mscDoubleProj`, conserved virtual center (`virtualConsensusPoint_doubleIntegrator_eq_const`), and repaired Theorem 2 (`mscDouble_tendsto`, `mscDouble_tendsto_of_min_re_gt_max_im_sq_div`). |
| `Papers/arxiv_2204_10723/Witnesses.lean` | 1,057 | **Section 5, non-vacuity, & errata**: `rot2D` and `rotZ3D` definiteness (`rot2D_section5_definiteness`, `rotZ3D_pi_div_four_isStrictlyAccretive`), heterogeneous asymmetric mixed PD/ND joint witness (`joint_msc_theorems_witness`), explicit damping threshold and Hopf-boundary witnesses (`mscDouble_explicit_damping_witness`, `mscDouble_hopf_boundary_witness`), Section 3.1 sign-omission instability (`sign_omission_instability_witness`), and Errata 1–3 counterexamples. |
| `Papers/arxiv_2204_10723.lean` | 134 | Umbrella module re-exporting all four paper modules. |

## Formalization Notes

Below we document three statement discrepancies identified in `arXiv:2204.10723v1` (Lemma 1's
omitted trace-positivity condition `0 < a`, Theorem 2's omitted `0 < α` and spectral damping
conditions, and Section 5.1's `SO(3)` negative-definiteness claim), together with compiling Lean
counterexamples on genuine carriers and sharp repaired theorems.

Paper: Minh Hoang Trinh, Dung Van Vu, Quoc Van Tran, and Hyo-Sung Ahn, *Matrix-Scaled Consensus*,
[arXiv:2204.10723](https://arxiv.org/abs/2204.10723) (`arXiv:2204.10723v1`, 2022-04-22).

Each entry below cites the exact compiled location in `generic-color.tex`
(`arXiv:2204.10723v1`), summarizes the mathematical discrepancy, exhibits a compiling Lean
counterexample on genuine carriers satisfying all standing assumptions of the paper, and points to
the repaired statement formalized in `namespace Papers.arxiv_2204_10723`.

---

### Erratum 1: Lemma 1 omits the trace-positivity condition $a > 0$

1. **Source location**: `arXiv:2204.10723v1`, `generic-color.tex`, Section 2.2 ("Useful lemma"),
   Lemma 1, line 115:
   > The complex-coefficient polynomial $p(s) = s^2 + (a + bj)s + c + jd$, where $j^2 = -1$, is
   > Hurwitz if and only if $abd + a^2 c - d^2 > 0$.
2. **Mathematical explanation**:
   - Let $s_1, s_2 \in \mathbb{C}$ be the roots of $p(s) = (s - s_1)(s - s_2)$. By Vieta's formulas,
     $$a = -(\mathrm{Re}(s_1) + \mathrm{Re}(s_2)), \qquad abd + a^2 c - d^2 = (-\mathrm{Re}(s_1))(-\mathrm{Re}(s_2))\bigl((\mathrm{Re}(s_1) + \mathrm{Re}(s_2))^2 + (\mathrm{Im}(s_1) - \mathrm{Im}(s_2))^2\bigr).$$
   - When both roots lie in the open right half-plane (or in general whenever $\mathrm{Re}(s_1) > 0$
     and $\mathrm{Re}(s_2) > 0$), the product $(-\mathrm{Re}(s_1))(-\mathrm{Re}(s_2))$ is positive so
     $abd + a^2 c - d^2 > 0$ can hold with $a < 0$.
   - Concretely, taking $(a, b, c, d) = (-1, 0, 1, 0)$ yields $p(s) = s^2 - s + 1$, for which
     $abd + a^2 c - d^2 = 1 > 0$, yet the roots are $s = \frac{1 \pm i\sqrt{3}}{2}$ with
     $\mathrm{Re}(s) = \frac{1}{2} > 0$.
   - The full Bilharz–Frank criterion (invoked later in the paper only when $a = \alpha > 0$)
     requires both $a > 0$ and $abd + a^2 c - d^2 > 0$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2204_10723/Witnesses.lean` and
   `PaperLib/Analysis/ODE/ComplexQuadratic.lean`):
   - `Papers.arxiv_2204_10723.erratum1_lemma1_counterexample` (derived from
     `ODE.exists_complex_quadratic_witnesses`) proves that at `(a, b, c, d) = (-1, 0, 1, 0)`,
     `0 < (-1) * 0 * 0 + (-1) ^ 2 * 1 - 0 ^ 2`, while `Polynomial.complexQuadratic (-1) 0 1 0` has
     root `(1 / 2) + (Real.sqrt 3 / 2) * I` with strictly positive real part, hence
     `¬ (Polynomial.complexQuadratic (-1) 0 1 0).IsComplexHurwitz`.
4. **Sharp repaired theorem** (`Papers/arxiv_2204_10723/Preliminaries.lean` and
   `PaperLib/Analysis/ODE/ComplexQuadratic.lean`):
   - `Papers.arxiv_2204_10723.complexQuadratic_hurwitz_iff` and
     `ODE.forall_re_neg_of_complex_quadratic_iff` prove for all `a b c d : ℝ`:
     `(Polynomial.complexQuadratic a b c d).IsComplexHurwitz ↔ 0 < a ∧ 0 < a * b * d + a ^ 2 * c - d ^ 2`.

---

### Erratum 2: Theorem 2 omits $\alpha > 0$ and the spectral damping condition (17)

1. **Source location**: `arXiv:2204.10723v1`, `generic-color.tex`, Section 4.2, Theorem 2, line 275
   (referring to control law (13), line 261):
   > Suppose that $\mathcal{G}$ is undirected and connected. Under the consensus law (13),
   > $\mathbf{x}(t)$ asymptotically converges to a point in $\mathcal{A}'$.
2. **Mathematical explanation**:
   - The surrounding text at line 263 specifies $\alpha > 0$, and the proof at lines 300–303 relies
     on Lemma 1 to impose the eigenvalue-by-eigenvalue
     damping inequality $\mathrm{Re}(\mu_k) > \mathrm{Im}(\mu_k)^2 / \alpha^2$ (via sufficient
     condition (17)) on all nonzero eigenvalues $\mu_k$ of
     $\mathbf{\Theta} = |\mathbf{S}| \bar{\mathbf{L}}$. Neither $\alpha > 0$ nor the damping
     condition is stated as a hypothesis of Theorem 2.
   - Since Section 2.4 (footnote at line 127) explicitly permits **asymmetric** scaling matrices
     $\mathbf{S}_i$, the matrix $\mathbf{\Theta}$ is generally non-symmetric and can possess complex
     conjugate eigenvalues with $\mathrm{Im}(\mu_k) \ne 0$. When $0 < \alpha$ is too small
     relative to $\mathrm{Im}(\mu_k)^2 / \mathrm{Re}(\mu_k)$, the quadratic factor
     $s^2 + \alpha s + \mu_k$ has a root with $\mathrm{Re}(s) > 0$, causing exponential divergence.
   - Concretely, take $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`), $d = 2$, $\alpha = 1 > 0$, and the
     asymmetric positive definite scaling matrices $S_0 = S_1 = \begin{bmatrix} 1 & -3 \\ 3 & 1 \end{bmatrix}$
     (`Papers.arxiv_2204_10723.skewAccMatrix`, for which $x^\top S_i x = x_1^2 + x_2^2 > 0$ for all $x \ne 0$).
     Then $\mathbf{\Theta}$ has nonzero eigenvalues $2 \pm 6i$ (violating $6^2 < 1^2 \cdot 2$), and
     $s^2 + s + (2 + 6i) = 0$ has unstable root $s = 1 + 2i$. Thus
     $w(t) = (e^t \cos(2t), -e^t \sin(2t))$, $x^1(t) = (w(t), -w(t))$, $x^2(t) = (w'(t), -w'(t))$
     solves (12)–(14) for all $t \in \mathbb{R}$ while $\|x^1(\pi k)\| = e^{\pi k} \sqrt{2} \to \infty$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2204_10723/Witnesses.lean`):
   - `Papers.arxiv_2204_10723.erratum2_theorem2_counterexample` constructs `(G, S, α, x1, x2)` on
     `Fin 2` and `Fin 2 → Fin 2 → ℝ`, proves `G.Connected`, `∀ i, (S i).IsStrictlyAccretive`,
     `0 < α`, and everywhere differentiability `(∀ t i, HasDerivAt ...)`, and proves that
     `(x1 t, x2 t)` fails to converge to any point in `mscDoubleConsensusSet S`.
4. **Sharp repaired theorems** (`Papers/arxiv_2204_10723/DoubleIntegrator.lean`):
   - `Papers.arxiv_2204_10723.re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix_iff_of_nontrivial`: for
     `Nontrivial V` and `0 < d`, establishes that all nonzero eigenvalues of `N₁` have strictly
     negative real part if and only if `0 < α` and `μ.im ^ 2 < α ^ 2 * μ.re` for all nonzero
     eigenvalues `μ` of `Θ`.
   - `Papers.arxiv_2204_10723.mscDouble_tendsto`: sharp repaired Theorem 2 under `0 < α` and
     `∀ μ, aeval μ (mscTheta G S).charpoly = 0 → μ ≠ 0 → μ.im ^ 2 < α ^ 2 * μ.re`.
   - `Papers.arxiv_2204_10723.mscDouble_tendsto_of_min_re_gt_max_im_sq_div`: repaired Theorem 2
     directly under the paper's sufficient condition (17) (with `Nontrivial V` and `0 < d` so
     the nonzero eigenvalue set is nonempty).
   - `Papers.arxiv_2204_10723.exists_damping_mscDouble`: guarantees the existence of a threshold
     `α₀ > 0` above which the spectral damping bound holds automatically.

---

### Erratum 3: Section 5.1 claims negative definite scaling matrices are chosen in $SO(3)$

1. **Source location**: `arXiv:2204.10723v1`, `generic-color.tex`, Section 5.1 ("Simulation 1: MSC of
   single integrators"), line 405:
   > Next, the scaling matrices are rotation matrices in $SO(3)$ so that $\mathbf{S}_1 = \ldots = \mathbf{S}_4$,
   > $\mathbf{S}_5 = \ldots = \mathbf{S}_8$, $\mathbf{S}_9 = \ldots = \mathbf{S}_{12}$, and
   > $\mathbf{S}_{13} = \ldots = \mathbf{S}_{16}$. The matrices $\mathbf{S}_1$, $\mathbf{S}_5$ are
   > chosen to be positive definite and $\mathbf{S}_9$, $\mathbf{S}_{13}$ are chosen to be
   > negative definite.
2. **Mathematical explanation**:
   - In odd dimension $d = 3$, every $R \in SO(3)$ satisfies $R^\top R = I_3$ and $\det R = +1$, so
     $$R^\top (R - I_3) = I_3 - R^\top = -(R - I_3)^\top.$$
     Taking determinants yields $\det(R - I_3) = (-1)^3 \det(R - I_3) = -\det(R - I_3)$, hence
     $\det(R - I_3) = 0$.
   - Thus every $R \in SO(3)$ admits a nonzero fixed rotation axis $v \in \mathbb{R}^3 \setminus \{0\}$
     with $R v = v$ (Euler's theorem), along which $v^\top R v = \|v\|^2 > 0$. Consequently, **no**
     matrix in $SO(3)$ can be negative definite (whereas positive definite rotations in $SO(3)$
     exist—for instance rotations about an axis by $|\theta| < \pi/2$—and negative definite matrices
     in $O(3) \setminus SO(3)$ exist, such as $-I_3$ or $-R$ for positive definite $R \in SO(3)$,
     which have $\det = -1$).
3. **Compiling Lean impossibility proof & contrast** (`Papers/arxiv_2204_10723/Witnesses.lean`):
   - `Papers.arxiv_2204_10723.erratum3_so3_not_negDef`: proves universally
     `∀ {R : Matrix (Fin 3) (Fin 3) ℝ}, R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ → ¬ (-R).IsStrictlyAccretive`.
   - `Papers.arxiv_2204_10723.rotZ3D_pi_div_four_isStrictlyAccretive` and
     `Papers.arxiv_2204_10723.neg_one_mem_orthogonalGroup_fin3` provide non-identity positive
     definite examples in `SO(3)` and negative definite examples in `O(3) \ SO(3)`.

---

### Additional Conventions & Scope

- **Spatial dimension $d$**: Sections 2.4, 3.1, and 4.1 state $d \ge 2$ ($\mathbf{x}_i \in \mathbb{R}^d$, $d \ge 2$).
  Single-integrator theorems (`SingleIntegrator.lean`) and basic consensus set identities
  (`Preliminaries.lean`) hold for arbitrary `d : ℕ`; results in `DoubleIntegrator.lean` that
  extract a nonzero eigenvalue of `mscTheta` (`re_neg_of_ne_zero_of_isRoot_mscDoubleMatrix_iff_of_nontrivial`,
  `mscDouble_damping_of_min_re_gt_max_im_sq_div`, `mscDouble_tendsto_of_min_re_gt_max_im_sq_div`)
  explicitly assume `[Nontrivial V]` ($n \ge 2$) and `0 < d` so the nonzero spectrum is nonempty
  (avoiding empty-set defaults on `sInf` / `sSup`).
- **Uncompiled comments and missing figure assets**: Lines `333–395` in `generic-color.tex` are
  commented out with `%` in the source file and excluded from formalization; external `.eps`
  figure files (`G1.eps`, `msc_sim1*.eps`, `msc4_*.eps`, `mscd*.eps`) are absent from the staged
  archive.
