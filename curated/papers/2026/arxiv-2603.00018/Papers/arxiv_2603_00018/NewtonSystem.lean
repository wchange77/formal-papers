module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Sebek, "Computing Left Eigenvalues
   of Quaternion Matrices", arXiv:2603.00018, https://arxiv.org/abs/2603.00018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.RealEmbedding
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Gauged Newton System and Real Block Linearization for Quaternionic Left Eigenpairs

This module formalizes the gauge constraint, explicit regauging cross-section, quaternionic
Fréchet derivative (Jacobian), square $(4n + 4) \times (4n + 4)$ real block Newton system, and
affine matrix-pencil extension for computing left eigenpairs $A x = \lambda x$ of quaternionic
matrices $A \in M_n(\mathbb{H})$ under standard Lean axioms.

Because the left eigenpair defect $d(\lambda, x) = A x - \lambda x$ is invariant under the
four-real-parameter right-scaling action $x \mapsto x q$ ($q \in \mathbb{H}^\times$), fixing a
pivot index $j$ and imposing the smooth four-component real gauge constraint
$g_j(x) = (\|x\|_2^2 - 1, \mathrm{Im}(x_j)) = 0$ together with the positive real pivot branch
$\mathrm{Re}(x_j) > 0$ selects a canonical representative $x^{\mathrm{g}}$ on each right
$\mathbb{H}^\times$-orbit in $\{x \in \mathbb{H}^n \mid x_j \neq 0\}$. Passing to real
coordinates via `Matrix.quatToReal` and `Quaternion.vecToReal` converts each Newton correction
step into a square real block linear system.

## Main declarations

* `Papers.arxiv_2603_00018.quatImVec`, `Papers.arxiv_2603_00018.gaugeMap`:
  imaginary three-vector $\mathrm{Im}(q) \in \mathbb{R}^3$ and smooth gauge map
  $g_j(x) = (\|x\|_2^2 - 1, \mathrm{Im}(x_j)) \in \mathbb{R}^4$, with zero-locus characterization
  `gaugeMap_eq_zero_iff`.
* `Papers.arxiv_2603_00018.regaugePhase`, `Papers.arxiv_2603_00018.regaugeTilde`,
  `Papers.arxiv_2603_00018.regaugeScale`, `Papers.arxiv_2603_00018.regauge`:
  explicit two-factor regauging map $x \mapsto x^{\mathrm{g}}$, proved to normalize $g_j$,
  enforce $(x^{\mathrm{g}})_j > 0$, preserve left eigenpairs (`mulVec_regauge_of_leftEigen`),
  fix already-gauged vectors (`regauge_eq_self`), quotient out right $\mathbb{H}^\times$-scaling
  (`regauge_op_smul`), and depend smoothly on $x$ where $x_j \neq 0$ (`contDiffAt_regauge`).
* `Papers.arxiv_2603_00018.exRegaugeVec`,
  `Papers.arxiv_2603_00018.exRegauge_tilde_snd_ne_paper_claim`,
  `Papers.arxiv_2603_00018.exRegauge_ne_paper_claim`,
  `Papers.arxiv_2603_00018.exRegauge_result`:
  concrete regauging verification on $\mathbb{H}^2$ together with disproof and sharp correction
  of the $\mathbf{k}$-component sign typo in the source calculation.
* `Papers.arxiv_2603_00018.eigenDefect`, `Papers.arxiv_2603_00018.gaugedDefectMap`,
  `Papers.arxiv_2603_00018.linearizedGauge`, `Papers.arxiv_2603_00018.gaugedJacobian`:
  quaternionic defect map $F_j(\lambda, x) = (A x - \lambda x, g_j(x))$, its $C^\infty$
  smoothness (`contDiff_gaugedDefectMap`), and its exact Fréchet derivatives
  (`hasFDerivAt_gaugeMap`, `hasFDerivAt_gaugedDefectMap`).
* `Papers.arxiv_2603_00018.rightMulReal`, `Papers.arxiv_2603_00018.couplingMatrix`,
  `Papers.arxiv_2603_00018.constraintMatrix`, `Papers.arxiv_2603_00018.newtonRealMatrix`:
  right-multiplication matrix $R(q)$, scalar coupling block $B(x)$, linearized gauge matrix
  $C_j(x)$, and square $(4n + 4) \times (4n + 4)$ real Newton matrix, with full linear-solve and
  invertibility equivalences (`newtonRealMatrix_mulVec_eq_iff`,
  `isUnit_newtonRealMatrix_iff_bijective_gaugedJacobian`).
* `Papers.arxiv_2603_00018.pencilDefect`, `Papers.arxiv_2603_00018.pencilJacobian`:
  generalized left eigenpair defect $(M - \lambda E) z$ and its Fréchet derivative
  (`hasFDerivAt_pencilDefect`).

## Source correspondence

* Section 4.1 (`\label{subsec_newton_gauge}`, `main.tex` lines 605–684):
  - Equations `\eqref{eq0gauge}`–`\eqref{eq_gauge}`: `quatImVec`, `gaugeMap`,
    `gaugeMap_eq_zero_iff`.
  - Lemma 1 & Remark 3:
    `regaugePhase`, `regaugeTilde`, `regaugeScale`, `regauge`, `gaugeMap_regauge`,
    `regauge_pivot_re_pos`, `mulVec_regauge_of_leftEigen`, `regauge_eq_self`,
    `regauge_op_smul`, `contDiffAt_regauge`, `fderiv_regauge_op_smul_self`.
  - Example 2: `exRegaugeVec`, `exRegauge_phase`,
    `exRegauge_tilde`, `exRegauge_result`, `exRegauge_gauge_and_pos`.
* Section 4.2 (`\label{subsec_newton_derivation}`, `main.tex` lines 686–798):
  - Equations `\eqref{eq_Fdef}`–`\eqref{eq_newton_core}` and Lemma 2: `eigenDefect`,
    `gaugedDefectMap`, `contDiff_gaugeMap`,
    `contDiff_gaugedDefectMap`, `linearizedGauge`, `hasFDerivAt_gaugeMap`,
    `linearizedGauge_eq_zero_iff`, `gaugedJacobian`, `hasFDerivAt_gaugedDefectMap`.
  - Examples 3 & 4:
    `ex_newton_fin_one`, `ex_newton_diag_two`.
* Section 4.3 (`\label{subsec_newton_real_form}`, `main.tex` lines 800–906):
  - Equations `\eqref{eq_Bx_def}`–`\eqref{eq_newton_real_system}` and Remark 4: `rightMulReal`,
    `equivTuple_mul_eq_rightMulReal`,
    `couplingMatrix`, `vecToReal_leftSmul`, `constraintMatrix`,
    `constraintMatrix_mulVec_eq_zero_iff`, `newtonRealMatrix`, `newtonRealMatrix_mulVec_eq_iff`,
    `isUnit_newtonRealMatrix_iff_bijective_gaugedJacobian`.
  - Examples 5 & 6:
    `ex_couplingMatrix_simple`, `ex_constraintMatrix_toy`.
* Section 4.7 (`\label{rem_pencil_extension}`, `main.tex` lines 1113–1128):
  - Remark 5: `pencilDefect`, `pencilJacobian`, `hasFDerivAt_pencilDefect`.

## Formalization Notes

* Example 2 (`\label{ex_regauge_concrete}`, `main.tex` lines 667 and 673, `arXiv:2603.00018`):
  for $x = (1 + \mathbf{j}, 2\mathbf{i})^{\mathsf{T}}$ and $q_1 = \frac{\sqrt{2}}{2}(1 -
  \mathbf{j})$, right multiplication gives $\tilde x_2 = (2\mathbf{i}) q_1 = \sqrt{2}(\mathbf{i} -
  \mathbf{k})$ because $\mathbf{i}\mathbf{j} = \mathbf{k}$, rather than $\sqrt{2}(\mathbf{i} +
  \mathbf{k})$ as printed in `main.tex:667`, and correspondingly
  $x^{\mathrm{g}}_2 = (\mathbf{i} - \mathbf{k}) / \sqrt{3}$ rather than
  $(\mathbf{i} + \mathbf{k}) / \sqrt{3}$ in `main.tex:673`. Both the disproof of the printed sign
  (`exRegauge_tilde_snd_ne_paper_claim`, `exRegauge_ne_paper_claim`) and the corrected formulas
  (`exRegauge_tilde`, `exRegauge_result`) are proved below.
-/

public section

open scoped Quaternion Matrix RealInnerProductSpace

namespace Papers.arxiv_2603_00018

/-! ### Gauge constraint and explicit regauging -/

/-- The three imaginary real coordinates $(\mathrm{imI}, \mathrm{imJ}, \mathrm{imK})$ of a real
quaternion $q \in \mathbb{H}$, packaged as a vector in $\mathrm{Fin}\,3 \to \mathbb{R}$. -/
def quatImVec (q : ℍ[ℝ]) : Fin 3 → ℝ := ![q.imI, q.imJ, q.imK]

/-- Unapplied defining equation for `quatImVec`. -/
theorem quatImVec_def : quatImVec = fun q : ℍ[ℝ] ↦ ![q.imI, q.imJ, q.imK] := (rfl)

@[simp, grind =] theorem quatImVec_apply_zero (q : ℍ[ℝ]) : quatImVec q 0 = q.imI := (rfl)
@[simp, grind =] theorem quatImVec_apply_one (q : ℍ[ℝ]) : quatImVec q 1 = q.imJ := (rfl)
@[simp, grind =] theorem quatImVec_apply_two (q : ℍ[ℝ]) : quatImVec q 2 = q.imK := (rfl)

@[simp, grind =] theorem quatImVec_zero : quatImVec 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem quatImVec_add (p q : ℍ[ℝ]) :
    quatImVec (p + q) = quatImVec p + quatImVec q := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem quatImVec_sub (p q : ℍ[ℝ]) :
    quatImVec (p - q) = quatImVec p - quatImVec q := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem quatImVec_neg (q : ℍ[ℝ]) :
    quatImVec (-q) = -quatImVec q := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem quatImVec_smul (r : ℝ) (q : ℍ[ℝ]) :
    quatImVec (r • q) = r • quatImVec q := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem quatImVec_coe (r : ℝ) :
    quatImVec (r : ℍ[ℝ]) = 0 := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem quatImVec_coe_mul (r : ℝ) (q : ℍ[ℝ]) :
    quatImVec ((r : ℍ[ℝ]) * q) = r • quatImVec q := by ext i; fin_cases i <;> simp

/-- The imaginary coordinate vector of $q \in \mathbb{H}$ vanishes if and only if $q$ equals its
real part coerced into $\mathbb{H}$. -/
@[simp, grind =]
theorem quatImVec_eq_zero_iff {q : ℍ[ℝ]} : quatImVec q = 0 ↔ q = (q.re : ℍ[ℝ]) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, quatImVec_coe]⟩
  ext
  · simp
  · simpa using congr_fun h 0
  · simpa using congr_fun h 1
  · simpa using congr_fun h 2

/-- Vanishing of `quatImVec q` is equivalent to vanishing of the imaginary quaternion part
`q.im`. -/
theorem quatImVec_eq_zero_iff_im_eq_zero {q : ℍ[ℝ]} : quatImVec q = 0 ↔ q.im = 0 := by
  rw [quatImVec_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext
    · simp
    · simpa using congr_arg QuaternionAlgebra.imI h
    · simpa using congr_arg QuaternionAlgebra.imJ h
    · simpa using congr_arg QuaternionAlgebra.imK h
  · ext
    · simp
    · simpa using congr_arg QuaternionAlgebra.imI h
    · simpa using congr_arg QuaternionAlgebra.imJ h
    · simpa using congr_arg QuaternionAlgebra.imK h

private theorem fin_cons_eq_zero_iff {a : ℝ} {u : Fin 3 → ℝ} :
    (Fin.cons a u : Fin 4 → ℝ) = 0 ↔ a = 0 ∧ u = 0 := by
  refine ⟨fun h ↦ ⟨by simpa using congr_fun h 0,
    funext fun i ↦ by simpa using congr_fun h i.succ⟩, fun ⟨ha, hu⟩ ↦ ?_⟩
  ext k
  exact Fin.cases (by simp [ha]) (fun i ↦ by simp [hu]) k

/-- The four-component smooth real gauge map
$g_j(x) = (\sum_k \mathrm{normSq}(x_k) - 1, \mathrm{Im}(x_j)) \in \mathrm{Fin}\,4 \to \mathbb{R}$
associated with a pivot index $j$. -/
def gaugeMap {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) : Fin 4 → ℝ :=
  Fin.cons ((∑ k : n, Quaternion.normSq (x k)) - 1) (quatImVec (x j))

/-- Unapplied defining equation for `gaugeMap`. -/
theorem gaugeMap_def {n : Type*} [Fintype n] (j : n) :
    gaugeMap j = fun x : n → ℍ[ℝ] ↦
      Fin.cons ((∑ k : n, Quaternion.normSq (x k)) - 1) (quatImVec (x j)) := (rfl)

@[simp, grind =]
theorem gaugeMap_apply_zero {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) :
    gaugeMap j x 0 = (∑ k : n, Quaternion.normSq (x k)) - 1 := (rfl)

@[simp, grind =]
theorem gaugeMap_apply_one {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) :
    gaugeMap j x 1 = (x j).imI := (rfl)

@[simp, grind =]
theorem gaugeMap_apply_two {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) :
    gaugeMap j x 2 = (x j).imJ := (rfl)

@[simp, grind =]
theorem gaugeMap_apply_three {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) :
    gaugeMap j x 3 = (x j).imK := (rfl)

theorem gaugeMap_apply_succ {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) (i : Fin 3) :
    gaugeMap j x i.succ = quatImVec (x j) i := (rfl)

/-- Sum of quaternion norm-squares equals the squared Euclidean $\ell_2$ norm on `PiLp 2`. -/
theorem sum_normSq_eq_norm_toLp_sq {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) :
    ∑ k : n, Quaternion.normSq (x k) = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Quaternion.normSq_eq_norm_mul_self, sq]

/-- First gauge component expressed in terms of the Euclidean $\ell_2$ norm. -/
theorem gaugeMap_apply_zero_eq_norm_sq {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) :
    gaugeMap j x 0 = ‖WithLp.toLp 2 x‖ ^ 2 - 1 := by
  rw [gaugeMap_apply_zero, sum_normSq_eq_norm_toLp_sq]

/-- Zero-locus characterization of `gaugeMap`: $g_j(x) = 0$ holds if and only if $\|x\|_2 = 1$
and the pivot entry $x_j$ is real. -/
theorem gaugeMap_eq_zero_iff {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) :
    gaugeMap j x = 0 ↔ ‖WithLp.toLp 2 x‖ = 1 ∧ x j = ((x j).re : ℍ[ℝ]) := by
  rw [gaugeMap_def, fin_cons_eq_zero_iff, sum_normSq_eq_norm_toLp_sq, sub_eq_zero,
    quatImVec_eq_zero_iff]
  refine ⟨fun ⟨hsq, hre⟩ ↦ ⟨?_, hre⟩, fun ⟨hn, hre⟩ ↦ ⟨by rw [hn, one_pow], hre⟩⟩
  nlinarith [norm_nonneg (WithLp.toLp 2 x)]

/-- Unit quaternionic phase factor $q_1 = x_j^{-1} \|x_j\|$ aligning the $j$-th entry to the
positive real ray. -/
noncomputable def regaugePhase {n : Type*} (j : n) (x : n → ℍ[ℝ]) : ℍ[ℝ] :=
  (x j)⁻¹ * (‖x j‖ : ℍ[ℝ])

/-- Defining equation for `regaugePhase`. -/
theorem regaugePhase_def {n : Type*} (j : n) (x : n → ℍ[ℝ]) :
    regaugePhase j x = (x j)⁻¹ * (‖x j‖ : ℍ[ℝ]) := (rfl)

/-- Phase-aligned intermediate vector $\tilde x = x q_1$ under right quaternionic scaling. -/
noncomputable def regaugeTilde {n : Type*} (j : n) (x : n → ℍ[ℝ]) : n → ℍ[ℝ] :=
  MulOpposite.op (regaugePhase j x) • x

/-- Defining equation for `regaugeTilde`. -/
theorem regaugeTilde_def {n : Type*} (j : n) (x : n → ℍ[ℝ]) :
    regaugeTilde j x = MulOpposite.op (regaugePhase j x) • x := (rfl)

@[simp, grind =]
theorem regaugeTilde_apply {n : Type*} (j : n) (x : n → ℍ[ℝ]) (k : n) :
    regaugeTilde j x k = x k * regaugePhase j x := (rfl)

/-- Positive real Euclidean scaling factor $q_2 = \|\tilde x\|_2^{-1}$. -/
noncomputable def regaugeScale {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) : ℝ :=
  ‖WithLp.toLp 2 (regaugeTilde j x)‖⁻¹

/-- Defining equation for `regaugeScale`. -/
theorem regaugeScale_def {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) :
    regaugeScale j x = ‖WithLp.toLp 2 (regaugeTilde j x)‖⁻¹ := (rfl)

/-- Canonical regauged representative $x^{\mathrm{g}} = q_2 \tilde x = \tilde x q_2$. -/
noncomputable def regauge {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) : n → ℍ[ℝ] :=
  regaugeScale j x • regaugeTilde j x

/-- Defining equation for `regauge`. -/
theorem regauge_def {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) :
    regauge j x = regaugeScale j x • regaugeTilde j x := (rfl)

@[simp, grind =]
theorem regauge_apply {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) (k : n) :
    regauge j x k = regaugeScale j x • (x k * regaugePhase j x) := (rfl)

private theorem quat_mul_star_self (q : ℍ[ℝ]) :
    q * star q = ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) := by
  ext <;> simp [Quaternion.normSq_def', sq] <;> ring

private theorem quat_smul_coe (r s : ℝ) : r • (s : ℍ[ℝ]) = ((r * s : ℝ) : ℍ[ℝ]) := by
  ext <;> simp

/-- Algebraic expression of `regaugePhase` avoiding quaternion division:
$x_j^{-1} \|x_j\| = \|x_j\|^{-1} \overline{x_j}$ for every $x$. -/
theorem regaugePhase_eq_inv_norm_smul_star {n : Type*} (j : n) (x : n → ℍ[ℝ]) :
    regaugePhase j x = ‖x j‖⁻¹ • star (x j) := by
  rw [regaugePhase_def]
  by_cases h : x j = 0
  · simp [h]
  · have hn : ‖x j‖ ≠ 0 := norm_ne_zero_iff.mpr h
    apply mul_left_cancel₀ h
    rw [mul_inv_cancel_left₀ h, mul_smul_comm, quat_mul_star_self,
      Quaternion.normSq_eq_norm_mul_self, quat_smul_coe, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Right-scaling representation of `regauge` by a single quaternion factor
$q_1 q_2 \in \mathbb{H}$. -/
theorem regauge_eq_op_smul {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) :
    regauge j x = MulOpposite.op (regaugePhase j x * (regaugeScale j x : ℍ[ℝ])) • x := by
  funext k
  rw [regauge_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ext <;> simp <;> ring

theorem regaugePhase_ne_zero {n : Type*} {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0) :
    regaugePhase j x ≠ 0 := by
  rw [regaugePhase_def]
  refine mul_ne_zero (inv_ne_zero hx) fun h0 ↦ norm_ne_zero_iff.mpr hx ?_
  simpa using congr_arg (fun q : ℍ[ℝ] ↦ q.re) h0

@[simp, grind =]
theorem norm_regaugePhase {n : Type*} {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0) :
    ‖regaugePhase j x‖ = 1 := by
  have hn : 0 < ‖x j‖ := norm_pos_iff.mpr hx
  rw [regaugePhase_def, norm_mul, norm_inv, Quaternion.norm_coe, Real.norm_of_nonneg hn.le,
    inv_mul_cancel₀ hn.ne']

@[simp, grind =]
theorem mul_regaugePhase_self {n : Type*} (j : n) (x : n → ℍ[ℝ]) :
    x j * regaugePhase j x = (‖x j‖ : ℍ[ℝ]) := by
  rw [regaugePhase_def]
  by_cases hx : x j = 0
  · simp [hx]
  · exact mul_inv_cancel_left₀ hx _

@[grind =]
theorem regaugeTilde_pivot {n : Type*} (j : n) (x : n → ℍ[ℝ]) :
    regaugeTilde j x j = (‖x j‖ : ℍ[ℝ]) :=
  mul_regaugePhase_self j x

theorem norm_op_smul_toLp {n : Type*} [Fintype n] (q : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    ‖WithLp.toLp 2 (MulOpposite.op q • x)‖ = ‖q‖ * ‖WithLp.toLp 2 x‖ := by
  have hsq : ‖WithLp.toLp 2 (MulOpposite.op q • x)‖ ^ 2 = (‖q‖ * ‖WithLp.toLp 2 x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Pi.smul_apply, norm_mul, mul_pow, mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

theorem norm_regaugeTilde {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0) :
    ‖WithLp.toLp 2 (regaugeTilde j x)‖ = ‖WithLp.toLp 2 x‖ := by
  rw [regaugeTilde_def, norm_op_smul_toLp, norm_regaugePhase hx, one_mul]

private theorem norm_toLp_pos_of_entry_ne_zero {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]}
    (hx : x j ≠ 0) : 0 < ‖WithLp.toLp 2 x‖ := by
  rw [norm_pos_iff]
  exact fun h0 ↦ hx (congr_fun (congr_arg WithLp.ofLp h0) j)

theorem regaugeScale_eq_inv_norm {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0) :
    regaugeScale j x = ‖WithLp.toLp 2 x‖⁻¹ := by
  rw [regaugeScale_def, norm_regaugeTilde hx]

theorem regaugeScale_pos {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0) :
    0 < regaugeScale j x := by
  rw [regaugeScale_eq_inv_norm hx, inv_pos]
  exact norm_toLp_pos_of_entry_ne_zero hx

theorem norm_regauge {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0) :
    ‖WithLp.toLp 2 (regauge j x)‖ = 1 := by
  have hpos : 0 < ‖WithLp.toLp 2 x‖ := norm_toLp_pos_of_entry_ne_zero hx
  have hlin : WithLp.toLp 2 (regauge j x) =
      regaugeScale j x • WithLp.toLp 2 (regaugeTilde j x) := rfl
  rw [hlin, norm_smul, Real.norm_of_nonneg (regaugeScale_pos hx).le, regaugeScale_eq_inv_norm hx,
    norm_regaugeTilde hx, inv_mul_cancel₀ hpos.ne']

/-- Explicit formula for the $j$-th entry of `regauge j x` as the real scalar
$\|x_j\| / \|x\|_2$. -/
theorem regauge_pivot_eq_div {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0) :
    regauge j x j = ((‖x j‖ / ‖WithLp.toLp 2 x‖ : ℝ) : ℍ[ℝ]) := by
  rw [regauge_apply, ← regaugeTilde_apply, regaugeTilde_pivot, regaugeScale_eq_inv_norm hx,
    quat_smul_coe, inv_mul_eq_div]

theorem regauge_pivot_re_pos {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0) :
    0 < (regauge j x j).re := by
  rw [regauge_pivot_eq_div hx, Quaternion.re_coe]
  exact div_pos (norm_pos_iff.mpr hx) (norm_toLp_pos_of_entry_ne_zero hx)

theorem regauge_pivot_eq_coe {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) :
    regauge j x j = ((regauge j x j).re : ℍ[ℝ]) := by
  rw [regauge_apply, ← regaugeTilde_apply, regaugeTilde_pivot, quat_smul_coe, Quaternion.re_coe]

theorem regauge_pivot_ne_zero {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0) :
    regauge j x j ≠ 0 := by
  intro h0
  have hpos := regauge_pivot_re_pos hx
  rw [h0, Quaternion.re_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Regauging enforces the smooth gauge constraint $g_j(x^{\mathrm{g}}) = 0$ whenever
$x_j \neq 0$. -/
@[simp, grind =]
theorem gaugeMap_regauge {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0) :
    gaugeMap j (regauge j x) = 0 :=
  (gaugeMap_eq_zero_iff j _).mpr ⟨norm_regauge hx, regauge_pivot_eq_coe j x⟩

/-- Regauging preserves the left eigenpair equation $A x = \lambda x$. -/
theorem mulVec_regauge_of_leftEigen {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ])
    {x : n → ℍ[ℝ]} (h : A *ᵥ x = lam • x) (j : n) :
    A *ᵥ regauge j x = lam • regauge j x := by
  rw [regauge_eq_op_smul]
  set q : ℍ[ℝ] := regaugePhase j x * (regaugeScale j x : ℍ[ℝ])
  funext i
  calc
    (A *ᵥ (MulOpposite.op q • x)) i = ∑ k, A i k * (x k * q) := rfl
    _ = (∑ k, A i k * x k) * q := by simp [Finset.sum_mul, mul_assoc]
    _ = (A *ᵥ x) i * q := rfl
    _ = (lam * x i) * q := by rw [h]; rfl
    _ = lam * (x i * q) := mul_assoc lam (x i) q

/-- Any vector already satisfying $g_j(x) = 0$ and $\mathrm{Re}(x_j) > 0$ is fixed by
`regauge`. -/
theorem regauge_eq_self {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]} (hg : gaugeMap j x = 0)
    (hpos : 0 < (x j).re) : regauge j x = x := by
  obtain ⟨hn, hreal⟩ := (gaugeMap_eq_zero_iff j x).mp hg
  have hnorm_xj : ‖x j‖ = (x j).re := by
    conv_lhs => rw [hreal]
    rw [Quaternion.norm_coe, Real.norm_of_nonneg hpos.le]
  have hxj : x j ≠ 0 := by rw [← norm_pos_iff, hnorm_xj]; exact hpos
  have hphase : regaugePhase j x = 1 := by
    have hcoe : ((‖x j‖ : ℝ) : ℍ[ℝ]) = x j := by rw [hnorm_xj]; exact hreal.symm
    rw [regaugePhase_def, hcoe, inv_mul_cancel₀ hxj]
  have htilde : regaugeTilde j x = x := funext fun k ↦ by simp [hphase]
  rw [regauge_def, regaugeScale_eq_inv_norm hxj, hn, inv_one, one_smul, htilde]

/-- Idempotence of `regauge` on $\{x \mid x_j \neq 0\}$. -/
theorem regauge_regauge {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0) :
    regauge j (regauge j x) = regauge j x :=
  regauge_eq_self (gaugeMap_regauge hx) (regauge_pivot_re_pos hx)

/-- Right $\mathbb{H}^\times$-invariance of `regauge`: for every $x$ with $x_j \neq 0$ and every
nonzero quaternion $q \in \mathbb{H}^\times$, regauging $x q$ yields the same canonical vector as
regauging $x$. -/
theorem regauge_op_smul {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0)
    {q : ℍ[ℝ]} (hq : q ≠ 0) :
    regauge j (MulOpposite.op q • x) = regauge j x := by
  have hxq : (MulOpposite.op q • x) j ≠ 0 := mul_ne_zero hx hq
  have hnq : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have htilde : regaugeTilde j (MulOpposite.op q • x) = ‖q‖ • regaugeTilde j x := by
    funext k
    simp only [regaugeTilde_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, regaugePhase_def, mul_inv_rev, norm_mul, Quaternion.coe_mul]
    calc
      x k * q * ((q⁻¹ * (x j)⁻¹) * ((‖x j‖ : ℍ[ℝ]) * (‖q‖ : ℍ[ℝ])))
          = x k * (q * q⁻¹) * ((x j)⁻¹ * (‖x j‖ : ℍ[ℝ])) * (‖q‖ : ℍ[ℝ]) := by
            simp only [mul_assoc]
      _ = (x k * ((x j)⁻¹ * (‖x j‖ : ℍ[ℝ]))) * (‖q‖ : ℍ[ℝ]) := by
            rw [mul_inv_cancel₀ hq, mul_one]
      _ = ‖q‖ • (x k * ((x j)⁻¹ * (‖x j‖ : ℍ[ℝ]))) := by
            ext <;> simp <;> ring
  have hsc : (‖q‖ * ‖WithLp.toLp 2 x‖)⁻¹ * ‖q‖ = regaugeScale j x := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hnq.ne', one_mul, regaugeScale_eq_inv_norm hx]
  rw [regauge_def, regaugeScale_eq_inv_norm hxq, norm_op_smul_toLp, htilde, smul_smul, hsc,
    ← regauge_def]

private noncomputable def starQuatCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := star, map_add' := star_add, map_smul' := fun _ _ ↦ by simp }

private noncomputable def toLpQuatCLM (n : Type*) [Fintype n] :
    (n → ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : n ↦ ℍ[ℝ]) :=
  LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (n → ℍ[ℝ])).symm.toLinearMap

/-- Smoothness ($C^\infty$) of `regauge j` on the open domain $\{x \in \mathbb{H}^n \mid x_j \neq
0\}$. -/
theorem contDiffAt_regauge {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (regauge j) x := by
  have hproj : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : n → ℍ[ℝ] ↦ y j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℍ[ℝ]) j).contDiff.contDiffAt
  have hnorm_j : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : n → ℍ[ℝ] ↦ ‖y j‖) x :=
    (contDiffAt_norm ℝ hx).comp x hproj
  have hphase_eq : regaugePhase j = fun y : n → ℍ[ℝ] ↦ ‖y j‖⁻¹ • starQuatCLM (y j) :=
    funext fun y ↦ regaugePhase_eq_inv_norm_smul_star j y
  have hphase : ContDiffAt ℝ (⊤ : ℕ∞) (regaugePhase j) x := by
    rw [hphase_eq]
    exact (hnorm_j.inv (norm_ne_zero_iff.mpr hx)).smul
      (starQuatCLM.contDiff.contDiffAt.comp x hproj)
  have htilde : ContDiffAt ℝ (⊤ : ℕ∞) (regaugeTilde j) x := by
    rw [contDiffAt_pi]
    intro k
    have hk : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : n → ℍ[ℝ] ↦ y k) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℍ[ℝ]) k).contDiff.contDiffAt
    exact isBoundedBilinearMap_mul.contDiff.contDiffAt.comp x (hk.prodMk hphase)
  have htoLp_ne : toLpQuatCLM n (regaugeTilde j x) ≠ 0 := by
    intro h0
    have hnorm := norm_regaugeTilde hx
    have hpos := norm_toLp_pos_of_entry_ne_zero hx
    change WithLp.toLp 2 (regaugeTilde j x) = 0 at h0
    rw [h0, norm_zero] at hnorm
    linarith
  have hnorm_tilde :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun y : n → ℍ[ℝ] ↦ ‖toLpQuatCLM n (regaugeTilde j y)‖) x :=
    (contDiffAt_norm ℝ htoLp_ne).comp x
      ((toLpQuatCLM n).contDiff.contDiffAt.comp x htilde)
  have hscale : ContDiffAt ℝ (⊤ : ℕ∞) (regaugeScale j) x :=
    hnorm_tilde.inv (norm_ne_zero_iff.mpr htoLp_ne)
  exact hscale.smul htilde

/-- Infinitesimal right-scaling invariance of `regauge`: the Fréchet derivative of `regauge j` at
any $x$ with $x_j \neq 0$ annihilates every tangent vector $x q$ along the right
$\mathbb{H}^\times$-orbit. -/
theorem fderiv_regauge_op_smul_self {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]} (hx : x j ≠ 0)
    (q : ℍ[ℝ]) :
    fderiv ℝ (regauge j) x (MulOpposite.op q • x) = 0 := by
  let γ : ℝ → n → ℍ[ℝ] := fun t ↦ x + t • (MulOpposite.op q • x)
  have hγ_eq : ∀ t : ℝ, γ t = MulOpposite.op (1 + t • q) • x := fun t ↦ by
    funext k
    simp [γ, mul_add, Algebra.mul_smul_comm]
  have hγ_deriv :=
    (hasFDerivAt_const (𝕜 := ℝ) x (0 : ℝ)).add
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (MulOpposite.op q • x))
  have hreg :
      HasFDerivAt (regauge j) (fderiv ℝ (regauge j) x)
        (x + (0 : ℝ) • (MulOpposite.op q • x)) := by
    have h0 : x + (0 : ℝ) • (MulOpposite.op q • x) = x := by simp
    rw [h0]
    exact ((contDiffAt_regauge hx).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hreg.comp (0 : ℝ) hγ_deriv
  have hev : ((regauge j) ∘ ((fun _ : ℝ ↦ x) + fun t : ℝ ↦ id t • (MulOpposite.op q • x)))
      =ᶠ[nhds (0 : ℝ)] fun _ ↦ regauge j x := by
    have hopen : IsOpen {t : ℝ | (1 : ℍ[ℝ]) + t • q ≠ 0} :=
      isOpen_compl_singleton.preimage
        (continuous_const.add (continuous_id.smul continuous_const))
    have hmem : (0 : ℝ) ∈ {t : ℝ | (1 : ℍ[ℝ]) + t • q ≠ 0} := by simp
    filter_upwards [hopen.mem_nhds hmem] with t ht
    change regauge j (γ t) = regauge j x
    rw [hγ_eq t, regauge_op_smul hx ht]
  have hzero := (hasFDerivAt_const (𝕜 := ℝ) (regauge j x) (0 : ℝ)).congr_of_eventuallyEq hev
  have heq := congr_arg (fun L : ℝ →L[ℝ] (n → ℍ[ℝ]) ↦ L 1) (hcomp.unique hzero)
  simpa using heq

/-! ### Concrete regauging example and sign-typo verification -/

/-- The concrete two-component quaternionic vector
$x = (1 + \mathbf{j}, 2\mathbf{i})^{\mathsf{T}}$ used to test explicit regauging at pivot $0$. -/
def exRegaugeVec : Fin 2 → ℍ[ℝ] := ![⟨1, 0, 1, 0⟩, ⟨0, 2, 0, 0⟩]

/-- Defining equation for `exRegaugeVec`. -/
theorem exRegaugeVec_def : exRegaugeVec = ![⟨1, 0, 1, 0⟩, ⟨0, 2, 0, 0⟩] := (rfl)

@[simp, grind =] theorem exRegaugeVec_zero : exRegaugeVec 0 = ⟨1, 0, 1, 0⟩ := (rfl)
@[simp, grind =] theorem exRegaugeVec_one : exRegaugeVec 1 = ⟨0, 2, 0, 0⟩ := (rfl)

private theorem norm_exRegaugeVec_zero : ‖exRegaugeVec 0‖ = Real.sqrt 2 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self]
  norm_num [Quaternion.normSq_def']

/-- Exact unit phase factor $q_1 = \frac{\sqrt{2}}{2}(1 - \mathbf{j})$ for `exRegaugeVec`. -/
theorem exRegauge_phase :
    regaugePhase 0 exRegaugeVec = (Real.sqrt 2 / 2 : ℝ) • (⟨1, 0, -1, 0⟩ : ℍ[ℝ]) := by
  rw [regaugePhase_eq_inv_norm_smul_star, norm_exRegaugeVec_zero]
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 :=
    inv_eq_of_mul_eq_one_right <| by
      rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num), div_self (by norm_num)]
  rw [hinv]
  ext <;> simp

/-- Exact phase-aligned vector $\tilde x = (\sqrt{2}, \sqrt{2}(\mathbf{i} - \mathbf{k}))$ for
`exRegaugeVec`. -/
theorem exRegauge_tilde :
    regaugeTilde 0 exRegaugeVec =
      ![(Real.sqrt 2 : ℍ[ℝ]), Real.sqrt 2 • (⟨0, 1, 0, -1⟩ : ℍ[ℝ])] := by
  funext i
  fin_cases i
  · rw [Fin.zero_eta, regaugeTilde_pivot, norm_exRegaugeVec_zero, Matrix.cons_val_zero]
  · rw [Fin.mk_one, regaugeTilde_apply, exRegauge_phase, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ext <;> simp <;> ring

/-- Disproof of the printed $+\mathbf{k}$ sign in the second component of $\tilde x$:
$\tilde x_2 \neq \sqrt{2}(\mathbf{i} + \mathbf{k})$. -/
theorem exRegauge_tilde_snd_ne_paper_claim :
    regaugeTilde 0 exRegaugeVec 1 ≠ Real.sqrt 2 • (⟨0, 1, 0, 1⟩ : ℍ[ℝ]) := by
  rw [exRegauge_tilde]
  intro h
  have hk := congr_arg (fun q : ℍ[ℝ] ↦ q.imK) h
  simp at hk
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

/-- Exact Euclidean scaling factor $q_2 = 1 / \sqrt{6}$ for `exRegaugeVec`. -/
theorem exRegauge_scale : regaugeScale 0 exRegaugeVec = 1 / Real.sqrt 6 := by
  have hx0 : exRegaugeVec 0 ≠ 0 := fun h ↦ by
    have := congr_arg (fun q : ℍ[ℝ] ↦ q.re) h; norm_num at this
  rw [regaugeScale_eq_inv_norm hx0, one_div]
  congr 1
  have hsq : ‖WithLp.toLp 2 exRegaugeVec‖ ^ 2 = 6 := by
    rw [← sum_normSq_eq_norm_toLp_sq, Fin.sum_univ_two]
    norm_num [Quaternion.normSq_def']
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Exact regauged vector
$x^{\mathrm{g}} = (1 / \sqrt{3}, (\mathbf{i} - \mathbf{k}) / \sqrt{3})^{\mathsf{T}}$ for
`exRegaugeVec`. -/
theorem exRegauge_result :
    regauge 0 exRegaugeVec =
      ![(1 / Real.sqrt 3 : ℍ[ℝ]), (1 / Real.sqrt 3 : ℝ) • (⟨0, 1, 0, -1⟩ : ℍ[ℝ])] := by
  have h26 : (1 / Real.sqrt 6 : ℝ) * Real.sqrt 2 = 1 / Real.sqrt 3 := by
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [h6]; field_simp [hs2]
  rw [regauge_def, exRegauge_scale, exRegauge_tilde]
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, quat_smul_coe, h26]
    ext <;> simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_smul,
      h26]

/-- Disproof of the printed $+\mathbf{k}$ sign in $x^{\mathrm{g}}$:
$x^{\mathrm{g}} \neq (1 / \sqrt{3}, (\mathbf{i} + \mathbf{k}) / \sqrt{3})^{\mathsf{T}}$. -/
theorem exRegauge_ne_paper_claim :
    regauge 0 exRegaugeVec ≠
      ![(1 / Real.sqrt 3 : ℍ[ℝ]), (1 / Real.sqrt 3 : ℝ) • (⟨0, 1, 0, 1⟩ : ℍ[ℝ])] := by
  rw [exRegauge_result]
  intro h
  have hk := congr_arg (fun v : Fin 2 → ℍ[ℝ] ↦ (v 1).imK) h
  simp at hk
  linarith [inv_pos.mpr (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num))]

/-- Verification that `regauge 0 exRegaugeVec` satisfies $g_0(x^{\mathrm{g}}) = 0$ and has
strictly positive real pivot. -/
theorem exRegauge_gauge_and_pos :
    gaugeMap 0 (regauge 0 exRegaugeVec) = 0 ∧ 0 < (regauge 0 exRegaugeVec 0).re := by
  have hx0 : exRegaugeVec 0 ≠ 0 := fun h ↦ by
    have := congr_arg (fun q : ℍ[ℝ] ↦ q.re) h; norm_num at this
  exact ⟨gaugeMap_regauge hx0, regauge_pivot_re_pos hx0⟩

/-! ### Quaternionic defect map, smoothness, and Fréchet Jacobian -/

/-- Left eigenpair defect $d(\lambda, x) = A x - \lambda x \in \mathbb{H}^n$. -/
def eigenDefect {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    n → ℍ[ℝ] := A *ᵥ x - lam • x

/-- Defining equation for `eigenDefect`. -/
theorem eigenDefect_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ])
    (x : n → ℍ[ℝ]) : eigenDefect A lam x = A *ᵥ x - lam • x := (rfl)

@[simp, grind =]
theorem eigenDefect_apply {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ])
    (x : n → ℍ[ℝ]) (i : n) : eigenDefect A lam x i = (A *ᵥ x) i - lam * x i := (rfl)

@[simp, grind =]
theorem eigenDefect_eq_zero_iff {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ])
    (x : n → ℍ[ℝ]) : eigenDefect A lam x = 0 ↔ A *ᵥ x = lam • x := sub_eq_zero

/-- Shifted-matrix representation of `eigenDefect`:
$A x - \lambda x = (A - \lambda I) x$. -/
theorem eigenDefect_eq_sub_diagonal_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    eigenDefect A lam x = (A - Matrix.diagonal (fun _ ↦ lam)) *ᵥ x := by
  rw [eigenDefect_def, Matrix.sub_mulVec]
  congr 1
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal]

/-- Augmented gauged defect map
$F_j(\lambda, x) = (A x - \lambda x, g_j(x)) \in \mathbb{H}^n \times \mathbb{R}^4$. -/
def gaugedDefectMap {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) : (n → ℍ[ℝ]) × (Fin 4 → ℝ) :=
  (eigenDefect A p.1 p.2, gaugeMap j p.2)

/-- Unapplied defining equation for `gaugedDefectMap`. -/
theorem gaugedDefectMap_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n) :
    gaugedDefectMap A j =
      fun p : ℍ[ℝ] × (n → ℍ[ℝ]) ↦ (eigenDefect A p.1 p.2, gaugeMap j p.2) := (rfl)

@[simp, grind =]
theorem gaugedDefectMap_fst {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) : (gaugedDefectMap A j p).1 = eigenDefect A p.1 p.2 := (rfl)

@[simp, grind =]
theorem gaugedDefectMap_snd {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) : (gaugedDefectMap A j p).2 = gaugeMap j p.2 := (rfl)

@[simp, grind =]
theorem gaugedDefectMap_eq_zero_iff {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (lam : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    gaugedDefectMap A j (lam, x) = 0 ↔ A *ᵥ x = lam • x ∧ gaugeMap j x = 0 := by
  rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, gaugedDefectMap_fst, gaugedDefectMap_snd,
    eigenDefect_eq_zero_iff]

/-- Regauging any left eigenpair $(\lambda, x)$ with $x_j \neq 0$ produces a zero of
`gaugedDefectMap A j` with the same eigenvalue $\lambda$. -/
theorem gaugedDefectMap_regauge_eq_zero {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) {j : n}
    {lam : ℍ[ℝ]} {x : n → ℍ[ℝ]} (hx : x j ≠ 0) (h : A *ᵥ x = lam • x) :
    gaugedDefectMap A j (lam, regauge j x) = 0 :=
  (gaugedDefectMap_eq_zero_iff A j lam _).mpr
    ⟨mulVec_regauge_of_leftEigen A lam h j, gaugeMap_regauge hx⟩

private noncomputable def quatImVecCLM : ℍ[ℝ] →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := quatImVec, map_add' := quatImVec_add, map_smul' := quatImVec_smul }

private noncomputable def mulVecQuatCLM {n : Type*} [Fintype n] (M : Matrix n n ℍ[ℝ]) :
    (n → ℍ[ℝ]) →L[ℝ] (n → ℍ[ℝ]) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ M *ᵥ x
      map_add' := Matrix.mulVec_add M
      map_smul' := fun r x ↦ by
        funext i
        simp [Matrix.mulVec, dotProduct, Finset.smul_sum, Algebra.mul_smul_comm] }

private theorem isBoundedBilinearMap_quatSmul {n : Type*} [Fintype n] :
    IsBoundedBilinearMap ℝ (fun p : ℍ[ℝ] × (n → ℍ[ℝ]) ↦ p.1 • p.2) where
  add_left q₁ q₂ x := add_smul q₁ q₂ x
  smul_left r q x := smul_assoc r q x
  add_right q x₁ x₂ := smul_add q x₁ x₂
  smul_right r q x := by
    funext i
    exact Algebra.mul_smul_comm r q (x i)
  bound := ⟨1, zero_lt_one, fun q x ↦ by simpa only [one_mul] using norm_smul_le q x⟩

private theorem isBoundedBilinearMap_quatInner :
    IsBoundedBilinearMap ℝ (fun p : ℍ[ℝ] × ℍ[ℝ] ↦ ⟪p.1, p.2⟫) where
  add_left := inner_add_left
  smul_left r q₁ q₂ := real_inner_smul_left q₁ q₂ r
  add_right := inner_add_right
  smul_right r q₁ q₂ := real_inner_smul_right q₁ q₂ r
  bound := ⟨1, zero_lt_one, fun q₁ q₂ ↦ by simpa only [one_mul] using norm_inner_le_norm q₁ q₂⟩

/-- Global $C^\infty$ smoothness of `gaugeMap j` as a polynomial map on $\mathbb{H}^n$. -/
theorem contDiff_gaugeMap {n : Type*} [Fintype n] (j : n) :
    ContDiff ℝ (⊤ : ℕ∞) (gaugeMap j) := by
  rw [contDiff_pi]
  intro a
  refine Fin.cases ?_ ?_ a
  · have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun x : n → ℍ[ℝ] ↦ ∑ k : n, ⟪x k, x k⟫) :=
      ContDiff.sum fun k _ ↦ by
        have hk : ContDiff ℝ (⊤ : ℕ∞) (fun x : n → ℍ[ℝ] ↦ x k) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℍ[ℝ]) k).contDiff
        exact isBoundedBilinearMap_quatInner.contDiff.comp (hk.prodMk hk)
    exact hsum.sub contDiff_const
  · intro i
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
      (quatImVecCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℍ[ℝ]) j))).contDiff

/-- Global $C^\infty$ smoothness of `gaugedDefectMap A j` on $\mathbb{H} \times \mathbb{H}^n$. -/
theorem contDiff_gaugedDefectMap {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n) :
    ContDiff ℝ (⊤ : ℕ∞) (gaugedDefectMap A j) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℍ[ℝ] × (n → ℍ[ℝ]) ↦ eigenDefect A p.1 p.2) :=
    ((mulVecQuatCLM A).contDiff.comp contDiff_snd).sub isBoundedBilinearMap_quatSmul.contDiff
  exact h1.prodMk ((contDiff_gaugeMap j).comp contDiff_snd)

private def quatReAddHom : ℍ[ℝ] →+ ℝ where
  toFun q := q.re
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem real_inner_vec_eq_re_star_dotProduct {n : Type*} [Fintype n] (x dx : n → ℍ[ℝ]) :
    (∑ k : n, ⟪x k, dx k⟫) = (star x ⬝ᵥ dx).re := by
  change (∑ k : n, (x k * star (dx k)).re) = quatReAddHom (∑ k : n, star (x k) * dx k)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (x k * star (dx k)).re = (star (x k) * dx k).re
  simp

/-- Linearized gauge operator $Dg_j(x) : \mathbb{H}^n \to_L \mathbb{R}^4$ sending
$\Delta x \mapsto (2\,\mathrm{Re}(x^* \Delta x), \mathrm{Im}(\Delta x_j))$. -/
noncomputable def linearizedGauge {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) :
    (n → ℍ[ℝ]) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dx ↦ Fin.cons (2 * (star x ⬝ᵥ dx).re) (quatImVec (dx j))
      map_add' := fun u v ↦ by
        ext a
        exact Fin.cases (by simp [dotProduct_add, mul_add]) (fun i ↦ by simp) a
      map_smul' := fun r u ↦ by
        ext a
        exact Fin.cases (by simp [dotProduct_smul]; ring) (fun i ↦ by simp) a }

/-- Defining formula for `linearizedGauge`. -/
@[grind =]
theorem linearizedGauge_apply {n : Type*} [Fintype n] (j : n) (x dx : n → ℍ[ℝ]) :
    linearizedGauge j x dx = Fin.cons (2 * (star x ⬝ᵥ dx).re) (quatImVec (dx j)) := (rfl)

@[simp, grind =]
theorem linearizedGauge_apply_zero {n : Type*} [Fintype n] (j : n) (x dx : n → ℍ[ℝ]) :
    linearizedGauge j x dx 0 = 2 * (star x ⬝ᵥ dx).re := (rfl)

@[simp, grind =]
theorem linearizedGauge_apply_succ {n : Type*} [Fintype n] (j : n) (x dx : n → ℍ[ℝ]) (i : Fin 3) :
    linearizedGauge j x dx i.succ = quatImVec (dx j) i := (rfl)

/-- Exact Fréchet derivative of `gaugeMap j` at any $x \in \mathbb{H}^n$. -/
theorem hasFDerivAt_gaugeMap {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) :
    HasFDerivAt (gaugeMap j) (linearizedGauge j x) x := by
  refine hasFDerivAt_pi'' fun a ↦ ?_
  refine Fin.cases ?_ ?_ a
  · let pk (k : n) : (n → ℍ[ℝ]) →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.proj k
    have hsum0 :=
      HasFDerivAt.sum (u := Finset.univ) fun k _ ↦
        (isBoundedBilinearMap_quatInner.hasFDerivAt (x k, x k)).comp x
          ((pk k).hasFDerivAt.prodMk (pk k).hasFDerivAt)
    have hsum : HasFDerivAt (fun y : n → ℍ[ℝ] ↦ ∑ k : n, Quaternion.normSq (y k))
        (∑ k : n, (isBoundedBilinearMap_quatInner.deriv (x k, x k)).comp
          ((pk k).prod (pk k))) x :=
      hsum0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        rw [Finset.sum_apply]; rfl)
    refine (hsum.sub_const 1).congr_fderiv ?_
    ext dx
    simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, IsBoundedBilinearMap.deriv_apply, pk,
      linearizedGauge_apply_zero]
    have h2 : (∑ k : n, (⟪x k, dx k⟫ + ⟪dx k, x k⟫)) = 2 * ∑ k : n, ⟪x k, dx k⟫ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (dx k) (x k), two_mul]
    rw [h2, real_inner_vec_eq_re_star_dotProduct]
  · intro i
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
      (quatImVecCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℍ[ℝ]) j))).hasFDerivAt
      (x := x)).congr_fderiv (by ext dx; rfl)

@[simp, grind =]
theorem fderiv_gaugeMap {n : Type*} [Fintype n] (j : n) (x : n → ℍ[ℝ]) :
    fderiv ℝ (gaugeMap j) x = linearizedGauge j x :=
  (hasFDerivAt_gaugeMap j x).fderiv

/-- Kernel characterization of `linearizedGauge`: $Dg_j(x)[\Delta x] = 0$ holds if and only if
$\mathrm{Re}(x^* \Delta x) = 0$ and $\mathrm{Im}(\Delta x_j) = 0$. -/
@[simp, grind =]
theorem linearizedGauge_eq_zero_iff {n : Type*} [Fintype n] (j : n) (x dx : n → ℍ[ℝ]) :
    linearizedGauge j x dx = 0 ↔ (star x ⬝ᵥ dx).re = 0 ∧ quatImVec (dx j) = 0 := by
  rw [linearizedGauge_apply, fin_cons_eq_zero_iff, mul_eq_zero]
  norm_num

/-- Fréchet Jacobian $DF_j(\lambda, x)$ of the gauged defect map at $p = (\lambda, x)$, mapping
$(\Delta\lambda, \Delta x) \mapsto (A \Delta x - \lambda \Delta x - (\Delta\lambda) x,
Dg_j(x)[\Delta x])$. -/
noncomputable def gaugedJacobian {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) :
    (ℍ[ℝ] × (n → ℍ[ℝ])) →L[ℝ] ((n → ℍ[ℝ]) × (Fin 4 → ℝ)) :=
  (((mulVecQuatCLM A).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (n → ℍ[ℝ])) -
      isBoundedBilinearMap_quatSmul.deriv p).prod
    ((linearizedGauge j p.2).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (n → ℍ[ℝ]))))

@[simp, grind =]
theorem gaugedJacobian_apply {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (p dp : ℍ[ℝ] × (n → ℍ[ℝ])) :
    gaugedJacobian A j p dp =
      (A *ᵥ dp.2 - p.1 • dp.2 - dp.1 • p.2, linearizedGauge j p.2 dp.2) := by
  ext : 1
  · simp [gaugedJacobian, mulVecQuatCLM, IsBoundedBilinearMap.deriv_apply, sub_sub]
  · rfl

/-- Shifted-matrix form of `gaugedJacobian`:
$DF_j(\lambda, x)[\Delta\lambda, \Delta x] =
((A - \lambda I) \Delta x - (\Delta\lambda) x, Dg_j(x)[\Delta x])$. -/
theorem gaugedJacobian_apply_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (j : n) (p dp : ℍ[ℝ] × (n → ℍ[ℝ])) :
    gaugedJacobian A j p dp =
      ((A - Matrix.diagonal (fun _ ↦ p.1)) *ᵥ dp.2 - dp.1 • p.2,
        linearizedGauge j p.2 dp.2) := by
  rw [gaugedJacobian_apply, ← eigenDefect_def, eigenDefect_eq_sub_diagonal_mulVec]

/-- Exact Fréchet derivative of `gaugedDefectMap A j` at $p = (\lambda, x)$. -/
theorem hasFDerivAt_gaugedDefectMap {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) :
    HasFDerivAt (gaugedDefectMap A j) (gaugedJacobian A j p) p := by
  have hA : HasFDerivAt (fun q : ℍ[ℝ] × (n → ℍ[ℝ]) ↦ A *ᵥ q.2)
      ((mulVecQuatCLM A).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (n → ℍ[ℝ]))) p :=
    (mulVecQuatCLM A).hasFDerivAt.comp p hasFDerivAt_snd
  have hsmul : HasFDerivAt (fun q : ℍ[ℝ] × (n → ℍ[ℝ]) ↦ q.1 • q.2)
      (isBoundedBilinearMap_quatSmul.deriv p) p :=
    isBoundedBilinearMap_quatSmul.hasFDerivAt p
  have hg : HasFDerivAt (fun q : ℍ[ℝ] × (n → ℍ[ℝ]) ↦ gaugeMap j q.2)
      ((linearizedGauge j p.2).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (n → ℍ[ℝ]))) p :=
    (hasFDerivAt_gaugeMap j p.2).comp p hasFDerivAt_snd
  exact (hA.sub hsmul).prodMk hg

@[simp, grind =]
theorem fderiv_gaugedDefectMap {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) :
    fderiv ℝ (gaugedDefectMap A j) p = gaugedJacobian A j p :=
  (hasFDerivAt_gaugedDefectMap A j p).fderiv

/-- One-by-one gauged eigenpair uniqueness: for $A = [q] \in M_1(\mathbb{H})$, solving
$F_0(\lambda, x) = 0$ with positive real pivot selects $(\lambda, x) = (q, 1)$ uniquely. -/
theorem ex_newton_fin_one (q lam : ℍ[ℝ]) (x : Fin 1 → ℍ[ℝ]) :
    gaugedDefectMap (Matrix.of fun _ _ : Fin 1 ↦ q) 0 (lam, x) = 0 ∧ 0 < (x 0).re ↔
      lam = q ∧ x = fun _ ↦ 1 := by
  rw [gaugedDefectMap_eq_zero_iff, gaugeMap_eq_zero_iff]
  constructor
  · rintro ⟨⟨heig, hnorm, hreal⟩, hpos⟩
    have hx0_norm : ‖x 0‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = ‖x 0‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      rw [hnorm, one_pow] at hsq
      nlinarith [norm_nonneg (x 0)]
    have hx0_re : (x 0).re = 1 := by
      conv_lhs at hx0_norm => rw [hreal]
      rw [Quaternion.norm_coe, Real.norm_of_nonneg hpos.le] at hx0_norm
      exact hx0_norm
    have hx0 : x 0 = 1 := by rw [hreal, hx0_re, Quaternion.coe_one]
    have hlam : lam = q := by
      have h0 := congr_fun heig 0
      simpa [Matrix.mulVec, dotProduct, hx0, eq_comm] using h0
    exact ⟨hlam, funext fun i ↦ by rw [Subsingleton.elim i 0, hx0]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨funext fun i ↦ by simp [Matrix.mulVec, dotProduct], ?_, by simp⟩, by simp⟩
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℍ[ℝ]))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℍ[ℝ])))]

/-- Two-by-two real diagonal sanity check: for $A = \mathrm{diag}(\alpha, \beta)$ with
$\alpha \neq \beta$, $(\alpha, e_1)$ is an exact gauged left eigenpair whose homogeneous Newton
system forces $(\Delta\lambda, \Delta x) = (0, 0)$. -/
theorem ex_newton_diag_two {α β : ℝ} (hαβ : α ≠ β) :
    gaugedDefectMap (Matrix.diagonal ![(α : ℍ[ℝ]), (β : ℍ[ℝ])]) 0
        ((α : ℍ[ℝ]), (Pi.single 0 1 : Fin 2 → ℍ[ℝ])) = 0 ∧
      ∀ dlam dx,
        gaugedJacobian (Matrix.diagonal ![(α : ℍ[ℝ]), (β : ℍ[ℝ])]) 0
          ((α : ℍ[ℝ]), (Pi.single 0 1 : Fin 2 → ℍ[ℝ])) (dlam, dx) = 0 →
        dlam = 0 ∧ dx = 0 := by
  let e₀ : Fin 2 → ℍ[ℝ] := Pi.single 0 1
  refine ⟨?_, ?_⟩
  · rw [gaugedDefectMap_eq_zero_iff, gaugeMap_eq_zero_iff]
    refine ⟨funext fun i ↦ by fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.diagonal],
      ?_, by simp⟩
    have hsq : ‖WithLp.toLp 2 e₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [e₀]
    nlinarith [norm_nonneg (WithLp.toLp 2 e₀)]
  · intro dlam dx hJ
    rw [gaugedJacobian_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      linearizedGauge_eq_zero_iff] at hJ
    obtain ⟨heq, hre0, him0⟩ := hJ
    have heq0 := congr_fun heq 0
    have heq1 := congr_fun heq 1
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.diagonal, Fin.isValue, smul_eq_mul] at heq0 heq1
    have hdlam : dlam = 0 := by simpa [e₀] using heq0
    have hdx1 : dx 1 = 0 := by
      have hba : ((β : ℍ[ℝ]) - (α : ℍ[ℝ])) * dx 1 = 0 := by
        rw [sub_mul]
        simpa [e₀, Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)] using heq1
      have hne : (β : ℍ[ℝ]) - (α : ℍ[ℝ]) ≠ 0 := fun h0 ↦
        hαβ.symm (sub_eq_zero.mp (by simpa using congr_arg (fun q : ℍ[ℝ] ↦ q.re) h0))
      exact (mul_eq_zero.mp hba).resolve_left hne
    have hdx0_re : (dx 0).re = 0 := by simpa [e₀, dotProduct, Fin.sum_univ_two] using hre0
    have hdx0 : dx 0 = 0 := by
      have hreal0 : dx 0 = ((dx 0).re : ℍ[ℝ]) := quatImVec_eq_zero_iff.mp him0
      rw [hreal0, hdx0_re, Quaternion.coe_zero]
    exact ⟨hdlam, funext fun i ↦ by fin_cases i; exacts [hdx0, hdx1]⟩

/-! ### Real-coordinate Newton block matrix and equivalence -/

/-- The $4 \times 4$ real matrix $R(q)$ representing right multiplication $p \mapsto p q$ on
$\mathbb{H}$ in the standard basis $(1, \mathbf{i}, \mathbf{j}, \mathbf{k})$. -/
noncomputable def rightMulReal (q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
    (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)) (LinearMap.mulRight ℝ q)

/-- Defining equation for `rightMulReal`. -/
theorem rightMulReal_def (q : ℍ[ℝ]) :
    rightMulReal q =
      LinearMap.toMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
        (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)) (LinearMap.mulRight ℝ q) := (rfl)

/-- Explicit $4 \times 4$ entry formula for `rightMulReal q`. -/
theorem rightMulReal_eq_matrix (q : ℍ[ℝ]) :
    rightMulReal q =
      !![q.re, -q.imI, -q.imJ, -q.imK;
         q.imI, q.re, q.imK, -q.imJ;
         q.imJ, -q.imK, q.re, q.imI;
         q.imK, q.imJ, -q.imI, q.re] :=
  Quaternion.toMatrix_mulRight q

/-- Right-multiplication coordinate intertwining:
$\mathrm{vec}(p q) = R(q)\,\mathrm{vec}(p)$ for all $p, q \in \mathbb{H}$. -/
theorem equivTuple_mul_eq_rightMulReal (p q : ℍ[ℝ]) :
    Quaternion.equivTuple ℝ (p * q) = rightMulReal q *ᵥ Quaternion.equivTuple ℝ p := by
  have hb : ∀ z : ℍ[ℝ],
      (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)).repr z = Quaternion.equivTuple ℝ z :=
    fun z ↦ by ext a; rw [QuaternionAlgebra.coe_basisOneIJK_repr]; rfl
  rw [rightMulReal_def, ← hb (p * q), ← hb p]
  exact (LinearMap.toMatrix_mulVec_repr (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
    (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)) (LinearMap.mulRight ℝ q) p).symm

@[simp, grind =]
theorem rightMulReal_one : rightMulReal 1 = 1 := by
  rw [rightMulReal_def, show LinearMap.mulRight ℝ (1 : ℍ[ℝ]) = LinearMap.id from
    LinearMap.ext fun x ↦ mul_one x, LinearMap.toMatrix_id]

@[simp, grind =]
theorem rightMulReal_zero : rightMulReal 0 = 0 := by
  rw [rightMulReal_def, show LinearMap.mulRight ℝ (0 : ℍ[ℝ]) = 0 from
    LinearMap.ext fun x ↦ mul_zero x, map_zero]

/-- The $4n \times 4$ real scalar-coupling matrix $B(x)$ stacking the right-multiplication blocks
$R(x_k)$ so that $\mathrm{vec}((\Delta\lambda) x) = B(x)\,\mathrm{vec}(\Delta\lambda)$. -/
noncomputable def couplingMatrix {n : Type*} (x : n → ℍ[ℝ]) : Matrix (Fin 4 × n) (Fin 4) ℝ :=
  Matrix.of fun rk b ↦ rightMulReal (x rk.2) rk.1 b

/-- Defining equation for `couplingMatrix`. -/
theorem couplingMatrix_def {n : Type*} (x : n → ℍ[ℝ]) :
    couplingMatrix x = Matrix.of fun rk b ↦ rightMulReal (x rk.2) rk.1 b := (rfl)

@[simp, grind =]
theorem couplingMatrix_apply {n : Type*} (x : n → ℍ[ℝ]) (a : Fin 4) (k : n) (b : Fin 4) :
    couplingMatrix x (a, k) b = rightMulReal (x k) a b := (rfl)

/-- Real coordinate representation of left quaternionic scalar multiplication:
$\mathrm{vec}((\Delta\lambda) x) = B(x)\,\mathrm{vec}(\Delta\lambda)$. -/
theorem vecToReal_leftSmul {n : Type*} (dlam : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    Quaternion.vecToReal (dlam • x) = couplingMatrix x *ᵥ Quaternion.equivTuple ℝ dlam := by
  ext ⟨a, k⟩
  have h := congr_fun (equivTuple_mul_eq_rightMulReal dlam (x k)) a
  simpa [Quaternion.vecToReal_def, Matrix.mulVec, dotProduct] using h

/-- Concrete $8 \times 4$ coupling matrix for $x = (1, \mathbf{j})^{\mathsf{T}} \in \mathbb{H}^2$:
the top $4 \times 4$ block is $I_4$ and the bottom $4 \times 4$ block is $R(\mathbf{j})$. -/
theorem ex_couplingMatrix_simple :
    let x : Fin 2 → ℍ[ℝ] := ![1, ⟨0, 0, 1, 0⟩]
    (Matrix.of fun a b : Fin 4 ↦ couplingMatrix x (a, 0) b) = 1 ∧
      (Matrix.of fun a b : Fin 4 ↦ couplingMatrix x (a, 1) b) = rightMulReal ⟨0, 0, 1, 0⟩ :=
  ⟨by ext a b; simp [couplingMatrix_apply, rightMulReal_one],
   by ext a b; simp [couplingMatrix_apply]⟩

/-- The $4 \times 4n$ linearized gauge constraint matrix $C_j(x)$, whose row $0$ is
$\mathrm{vec}(x)^{\mathsf{T}}$ and whose rows $1, 2, 3$ extract the imaginary coordinates of the
$j$-th quaternion component. -/
def constraintMatrix {n : Type*} [DecidableEq n] (j : n) (x : n → ℍ[ℝ]) :
    Matrix (Fin 4) (Fin 4 × n) ℝ :=
  Matrix.of <| Fin.cases (Quaternion.vecToReal x) fun i rk ↦ if rk = (i.succ, j) then 1 else 0

/-- Defining equation for `constraintMatrix`. -/
theorem constraintMatrix_def {n : Type*} [DecidableEq n] (j : n) (x : n → ℍ[ℝ]) :
    constraintMatrix j x =
      Matrix.of (Fin.cases (Quaternion.vecToReal x) fun i rk ↦
        if rk = (i.succ, j) then 1 else 0) := (rfl)

@[simp, grind =]
theorem constraintMatrix_apply_zero {n : Type*} [DecidableEq n] (j : n) (x : n → ℍ[ℝ])
    (rk : Fin 4 × n) : constraintMatrix j x 0 rk = Quaternion.vecToReal x rk := (rfl)

@[simp, grind =]
theorem constraintMatrix_apply_succ {n : Type*} [DecidableEq n] (j : n) (x : n → ℍ[ℝ])
    (i : Fin 3) (rk : Fin 4 × n) :
    constraintMatrix j x i.succ rk = if rk = (i.succ, j) then 1 else 0 := (rfl)

/-- Euclidean dot product of real-stacked quaternionic vectors equals $\mathrm{Re}(x^* y)$. -/
theorem vecToReal_dotProduct_eq_re_star_dotProduct {n : Type*} [Fintype n] (x y : n → ℍ[ℝ]) :
    Quaternion.vecToReal x ⬝ᵥ Quaternion.vecToReal y = (star x ⬝ᵥ y).re := by
  change (∑ p : Fin 4 × n, Quaternion.vecToReal x p * Quaternion.vecToReal y p) =
    quatReAddHom (∑ k : n, star (x k) * y k)
  rw [Fintype.sum_prod_type, Fin.sum_univ_four, map_sum]
  simp only [Quaternion.vecToReal_apply_zero, Quaternion.vecToReal_apply_one,
    Quaternion.vecToReal_apply_two, Quaternion.vecToReal_apply_three, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change _ = (star (x k) * y k).re
  simp

@[simp, grind =]
theorem constraintMatrix_mulVec_zero {n : Type*} [Fintype n] [DecidableEq n] (j : n)
    (x dx : n → ℍ[ℝ]) :
    (constraintMatrix j x *ᵥ Quaternion.vecToReal dx) 0 = (star x ⬝ᵥ dx).re :=
  vecToReal_dotProduct_eq_re_star_dotProduct x dx

@[simp, grind =]
theorem constraintMatrix_mulVec_succ {n : Type*} [Fintype n] [DecidableEq n] (j : n)
    (x dx : n → ℍ[ℝ]) (i : Fin 3) :
    (constraintMatrix j x *ᵥ Quaternion.vecToReal dx) i.succ = quatImVec (dx j) i := by
  simp only [Matrix.mulVec, dotProduct, constraintMatrix_apply_succ, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  fin_cases i <;> simp

/-- Action of `constraintMatrix` on $\mathrm{vec}(\Delta x)$ in the two-component toy case with
pivot $0$. -/
theorem ex_constraintMatrix_toy (x dx : Fin 2 → ℍ[ℝ]) :
    constraintMatrix 0 x *ᵥ Quaternion.vecToReal dx =
      ![(star x ⬝ᵥ dx).re, (dx 0).imI, (dx 0).imJ, (dx 0).imK] := by
  ext a
  fin_cases a
  · exact constraintMatrix_mulVec_zero 0 x dx
  · exact constraintMatrix_mulVec_succ 0 x dx 0
  · exact constraintMatrix_mulVec_succ 0 x dx 1
  · exact constraintMatrix_mulVec_succ 0 x dx 2

/-- Equivalence between the real matrix constraint $C_j(x)\,\mathrm{vec}(\Delta x) = 0$ and the
first-order linearized gauge condition $Dg_j(x)[\Delta x] = 0$. -/
theorem constraintMatrix_mulVec_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n] (j : n)
    (x dx : n → ℍ[ℝ]) :
    constraintMatrix j x *ᵥ Quaternion.vecToReal dx = 0 ↔ linearizedGauge j x dx = 0 := by
  rw [linearizedGauge_eq_zero_iff]
  refine ⟨fun h ↦ ⟨by simpa using congr_fun h 0,
    funext fun i ↦ by simpa using congr_fun h i.succ⟩, fun ⟨h0, him⟩ ↦ ?_⟩
  ext a
  exact Fin.cases (by simpa using h0) (fun i ↦ by simpa using congr_fun him i) a

/-- The square $(4n + 4) \times (4n + 4)$ real block Newton matrix
$\begin{bmatrix} \rho(A - \lambda I) & -B(x) \\ C_j(x) & 0 \end{bmatrix}$. -/
noncomputable def newtonRealMatrix {n : Type*} [DecidableEq n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (lam : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    Matrix ((Fin 4 × n) ⊕ Fin 4) ((Fin 4 × n) ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks (A - Matrix.diagonal (fun _ ↦ lam)).quatToReal (-couplingMatrix x)
    (constraintMatrix j x) 0

/-- Defining equation for `newtonRealMatrix`. -/
theorem newtonRealMatrix_def {n : Type*} [DecidableEq n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (lam : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    newtonRealMatrix A j lam x =
      Matrix.fromBlocks (A - Matrix.diagonal (fun _ ↦ lam)).quatToReal (-couplingMatrix x)
        (constraintMatrix j x) 0 := (rfl)

/-- Exact action of `newtonRealMatrix` on stacked real increments
$(\mathrm{vec}(\Delta x), \mathrm{vec}(\Delta\lambda))$. -/
theorem newtonRealMatrix_mulVec_sumElim {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (j : n) (lam : ℍ[ℝ]) (x : n → ℍ[ℝ]) (dlam : ℍ[ℝ]) (dx : n → ℍ[ℝ]) :
    newtonRealMatrix A j lam x *ᵥ
        Sum.elim (Quaternion.vecToReal dx) (Quaternion.equivTuple ℝ dlam) =
      Sum.elim
        (Quaternion.vecToReal ((A - Matrix.diagonal (fun _ ↦ lam)) *ᵥ dx - dlam • x))
        (constraintMatrix j x *ᵥ Quaternion.vecToReal dx) := by
  rw [newtonRealMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.neg_mulVec, Matrix.zero_mulVec, add_zero, Quaternion.vecToReal_sub,
    Matrix.vecToReal_mulVec, vecToReal_leftSmul, ← sub_eq_add_neg]

/-- Equivalence between the square real linear Newton system and the quaternionic core Newton
correction paired with the linearized gauge constraint. -/
theorem newtonRealMatrix_mulVec_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (j : n) (lam : ℍ[ℝ]) (x : n → ℍ[ℝ]) (dlam : ℍ[ℝ]) (dx : n → ℍ[ℝ]) :
    newtonRealMatrix A j lam x *ᵥ
        Sum.elim (Quaternion.vecToReal dx) (Quaternion.equivTuple ℝ dlam) =
      -Sum.elim (Quaternion.vecToReal (eigenDefect A lam x)) 0 ↔
        (A - Matrix.diagonal (fun _ ↦ lam)) *ᵥ dx - dlam • x = -eigenDefect A lam x ∧
          linearizedGauge j x dx = 0 := by
  have hneg :
      -Sum.elim (Quaternion.vecToReal (eigenDefect A lam x)) (0 : Fin 4 → ℝ) =
        Sum.elim (Quaternion.vecToReal (-eigenDefect A lam x)) 0 := by
    ext s; cases s <;> simp
  rw [newtonRealMatrix_mulVec_sumElim, hneg, Sum.elim_eq_iff, Quaternion.vecToReal_inj,
    constraintMatrix_mulVec_eq_zero_iff]

/-- On a regauged iterate satisfying $g_j(x) = 0$, the square real Newton system is equivalent to
the full operator equation $DF_j(\lambda, x)[\Delta\lambda, \Delta x] = -F_j(\lambda, x)$. -/
theorem newtonRealMatrix_mulVec_eq_iff_gaugedJacobian {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (j : n) {lam : ℍ[ℝ]} {x : n → ℍ[ℝ]} (hg : gaugeMap j x = 0)
    (dlam : ℍ[ℝ]) (dx : n → ℍ[ℝ]) :
    newtonRealMatrix A j lam x *ᵥ
        Sum.elim (Quaternion.vecToReal dx) (Quaternion.equivTuple ℝ dlam) =
      -Sum.elim (Quaternion.vecToReal (eigenDefect A lam x)) 0 ↔
        gaugedJacobian A j (lam, x) (dlam, dx) = -gaugedDefectMap A j (lam, x) := by
  rw [newtonRealMatrix_mulVec_eq_iff, gaugedJacobian_apply_diagonal, Prod.ext_iff]
  simp [hg]

private noncomputable def newtonDomEquiv (n : Type*) :
    (ℍ[ℝ] × (n → ℍ[ℝ])) ≃ ((((Fin 4 × n) ⊕ Fin 4) → ℝ)) where
  toFun p := Sum.elim (Quaternion.vecToReal p.2) (Quaternion.equivTuple ℝ p.1)
  invFun u :=
    ((Quaternion.equivTuple ℝ).symm (u ∘ Sum.inr),
      (Quaternion.vecToRealLinearEquiv ℝ n).symm (u ∘ Sum.inl))
  left_inv p := by
    ext : 1
    · exact (Quaternion.equivTuple ℝ).symm_apply_apply p.1
    · exact Quaternion.vecToRealLinearEquiv_symm_vecToReal p.2
  right_inv u := by
    ext s
    cases s with
    | inl rk =>
      exact congr_fun (Quaternion.vecToReal_vecToRealLinearEquiv_symm (u ∘ Sum.inl)) rk
    | inr b =>
      exact congr_fun ((Quaternion.equivTuple ℝ).apply_symm_apply (u ∘ Sum.inr)) b

private noncomputable def newtonCodEquiv (n : Type*) :
    ((n → ℍ[ℝ]) × (Fin 4 → ℝ)) ≃ ((((Fin 4 × n) ⊕ Fin 4) → ℝ)) where
  toFun y := Sum.elim (Quaternion.vecToReal y.1) (Fin.cons ((1 / 2 : ℝ) * y.2 0) (Fin.tail y.2))
  invFun v :=
    ((Quaternion.vecToRealLinearEquiv ℝ n).symm (v ∘ Sum.inl),
      Fin.cons (2 * v (Sum.inr 0)) (fun i ↦ v (Sum.inr i.succ)))
  left_inv y := by
    ext : 1
    · exact Quaternion.vecToRealLinearEquiv_symm_vecToReal y.1
    · ext a
      exact Fin.cases (by simp) (fun i ↦ by simp [Fin.tail]) a
  right_inv v := by
    ext s
    cases s with
    | inl rk =>
      exact congr_fun (Quaternion.vecToReal_vecToRealLinearEquiv_symm (v ∘ Sum.inl)) rk
    | inr a =>
      exact Fin.cases (by simp) (fun i ↦ by simp) a

private theorem newtonCodEquiv_gaugedJacobian {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (j : n) (lam : ℍ[ℝ]) (x : n → ℍ[ℝ]) (dp : ℍ[ℝ] × (n → ℍ[ℝ])) :
    newtonCodEquiv n (gaugedJacobian A j (lam, x) dp) =
      newtonRealMatrix A j lam x *ᵥ newtonDomEquiv n dp := by
  have h1 := newtonRealMatrix_mulVec_sumElim A j lam x dp.1 dp.2
  rw [show newtonDomEquiv n dp =
      Sum.elim (Quaternion.vecToReal dp.2) (Quaternion.equivTuple ℝ dp.1) from rfl, h1,
    gaugedJacobian_apply_diagonal]
  ext s
  cases s with
  | inl rk => simp [newtonCodEquiv]
  | inr a =>
    exact Fin.cases (by simp [newtonCodEquiv]) (fun i ↦ by simp [newtonCodEquiv, Fin.tail]) a

private theorem isUnit_matrix_iff_bijective_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) : IsUnit M ↔ Function.Bijective M.mulVec := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine ⟨fun hinj ↦ ?_, Function.Bijective.injective⟩
  obtain ⟨u, hu⟩ := Matrix.mulVec_injective_iff_isUnit.mp hinj
  refine ⟨hinj, fun y ↦ ⟨(↑u⁻¹ : Matrix m m ℝ) *ᵥ y, ?_⟩⟩
  rw [Matrix.mulVec_mulVec, ← hu, Units.mul_inv, Matrix.one_mulVec]

/-- Invertibility of the $(4n + 4) \times (4n + 4)$ real block matrix `newtonRealMatrix A j lam x`
is equivalent to bijectivity of the Fréchet Jacobian `gaugedJacobian A j (lam, x)`. -/
theorem isUnit_newtonRealMatrix_iff_bijective_gaugedJacobian {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℍ[ℝ]) (j : n) (lam : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    IsUnit (newtonRealMatrix A j lam x) ↔ Function.Bijective (gaugedJacobian A j (lam, x)) := by
  rw [isUnit_matrix_iff_bijective_mulVec]
  let J : (ℍ[ℝ] × (n → ℍ[ℝ])) → ((n → ℍ[ℝ]) × (Fin 4 → ℝ)) := gaugedJacobian A j (lam, x)
  have hfact : ⇑(newtonCodEquiv n) ∘ J =
      (newtonRealMatrix A j lam x).mulVec ∘ ⇑(newtonDomEquiv n) :=
    funext (newtonCodEquiv_gaugedJacobian A j lam x)
  change _ ↔ Function.Bijective J
  have h1 := (newtonDomEquiv n).bijective_comp (newtonRealMatrix A j lam x).mulVec
  have h2 := (newtonCodEquiv n).comp_bijective J
  rw [← h1, ← hfact, h2]

/-- Because the domain and codomain of `gaugedJacobian A j p` both have finite real dimension
$4n + 4$, bijectivity of `gaugedJacobian A j p` is equivalent to injectivity (trivial homogeneous
Newton kernel). -/
theorem bijective_gaugedJacobian_iff_injective {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ])
    (j : n) (p : ℍ[ℝ] × (n → ℍ[ℝ])) :
    Function.Bijective (gaugedJacobian A j p) ↔ Function.Injective (gaugedJacobian A j p) := by
  classical
  rcases p with ⟨lam, x⟩
  let J : (ℍ[ℝ] × (n → ℍ[ℝ])) → ((n → ℍ[ℝ]) × (Fin 4 → ℝ)) := gaugedJacobian A j (lam, x)
  have hfact : ⇑(newtonCodEquiv n) ∘ J =
      (newtonRealMatrix A j lam x).mulVec ∘ ⇑(newtonDomEquiv n) :=
    funext (newtonCodEquiv_gaugedJacobian A j lam x)
  have hinj : Function.Injective J ↔
      Function.Injective (newtonRealMatrix A j lam x).mulVec := by
    rw [← (newtonCodEquiv n).injective.of_comp_iff J, hfact,
      Function.Injective.of_comp_iff' _ (newtonDomEquiv n).bijective]
  rw [← isUnit_newtonRealMatrix_iff_bijective_gaugedJacobian,
    ← Matrix.mulVec_injective_iff_isUnit]
  exact hinj.symm

/-! ### Generalized matrix-pencil extension -/

/-- Generalized left eigenpair defect $(M - \lambda E) z \in \mathbb{H}^n$ of a quaternionic
matrix pencil $M - \lambda E$. -/
def pencilDefect {n : Type*} [Fintype n] (M E : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) (z : n → ℍ[ℝ]) :
    n → ℍ[ℝ] := (M - lam • E) *ᵥ z

/-- Defining equation for `pencilDefect`. -/
theorem pencilDefect_def {n : Type*} [Fintype n] (M E : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ])
    (z : n → ℍ[ℝ]) : pencilDefect M E lam z = (M - lam • E) *ᵥ z := (rfl)

/-- Affine-in-$\lambda$ expansion $(M - \lambda E) z = M z - \lambda (E z)$. -/
@[grind =]
theorem pencilDefect_eq_sub_smul_mulVec {n : Type*} [Fintype n] (M E : Matrix n n ℍ[ℝ])
    (lam : ℍ[ℝ]) (z : n → ℍ[ℝ]) :
    pencilDefect M E lam z = M *ᵥ z - lam • (E *ᵥ z) := by
  rw [pencilDefect_def, Matrix.sub_mulVec]
  congr 1
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Diagonal-matrix form of `pencilDefect`:
$(M - \lambda E) z = (M - \mathrm{diag}(\lambda, \dots, \lambda) E) z$. -/
theorem pencilDefect_eq_sub_diagonal_mul {n : Type*} [Fintype n] [DecidableEq n]
    (M E : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) (z : n → ℍ[ℝ]) :
    pencilDefect M E lam z = (M - Matrix.diagonal (fun _ ↦ lam) * E) *ᵥ z := by
  rw [pencilDefect_def]
  congr 2
  exact Matrix.ext fun i k ↦ by simp [Matrix.diagonal_mul]

/-- Specializing `pencilDefect` to $E = I$ recovers `eigenDefect`. -/
@[simp, grind =]
theorem pencilDefect_one {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ])
    (lam : ℍ[ℝ]) (z : n → ℍ[ℝ]) :
    pencilDefect A 1 lam z = eigenDefect A lam z := by
  rw [pencilDefect_eq_sub_smul_mulVec, Matrix.one_mulVec, eigenDefect_def]

/-- Fréchet derivative operator of `pencilDefect M E` at $p = (\lambda, z)$, mapping
$(\Delta\lambda, \Delta z) \mapsto (M - \lambda E) \Delta z - (\Delta\lambda) (E z)$. -/
noncomputable def pencilJacobian {n : Type*} [Fintype n] (M E : Matrix n n ℍ[ℝ])
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) : (ℍ[ℝ] × (n → ℍ[ℝ])) →L[ℝ] (n → ℍ[ℝ]) :=
  (mulVecQuatCLM M).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (n → ℍ[ℝ])) -
    ((isBoundedBilinearMap_quatSmul (n := n)).deriv (p.1, E *ᵥ p.2)).comp
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (n → ℍ[ℝ])).prod
        ((mulVecQuatCLM E).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (n → ℍ[ℝ]))))

@[simp, grind =]
theorem pencilJacobian_apply {n : Type*} [Fintype n] (M E : Matrix n n ℍ[ℝ])
    (p dp : ℍ[ℝ] × (n → ℍ[ℝ])) :
    pencilJacobian M E p dp = (M - p.1 • E) *ᵥ dp.2 - dp.1 • (E *ᵥ p.2) := by
  rw [← pencilDefect_def, pencilDefect_eq_sub_smul_mulVec]
  simp [pencilJacobian, mulVecQuatCLM, IsBoundedBilinearMap.deriv_apply, sub_sub]

/-- Exact Fréchet derivative of the generalized pencil defect $(M - \lambda E) z$. -/
theorem hasFDerivAt_pencilDefect {n : Type*} [Fintype n] (M E : Matrix n n ℍ[ℝ])
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) :
    HasFDerivAt (fun q : ℍ[ℝ] × (n → ℍ[ℝ]) ↦ pencilDefect M E q.1 q.2)
      (pencilJacobian M E p) p := by
  have hM : HasFDerivAt (fun q : ℍ[ℝ] × (n → ℍ[ℝ]) ↦ M *ᵥ q.2)
      ((mulVecQuatCLM M).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (n → ℍ[ℝ]))) p :=
    (mulVecQuatCLM M).hasFDerivAt.comp p hasFDerivAt_snd
  have hE : HasFDerivAt (fun q : ℍ[ℝ] × (n → ℍ[ℝ]) ↦ (q.1, E *ᵥ q.2))
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (n → ℍ[ℝ])).prod
        ((mulVecQuatCLM E).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (n → ℍ[ℝ])))) p :=
    hasFDerivAt_fst.prodMk ((mulVecQuatCLM E).hasFDerivAt.comp p hasFDerivAt_snd)
  have hsmul :=
    ((isBoundedBilinearMap_quatSmul (n := n)).hasFDerivAt (p.1, E *ᵥ p.2)).comp p hE
  exact (hM.sub hsmul).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ pencilDefect_eq_sub_smul_mulVec M E q.1 q.2)

end Papers.arxiv_2603_00018
