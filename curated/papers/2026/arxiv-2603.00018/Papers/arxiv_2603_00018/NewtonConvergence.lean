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

public import Papers.arxiv_2603_00018.Basic
public import Papers.arxiv_2603_00018.NewtonSystem
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local Quadratic Convergence, Spherical Continua, and Direct Newton Iteration

This module formalizes simplicity of gauged quaternionic left eigenpairs, the necessary and
sufficient Jacobian invertibility characterization, local quadratic convergence of the regauged
Newton iteration, Jacobian singularity along non-isolated spherical eigenvalue continua, and the
damped residual-checked direct Newton algorithm for Sebek's paper on computing left eigenvalues
of quaternion matrices (`arXiv:2603.00018`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_00018.IsLiteralSimpleGaugedLeftEigenpair`,
  `Papers.arxiv_2603_00018.IsSimpleGaugedLeftEigenpair`,
  `Papers.arxiv_2603_00018.isSimpleGaugedLeftEigenpair_of_real_entries`:
  literal and noncommutative-repaired simplicity predicates for gauged left eigenpairs, with
  equivalence when all entries of $x_\star$ are real and $(x_\star)_j > 0$.
* `Papers.arxiv_2603_00018.gaugedJacobian_bijective_iff`,
  `Papers.arxiv_2603_00018.isUnit_newtonRealMatrix_iff`,
  `Papers.arxiv_2603_00018.gaugedJacobianEquiv`:
  sharp `iff` criteria for bijectivity of $DF_j(\lambda_\star, x_\star)$ and invertibility of
  `newtonRealMatrix`.
* `Papers.arxiv_2603_00018.newtonStepDelta`, `Papers.arxiv_2603_00018.regaugedNewtonStep`,
  `Papers.arxiv_2603_00018.dampedRegaugedNewtonStep`, `Papers.arxiv_2603_00018.maxNormPivot`,
  `Papers.arxiv_2603_00018.newtonAlgorithmRun`,
  `Papers.arxiv_2603_00018.ex_newton_shifted_diag`:
  regauged Newton iteration, damped residual-checked direct Newton algorithm with early-stopping
  soundness (`newtonAlgorithmRun_residual_le_of_lt`), and shifted-diagonal decoupling.
* `Papers.arxiv_2603_00018.IsSimpleGaugedLeftEigenpair.exists_nhds_quadratic_convergence` and
  `.exists_nhds_regauged_quadratic_convergence`: local quadratic convergence for unregauged and
  regauged initializations.
* `Papers.arxiv_2603_00018.not_bijective_fderiv_of_accPt_zero`,
  `Papers.arxiv_2603_00018.fderiv_apply_deriv_eq_zero_of_comp_eq_zero`,
  `Papers.arxiv_2603_00018.exSphericalMat`,
  `Papers.arxiv_2603_00018.exSphericalMat_leftSpectrum_eq_unit_im_sphere`,
  `Papers.arxiv_2603_00018.ex_newton_spherical_warning`:
  Jacobian singularity at non-isolated zeros and on the spherical $2 \times 2$ example.
* `Papers.arxiv_2603_00018.errata_literal_simple_not_invertible_and_not_convergent`,
  `Papers.arxiv_2603_00018.errata_negative_pivot_not_convergent`:
  counterexamples establishing both source discrepancies.

## Source correspondence

* Section 4.4 (`\label{subsec_newton_convergence}`, `main.tex` lines 908–997):
  - Definition 7: `IsLiteralSimpleGaugedLeftEigenpair`,
    `IsSimpleGaugedLeftEigenpair`, `isSimpleGaugedLeftEigenpair_of_real_entries`,
    `regauge_eq_neg_of_pivot_re_neg`, `isSimpleGaugedLeftEigenpair_regauge_of_pivot_re_neg`.
  - Theorem 5: `gaugedJacobian_bijective_iff`,
    `isUnit_newtonRealMatrix_iff`, `gaugedJacobianEquiv`,
    `IsSimpleGaugedLeftEigenpair.exists_nhds_quadratic_convergence`,
    `IsSimpleGaugedLeftEigenpair.exists_nhds_regauged_quadratic_convergence`.
* Section 4.5 (`\label{subsec_newton_spherical}`, `main.tex` lines 999–1068):
  - Proposition 8:
    `not_bijective_fderiv_of_accPt_zero`, `not_bijective_gaugedJacobian_of_accPt_zero`,
    `not_isUnit_newtonRealMatrix_of_accPt_zero`, `fderiv_apply_deriv_eq_zero_of_comp_eq_zero`.
  - Example 7: `exSphericalMat`,
    `exSphericalMat_leftSpectrum_eq_unit_im_sphere`, `exSphericalLam`, `exSphericalVec`,
    `exSphericalLamStar`, `exSphericalVecStar`, `exSphericalDelta`,
    `exSpherical_gaugedDefectMap_eq_zero`, `exSpherical_accPt_zero`,
    `ex_newton_spherical_warning`.
* Section 4.6 (`\label{subsec_newton_algorithm}`, `main.tex` lines 1070–1111):
  - Algorithm 1 and Example 8:
    `newtonStepDelta`, `unregaugedNewtonStep`, `regaugedNewtonStep`, `dampedRegaugedNewtonStep`,
    `maxNormPivot`, `newtonAlgorithmLoop`, `newtonAlgorithmRun`,
    `newtonAlgorithmRun_residual_le_of_lt`, `ex_newton_shifted_diag`.

## Formalization Notes

* Noncommutativity in Definition 7 (`main.tex:921`) and Theorem 5 proof (`main.tex:958-963`,
  `arXiv:2603.00018`): right-multiplying $(\Delta\lambda) x_\star \in
  \mathrm{range}(A - \lambda_\star I)$ by $(\Delta\lambda)^{-1}$ does not yield $x_\star$ when
  $\Delta\lambda$ fails to commute with $x_\star$. On `exSphericalMat` at
  $(\mathbf{i}, (1, \mathbf{i})^{\mathsf{T}} / \sqrt{2})$, Definition 7 holds literally, yet
  $\mathbf{j} x_\star \in \mathrm{range}(A - \mathbf{i} I)$, $DF_0$ is singular, and nearby
  gauged eigenpairs fail to converge (`errata_literal_simple_not_invertible_and_not_convergent`).
  The sharp condition is $\forall \mu \neq 0,\, \mu x_\star \notin
  \mathrm{range}(A - \lambda_\star I)$ (`gaugedJacobian_bijective_iff`).
* Positive-pivot branch selection in Definition 7 (`main.tex:916-917`) versus Lemma 1 regauging
  (`main.tex:937, 983`, `arXiv:2603.00018`): $g_j(x_\star) = 0$ and $(x_\star)_j \neq 0$ allow
  $(x_\star)_j < 0$, whereas `regauge j` maps every iterate to $(x_k)_j > 0$
  (`errata_negative_pivot_not_convergent`). Including $\mathrm{Re}((x_\star)_j) > 0$ in
  `IsSimpleGaugedLeftEigenpair` repairs local quadratic convergence.
-/

public section

open scoped Quaternion Matrix Topology Filter

namespace Papers.arxiv_2603_00018

/-! ### Simple gauged left eigenpairs and Jacobian invertibility -/

/-- Literal simplicity predicate for a gauged left eigenpair $(\lambda_\star, x_\star)$ with
pivot $j$: $A x_\star = \lambda_\star x_\star$, $g_j(x_\star) = 0$, $(x_\star)_j \neq 0$,
$\ker(A - \lambda_\star I) = \{x_\star q \mid q \in \mathbb{H}\}$, and
$x_\star \notin \mathrm{range}(A - \lambda_\star I)$. -/
def IsLiteralSimpleGaugedLeftEigenpair {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (j : n) (lamStar : ℍ[ℝ]) (xStar : n → ℍ[ℝ]) : Prop :=
  A *ᵥ xStar = lamStar • xStar ∧ gaugeMap j xStar = 0 ∧ xStar j ≠ 0 ∧
    (∀ v : n → ℍ[ℝ], (A - Matrix.diagonal (fun _ ↦ lamStar)) *ᵥ v = 0 ↔
      ∃ q : ℍ[ℝ], v = MulOpposite.op q • xStar) ∧
    xStar ∉ rightRange (A - Matrix.diagonal (fun _ ↦ lamStar))

/-- Unapplied defining equation for `IsLiteralSimpleGaugedLeftEigenpair`. -/
theorem isLiteralSimpleGaugedLeftEigenpair_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (j : n) :
    IsLiteralSimpleGaugedLeftEigenpair A j = fun lamStar xStar ↦
      A *ᵥ xStar = lamStar • xStar ∧ gaugeMap j xStar = 0 ∧ xStar j ≠ 0 ∧
        (∀ v : n → ℍ[ℝ], (A - Matrix.diagonal (fun _ ↦ lamStar)) *ᵥ v = 0 ↔
          ∃ q : ℍ[ℝ], v = MulOpposite.op q • xStar) ∧
        xStar ∉ rightRange (A - Matrix.diagonal (fun _ ↦ lamStar)) := (rfl)

@[simp, grind =] theorem isLiteralSimpleGaugedLeftEigenpair_iff {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℍ[ℝ]) (j : n) (lamStar : ℍ[ℝ]) (xStar : n → ℍ[ℝ]) :
    IsLiteralSimpleGaugedLeftEigenpair A j lamStar xStar ↔
      A *ᵥ xStar = lamStar • xStar ∧ gaugeMap j xStar = 0 ∧ xStar j ≠ 0 ∧
        (∀ v : n → ℍ[ℝ], (A - Matrix.diagonal (fun _ ↦ lamStar)) *ᵥ v = 0 ↔
          ∃ q : ℍ[ℝ], v = MulOpposite.op q • xStar) ∧
        xStar ∉ rightRange (A - Matrix.diagonal (fun _ ↦ lamStar)) := Iff.rfl

/-- Simple gauged left eigenpair $(\lambda_\star, x_\star)$ at pivot $j$: a gauged left eigenpair
on the positive real pivot branch $\mathrm{Re}((x_\star)_j) > 0$ whose shifted matrix
$A - \lambda_\star I$ has right kernel $x_\star \mathbb{H}$ and right range disjoint from
$\mathbb{H}^\times \cdot x_\star$. -/
def IsSimpleGaugedLeftEigenpair {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (j : n) (lamStar : ℍ[ℝ]) (xStar : n → ℍ[ℝ]) : Prop :=
  A *ᵥ xStar = lamStar • xStar ∧ gaugeMap j xStar = 0 ∧ 0 < (xStar j).re ∧
    (∀ v : n → ℍ[ℝ], (A - Matrix.diagonal (fun _ ↦ lamStar)) *ᵥ v = 0 ↔
      ∃ q : ℍ[ℝ], v = MulOpposite.op q • xStar) ∧
    (∀ mu : ℍ[ℝ], mu ≠ 0 → mu • xStar ∉ rightRange (A - Matrix.diagonal (fun _ ↦ lamStar)))

/-- Unapplied defining equation for `IsSimpleGaugedLeftEigenpair`. -/
theorem isSimpleGaugedLeftEigenpair_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (j : n) :
    IsSimpleGaugedLeftEigenpair A j = fun lamStar xStar ↦
      A *ᵥ xStar = lamStar • xStar ∧ gaugeMap j xStar = 0 ∧ 0 < (xStar j).re ∧
        (∀ v : n → ℍ[ℝ], (A - Matrix.diagonal (fun _ ↦ lamStar)) *ᵥ v = 0 ↔
          ∃ q : ℍ[ℝ], v = MulOpposite.op q • xStar) ∧
        (∀ mu : ℍ[ℝ], mu ≠ 0 →
          mu • xStar ∉ rightRange (A - Matrix.diagonal (fun _ ↦ lamStar))) := (rfl)

@[simp, grind =] theorem isSimpleGaugedLeftEigenpair_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (j : n) (lamStar : ℍ[ℝ]) (xStar : n → ℍ[ℝ]) :
    IsSimpleGaugedLeftEigenpair A j lamStar xStar ↔
      A *ᵥ xStar = lamStar • xStar ∧ gaugeMap j xStar = 0 ∧ 0 < (xStar j).re ∧
        (∀ v : n → ℍ[ℝ], (A - Matrix.diagonal (fun _ ↦ lamStar)) *ᵥ v = 0 ↔
          ∃ q : ℍ[ℝ], v = MulOpposite.op q • xStar) ∧
        (∀ mu : ℍ[ℝ], mu ≠ 0 →
          mu • xStar ∉ rightRange (A - Matrix.diagonal (fun _ ↦ lamStar))) := Iff.rfl

section SimpleProjections
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℍ[ℝ]} {j : n}
  {lamStar : ℍ[ℝ]} {xStar : n → ℍ[ℝ]}

/-- Left eigenpair equation extracted from `IsSimpleGaugedLeftEigenpair`. -/
theorem IsSimpleGaugedLeftEigenpair.mulVec_eq
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) : A *ᵥ xStar = lamStar • xStar := h.1

/-- Gauge normalization extracted from `IsSimpleGaugedLeftEigenpair`. -/
theorem IsSimpleGaugedLeftEigenpair.gaugeMap_eq_zero
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) : gaugeMap j xStar = 0 := h.2.1

/-- Positive real pivot condition extracted from `IsSimpleGaugedLeftEigenpair`. -/
theorem IsSimpleGaugedLeftEigenpair.pivot_re_pos
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) : 0 < (xStar j).re := h.2.2.1

/-- Nonvanishing of the pivot entry for any simple gauged left eigenpair. -/
theorem IsSimpleGaugedLeftEigenpair.pivot_ne_zero
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) : xStar j ≠ 0 := fun h0 ↦ by
  have hpos := h.pivot_re_pos; rw [h0, Quaternion.re_zero] at hpos; exact lt_irrefl 0 hpos

/-- Every simple gauged left eigenpair is a zero of `gaugedDefectMap A j`. -/
theorem IsSimpleGaugedLeftEigenpair.gaugedDefectMap_eq_zero
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    gaugedDefectMap A j (lamStar, xStar) = 0 :=
  (gaugedDefectMap_eq_zero_iff A j lamStar xStar).mpr ⟨h.mulVec_eq, h.gaugeMap_eq_zero⟩

/-- Every simple gauged left eigenpair is fixed by `regauge j`. -/
theorem IsSimpleGaugedLeftEigenpair.regauge_eq
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) : regauge j xStar = xStar :=
  regauge_eq_self h.gaugeMap_eq_zero h.pivot_re_pos

/-- Every `IsSimpleGaugedLeftEigenpair` satisfies `IsLiteralSimpleGaugedLeftEigenpair`. -/
theorem IsSimpleGaugedLeftEigenpair.isLiteralSimpleGaugedLeftEigenpair
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    IsLiteralSimpleGaugedLeftEigenpair A j lamStar xStar :=
  ⟨h.mulVec_eq, h.gaugeMap_eq_zero, h.pivot_ne_zero, h.2.2.2.1,
    by simpa only [one_smul] using h.2.2.2.2 1 one_ne_zero⟩

/-- When all entries of $x_\star$ are real and $(x_\star)_j > 0$,
`IsSimpleGaugedLeftEigenpair` is equivalent to `IsLiteralSimpleGaugedLeftEigenpair`. -/
theorem isSimpleGaugedLeftEigenpair_of_real_entries
    (hreal : ∀ k : n, xStar k = ((xStar k).re : ℍ[ℝ])) (hpos : 0 < (xStar j).re) :
    IsSimpleGaugedLeftEigenpair A j lamStar xStar ↔
      IsLiteralSimpleGaugedLeftEigenpair A j lamStar xStar := by
  refine ⟨IsSimpleGaugedLeftEigenpair.isLiteralSimpleGaugedLeftEigenpair, fun ⟨heig, hg, _, hk,
    hr⟩ ↦ ⟨heig, hg, hpos, hk, fun mu hmu hmem ↦ hr ?_⟩⟩
  have hcomm : mu • xStar = MulOpposite.op mu • xStar := funext fun k ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hreal k,
      smul_eq_mul, Quaternion.coe_commutes]
  rw [hcomm] at hmem
  have hinv := Submodule.smul_mem _ (MulOpposite.op mu⁻¹) hmem
  rwa [show MulOpposite.op mu⁻¹ • (MulOpposite.op mu • xStar) = xStar from funext fun k ↦ by
    simp [MulOpposite.smul_eq_mul_unop, mul_assoc, mul_inv_cancel₀ hmu]] at hinv

end SimpleProjections

/-- For $g_j(x) = 0$ with $\mathrm{Re}(x_j) < 0$, `regauge j x` flips the sign to $-x$. -/
theorem regauge_eq_neg_of_pivot_re_neg {n : Type*} [Fintype n] {j : n} {x : n → ℍ[ℝ]}
    (hg : gaugeMap j x = 0) (hneg : (x j).re < 0) : regauge j x = -x := by
  have hnx : (-x) j ≠ 0 := neg_ne_zero.mpr fun h0 ↦ by
    rw [h0, Quaternion.re_zero] at hneg; linarith
  have hg_neg : gaugeMap j (-x) = 0 := by
    obtain ⟨hn, hre⟩ := (gaugeMap_eq_zero_iff j x).mp hg
    refine (gaugeMap_eq_zero_iff j (-x)).mpr ⟨by rwa [WithLp.toLp_neg, norm_neg], ?_⟩
    simp only [Pi.neg_apply, Quaternion.re_neg, Quaternion.coe_neg]; exact congr_arg Neg.neg hre
  calc regauge j x = regauge j (MulOpposite.op (-1 : ℍ[ℝ]) • (-x)) := by congr 1; funext k; simp
    _ = regauge j (-x) := regauge_op_smul hnx (neg_ne_zero.mpr one_ne_zero)
    _ = -x := regauge_eq_self hg_neg (by simp [hneg])

/-- Regauging a negative-pivot gauged eigenpair $(x_\star)_j < 0$ whose shifted matrix satisfies
the right-kernel and left-line range conditions yields a simple gauged left eigenpair. -/
theorem isSimpleGaugedLeftEigenpair_regauge_of_pivot_re_neg
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {j : n} {lamStar : ℍ[ℝ]} {xStar : n → ℍ[ℝ]}
    (heig : A *ᵥ xStar = lamStar • xStar) (hg : gaugeMap j xStar = 0) (hneg : (xStar j).re < 0)
    (hker : ∀ v : n → ℍ[ℝ], (A - Matrix.diagonal (fun _ ↦ lamStar)) *ᵥ v = 0 ↔
      ∃ q : ℍ[ℝ], v = MulOpposite.op q • xStar)
    (hrange : ∀ mu : ℍ[ℝ], mu ≠ 0 →
      mu • xStar ∉ rightRange (A - Matrix.diagonal (fun _ ↦ lamStar))) :
    IsSimpleGaugedLeftEigenpair A j lamStar (regauge j xStar) := by
  rw [regauge_eq_neg_of_pivot_re_neg hg hneg]
  have hxj : xStar j ≠ 0 := fun h0 ↦ by simp [h0] at hneg
  have hg_neg : gaugeMap j (-xStar) = 0 := by
    rw [← regauge_eq_neg_of_pivot_re_neg hg hneg]; exact gaugeMap_regauge hxj
  refine ⟨by rw [Matrix.mulVec_neg, heig, smul_neg], hg_neg, by simp [hneg], fun v ↦ ?_,
    fun mu hmu ↦ ?_⟩
  · rw [hker v]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨-q, funext fun k ↦ by simp [hq]⟩,
      fun ⟨q, hq⟩ ↦ ⟨-q, funext fun k ↦ by simp [hq]⟩⟩
  · rw [show mu • (-xStar) = (-mu) • xStar by rw [smul_neg, neg_smul]]
    exact hrange (-mu) (neg_ne_zero.mpr hmu)

private theorem shifted_mulVec_eq_zero_of_leftEigen {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {lamStar : ℍ[ℝ]} {xStar : n → ℍ[ℝ]}
    (heig : A *ᵥ xStar = lamStar • xStar) :
    (A - Matrix.diagonal (fun _ ↦ lamStar)) *ᵥ xStar = 0 := by
  rw [← eigenDefect_eq_sub_diagonal_mulVec, eigenDefect_eq_zero_iff]; exact heig

private theorem linearizedGauge_op_smul_self {n : Type*} [Fintype n] {j : n} {xStar : n → ℍ[ℝ]}
    (hg : gaugeMap j xStar = 0) (q : ℍ[ℝ]) :
    linearizedGauge j xStar (MulOpposite.op q • xStar) =
      Fin.cons (2 * q.re) ((xStar j).re • quatImVec q) := by
  obtain ⟨hnorm, hreal⟩ := (gaugeMap_eq_zero_iff j xStar).mp hg
  have hdot : star xStar ⬝ᵥ (MulOpposite.op q • xStar) = q := by
    rw [← quatInner_def, quatInner_op_smul_right, quatInner_self_eq_norm_sq, quatVecNorm_def,
      hnorm, one_pow, Quaternion.coe_one, one_mul]
  have him : quatImVec ((MulOpposite.op q • xStar) j) = (xStar j).re • quatImVec q := by
    rw [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    conv_lhs => rw [hreal]
    exact quatImVec_coe_mul (xStar j).re q
  rw [linearizedGauge_apply, hdot, him]

private theorem eq_zero_of_linearizedGauge_op_smul_eq_zero {n : Type*} [Fintype n] {j : n}
    {xStar : n → ℍ[ℝ]} (hg : gaugeMap j xStar = 0) (hxj : xStar j ≠ 0) {q : ℍ[ℝ]}
    (h0 : linearizedGauge j xStar (MulOpposite.op q • xStar) = 0) : q = 0 := by
  obtain ⟨_, hreal⟩ := (gaugeMap_eq_zero_iff j xStar).mp hg
  have hre_ne : (xStar j).re ≠ 0 := fun hr ↦ hxj (by rw [hreal, hr, Quaternion.coe_zero])
  rw [linearizedGauge_op_smul_self hg] at h0
  have hq_re : q.re = 0 := by
    have h1 := congr_fun h0 0; simp only [Fin.cons_zero, Pi.zero_apply] at h1; linarith
  have hq_im : quatImVec q = 0 := funext fun i ↦ by
    have hi := congr_fun h0 i.succ
    simp only [Fin.cons_succ, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at hi
    exact hi.resolve_left hre_ne
  rw [quatImVec_eq_zero_iff.mp hq_im, hq_re, Quaternion.coe_zero]

private theorem exists_op_smul_linearizedGauge_sub_eq_zero {n : Type*} [Fintype n] {j : n}
    {xStar : n → ℍ[ℝ]} (hg : gaugeMap j xStar = 0) (hxj : xStar j ≠ 0) (v : n → ℍ[ℝ]) :
    ∃ q : ℍ[ℝ], linearizedGauge j xStar (v - MulOpposite.op q • xStar) = 0 := by
  obtain ⟨_, hreal⟩ := (gaugeMap_eq_zero_iff j xStar).mp hg
  have hre_ne : (xStar j).re ≠ 0 := fun hr ↦ hxj (by rw [hreal, hr, Quaternion.coe_zero])
  let r : ℝ := (xStar j).re
  refine ⟨⟨(star xStar ⬝ᵥ v).re, r⁻¹ * (v j).imI, r⁻¹ * (v j).imJ, r⁻¹ * (v j).imK⟩, ?_⟩
  rw [map_sub, sub_eq_zero, linearizedGauge_op_smul_self hg, linearizedGauge_apply]
  congr 1; ext i; fin_cases i <;> simp [r, mul_inv_cancel_left₀ hre_ne]

/-- Necessary and sufficient characterization of Jacobian invertibility at any gauged left
eigenpair $(\lambda_\star, x_\star)$ with $(x_\star)_j \neq 0$. -/
theorem gaugedJacobian_bijective_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (j : n) {lamStar : ℍ[ℝ]} {xStar : n → ℍ[ℝ]}
    (heig : A *ᵥ xStar = lamStar • xStar) (hg : gaugeMap j xStar = 0) (hxj : xStar j ≠ 0) :
    Function.Bijective (gaugedJacobian A j (lamStar, xStar)) ↔
      (∀ v : n → ℍ[ℝ], (A - Matrix.diagonal (fun _ ↦ lamStar)) *ᵥ v = 0 ↔
        ∃ q : ℍ[ℝ], v = MulOpposite.op q • xStar) ∧
      (∀ mu : ℍ[ℝ], mu ≠ 0 →
        mu • xStar ∉ rightRange (A - Matrix.diagonal (fun _ ↦ lamStar))) := by
  rw [bijective_gaugedJacobian_iff_injective]
  have hMx : (A - Matrix.diagonal (fun _ ↦ lamStar)) *ᵥ xStar = 0 :=
    shifted_mulVec_eq_zero_of_leftEigen heig
  refine ⟨fun hinj ↦ ?_, ?_⟩
  · have hker_zero : ∀ dlam dx,
        gaugedJacobian A j (lamStar, xStar) (dlam, dx) = 0 → dlam = 0 ∧ dx = 0 :=
      fun dlam dx h0 ↦ Prod.mk.inj <| hinj <| by
        rw [h0, show (0, 0) = (0 : ℍ[ℝ] × (n → ℍ[ℝ])) from rfl, map_zero]
    refine ⟨fun v ↦ ⟨fun hv ↦ ?_, fun ⟨q, hq⟩ ↦ by rw [hq, mulVec_op_smul, hMx, smul_zero]⟩,
      fun mu hmu hmem ↦ ?_⟩
    · obtain ⟨q, hq⟩ := exists_op_smul_linearizedGauge_sub_eq_zero hg hxj v
      have hJ : gaugedJacobian A j (lamStar, xStar) (0, v - MulOpposite.op q • xStar) = 0 := by
        rw [gaugedJacobian_apply_diagonal, Matrix.mulVec_sub, hv, mulVec_op_smul, hMx, smul_zero,
          sub_zero, zero_smul, sub_zero, hq]; rfl
      exact ⟨q, sub_eq_zero.mp (hker_zero 0 _ hJ).2⟩
    · obtain ⟨w, hw⟩ := mem_rightRange_iff.mp hmem
      obtain ⟨q, hq⟩ := exists_op_smul_linearizedGauge_sub_eq_zero hg hxj w
      have hJ : gaugedJacobian A j (lamStar, xStar) (mu, w - MulOpposite.op q • xStar) = 0 := by
        rw [gaugedJacobian_apply_diagonal, Matrix.mulVec_sub, hw, mulVec_op_smul, hMx, smul_zero,
          sub_zero, sub_self, hq]; rfl
      exact hmu (hker_zero mu _ hJ).1
  · rintro ⟨hker, hrange⟩ ⟨lam₁, x₁⟩ ⟨lam₂, x₂⟩ hp
    have hdiff : gaugedJacobian A j (lamStar, xStar) (lam₁ - lam₂, x₁ - x₂) = 0 := by
      change gaugedJacobian A j (lamStar, xStar) ((lam₁, x₁) - (lam₂, x₂)) = 0
      rw [map_sub, hp, sub_self]
    rw [gaugedJacobian_apply_diagonal, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hdiff
    obtain ⟨hcore, hlin⟩ := hdiff
    have hdlam : lam₁ - lam₂ = 0 := by
      by_contra hne
      exact hrange (lam₁ - lam₂) hne (mem_rightRange_iff.mpr ⟨x₁ - x₂, sub_eq_zero.mp hcore⟩)
    rw [hdlam, zero_smul, sub_zero] at hcore
    obtain ⟨q, hq⟩ := (hker (x₁ - x₂)).mp hcore
    rw [hq] at hlin
    rw [eq_zero_of_linearizedGauge_op_smul_eq_zero hg hxj hlin, MulOpposite.op_zero,
      zero_smul] at hq
    exact Prod.ext (sub_eq_zero.mp hdlam) (sub_eq_zero.mp hq)

/-- Real block matrix form of `gaugedJacobian_bijective_iff`. -/
theorem isUnit_newtonRealMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (j : n) {lamStar : ℍ[ℝ]} {xStar : n → ℍ[ℝ]}
    (heig : A *ᵥ xStar = lamStar • xStar) (hg : gaugeMap j xStar = 0) (hxj : xStar j ≠ 0) :
    IsUnit (newtonRealMatrix A j lamStar xStar) ↔
      (∀ v : n → ℍ[ℝ], (A - Matrix.diagonal (fun _ ↦ lamStar)) *ᵥ v = 0 ↔
        ∃ q : ℍ[ℝ], v = MulOpposite.op q • xStar) ∧
      (∀ mu : ℍ[ℝ], mu ≠ 0 →
        mu • xStar ∉ rightRange (A - Matrix.diagonal (fun _ ↦ lamStar))) := by
  rw [isUnit_newtonRealMatrix_iff_bijective_gaugedJacobian]
  exact gaugedJacobian_bijective_iff A j heig hg hxj

section JacobianEquiv
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℍ[ℝ]} {j : n}
  {lamStar : ℍ[ℝ]} {xStar : n → ℍ[ℝ]}

/-- Bijectivity of `gaugedJacobian` at any simple gauged left eigenpair. -/
theorem IsSimpleGaugedLeftEigenpair.bijective_gaugedJacobian
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    Function.Bijective (gaugedJacobian A j (lamStar, xStar)) :=
  (gaugedJacobian_bijective_iff A j h.mulVec_eq h.gaugeMap_eq_zero h.pivot_ne_zero).mpr
    ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Invertibility of `newtonRealMatrix` at any simple gauged left eigenpair. -/
theorem IsSimpleGaugedLeftEigenpair.isUnit_newtonRealMatrix
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    IsUnit (newtonRealMatrix A j lamStar xStar) :=
  (isUnit_newtonRealMatrix_iff_bijective_gaugedJacobian A j lamStar xStar).mpr
    h.bijective_gaugedJacobian

/-- Continuous linear equivalence bundling $DF_j(\lambda_\star, x_\star)$ at a simple gauged left
eigenpair. -/
noncomputable def gaugedJacobianEquiv (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    (ℍ[ℝ] × (n → ℍ[ℝ])) ≃L[ℝ] ((n → ℍ[ℝ]) × (Fin 4 → ℝ)) :=
  (LinearEquiv.ofBijective (gaugedJacobian A j (lamStar, xStar)).toLinearMap
    h.bijective_gaugedJacobian).toContinuousLinearEquiv

/-- Alias enabling dot-notation `h.gaugedJacobianEquiv` on `IsSimpleGaugedLeftEigenpair`. -/
noncomputable abbrev IsSimpleGaugedLeftEigenpair.gaugedJacobianEquiv
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    (ℍ[ℝ] × (n → ℍ[ℝ])) ≃L[ℝ] ((n → ℍ[ℝ]) × (Fin 4 → ℝ)) :=
  Papers.arxiv_2603_00018.gaugedJacobianEquiv h

@[simp, grind =] theorem coe_gaugedJacobianEquiv
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    ((gaugedJacobianEquiv h : (ℍ[ℝ] × (n → ℍ[ℝ])) ≃L[ℝ] ((n → ℍ[ℝ]) × (Fin 4 → ℝ))) :
      (ℍ[ℝ] × (n → ℍ[ℝ])) →L[ℝ] ((n → ℍ[ℝ]) × (Fin 4 → ℝ))) =
      gaugedJacobian A j (lamStar, xStar) :=
  ContinuousLinearMap.ext fun _ ↦ rfl

@[simp, grind =] theorem gaugedJacobianEquiv_apply
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) (dp : ℍ[ℝ] × (n → ℍ[ℝ])) :
    gaugedJacobianEquiv h dp = gaugedJacobian A j (lamStar, xStar) dp := (rfl)

end JacobianEquiv

private theorem isInvertible_of_bijective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F}
    (hbij : Function.Bijective L) : L.IsInvertible :=
  ⟨(LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-! ### Regauged Newton iteration, damped residual-checked algorithm, and shifted diagonal -/

/-- Newton correction increment $(\Delta\lambda, \Delta x) =
-DF_j(\lambda, x)^{-1}(d(\lambda, x), 0)$. -/
noncomputable def newtonStepDelta {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) : ℍ[ℝ] × (n → ℍ[ℝ]) :=
  -(gaugedJacobian A j p).inverse (eigenDefect A p.1 p.2, 0)

/-- Defining equation for `newtonStepDelta`. -/
theorem newtonStepDelta_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) :
    newtonStepDelta A j p = -(gaugedJacobian A j p).inverse (eigenDefect A p.1 p.2, 0) := (rfl)

/-- At any exact left eigenpair $A x = \lambda x$, `newtonStepDelta` vanishes. -/
@[simp, grind =] theorem newtonStepDelta_eq_zero_of_leftEigen {n : Type*} [Fintype n]
    (A : Matrix n n ℍ[ℝ]) (j : n) {lam : ℍ[ℝ]} {x : n → ℍ[ℝ]} (heig : A *ᵥ x = lam • x) :
    newtonStepDelta A j (lam, x) = 0 := by
  rw [newtonStepDelta_def, (eigenDefect_eq_zero_iff A lam x).mpr heig,
    show ((0 : n → ℍ[ℝ]), (0 : Fin 4 → ℝ)) = 0 from rfl, map_zero, neg_zero]

/-- When `newtonRealMatrix` is invertible, `newtonStepDelta` is the unique solution of the
quaternionic Newton correction equations. -/
theorem newtonStepDelta_spec_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {j : n} {p : ℍ[ℝ] × (n → ℍ[ℝ])}
    (hu : IsUnit (newtonRealMatrix A j p.1 p.2)) (dp : ℍ[ℝ] × (n → ℍ[ℝ])) :
    dp = newtonStepDelta A j p ↔
      (A - Matrix.diagonal (fun _ ↦ p.1)) *ᵥ dp.2 - dp.1 • p.2 = -eigenDefect A p.1 p.2 ∧
        linearizedGauge j p.2 dp.2 = 0 := by
  have hinv : (gaugedJacobian A j p).IsInvertible := isInvertible_of_bijective
    ((isUnit_newtonRealMatrix_iff_bijective_gaugedJacobian A j p.1 p.2).mp hu)
  have hrhs : -((eigenDefect A p.1 p.2, (0 : Fin 4 → ℝ))) = (-eigenDefect A p.1 p.2, 0) := by
    ext : 1 <;> simp
  rw [newtonStepDelta_def, ← map_neg, eq_comm, hinv.inverse_apply_eq, eq_comm,
    gaugedJacobian_apply_diagonal, hrhs, Prod.ext_iff]

/-- Real block-system characterization of `newtonStepDelta`. -/
theorem newtonStepDelta_realMatrix_spec_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {j : n} {lam : ℍ[ℝ]} {x : n → ℍ[ℝ]}
    (hu : IsUnit (newtonRealMatrix A j lam x)) (dlam : ℍ[ℝ]) (dx : n → ℍ[ℝ]) :
    (dlam, dx) = newtonStepDelta A j (lam, x) ↔
      newtonRealMatrix A j lam x *ᵥ
          Sum.elim (Quaternion.vecToReal dx) (Quaternion.equivTuple ℝ dlam) =
        -Sum.elim (Quaternion.vecToReal (eigenDefect A lam x)) 0 := by
  rw [newtonStepDelta_spec_iff (p := (lam, x)) hu (dlam, dx), newtonRealMatrix_mulVec_eq_iff]

/-- Unregauged Newton update $(\lambda + \Delta\lambda, x + \Delta x)$. -/
noncomputable def unregaugedNewtonStep {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) : ℍ[ℝ] × (n → ℍ[ℝ]) := p + newtonStepDelta A j p

/-- Defining equation for `unregaugedNewtonStep`. -/
theorem unregaugedNewtonStep_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) : unregaugedNewtonStep A j p = p + newtonStepDelta A j p := (rfl)

/-- Single regauged Newton step updating $\lambda' = \lambda + \Delta\lambda$ and
$x' = \mathrm{regauge}_j(x + \Delta x)$. -/
noncomputable def regaugedNewtonStep {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) : ℍ[ℝ] × (n → ℍ[ℝ]) :=
  ((unregaugedNewtonStep A j p).1, regauge j (unregaugedNewtonStep A j p).2)

/-- Defining equation for `regaugedNewtonStep`. -/
theorem regaugedNewtonStep_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) :
    regaugedNewtonStep A j p =
      ((unregaugedNewtonStep A j p).1, regauge j (unregaugedNewtonStep A j p).2) := (rfl)

/-- At any exact left eigenpair $A x = \lambda x$, `regaugedNewtonStep` simply regauges $x$. -/
theorem regaugedNewtonStep_of_leftEigen {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    {lam : ℍ[ℝ]} {x : n → ℍ[ℝ]} (heig : A *ᵥ x = lam • x) :
    regaugedNewtonStep A j (lam, x) = (lam, regauge j x) := by
  rw [regaugedNewtonStep_def, unregaugedNewtonStep_def,
    newtonStepDelta_eq_zero_of_leftEigen A j heig, add_zero]

/-- Any gauged left eigenpair with $\mathrm{Re}(x_j) > 0$ is fixed by `regaugedNewtonStep`. -/
theorem regaugedNewtonStep_eq_self {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    {lam : ℍ[ℝ]} {x : n → ℍ[ℝ]} (heig : A *ᵥ x = lam • x) (hg : gaugeMap j x = 0)
    (hpos : 0 < (x j).re) : regaugedNewtonStep A j (lam, x) = (lam, x) := by
  rw [regaugedNewtonStep_of_leftEigen A j heig, regauge_eq_self hg hpos]

/-- Damped regauged Newton update $(\lambda + \alpha\,\Delta\lambda,
\mathrm{regauge}_j(x + \alpha\,\Delta x))$. -/
noncomputable def dampedRegaugedNewtonStep {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (α : ℝ) (p : ℍ[ℝ] × (n → ℍ[ℝ])) : ℍ[ℝ] × (n → ℍ[ℝ]) :=
  ((p + α • newtonStepDelta A j p).1, regauge j (p + α • newtonStepDelta A j p).2)

/-- Defining equation for `dampedRegaugedNewtonStep`. -/
theorem dampedRegaugedNewtonStep_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (α : ℝ) (p : ℍ[ℝ] × (n → ℍ[ℝ])) :
    dampedRegaugedNewtonStep A j α p =
      ((p + α • newtonStepDelta A j p).1, regauge j (p + α • newtonStepDelta A j p).2) := (rfl)

@[simp, grind =] theorem dampedRegaugedNewtonStep_one {n : Type*} [Fintype n]
    (A : Matrix n n ℍ[ℝ]) (j : n) (p : ℍ[ℝ] × (n → ℍ[ℝ])) :
    dampedRegaugedNewtonStep A j 1 p = regaugedNewtonStep A j p := by
  rw [dampedRegaugedNewtonStep_def, one_smul, ← unregaugedNewtonStep_def, regaugedNewtonStep_def]

/-- Maximum-modulus pivot index $j \in \arg\max_k \|x_k\|$ on a finite nonempty index type. -/
noncomputable def maxNormPivot {n : Type*} [Fintype n] [Nonempty n] (x : n → ℍ[ℝ]) : n :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun k : n ↦ ‖x k‖) Finset.univ_nonempty)

/-- Every entry norm $\|x_k\|$ is bounded above by the entry norm at `maxNormPivot x`. -/
theorem norm_le_norm_maxNormPivot {n : Type*} [Fintype n] [Nonempty n] (x : n → ℍ[ℝ]) (k : n) :
    ‖x k‖ ≤ ‖x (maxNormPivot x)‖ :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (fun i : n ↦ ‖x i‖) Finset.univ_nonempty)).2 k
    (Finset.mem_univ k)

/-- For any nonzero vector $x \neq 0$, the pivot entry at `maxNormPivot x` is nonzero. -/
theorem apply_maxNormPivot_ne_zero {n : Type*} [Fintype n] [Nonempty n] {x : n → ℍ[ℝ]}
    (hx : x ≠ 0) : x (maxNormPivot x) ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  exact norm_pos_iff.mp (lt_of_lt_of_le (norm_pos_iff.mpr hk) (norm_le_norm_maxNormPivot x k))

/-- Bounded-iteration inner loop of the damped residual-checked Newton algorithm. -/
noncomputable def newtonAlgorithmLoop {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (ε α : ℝ) : ℕ → (ℍ[ℝ] × (n → ℍ[ℝ])) → (ℍ[ℝ] × (n → ℍ[ℝ])) × ℕ
  | 0, p => (p, 0)
  | K + 1, p => by
      classical
      exact if ‖WithLp.toLp 2 (eigenDefect A p.1 p.2)‖ ≤ ε then (p, 0)
        else let res := newtonAlgorithmLoop A j ε α K (dampedRegaugedNewtonStep A j α p)
          (res.1, res.2 + 1)

@[simp, grind =] theorem newtonAlgorithmLoop_zero {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ])
    (j : n) (ε α : ℝ) (p : ℍ[ℝ] × (n → ℍ[ℝ])) :
    newtonAlgorithmLoop A j ε α 0 p = (p, 0) := (rfl)

/-- Step-count upper bound for `newtonAlgorithmLoop`. -/
theorem newtonAlgorithmLoop_steps_le {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (ε α : ℝ) (K : ℕ) (p : ℍ[ℝ] × (n → ℍ[ℝ])) :
    (newtonAlgorithmLoop A j ε α K p).2 ≤ K := by
  induction K generalizing p with
  | zero => simp
  | succ K ih =>
    classical simp only [newtonAlgorithmLoop]; split_ifs
    exacts [Nat.zero_le _, Nat.succ_le_succ (ih _)]

/-- Early-termination residual guarantee for `newtonAlgorithmLoop`. -/
theorem newtonAlgorithmLoop_residual_le_of_lt {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ])
    (j : n) (ε α : ℝ) : ∀ {K : ℕ} {p : ℍ[ℝ] × (n → ℍ[ℝ])},
      (newtonAlgorithmLoop A j ε α K p).2 < K →
      ‖WithLp.toLp 2 (eigenDefect A (newtonAlgorithmLoop A j ε α K p).1.1
        (newtonAlgorithmLoop A j ε α K p).1.2)‖ ≤ ε
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | K + 1, _, hlt => by
      classical simp only [newtonAlgorithmLoop] at hlt ⊢; split_ifs at hlt ⊢ with hres
      exacts [hres, newtonAlgorithmLoop_residual_le_of_lt A j ε α (Nat.lt_of_succ_lt_succ hlt)]

/-- Direct damped Newton algorithm with initial regauging and Euclidean residual stopping rule,
returning $(\lambda, x)$, $\|A x - \lambda x\|_2$, and the iteration count. -/
noncomputable def newtonAlgorithmRun {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (ε α : ℝ) (KMax : ℕ) (p₀ : ℍ[ℝ] × (n → ℍ[ℝ])) : (ℍ[ℝ] × (n → ℍ[ℝ])) × ℝ × ℕ :=
  let res := newtonAlgorithmLoop A j ε α KMax (p₀.1, regauge j p₀.2)
  (res.1, ‖WithLp.toLp 2 (eigenDefect A res.1.1 res.1.2)‖, res.2)

/-- Defining equation for `newtonAlgorithmRun`. -/
theorem newtonAlgorithmRun_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (ε α : ℝ) (KMax : ℕ) (p₀ : ℍ[ℝ] × (n → ℍ[ℝ])) :
    newtonAlgorithmRun A j ε α KMax p₀ =
      let res := newtonAlgorithmLoop A j ε α KMax (p₀.1, regauge j p₀.2)
      (res.1, ‖WithLp.toLp 2 (eigenDefect A res.1.1 res.1.2)‖, res.2) := (rfl)

@[simp, grind =] theorem newtonAlgorithmRun_residual_eq {n : Type*} [Fintype n]
    (A : Matrix n n ℍ[ℝ]) (j : n) (ε α : ℝ) (KMax : ℕ) (p₀ : ℍ[ℝ] × (n → ℍ[ℝ])) :
    (newtonAlgorithmRun A j ε α KMax p₀).2.1 =
      ‖WithLp.toLp 2 (eigenDefect A (newtonAlgorithmRun A j ε α KMax p₀).1.1
        (newtonAlgorithmRun A j ε α KMax p₀).1.2)‖ := (rfl)

/-- The iteration count of `newtonAlgorithmRun` never exceeds `KMax`. -/
theorem newtonAlgorithmRun_steps_le {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n)
    (ε α : ℝ) (KMax : ℕ) (p₀ : ℍ[ℝ] × (n → ℍ[ℝ])) :
    (newtonAlgorithmRun A j ε α KMax p₀).2.2 ≤ KMax :=
  newtonAlgorithmLoop_steps_le A j ε α KMax (p₀.1, regauge j p₀.2)

/-- Early-termination soundness of `newtonAlgorithmRun`: if step $k < K_{\max}$, the returned pair
satisfies $\|A x - \lambda x\|_2 \le \varepsilon$. -/
theorem newtonAlgorithmRun_residual_le_of_lt {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ])
    (j : n) (ε α : ℝ) (KMax : ℕ) (p₀ : ℍ[ℝ] × (n → ℍ[ℝ]))
    (hlt : (newtonAlgorithmRun A j ε α KMax p₀).2.2 < KMax) :
    ‖WithLp.toLp 2 (eigenDefect A (newtonAlgorithmRun A j ε α KMax p₀).1.1
      (newtonAlgorithmRun A j ε α KMax p₀).1.2)‖ ≤ ε :=
  newtonAlgorithmLoop_residual_le_of_lt A j ε α hlt

/-- At `KMax = 0`, `newtonAlgorithmRun` performs initial regauging and enforces $g_j(x) = 0$ and
$\mathrm{Re}(x_j) > 0$ whenever $(x_0)_j \neq 0$. -/
theorem newtonAlgorithmRun_zero_gauged {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) {j : n}
    (ε α : ℝ) {p₀ : ℍ[ℝ] × (n → ℍ[ℝ])} (hx₀ : p₀.2 j ≠ 0) :
    gaugeMap j (newtonAlgorithmRun A j ε α 0 p₀).1.2 = 0 ∧
      0 < ((newtonAlgorithmRun A j ε α 0 p₀).1.2 j).re :=
  ⟨gaugeMap_regauge hx₀, regauge_pivot_re_pos hx₀⟩

/-- One-step Newton decoupling on $A = \mathrm{diag}(\alpha, \beta)$ with $\alpha \neq \beta$:
$(\alpha, e_0)$ is a simple gauged left eigenpair at pivot $0$, the defect equals
$((\alpha - \lambda) x_0, (\beta - \lambda) x_1)^{\mathsf{T}}$, the second component decouples as
$(\beta - \lambda)\,\Delta x_1 - (\Delta\lambda) x_1 = -(\beta - \lambda) x_1$, and for
$\Delta\lambda = 0$ with $\lambda \neq \beta$ this is uniquely solved by $\Delta x_1 = -x_1$. -/
theorem ex_newton_shifted_diag {α β : ℝ} (hαβ : α ≠ β) (lam dlam : ℍ[ℝ])
    (x dx : Fin 2 → ℍ[ℝ]) :
    let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![(α : ℍ[ℝ]), (β : ℍ[ℝ])]
    IsSimpleGaugedLeftEigenpair A 0 (α : ℍ[ℝ]) (Pi.single 0 1) ∧
      eigenDefect A lam x = ![((α : ℍ[ℝ]) - lam) * x 0, ((β : ℍ[ℝ]) - lam) * x 1] ∧
      ((((A - Matrix.diagonal (fun _ ↦ lam)) *ᵥ dx - dlam • x : Fin 2 → ℍ[ℝ]) 1 =
          -eigenDefect A lam x 1) ↔
        ((β : ℍ[ℝ]) - lam) * dx 1 - dlam * x 1 = -(((β : ℍ[ℝ]) - lam) * x 1)) ∧
      (lam ≠ (β : ℍ[ℝ]) →
        (((β : ℍ[ℝ]) - lam) * dx 1 - (0 : ℍ[ℝ]) * x 1 = -(((β : ℍ[ℝ]) - lam) * x 1) ↔
          dx 1 = -x 1)) := by
  intro A; obtain ⟨hdef0, hinj⟩ := ex_newton_diag_two hαβ
  obtain ⟨heig, hg⟩ := (gaugedDefectMap_eq_zero_iff A 0 (α : ℍ[ℝ]) (Pi.single 0 1)).mp hdef0
  have hbij : Function.Bijective (gaugedJacobian A 0 ((α : ℍ[ℝ]), Pi.single 0 1)) := by
    rw [bijective_gaugedJacobian_iff_injective]; intro p₁ p₂ hp
    obtain ⟨h1, h2⟩ := hinj (p₁ - p₂).1 (p₁ - p₂).2 (by rw [map_sub, hp, sub_self])
    exact sub_eq_zero.mp (Prod.ext h1 h2)
  obtain ⟨hker, hrange⟩ := (gaugedJacobian_bijective_iff A 0 heig hg (by simp)).mp hbij
  refine ⟨⟨heig, hg, by simp, hker, hrange⟩, funext fun i ↦ by
    fin_cases i <;> simp [A, eigenDefect_apply, Matrix.mulVec, dotProduct, Matrix.diagonal,
      sub_mul], ?_, fun hlam ↦ ?_⟩
  · simp [A, eigenDefect_apply, Matrix.mulVec, dotProduct, Matrix.diagonal, sub_mul]
  · rw [zero_mul, sub_zero, ← mul_neg]
    exact ⟨mul_left_cancel₀ (sub_ne_zero.mpr hlam.symm), fun h ↦ by rw [h]⟩

/-! ### Local quadratic convergence of the regauged Newton iteration -/

private noncomputable def regaugePair {n : Type*} [Fintype n] (j : n)
    (p : ℍ[ℝ] × (n → ℍ[ℝ])) : ℍ[ℝ] × (n → ℍ[ℝ]) := (p.1, regauge j p.2)

private theorem contDiff_gaugedJacobian {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (j : n) :
    ContDiff ℝ (⊤ : ℕ∞) (gaugedJacobian A j) := by
  rw [show gaugedJacobian A j = fderiv ℝ (gaugedDefectMap A j) from
    funext fun p ↦ (fderiv_gaugedDefectMap A j p).symm]
  exact (contDiff_infty_iff_fderiv.mp (contDiff_gaugedDefectMap A j)).2

private theorem contDiffAt_unregaugedNewtonStep {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {j : n} {lamStar : ℍ[ℝ]} {xStar : n → ℍ[ℝ]}
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    ContDiffAt ℝ (⊤ : ℕ∞) (unregaugedNewtonStep A j) (lamStar, xStar) := by
  let zStar : ℍ[ℝ] × (n → ℍ[ℝ]) := (lamStar, xStar)
  have hinv : (gaugedJacobian A j zStar).IsInvertible :=
    isInvertible_of_bijective h.bijective_gaugedJacobian
  have hJ_inv : ContDiffAt ℝ (⊤ : ℕ∞) (fun p ↦ (gaugedJacobian A j p).inverse) zStar :=
    hinv.contDiffAt_map_inverse.comp zStar (contDiff_gaugedJacobian A j).contDiffAt
  have hrhs : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℍ[ℝ] × (n → ℍ[ℝ]) ↦ (eigenDefect A p.1 p.2, (0 : Fin 4 → ℝ))) := by
    simpa only [Function.comp_def, gaugedDefectMap_fst] using
      ((contDiff_fst.comp (contDiff_gaugedDefectMap A j)).prodMk
        (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ ↦ (0 : Fin 4 → ℝ)))
  exact contDiffAt_id.add (hJ_inv.clm_apply hrhs.contDiffAt).neg

private theorem contDiffAt_regaugePair {n : Type*} [Fintype n] {j : n}
    {p : ℍ[ℝ] × (n → ℍ[ℝ])} (hx : p.2 j ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (regaugePair j) p :=
  contDiffAt_fst.prodMk ((contDiffAt_regauge hx).comp p contDiffAt_snd)

private theorem contDiffAt_regaugedNewtonStep {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {j : n} {lamStar : ℍ[ℝ]} {xStar : n → ℍ[ℝ]}
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    ContDiffAt ℝ (⊤ : ℕ∞) (regaugedNewtonStep A j) (lamStar, xStar) := by
  have hx : (unregaugedNewtonStep A j (lamStar, xStar)).2 j ≠ 0 := by
    rw [unregaugedNewtonStep_def, newtonStepDelta_eq_zero_of_leftEigen A j h.mulVec_eq, add_zero]
    exact h.pivot_ne_zero
  exact (contDiffAt_regaugePair hx).comp (lamStar, xStar) (contDiffAt_unregaugedNewtonStep h)

private theorem fderiv_regaugedNewtonStep_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {j : n} {lamStar : ℍ[ℝ]} {xStar : n → ℍ[ℝ]}
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    fderiv ℝ (regaugedNewtonStep A j) (lamStar, xStar) = 0 := by
  let E := ℍ[ℝ] × (n → ℍ[ℝ]); let F := (n → ℍ[ℝ]) × (Fin 4 → ℝ)
  let zStar : E := (lamStar, xStar)
  have hinv : (gaugedJacobian A j zStar).IsInvertible :=
    isInvertible_of_bijective h.bijective_gaugedJacobian
  have hJ_inv_diff : DifferentiableAt ℝ (fun p ↦ (gaugedJacobian A j p).inverse) zStar :=
    (hinv.contDiffAt_map_inverse.comp zStar
      (contDiff_gaugedJacobian A j).contDiffAt).differentiableAt (by simp)
  let proj₁ : F →L[ℝ] F := (ContinuousLinearMap.fst ℝ (n → ℍ[ℝ]) (Fin 4 → ℝ)).prod 0
  have hrhs_fderiv :
      HasFDerivAt (fun p : E ↦ (eigenDefect A p.1 p.2, (0 : Fin 4 → ℝ)))
        (proj₁.comp (gaugedJacobian A j zStar)) zStar :=
    (proj₁.hasFDerivAt.comp zStar (hasFDerivAt_gaugedDefectMap A j zStar)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ Prod.ext (gaugedDefectMap_fst A j p).symm rfl)
  have hrhs_zero : (eigenDefect A zStar.1 zStar.2, (0 : Fin 4 → ℝ)) = 0 :=
    Prod.ext ((eigenDefect_eq_zero_iff A lamStar xStar).mpr h.mulVec_eq) rfl
  have hclm := hJ_inv_diff.hasFDerivAt.clm_apply hrhs_fderiv
  rw [hrhs_zero, map_zero, add_zero] at hclm
  have hunreg_fderiv : HasFDerivAt (unregaugedNewtonStep A j)
      (ContinuousLinearMap.id ℝ E -
        (gaugedJacobian A j zStar).inverse.comp (proj₁.comp (gaugedJacobian A j zStar))) zStar :=
    (hasFDerivAt_id zStar).add hclm.neg
  have hunreg_eq : unregaugedNewtonStep A j zStar = zStar := by
    rw [unregaugedNewtonStep_def, newtonStepDelta_eq_zero_of_leftEigen A j h.mulVec_eq, add_zero]
  have hreg_diff : DifferentiableAt ℝ (regauge j) xStar :=
    (contDiffAt_regauge h.pivot_ne_zero).differentiableAt (by simp)
  have hpair_fderiv : HasFDerivAt (regaugePair j)
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (n → ℍ[ℝ])).prod
        ((fderiv ℝ (regauge j) xStar).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (n → ℍ[ℝ]))))
      (unregaugedNewtonStep A j zStar) := by
    rw [hunreg_eq]
    exact hasFDerivAt_fst.prodMk (hreg_diff.hasFDerivAt.comp zStar hasFDerivAt_snd)
  have hcomp := hpair_fderiv.comp zStar hunreg_fderiv
  rw [show regaugePair j ∘ unregaugedNewtonStep A j = regaugedNewtonStep A j from rfl] at hcomp
  rw [hcomp.fderiv]; apply ContinuousLinearMap.ext; intro dp
  let w : E := (ContinuousLinearMap.id ℝ E -
    (gaugedJacobian A j zStar).inverse.comp (proj₁.comp (gaugedJacobian A j zStar))) dp
  have hJw : gaugedJacobian A j zStar w = (0, (gaugedJacobian A j zStar dp).2) := by
    change gaugedJacobian A j zStar
        (dp - (gaugedJacobian A j zStar).inverse ((gaugedJacobian A j zStar dp).1, 0)) = _
    rw [map_sub, hinv.self_apply_inverse]; ext : 1 <;> simp
  have hcore : (A - Matrix.diagonal (fun _ ↦ lamStar)) *ᵥ w.2 - w.1 • xStar = 0 := by
    have h1 := congr_arg Prod.fst hJw; rwa [gaugedJacobian_apply_diagonal] at h1
  have hw1 : w.1 = 0 := by
    by_contra hne; exact h.2.2.2.2 w.1 hne (mem_rightRange_iff.mpr ⟨w.2, sub_eq_zero.mp hcore⟩)
  rw [hw1, zero_smul, sub_zero] at hcore
  obtain ⟨q, hq⟩ := (h.2.2.2.1 w.2).mp hcore
  change (w.1, fderiv ℝ (regauge j) xStar w.2) = (0, 0)
  rw [hw1, hq, fderiv_regauge_op_smul_self h.pivot_ne_zero q]

private theorem isOpen_isUnit_newtonRealMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {j : n} {lamStar : ℍ[ℝ]} {xStar : n → ℍ[ℝ]}
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    IsOpen {p : ℍ[ℝ] × (n → ℍ[ℝ]) | IsUnit (newtonRealMatrix A j p.1 p.2)} := by
  let L₀ := gaugedJacobianEquiv h
  let T : (ℍ[ℝ] × (n → ℍ[ℝ])) → ((ℍ[ℝ] × (n → ℍ[ℝ])) →L[ℝ] (ℍ[ℝ] × (n → ℍ[ℝ]))) :=
    fun p ↦ (L₀.symm : _ →L[ℝ] _) ∘L gaugedJacobian A j p
  have hcont : Continuous T := (contDiff_const.clm_comp (contDiff_gaugedJacobian A j)).continuous
  have heq : {p : ℍ[ℝ] × (n → ℍ[ℝ]) | IsUnit (newtonRealMatrix A j p.1 p.2)} =
      T ⁻¹' {M | IsUnit M} := by
    ext p; change IsUnit (newtonRealMatrix A j p.1 p.2) ↔ IsUnit (T p)
    rw [isUnit_newtonRealMatrix_iff_bijective_gaugedJacobian]
    refine ⟨fun hbij ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · have hinv : (T p).IsInvertible := by
        dsimp [T]; rw [ContinuousLinearMap.isInvertible_equiv_comp]
        exact isInvertible_of_bijective hbij
      rcases hinv with ⟨e, he⟩; rw [← he]
      exact ((ContinuousLinearEquiv.unitsEquiv ℝ (ℍ[ℝ] × (n → ℍ[ℝ]))).symm e).isUnit
    · have hinvT : (T p).IsInvertible := by
        rw [← hu]; exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ (ℍ[ℝ] × (n → ℍ[ℝ])) u, rfl⟩
      dsimp [T] at hinvT; rw [ContinuousLinearMap.isInvertible_equiv_comp] at hinvT
      exact hinvT.bijective
  rw [heq]; exact Units.isOpen.preimage hcont

/-- Local quadratic convergence of the regauged Newton iteration around any simple gauged left
eigenpair $(\lambda_\star, x_\star)$. -/
theorem IsSimpleGaugedLeftEigenpair.exists_nhds_quadratic_convergence
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {j : n} {lamStar : ℍ[ℝ]} {xStar : n → ℍ[ℝ]}
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    ∃ (U : Set (ℍ[ℝ] × (n → ℍ[ℝ]))) (C : ℝ),
      IsOpen U ∧ (lamStar, xStar) ∈ U ∧ 0 < C ∧
      ∀ z₀ ∈ U, z₀.2 j ≠ 0 ∧
        (∀ k : ℕ, let zk := (regaugedNewtonStep A j)^[k] z₀
          zk ∈ U ∧ IsUnit (newtonRealMatrix A j zk.1 zk.2) ∧
            (zk.2 + (newtonStepDelta A j zk).2) j ≠ 0) ∧
        (∀ k : ℕ, 1 ≤ k →
          gaugeMap j ((regaugedNewtonStep A j)^[k] z₀).2 = 0 ∧
            0 < (((regaugedNewtonStep A j)^[k] z₀).2 j).re) ∧
        (∀ k : ℕ, ‖(regaugedNewtonStep A j)^[k + 1] z₀ - (lamStar, xStar)‖ ≤
          C * ‖(regaugedNewtonStep A j)^[k] z₀ - (lamStar, xStar)‖ ^ 2) ∧
        C * ‖z₀ - (lamStar, xStar)‖ < 1 ∧
        (∀ k : ℕ, ‖(regaugedNewtonStep A j)^[k] z₀ - (lamStar, xStar)‖ ≤
          C⁻¹ * (C * ‖z₀ - (lamStar, xStar)‖) ^ (2 ^ k)) ∧
        Filter.Tendsto (fun k ↦ (regaugedNewtonStep A j)^[k] z₀)
          Filter.atTop (nhds (lamStar, xStar)) := by
  let zStar : ℍ[ℝ] × (n → ℍ[ℝ]) := (lamStar, xStar); let Φ := regaugedNewtonStep A j
  have hΦ_fix : Φ zStar = zStar :=
    regaugedNewtonStep_eq_self A j h.mulVec_eq h.gaugeMap_eq_zero h.pivot_re_pos
  have hΦ_cd2 : ContDiffAt ℝ 2 Φ zStar := (contDiffAt_regaugedNewtonStep h).of_le (by simp)
  have hΦ_fderiv0 : fderiv ℝ Φ zStar = 0 := fderiv_regaugedNewtonStep_eq_zero h
  obtain ⟨K, t, ht_nhds, hLip⟩ :=
    (hΦ_cd2.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hev_diff : ∀ᶠ y in nhds zStar, DifferentiableAt ℝ Φ y :=
    (hΦ_cd2.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hO₁ : {p : ℍ[ℝ] × (n → ℍ[ℝ]) | p.2 j ≠ 0} ∈ nhds zStar :=
    (isOpen_compl_singleton.preimage ((continuous_apply j).comp continuous_snd)).mem_nhds
      h.pivot_ne_zero
  have hO₂ : {p : ℍ[ℝ] × (n → ℍ[ℝ]) | IsUnit (newtonRealMatrix A j p.1 p.2)} ∈ nhds zStar :=
    (isOpen_isUnit_newtonRealMatrix h).mem_nhds h.isUnit_newtonRealMatrix
  have hunreg_cont : ContinuousAt (fun p ↦ (unregaugedNewtonStep A j p).2 j) zStar :=
    ((continuous_apply j).comp continuous_snd).continuousAt.comp
      ((contDiffAt_unregaugedNewtonStep h).continuousAt)
  have hunreg_zStar : (unregaugedNewtonStep A j zStar).2 j ≠ 0 := by
    rw [unregaugedNewtonStep_def, newtonStepDelta_eq_zero_of_leftEigen A j h.mulVec_eq, add_zero]
    exact h.pivot_ne_zero
  have hO₃ : {p : ℍ[ℝ] × (n → ℍ[ℝ]) | (unregaugedNewtonStep A j p).2 j ≠ 0} ∈ nhds zStar :=
    hunreg_cont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hunreg_zStar)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem ht_nhds hev_diff) hO₁) hO₂) hO₃
  let C : ℝ := (K : ℝ) + 1; have hC_pos : 0 < C := by positivity
  let ρ : ℝ := min (r₁ / 2) (1 / (2 * C))
  have hρ_pos : 0 < ρ := lt_min (half_pos hr₁_pos) (div_pos one_pos (by positivity))
  have hρ_lt_r₁ : ρ < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
  have hCρ_le : C * ρ ≤ 1 / 2 := calc
    C * ρ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
    _ = 1 / 2 := by field_simp [hC_pos.ne']
  refine ⟨Metric.ball zStar ρ, C, Metric.isOpen_ball, Metric.mem_ball_self hρ_pos, hC_pos, ?_⟩
  have hquad_ball : ∀ y ∈ Metric.ball zStar ρ, ‖Φ y - zStar‖ ≤ C * ‖y - zStar‖ ^ 2 := by
    intro y hy; let R : ℝ := ‖y - zStar‖
    have hS_sub : Metric.closedBall zStar R ⊆ Metric.ball zStar r₁ :=
      Metric.closedBall_subset_ball (lt_trans (mem_ball_iff_norm.mp hy) hρ_lt_r₁)
    have hdiff_S : ∀ w ∈ Metric.closedBall zStar R, DifferentiableAt ℝ Φ w :=
      fun w hw ↦ (hr₁_sub (hS_sub hw)).1.1.1.2
    have hbound_S : ∀ w ∈ Metric.closedBall zStar R, ‖fderiv ℝ Φ w‖ ≤ C * R := fun w hw ↦ by
      have hlip_w := hLip.dist_le_mul w (hr₁_sub (hS_sub hw)).1.1.1.1
        zStar (hr₁_sub (Metric.mem_ball_self hr₁_pos)).1.1.1.1
      rw [dist_eq_norm, dist_eq_norm, hΦ_fderiv0, sub_zero] at hlip_w
      exact le_trans hlip_w
        (mul_le_mul (by simp [C]) (mem_closedBall_iff_norm.mp hw) (norm_nonneg _) hC_pos.le)
    simpa only [hΦ_fix, sq, mul_assoc, R] using Convex.norm_image_sub_le_of_norm_fderiv_le
      hdiff_S hbound_S (convex_closedBall zStar R) (Metric.mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.mpr le_rfl)
  have hmaps : ∀ y ∈ Metric.ball zStar ρ, Φ y ∈ Metric.ball zStar ρ := fun y hy ↦ by
    rw [mem_ball_iff_norm]; have hq := hquad_ball y hy; have hy_lt := mem_ball_iff_norm.mp hy
    by_cases hy0 : ‖y - zStar‖ = 0
    · rw [hy0] at hq; linarith [norm_nonneg (Φ y - zStar)]
    · have hy_pos : 0 < ‖y - zStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
      have hCy : C * ‖y - zStar‖ < 1 / 2 :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hy_lt hC_pos) hCρ_le
      calc ‖Φ y - zStar‖ ≤ (C * ‖y - zStar‖) * ‖y - zStar‖ := by simpa [sq, mul_assoc] using hq
        _ < (1 / 2) * ρ := mul_lt_mul'' hCy hy_lt (by positivity) hy_pos.le
        _ < ρ := by linarith
  intro z₀ hz₀
  have hzk_mem : ∀ k : ℕ, Φ^[k] z₀ ∈ Metric.ball zStar ρ := fun k ↦ by
    induction k with
    | zero => exact hz₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih
  have hstep_quad : ∀ k : ℕ, ‖Φ^[k + 1] z₀ - zStar‖ ≤ C * ‖Φ^[k] z₀ - zStar‖ ^ 2 := fun k ↦ by
    rw [Function.iterate_succ_apply']; exact hquad_ball _ (hzk_mem k)
  have hCz₀_lt : C * ‖z₀ - zStar‖ < 1 := by
    linarith [mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp hz₀) hC_pos]
  have hrate_mul : ∀ k : ℕ, C * ‖Φ^[k] z₀ - zStar‖ ≤ (C * ‖z₀ - zStar‖) ^ (2 ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hq := mul_le_mul_of_nonneg_left (hstep_quad k) hC_pos.le
      have hsq : C * (C * ‖Φ^[k] z₀ - zStar‖ ^ 2) = (C * ‖Φ^[k] z₀ - zStar‖) ^ 2 := by ring
      calc C * ‖Φ^[k + 1] z₀ - zStar‖ ≤ (C * ‖Φ^[k] z₀ - zStar‖) ^ 2 := by linarith
        _ ≤ ((C * ‖z₀ - zStar‖) ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
        _ = (C * ‖z₀ - zStar‖) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
  have hrate : ∀ k : ℕ, ‖Φ^[k] z₀ - zStar‖ ≤ C⁻¹ * (C * ‖z₀ - zStar‖) ^ (2 ^ k) := fun k ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hrate_mul k) (inv_nonneg.mpr hC_pos.le)
    rwa [inv_mul_cancel_left₀ hC_pos.ne'] at hmul
  have htendsto : Filter.Tendsto (fun k ↦ Φ^[k] z₀) Filter.atTop (nhds zStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow : Filter.Tendsto (fun k : ℕ ↦ (2 : ℕ) ^ k) Filter.atTop Filter.atTop :=
      StrictMono.tendsto_atTop fun _ _ hab ↦ Nat.pow_lt_pow_right (by norm_num) hab
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hrate ?_
    simpa using (tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hCz₀_lt).comp hpow))
  refine ⟨(hr₁_sub (Metric.ball_subset_ball hρ_lt_r₁.le hz₀)).1.1.2, fun k ↦ ?_, fun k hk ↦ ?_,
    hstep_quad, hCz₀_lt, hrate, htendsto⟩
  · have hk_r₁ := hr₁_sub (Metric.ball_subset_ball hρ_lt_r₁.le (hzk_mem k))
    exact ⟨hzk_mem k, hk_r₁.1.2, hk_r₁.2⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hm_r₁ := hr₁_sub (Metric.ball_subset_ball hρ_lt_r₁.le (hzk_mem m))
    rw [Function.iterate_succ_apply']
    exact ⟨gaugeMap_regauge hm_r₁.2, regauge_pivot_re_pos hm_r₁.2⟩

/-- Regauged-initialization local quadratic convergence (matching the direct Newton algorithm's
initial regauging step). -/
theorem IsSimpleGaugedLeftEigenpair.exists_nhds_regauged_quadratic_convergence
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {j : n} {lamStar : ℍ[ℝ]} {xStar : n → ℍ[ℝ]}
    (h : IsSimpleGaugedLeftEigenpair A j lamStar xStar) :
    ∃ (U₀ : Set (ℍ[ℝ] × (n → ℍ[ℝ]))) (C : ℝ),
      IsOpen U₀ ∧ (lamStar, xStar) ∈ U₀ ∧ 0 < C ∧
      ∀ p₀ ∈ U₀, p₀.2 j ≠ 0 ∧
        let z₀ := (p₀.1, regauge j p₀.2)
        (∀ k : ℕ, let zk := (regaugedNewtonStep A j)^[k] z₀
          IsUnit (newtonRealMatrix A j zk.1 zk.2) ∧ gaugeMap j zk.2 = 0 ∧ 0 < (zk.2 j).re) ∧
        (∀ k : ℕ, ‖(regaugedNewtonStep A j)^[k + 1] z₀ - (lamStar, xStar)‖ ≤
          C * ‖(regaugedNewtonStep A j)^[k] z₀ - (lamStar, xStar)‖ ^ 2) ∧
        C * ‖z₀ - (lamStar, xStar)‖ < 1 ∧
        (∀ k : ℕ, ‖(regaugedNewtonStep A j)^[k] z₀ - (lamStar, xStar)‖ ≤
          C⁻¹ * (C * ‖z₀ - (lamStar, xStar)‖) ^ (2 ^ k)) ∧
        Filter.Tendsto (fun k ↦ (regaugedNewtonStep A j)^[k] z₀)
          Filter.atTop (nhds (lamStar, xStar)) := by
  obtain ⟨U, C, hU_open, _, hC_pos, hU_conv⟩ := h.exists_nhds_quadratic_convergence
  let U₀ : Set (ℍ[ℝ] × (n → ℍ[ℝ])) := {p | p.2 j ≠ 0 ∧ regaugePair j p ∈ U}
  have hU₀_open : IsOpen U₀ := isOpen_iff_mem_nhds.mpr fun p ⟨hp_ne, hp_U⟩ ↦ Filter.inter_mem
    ((isOpen_compl_singleton.preimage ((continuous_apply j).comp continuous_snd)).mem_nhds hp_ne)
    ((contDiffAt_regaugePair hp_ne).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hp_U))
  refine ⟨U₀, C, hU₀_open, ⟨h.pivot_ne_zero, ?_⟩, hC_pos, fun p₀ ⟨hx₀_ne, hz₀_U⟩ ↦ ?_⟩
  · change (lamStar, regauge j xStar) ∈ U; rwa [h.regauge_eq]
  · obtain ⟨_, hunit, hgk, hquad, hClt, hrate, htend⟩ := hU_conv (p₀.1, regauge j p₀.2) hz₀_U
    refine ⟨hx₀_ne, fun k ↦ ⟨(hunit k).2.1, ?_⟩, hquad, hClt, hrate, htend⟩
    cases k with
    | zero => exact ⟨gaugeMap_regauge hx₀_ne, regauge_pivot_re_pos hx₀_ne⟩
    | succ k => exact hgk (k + 1) (Nat.succ_pos k)

/-! ### Non-isolated zeros, spherical eigenvalue continua, and source discrepancy counterexamples -/

/-- Non-isolated zeros imply Jacobian singularity: if $f : E \to F$ between finite-dimensional
real normed spaces is $C^1$ at $z_\star$, vanishes at $z_\star$, and $z_\star$ is an accumulation
point of $f^{-1}(\{0\})$, then `fderiv ℝ f zStar` is not bijective. -/
theorem not_bijective_fderiv_of_accPt_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {zStar : E}
    (hf : ContDiffAt ℝ 1 f zStar) (hz : f zStar = 0) (hacc : AccPt zStar (𝓟 (f ⁻¹' {0}))) :
    ¬ Function.Bijective (fderiv ℝ f zStar) := by
  intro hbij
  let e : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ f zStar).toLinearMap hbij).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt f (e : E →L[ℝ] F) zStar :=
    hf.hasStrictFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  obtain ⟨z, ⟨hz_inv, hz_zero⟩, hne⟩ :=
    accPt_iff_nhds.mp hacc {z | hstrict.localInverse f e zStar (f z) = z}
      hstrict.eventually_left_inverse
  refine hne ?_
  calc
    z = hstrict.localInverse f e zStar (f z) := hz_inv.symm
    _ = hstrict.localInverse f e zStar (f zStar) := by rw [Set.mem_preimage.mp hz_zero, hz]
    _ = zStar := hstrict.localInverse_apply_image

/-- Any non-isolated zero of `gaugedDefectMap A j` has non-bijective Fréchet Jacobian. -/
theorem not_bijective_gaugedJacobian_of_accPt_zero {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ])
    (j : n) {zStar : ℍ[ℝ] × (n → ℍ[ℝ])} (hz : gaugedDefectMap A j zStar = 0)
    (hacc : AccPt zStar (𝓟 (gaugedDefectMap A j ⁻¹' {0}))) :
    ¬ Function.Bijective (gaugedJacobian A j zStar) := by
  rw [← fderiv_gaugedDefectMap A j zStar]
  exact not_bijective_fderiv_of_accPt_zero
    ((contDiff_gaugedDefectMap A j).contDiffAt.of_le (by simp)) hz hacc

/-- Any non-isolated zero of `gaugedDefectMap A j` has singular real Newton block matrix. -/
theorem not_isUnit_newtonRealMatrix_of_accPt_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (j : n) {zStar : ℍ[ℝ] × (n → ℍ[ℝ])}
    (hz : gaugedDefectMap A j zStar = 0)
    (hacc : AccPt zStar (𝓟 (gaugedDefectMap A j ⁻¹' {0}))) :
    ¬ IsUnit (newtonRealMatrix A j zStar.1 zStar.2) := by
  rw [isUnit_newtonRealMatrix_iff_bijective_gaugedJacobian]
  exact not_bijective_gaugedJacobian_of_accPt_zero A j hz hacc

/-- Differentiable-curve kernel lemma: if $f(\gamma(t)) = 0$ near $0$, then
$Df(\gamma(0))[\dot\gamma(0)] = 0$, so $\dot\gamma(0) \neq 0$ forces non-injectivity of
$Df(\gamma(0))$. -/
theorem fderiv_apply_deriv_eq_zero_of_comp_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {γ : ℝ → E}
    (hf : DifferentiableAt ℝ f (γ 0)) (hγ : DifferentiableAt ℝ γ 0)
    (hzero : ∀ᶠ t in nhds (0 : ℝ), f (γ t) = 0) :
    fderiv ℝ f (γ 0) (deriv γ 0) = 0 ∧
      (deriv γ 0 ≠ 0 → ¬ Function.Injective (fderiv ℝ f (γ 0))) := by
  have heq : fderiv ℝ f (γ 0) (deriv γ 0) = 0 :=
    (hf.hasFDerivAt.comp_hasDerivAt 0 hγ.hasDerivAt).unique
      ((hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq hzero)
  exact ⟨heq, fun hne hinj ↦ hne (hinj (by rw [heq, map_zero]))⟩

/-- Skew-symmetric $2 \times 2$ quaternion matrix
$A = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ whose left spectrum is the unit pure-imaginary
$2$-sphere in $\mathbb{H}$. -/
def exSphericalMat : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![0, 1], ![-1, 0]]

/-- Defining equation for `exSphericalMat`. -/
theorem exSphericalMat_def :
    exSphericalMat = Matrix.of ![![(0 : ℍ[ℝ]), 1], ![-1, 0]] := (rfl)

@[simp, grind =] theorem exSphericalMat_zero_zero : exSphericalMat 0 0 = 0 := (rfl)
@[simp, grind =] theorem exSphericalMat_zero_one : exSphericalMat 0 1 = 1 := (rfl)
@[simp, grind =] theorem exSphericalMat_one_zero : exSphericalMat 1 0 = -1 := (rfl)
@[simp, grind =] theorem exSphericalMat_one_one : exSphericalMat 1 1 = 0 := (rfl)

private theorem quat_sq_eq_neg_one_iff {q : ℍ[ℝ]} : q * q = -1 ↔ q.re = 0 ∧ ‖q‖ = 1 := by
  refine ⟨fun hsq ↦ ?_, fun ⟨hre, hnorm⟩ ↦ ?_⟩
  · have hnorm : ‖q‖ = 1 := by
      have h1 : ‖q * q‖ = 1 := by rw [hsq, norm_neg, norm_one]
      rw [norm_mul, ← sq] at h1; nlinarith [norm_nonneg q]
    have hre : q.re = 0 := by
      by_contra hne
      have himI : q.re * q.imI + q.imI * q.re + q.imJ * q.imK - q.imK * q.imJ = 0 := by
        simpa using congr_arg QuaternionAlgebra.imI hsq
      have himJ : q.re * q.imJ - q.imI * q.imK + q.imJ * q.re + q.imK * q.imI = 0 := by
        simpa using congr_arg QuaternionAlgebra.imJ hsq
      have himK : q.re * q.imK + q.imI * q.imJ - q.imJ * q.imI + q.imK * q.re = 0 := by
        simpa using congr_arg QuaternionAlgebra.imK hsq
      have hre_sq : q.re * q.re - q.imI * q.imI - q.imJ * q.imJ - q.imK * q.imK = -1 := by
        simpa using congr_arg QuaternionAlgebra.re hsq
      have h2re : 2 * q.re ≠ 0 := mul_ne_zero two_ne_zero hne
      have hi0 := (mul_eq_zero.mp (show (2 * q.re) * q.imI = 0 by linarith)).resolve_left h2re
      have hj0 := (mul_eq_zero.mp (show (2 * q.re) * q.imJ = 0 by linarith)).resolve_left h2re
      have hk0 := (mul_eq_zero.mp (show (2 * q.re) * q.imK = 0 by linarith)).resolve_left h2re
      rw [hi0, hj0, hk0] at hre_sq; nlinarith [sq_nonneg q.re]
    exact ⟨hre, hnorm⟩
  · have hnsq : Quaternion.normSq q = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hnorm, mul_one]
    rw [Quaternion.normSq_def', hre] at hnsq; ext <;> simp [hre] <;> nlinarith

/-- The left eigenvalue set of `exSphericalMat` equals the unit pure-imaginary $2$-sphere
$\{q \in \mathbb{H} \mid \mathrm{Re}(q) = 0 \wedge \|q\| = 1\}$. -/
theorem exSphericalMat_leftSpectrum_eq_unit_im_sphere :
    {q : ℍ[ℝ] | ∃ x : Fin 2 → ℍ[ℝ], x ≠ 0 ∧ exSphericalMat *ᵥ x = q • x} =
      {q : ℍ[ℝ] | q.re = 0 ∧ ‖q‖ = 1} := by
  ext q; change (∃ x : Fin 2 → ℍ[ℝ], x ≠ 0 ∧ exSphericalMat *ᵥ x = q • x) ↔ q.re = 0 ∧ ‖q‖ = 1
  rw [← quat_sq_eq_neg_one_iff]
  refine ⟨fun ⟨x, hx, heig⟩ ↦ ?_, fun hsq ↦ ⟨![1, q], fun h0 ↦ one_ne_zero (congr_fun h0 0),
    funext fun i ↦ by fin_cases i <;> simp [Matrix.mulVec, dotProduct, hsq]⟩⟩
  have h0 : x 1 = q * x 0 := by simpa [Matrix.mulVec, dotProduct] using congr_fun heig 0
  have h1 : -x 0 = q * x 1 := by simpa [Matrix.mulVec, dotProduct] using congr_fun heig 1
  have hx0 : x 0 ≠ 0 := fun hz ↦ hx <| funext fun i ↦ by fin_cases i <;> simp [h0, hz]
  rw [h0, ← mul_assoc] at h1
  have hprod : (q * q + 1) * x 0 = 0 := by rw [add_mul, one_mul, ← h1, neg_add_cancel]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hprod).resolve_right hx0)

/-- Smooth circle of unit imaginary left eigenvalues
$\lambda(\theta) = \cos\theta\,\mathbf{i} + \sin\theta\,\mathbf{j}$ of `exSphericalMat`. -/
noncomputable def exSphericalLam (θ : ℝ) : ℍ[ℝ] := ⟨0, Real.cos θ, Real.sin θ, 0⟩

/-- Defining equation for `exSphericalLam`. -/
theorem exSphericalLam_def (θ : ℝ) : exSphericalLam θ = ⟨0, Real.cos θ, Real.sin θ, 0⟩ := (rfl)

/-- Smooth circle of positive-pivot gauged left eigenvectors
$x(\theta) = (\sqrt{2})^{-1} (1, \lambda(\theta))^{\mathsf{T}}$ for `exSphericalMat`. -/
noncomputable def exSphericalVec (θ : ℝ) : Fin 2 → ℍ[ℝ] :=
  (Real.sqrt 2)⁻¹ • ![(1 : ℍ[ℝ]), exSphericalLam θ]

/-- Defining equation for `exSphericalVec`. -/
theorem exSphericalVec_def (θ : ℝ) :
    exSphericalVec θ = (Real.sqrt 2)⁻¹ • ![(1 : ℍ[ℝ]), exSphericalLam θ] := (rfl)

/-- Basepoint left eigenvalue $\lambda_\star = \mathbf{i}$ in the spherical warning example. -/
def exSphericalLamStar : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
/-- Defining equation for `exSphericalLamStar`. -/
theorem exSphericalLamStar_def : exSphericalLamStar = ⟨0, 1, 0, 0⟩ := (rfl)

/-- Basepoint gauged left eigenvector $x_\star = (\sqrt{2})^{-1}(1, \mathbf{i})^{\mathsf{T}}$. -/
noncomputable def exSphericalVecStar : Fin 2 → ℍ[ℝ] :=
  (Real.sqrt 2)⁻¹ • ![(1 : ℍ[ℝ]), ⟨0, 1, 0, 0⟩]
/-- Defining equation for `exSphericalVecStar`. -/
theorem exSphericalVecStar_def :
    exSphericalVecStar = (Real.sqrt 2)⁻¹ • ![(1 : ℍ[ℝ]), ⟨0, 1, 0, 0⟩] := (rfl)

/-- Explicit nontrivial homogeneous Jacobian kernel vector
$(\Delta\lambda, \Delta x) = (\mathbf{j}, (\sqrt{2})^{-1}(0, \mathbf{j})^{\mathsf{T}})$. -/
noncomputable def exSphericalDelta : ℍ[ℝ] × (Fin 2 → ℍ[ℝ]) :=
  (⟨0, 0, 1, 0⟩, (Real.sqrt 2)⁻¹ • ![0, ⟨0, 0, 1, 0⟩])
/-- Defining equation for `exSphericalDelta`. -/
theorem exSphericalDelta_def :
    exSphericalDelta = (⟨0, 0, 1, 0⟩, (Real.sqrt 2)⁻¹ • ![0, ⟨0, 0, 1, 0⟩]) := (rfl)

@[simp, grind =] theorem exSphericalLam_zero : exSphericalLam 0 = exSphericalLamStar := by
  ext <;> simp [exSphericalLam, exSphericalLamStar]
@[simp, grind =] theorem exSphericalVec_zero : exSphericalVec 0 = exSphericalVecStar := by
  rw [exSphericalVec_def, exSphericalLam_zero, exSphericalLamStar_def, exSphericalVecStar_def]

/-- Every point $(\lambda(\theta), x(\theta))$ along the circle is an exact positive-pivot gauged
left eigenpair of `exSphericalMat`. -/
theorem exSpherical_gaugedDefectMap_eq_zero (θ : ℝ) :
    gaugedDefectMap exSphericalMat 0 (exSphericalLam θ, exSphericalVec θ) = 0 ∧
      0 < (exSphericalVec θ 0).re := by
  have hlam_sq : exSphericalLam θ * exSphericalLam θ = -1 := by
    have hcs := Real.cos_sq_add_sin_sq θ; ext <;> simp [exSphericalLam] <;> nlinarith
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heig : exSphericalMat *ᵥ exSphericalVec θ = exSphericalLam θ • exSphericalVec θ := by
    rw [exSphericalVec_def, Matrix.mulVec_smul, smul_comm (exSphericalLam θ) (Real.sqrt 2)⁻¹]
    congr 1; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, hlam_sq]
  have hg : gaugeMap 0 (exSphericalVec θ) = 0 := by
    ext a; refine Fin.cases ?_ (fun i ↦ ?_) a
    · simp only [gaugeMap_apply_zero, Fin.sum_univ_two, exSphericalVec_def, Pi.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Quaternion.normSq_smul, map_one, mul_one, Pi.zero_apply]
      have hlam_nsq : Quaternion.normSq (exSphericalLam θ) = 1 := by
        rw [Quaternion.normSq_def']; simpa [exSphericalLam, sq] using Real.cos_sq_add_sin_sq θ
      rw [hlam_nsq, mul_one, inv_pow, Real.sq_sqrt (by norm_num)]; ring
    · rw [gaugeMap_apply_succ]; fin_cases i <;> simp [exSphericalVec_def]
  refine ⟨(gaugedDefectMap_eq_zero_iff exSphericalMat 0 _ _).mpr ⟨heig, hg⟩, ?_⟩
  simp only [exSphericalVec_def, Pi.smul_apply, Matrix.cons_val_zero, Quaternion.re_smul,
    Quaternion.re_one, smul_eq_mul, mul_one, inv_pos]; exact hs2

private theorem exists_nearby_exSpherical_pair {U : Set (ℍ[ℝ] × (Fin 2 → ℍ[ℝ]))}
    (hU : U ∈ nhds (exSphericalLamStar, exSphericalVecStar)) :
    ∃ θ : ℝ, (exSphericalLam θ, exSphericalVec θ) ∈ U ∧
      (exSphericalLam θ, exSphericalVec θ) ≠ (exSphericalLamStar, exSphericalVecStar) := by
  let γ : ℝ → ℍ[ℝ] × (Fin 2 → ℍ[ℝ]) := fun θ ↦ (exSphericalLam θ, exSphericalVec θ)
  have hcont_lam : Continuous exSphericalLam := by
    have hI : Continuous (fun θ : ℝ ↦ Real.cos θ • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) +
        Real.sin θ • (⟨0, 0, 1, 0⟩ : ℍ[ℝ])) :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    exact hI.congr fun θ ↦ by ext <;> simp [exSphericalLam]
  have hcont_vec : Continuous exSphericalVec :=
    (continuous_const : Continuous fun _ : ℝ ↦ (Real.sqrt 2)⁻¹).smul
      (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_const, hcont_lam])
  have hU0 : U ∈ nhds (γ 0) := by
    rwa [show γ 0 = (exSphericalLamStar, exSphericalVecStar) from
      Prod.ext exSphericalLam_zero exSphericalVec_zero]
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhds_iff.mp ((hcont_lam.prodMk hcont_vec).continuousAt.preimage_mem_nhds hU0)
  let θ : ℝ := min (δ / 2) 1
  have hθ_pos : 0 < θ := lt_min (half_pos hδ_pos) one_pos
  have hθ_ball : θ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hθ_lt_pi : θ < Real.pi :=
    lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le one_lt_two Real.two_le_pi)
  refine ⟨θ, hδ_sub hθ_ball, fun heq ↦ ?_⟩
  have himJ := congr_arg (fun p : ℍ[ℝ] × (Fin 2 → ℍ[ℝ]) ↦ p.1.imJ) heq
  simp only [exSphericalLam_def, exSphericalLamStar_def] at himJ
  exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne' himJ

/-- The basepoint $(\mathbf{i}, (\sqrt{2})^{-1}(1, \mathbf{i})^{\mathsf{T}})$ is a non-isolated
zero of `gaugedDefectMap exSphericalMat 0`. -/
theorem exSpherical_accPt_zero :
    AccPt (exSphericalLamStar, exSphericalVecStar)
      (𝓟 (gaugedDefectMap exSphericalMat 0 ⁻¹' {0})) := by
  rw [accPt_iff_nhds]; intro U hU
  obtain ⟨θ, hθU, hne⟩ := exists_nearby_exSpherical_pair hU
  exact ⟨(exSphericalLam θ, exSphericalVec θ),
    ⟨hθU, (exSpherical_gaugedDefectMap_eq_zero θ).1⟩, hne⟩

/-- Spherical warning verification at $(\mathbf{i}, (\sqrt{2})^{-1}(1, \mathbf{i})^{\mathsf{T}})$:
`exSphericalDelta` is a nonzero element of $\ker(DF_0)$, so neither `gaugedJacobian` nor
`newtonRealMatrix` is invertible. -/
theorem ex_newton_spherical_warning :
    gaugedDefectMap exSphericalMat 0 (exSphericalLamStar, exSphericalVecStar) = 0 ∧
      0 < (exSphericalVecStar 0).re ∧ exSphericalDelta ≠ 0 ∧
      gaugedJacobian exSphericalMat 0 (exSphericalLamStar, exSphericalVecStar)
        exSphericalDelta = 0 ∧
      ¬ Function.Bijective
        (gaugedJacobian exSphericalMat 0 (exSphericalLamStar, exSphericalVecStar)) ∧
      ¬ IsUnit (newtonRealMatrix exSphericalMat 0 exSphericalLamStar exSphericalVecStar) := by
  have h0 := exSpherical_gaugedDefectMap_eq_zero 0
  rw [exSphericalLam_zero, exSphericalVec_zero] at h0
  have hne : exSphericalDelta ≠ 0 := fun hz ↦ by
    have h1 := congr_arg (fun p : ℍ[ℝ] × (Fin 2 → ℍ[ℝ]) ↦ p.1.imJ) hz
    norm_num [exSphericalDelta] at h1
  have hker : gaugedJacobian exSphericalMat 0 (exSphericalLamStar, exSphericalVecStar)
      exSphericalDelta = 0 := by
    rw [gaugedJacobian_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      linearizedGauge_eq_zero_iff]
    refine ⟨funext fun i ↦ ?_,
      by simp [exSphericalDelta_def, exSphericalVecStar_def, dotProduct, Fin.sum_univ_two],
      by ext i; fin_cases i <;> simp [exSphericalDelta_def]⟩
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
          exSphericalDelta_def, exSphericalLamStar_def, exSphericalVecStar_def,
          Matrix.mulVec_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, exSphericalMat_zero_zero,
          exSphericalMat_zero_one, exSphericalMat_one_zero, exSphericalMat_one_one]
       ext <;> simp)
  have hnot_bij : ¬ Function.Bijective
      (gaugedJacobian exSphericalMat 0 (exSphericalLamStar, exSphericalVecStar)) :=
    fun hbij ↦ hne (hbij.injective (by rw [hker, map_zero]))
  refine ⟨h0.1, h0.2, hne, hker, hnot_bij, ?_⟩
  rw [isUnit_newtonRealMatrix_iff_bijective_gaugedJacobian]; exact hnot_bij

/-- Counterexample to literal simplicity without left-line range exclusion: on `exSphericalMat`
at pivot $0$ and $(\mathbf{i}, (\sqrt{2})^{-1}(1, \mathbf{i})^{\mathsf{T}})$,
`IsLiteralSimpleGaugedLeftEigenpair` and $\mathrm{Re}((x_\star)_0) > 0$ hold, yet
$\mathbf{j} x_\star \in \mathrm{range}(A - \mathbf{i} I)$, the Newton Jacobian is singular, and
every neighborhood of $(\lambda_\star, x_\star)$ contains gauged eigenpairs $z_0 \neq
(\lambda_\star, x_\star)$ fixed by `regaugedNewtonStep` that fail to converge to
$(\lambda_\star, x_\star)$. -/
theorem errata_literal_simple_not_invertible_and_not_convergent :
    IsLiteralSimpleGaugedLeftEigenpair exSphericalMat 0 exSphericalLamStar exSphericalVecStar ∧
      0 < (exSphericalVecStar 0).re ∧
      (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) • exSphericalVecStar ∈
        rightRange (exSphericalMat - Matrix.diagonal (fun _ ↦ exSphericalLamStar)) ∧
      ¬ IsSimpleGaugedLeftEigenpair exSphericalMat 0 exSphericalLamStar exSphericalVecStar ∧
      ¬ IsUnit (newtonRealMatrix exSphericalMat 0 exSphericalLamStar exSphericalVecStar) ∧
      ∀ U ∈ nhds (exSphericalLamStar, exSphericalVecStar),
        ∃ z₀ ∈ U, z₀.2 0 ≠ 0 ∧ gaugedDefectMap exSphericalMat 0 z₀ = 0 ∧ 0 < (z₀.2 0).re ∧
          z₀ ≠ (exSphericalLamStar, exSphericalVecStar) ∧
          (∀ k : ℕ, (regaugedNewtonStep exSphericalMat 0)^[k] z₀ = z₀) ∧
          ¬ Filter.Tendsto (fun k ↦ (regaugedNewtonStep exSphericalMat 0)^[k] z₀)
            Filter.atTop (nhds (exSphericalLamStar, exSphericalVecStar)) := by
  obtain ⟨hdef0, hpos, _, hJker, _, hnot_unit⟩ := ex_newton_spherical_warning
  obtain ⟨heig, hg⟩ := (gaugedDefectMap_eq_zero_iff exSphericalMat 0 _ _).mp hdef0
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hxj : exSphericalVecStar 0 ≠ 0 := fun hz ↦ by
    have hre := hpos; rw [hz, Quaternion.re_zero] at hre; exact lt_irrefl 0 hre
  let M : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    exSphericalMat - Matrix.diagonal (fun _ ↦ exSphericalLamStar)
  have hker_M : ∀ v : Fin 2 → ℍ[ℝ],
      M *ᵥ v = 0 ↔ ∃ q : ℍ[ℝ], v = MulOpposite.op q • exSphericalVecStar := fun v ↦ by
    refine ⟨fun hv ↦ ?_, fun ⟨q, hq⟩ ↦ by
      rw [hq, mulVec_op_smul, shifted_mulVec_eq_zero_of_leftEigen heig, smul_zero]⟩
    have hv1_eq : v 1 = exSphericalLamStar * v 0 := eq_of_sub_eq_zero <| by
      have h0 := congr_fun hv 0; rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply] at h0
      simpa [Matrix.mulVec, dotProduct, Matrix.diagonal] using h0
    refine ⟨Real.sqrt 2 • v 0, funext fun k ↦ ?_⟩; fin_cases k
    · simp only [Fin.zero_eta, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        exSphericalVecStar_def, Matrix.cons_val_zero, Algebra.smul_mul_assoc, one_mul,
        smul_smul, inv_mul_cancel₀ hs2.ne', one_smul]
    · simp only [Fin.mk_one, hv1_eq, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, exSphericalVecStar_def, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, exSphericalLamStar_def, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hs2.ne', one_smul]
  have hnot_mem : exSphericalVecStar ∉ rightRange M := fun hmem ↦ by
    obtain ⟨w, hw⟩ := mem_rightRange_iff.mp hmem
    have hw0 : w 1 - exSphericalLamStar * w 0 = exSphericalVecStar 0 := by
      have h0 := congr_fun hw 0; rw [Matrix.sub_mulVec, Pi.sub_apply] at h0
      simpa [Matrix.mulVec, dotProduct, Matrix.diagonal] using h0
    have hw1 : -w 0 - exSphericalLamStar * w 1 = exSphericalVecStar 1 := by
      have h1 := congr_fun hw 1; rw [Matrix.sub_mulVec, Pi.sub_apply] at h1
      simpa [Matrix.mulVec, dotProduct, Matrix.diagonal] using h1
    have h_imI0 := congr_arg QuaternionAlgebra.imI hw0
    have h_re1 := congr_arg QuaternionAlgebra.re hw1
    have h_imI1 := congr_arg QuaternionAlgebra.imI hw1
    have h_re0 := congr_arg QuaternionAlgebra.re hw0
    simp [exSphericalLamStar_def, exSphericalVecStar_def] at h_imI0 h_re1 h_imI1 h_re0
    linarith [inv_pos.mpr hs2]
  have hj_mem : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) • exSphericalVecStar ∈ rightRange M := by
    refine mem_rightRange_iff.mpr ⟨exSphericalDelta.2, sub_eq_zero.mp ?_⟩
    have h1 := congr_arg Prod.fst hJker; rwa [gaugedJacobian_apply_diagonal] at h1
  refine ⟨⟨heig, hg, hxj, hker_M, hnot_mem⟩, hpos, hj_mem,
    fun hs ↦ hnot_unit hs.isUnit_newtonRealMatrix, hnot_unit, fun U hU ↦ ?_⟩
  obtain ⟨θ, hθU, hz₀_ne⟩ := exists_nearby_exSpherical_pair hU
  obtain ⟨hz₀_def, hz₀_pos⟩ := exSpherical_gaugedDefectMap_eq_zero θ
  obtain ⟨hz₀_eig, hz₀_g⟩ := (gaugedDefectMap_eq_zero_iff exSphericalMat 0 _ _).mp hz₀_def
  have hz₀_xj : exSphericalVec θ 0 ≠ 0 := fun h0 ↦ by
    have hp := hz₀_pos; rw [h0, Quaternion.re_zero] at hp; exact lt_irrefl 0 hp
  have hiter_fix : ∀ k : ℕ,
      (regaugedNewtonStep exSphericalMat 0)^[k] (exSphericalLam θ, exSphericalVec θ) =
        (exSphericalLam θ, exSphericalVec θ) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact regaugedNewtonStep_eq_self exSphericalMat 0 hz₀_eig hz₀_g hz₀_pos
  refine ⟨(exSphericalLam θ, exSphericalVec θ), hθU, hz₀_xj, hz₀_def, hz₀_pos, hz₀_ne,
    hiter_fix, fun htend ↦ hz₀_ne (tendsto_nhds_unique ?_ htend)⟩
  simpa only [hiter_fix] using tendsto_const_nhds

/-- Counterexample to negative-pivot convergence without positive-branch selection: on
$A = \mathrm{diag}(1, 2)$ at pivot $0$ and $(\lambda_\star, x_\star) =
(1, (-1, 0)^{\mathsf{T}})$, `IsLiteralSimpleGaugedLeftEigenpair` holds and `newtonRealMatrix` is
invertible, yet starting `regaugedNewtonStep` at $(1, x_\star)$ itself produces
$(1, (1, 0)^{\mathsf{T}}) \neq (1, x_\star)$ for every $k \ge 1$ and never converges to
$(1, x_\star)$, whereas $(1, (1, 0)^{\mathsf{T}})$ is a genuine `IsSimpleGaugedLeftEigenpair`. -/
theorem errata_negative_pivot_not_convergent :
    let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
      Matrix.diagonal ![((1 : ℝ) : ℍ[ℝ]), ((2 : ℝ) : ℍ[ℝ])]
    let xNeg : Fin 2 → ℍ[ℝ] := ![-1, 0]
    let xPos : Fin 2 → ℍ[ℝ] := ![1, 0]
    IsLiteralSimpleGaugedLeftEigenpair A 0 1 xNeg ∧ IsUnit (newtonRealMatrix A 0 1 xNeg) ∧
      (xNeg 0).re < 0 ∧ ¬ IsSimpleGaugedLeftEigenpair A 0 1 xNeg ∧
      IsSimpleGaugedLeftEigenpair A 0 1 xPos ∧
      (∀ k : ℕ, 1 ≤ k → (regaugedNewtonStep A 0)^[k] (1, xNeg) = (1, xPos)) ∧
      ¬ Filter.Tendsto (fun k ↦ (regaugedNewtonStep A 0)^[k] (1, xNeg))
        Filter.atTop (nhds (1, xNeg)) := by
  intro A xNeg xPos
  have hxPos_eq : xPos = Pi.single 0 1 := funext fun i ↦ by fin_cases i <;> simp [xPos]
  have hxNeg_eq : xNeg = -xPos := funext fun i ↦ by fin_cases i <;> simp [xNeg, xPos]
  have hSimplePos : IsSimpleGaugedLeftEigenpair A 0 1 xPos := by
    have hs := (ex_newton_shifted_diag (show (1 : ℝ) ≠ 2 by norm_num) 0 0 0 0).1
    rw [Quaternion.coe_one] at hs; rwa [← hxPos_eq] at hs
  have heig_neg : A *ᵥ xNeg = (1 : ℍ[ℝ]) • xNeg := by
    rw [hxNeg_eq, Matrix.mulVec_neg, hSimplePos.mulVec_eq, smul_neg]
  have hg_neg : gaugeMap 0 xNeg = 0 := by
    ext a; refine Fin.cases (by simp [xNeg, Fin.sum_univ_two]) (fun i ↦ ?_) a
    fin_cases i <;> simp [xNeg]
  have hre_neg : (xNeg 0).re < 0 := by simp [xNeg]
  have hxj_neg : xNeg 0 ≠ 0 := by simp [xNeg]
  have hker_neg : ∀ v : Fin 2 → ℍ[ℝ],
      (A - Matrix.diagonal (fun _ ↦ (1 : ℍ[ℝ]))) *ᵥ v = 0 ↔
        ∃ q : ℍ[ℝ], v = MulOpposite.op q • xNeg := fun v ↦ by
    rw [hSimplePos.2.2.2.1 v]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨-q, funext fun k ↦ by simp [hq, hxNeg_eq]⟩,
      fun ⟨q, hq⟩ ↦ ⟨-q, funext fun k ↦ by simp [hq, hxNeg_eq]⟩⟩
  have hrange_neg : ∀ mu : ℍ[ℝ], mu ≠ 0 →
      mu • xNeg ∉ rightRange (A - Matrix.diagonal (fun _ ↦ (1 : ℍ[ℝ]))) := fun mu hmu ↦ by
    rw [show mu • xNeg = (-mu) • xPos by rw [hxNeg_eq, smul_neg, neg_smul]]
    exact hSimplePos.2.2.2.2 (-mu) (neg_ne_zero.mpr hmu)
  have hstep_one : regaugedNewtonStep A 0 (1, xNeg) = (1, xPos) := by
    rw [regaugedNewtonStep_of_leftEigen A 0 heig_neg,
      regauge_eq_neg_of_pivot_re_neg hg_neg hre_neg, hxNeg_eq, neg_neg]
  have hstep_pos : regaugedNewtonStep A 0 (1, xPos) = (1, xPos) :=
    regaugedNewtonStep_eq_self A 0 hSimplePos.mulVec_eq hSimplePos.gaugeMap_eq_zero
      hSimplePos.pivot_re_pos
  have hiter : ∀ k : ℕ, 1 ≤ k → (regaugedNewtonStep A 0)^[k] (1, xNeg) = (1, xPos) := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
    induction m with
    | zero => simpa using hstep_one
    | succ m ih =>
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Function.iterate_succ_apply', ih, hstep_pos]
  refine ⟨⟨heig_neg, hg_neg, hxj_neg, hker_neg,
      by simpa only [one_smul] using hrange_neg 1 one_ne_zero⟩,
    (isUnit_newtonRealMatrix_iff A 0 heig_neg hg_neg hxj_neg).mpr ⟨hker_neg, hrange_neg⟩,
    hre_neg, fun hs ↦ by linarith [hs.pivot_re_pos, hre_neg], hSimplePos, hiter, fun htend ↦ ?_⟩
  have hev : (fun k : ℕ ↦ (regaugedNewtonStep A 0)^[k] (1, xNeg)) =ᶠ[Filter.atTop]
      fun _ ↦ ((1 : ℍ[ℝ]), xPos) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk using hiter k hk
  have heq : ((1 : ℍ[ℝ]), xPos) = (1, xNeg) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) htend
  have h0 := congr_arg (fun p : ℍ[ℝ] × (Fin 2 → ℍ[ℝ]) ↦ (p.2 0).re) heq
  norm_num [xPos, xNeg] at h0

end Papers.arxiv_2603_00018
