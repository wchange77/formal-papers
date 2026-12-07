module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliyu Muhammed Awwal, Poom Kumam, Hassan
   Mohammad, "Iterative algorithm with structured diagonal Hessian approximation for solving
   nonlinear least squares problems", arXiv:2002.01871v1, https://arxiv.org/abs/2002.01871v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_01871.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Structured Gradient/Hessian, Diagonal Least-Squares Lemma, and ASDH Method

Formalization of Sections 1 and 2 of Awwal, Kumam, and Mohammad (2020), *Iterative algorithm with
structured diagonal Hessian approximation for solving nonlinear least squares problems*
(`arXiv:2002.01871v1`):

- **Section 1 (Gradient and structured Hessian, Eqs. (1.1)–(1.3))**: component-sum representation
  `nlsObj_eq_sum_sq`, exact Fréchet derivative and gradient `hasGradientAt_nlsObj`
  (`∇ f(x) = J(x)ᵀ F(x) = ∑_{i=1}^m F_i(x) ∇ F_i(x)`), and exact structured Hessian
  `fderiv_nlsGrad` (`∇² f(x) = J(x)ᵀ J(x) + C(x)`) together with symmetry `nlsHessian_isSymm`.
- **Section 2 (Structured secant equation, Lemma 2.1, safeguarding, and Remark A)**:
  first-order Taylor secant remainders `isLittleO_nlsSecondHessian_secant` and
  `isLittleO_nlsHessian_secant` (Eqs. (2.4)–(2.6)), closed-form nonnegative diagonal least-squares
  optimality and uniqueness `nonnegDiagLS_spec` / `nonnegDiagLS_unique` (Lemma 2.1, Eq. (2.9)),
  sign-matching safeguards `safeguardYHat_div_pos` / `safeguardYBar_div_pos` (Eqs. (2.12)–(2.15)),
  spectral bounds `asdhDiag_mem_Icc` (Eq. (2.18)), positive definiteness `asdhHessian_posDef`,
  descent direction properties, finite Armijo backtracking termination `exists_asdh_backtrack`,
  iteration invariants `asdhRun_obj_le_P_and_armijo`, and Zhang–Hager nonmonotone line-search
  identities `asdhRun_P_convex_comb_range`, `asdhRun_PQ_of_eta_zero`, and `asdhRun_PQ_of_eta_one`
  (Remark A(i)–(iii)).
-/

namespace Papers.arxiv_2002_01871

open Filter Set
open scoped InnerProductSpace Matrix Topology

public section

noncomputable section

/-! ### Section 1: Objective, Gradient, and Structured Hessian (Eqs. (1.1)–(1.3)) -/

section ObjectiveCalculus

/-- Component-sum identity `f(x) = (1 / 2) ∑_{i=1}^m [F_i(x)]²` (Section 1, Eq. (1.1)). -/
theorem nlsObj_eq_sum_sq {m n : ℕ} (prob : NLSProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    nlsObj prob x = (1 / 2 : ℝ) * ∑ i : Fin m, (prob.F x i) ^ 2 := by
  rw [nlsObj_def, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma contDiff_component {m n : ℕ} (prob : NLSProblem m n) (i : Fin m) :
    ContDiff ℝ 2 fun z ↦ prob.F z i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp prob.contDiff_F

/-- Each residual component `F_i : ℝⁿ → ℝ` is Fréchet differentiable everywhere. -/
theorem differentiable_nlsComponent {m n : ℕ} (prob : NLSProblem m n) (i : Fin m) :
    Differentiable ℝ fun z ↦ prob.F z i :=
  (contDiff_component prob i).differentiable (by norm_num)

/-- Each Jacobian entry `x ↦ J(x)_{i, j}` is Fréchet differentiable everywhere. -/
theorem differentiable_nlsJacobian_entry {m n : ℕ} (prob : NLSProblem m n)
    (i : Fin m) (j : Fin n) :
    Differentiable ℝ fun z ↦ nlsJacobian prob z i j := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ fun z ↦ prob.F z i) :=
    (contDiff_component prob i).fderiv_right (m := 1) (by norm_num)
  have happly : ContDiff ℝ 1
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘
        (fderiv ℝ fun w ↦ prob.F w i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp hf1
  exact happly.differentiable (by norm_num)

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v j • EuclideanSpace.single j 1 := by
  ext k
  simp [Pi.single_apply]

private lemma euclideanSpace_norm_le_sum {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ≤ ∑ j : Fin n, ‖z j‖ := by
  conv_lhs => rw [euclideanSpace_eq_sum_single z]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hsingle : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
    have hsq : ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    nlinarith [norm_nonneg (EuclideanSpace.single j (1 : ℝ))]
  rw [norm_smul, hsingle, mul_one]

private lemma fderiv_component_apply {m n : ℕ} (prob : NLSProblem m n)
    (x v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    fderiv ℝ (fun z ↦ prob.F z i) x v = ∑ j : Fin n, nlsJacobian prob x i j * v j := by
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, nlsJacobian_apply]

/-- Exact Fréchet derivative of `f(x) = (1 / 2) ‖F(x)‖²` via `g(x) = J(x)ᵀ F(x)` (Eq. (1.2)). -/
theorem hasFDerivAt_nlsObj {m n : ℕ} (prob : NLSProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (nlsObj prob) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (nlsGrad prob x)) x := by
  have hterm : ∀ i : Fin m, HasFDerivAt (fun z ↦ (prob.F z i) ^ 2)
      ((2 * prob.F x i) • fderiv ℝ (fun z ↦ prob.F z i) x) x := fun i ↦ by
    change HasFDerivAt ((fun t : ℝ ↦ t ^ 2) ∘ fun z ↦ prob.F z i)
      ((2 * prob.F x i) • fderiv ℝ (fun z ↦ prob.F z i) x) x
    simpa [Nat.cast_ofNat, mul_comm, mul_assoc] using
      (hasDerivAt_pow 2 (prob.F x i)).comp_hasFDerivAt x
        (differentiable_nlsComponent prob i x).hasFDerivAt
  have hsum : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ∑ i : Fin m, (prob.F z i) ^ 2)
      ((1 / 2 : ℝ) • ∑ i : Fin m, (2 * prob.F x i) • fderiv ℝ (fun z ↦ prob.F z i) x) x :=
    (HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_mul (1 / 2 : ℝ)
  have heq : (fun z ↦ (1 / 2 : ℝ) * ∑ i : Fin m, (prob.F z i) ^ 2) = nlsObj prob :=
    funext fun z ↦ (nlsObj_eq_sum_sq prob z).symm
  rw [heq] at hsum
  convert hsum using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, nlsGrad_apply, smul_apply, sum_apply, smul_eq_mul,
    fderiv_component_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact Hilbert-space gradient `∇ f(x) = J(x)ᵀ F(x)` of `f(x) = (1 / 2) ‖F(x)‖²` (Eq. (1.2)). -/
theorem hasGradientAt_nlsObj {m n : ℕ} (prob : NLSProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (nlsObj prob) (nlsGrad prob x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_nlsObj prob x

/-- Pointwise differentiability of `nlsObj prob`. -/
theorem differentiableAt_nlsObj {m n : ℕ} (prob : NLSProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (nlsObj prob) x :=
  (hasFDerivAt_nlsObj prob x).differentiableAt

/-- Global differentiability of `nlsObj prob`. -/
theorem differentiable_nlsObj {m n : ℕ} (prob : NLSProblem m n) :
    Differentiable ℝ (nlsObj prob) :=
  fun x ↦ differentiableAt_nlsObj prob x

/-- `fderiv ℝ (nlsObj prob) x` equals `toDual (nlsGrad prob x)`. -/
theorem fderiv_nlsObj {m n : ℕ} (prob : NLSProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (nlsObj prob) x = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (nlsGrad prob x) :=
  (hasFDerivAt_nlsObj prob x).fderiv

/-- `gradient (nlsObj prob) x = nlsGrad prob x` (Eq. (1.2)). -/
theorem gradient_nlsObj {m n : ℕ} (prob : NLSProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (nlsObj prob) x = nlsGrad prob x :=
  (hasGradientAt_nlsObj prob x).gradient

/-- Component-gradient expansion `g(x) = ∑_{i=1}^m F_i(x) ∇ F_i(x)` (Eq. (1.2)). -/
theorem nlsGrad_eq_sum_gradient {m n : ℕ} (prob : NLSProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) :
    nlsGrad prob x = ∑ i : Fin m, prob.F x i • gradient (fun z ↦ prob.F z i) x := by
  apply ext_inner_right ℝ
  intro v
  have hgrad_i : ∀ i : Fin m, ∀ j : Fin n,
      gradient (fun z ↦ prob.F z i) x j = nlsJacobian prob x i j := fun i j ↦ by
    have hinner : inner ℝ (gradient (fun z ↦ prob.F z i) x) (EuclideanSpace.single j 1) =
        fderiv ℝ (fun z ↦ prob.F z i) x (EuclideanSpace.single j 1) := by
      rw [(differentiable_nlsComponent prob i x).hasGradientAt.hasFDerivAt.fderiv,
        InnerProductSpace.toDual_apply_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [dotProduct, Pi.single_apply, nlsJacobian_apply] using hinner
  rw [sum_inner]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, nlsGrad_apply,
    PiLp.smul_apply, smul_eq_mul, hgrad_i, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Right-hand directional derivative of `t ↦ f(x + t • d)` at `t = 0` is `⟪g(x), d⟫`. -/
theorem hasDerivWithinAt_nlsObj_line {m n : ℕ} (prob : NLSProblem m n)
    (x d : EuclideanSpace ℝ (Fin n)) :
    HasDerivWithinAt (fun t : ℝ ↦ nlsObj prob (x + t • d))
      (inner ℝ (nlsGrad prob x) d) (Ici 0) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ nlsObj prob (x + t • d))
      (inner ℝ (nlsGrad prob x) d) 0 := by
    change HasDerivAt ((nlsObj prob) ∘ fun t : ℝ ↦ x + t • d) (inner ℝ (nlsGrad prob x) d) 0
    simpa [InnerProductSpace.toDual_apply_apply] using
      (hasFDerivAt_nlsObj prob (x + (0 : ℝ) • d)).comp_hasDerivAt 0 hline
  exact hcomp.hasDerivWithinAt

/-- Entrywise expansion of `H(x) = J(x)ᵀ J(x) + C(x)` (Section 1, Eq. (1.3)). -/
theorem nlsHessian_apply {m n : ℕ} (prob : NLSProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    nlsHessian prob x j k =
      (∑ i : Fin m, nlsJacobian prob x i j * nlsJacobian prob x i k) +
        nlsSecondHessian prob x j k := by
  rw [nlsHessian_def, Matrix.add_apply, Matrix.mul_apply]
  simp [Matrix.transpose_apply]

/-- The `(j, k)`-entry of the derivative of `g(x)` equals `H(x)_{j, k}` (Eq. (1.3)). -/
theorem fderiv_nlsGrad_entry {m n : ℕ} (prob : NLSProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    fderiv ℝ (fun z ↦ nlsGrad prob z j) x (EuclideanSpace.single k 1) = nlsHessian prob x j k := by
  have hterm : ∀ i : Fin m, HasFDerivAt (fun z ↦ nlsJacobian prob z i j * prob.F z i)
      (nlsJacobian prob x i j • fderiv ℝ (fun z ↦ prob.F z i) x +
        prob.F x i • fderiv ℝ (fun z ↦ nlsJacobian prob z i j) x) x := fun i ↦
    ((differentiable_nlsJacobian_entry prob i j x).hasFDerivAt).mul
      ((differentiable_nlsComponent prob i x).hasFDerivAt)
  have hsum : HasFDerivAt (fun z ↦ nlsGrad prob z j)
      (∑ i : Fin m, (nlsJacobian prob x i j • fderiv ℝ (fun z ↦ prob.F z i) x +
        prob.F x i • fderiv ℝ (fun z ↦ nlsJacobian prob z i j) x)) x := by
    have heq : (fun z ↦ nlsGrad prob z j) =
        fun z ↦ ∑ i : Fin m, nlsJacobian prob z i j * prob.F z i :=
      funext fun z ↦ nlsGrad_apply prob z j
    rw [heq]
    exact HasFDerivAt.fun_sum fun i _ ↦ hterm i
  rw [hsum.fderiv]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    nlsHessian_apply, nlsSecondHessian_apply, nlsJacobian_apply]

private lemma differentiableAt_nlsGrad {m n : ℕ} (prob : NLSProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (nlsGrad prob) x := by
  have hcoord : DifferentiableAt ℝ (fun z (j : Fin n) ↦ nlsGrad prob z j) x :=
    differentiableAt_pi.mpr fun j ↦ by
      have heq : (fun z ↦ nlsGrad prob z j) =
          fun z ↦ ∑ i : Fin m, nlsJacobian prob z i j * prob.F z i :=
        funext fun z ↦ nlsGrad_apply prob z j
      rw [heq]
      exact DifferentiableAt.fun_sum fun i _ ↦
        (differentiable_nlsJacobian_entry prob i j x).mul (differentiable_nlsComponent prob i x)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.differentiableAt.comp x hcoord

/-- Full Fréchet derivative of `g(x)` is `v ↦ H(x) v` with `H(x) = J(x)ᵀ J(x) + C(x)`
(Eq. (1.3)). -/
theorem fderiv_nlsGrad {m n : ℕ} (prob : NLSProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (nlsGrad prob) x =
      (Matrix.toEuclideanLin (nlsHessian prob x)).toContinuousLinearMap := by
  have hg_diff : DifferentiableAt ℝ (nlsGrad prob) x := differentiableAt_nlsGrad prob x
  ext v j
  have hproj : ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
      (fderiv ℝ (nlsGrad prob) x)) v = fderiv ℝ (fun z ↦ nlsGrad prob z j) x v := by
    rw [← ((EuclideanSpace.proj j).hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv]
    rfl
  change ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
    (fderiv ℝ (nlsGrad prob) x)) v = ((nlsHessian prob x).mulVec fun k ↦ v k) j
  rw [hproj]
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, fderiv_nlsGrad_entry, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Symmetry of the structured Hessian `H(x) = J(x)ᵀ J(x) + C(x)`. -/
theorem nlsHessian_isSymm {m n : ℕ} (prob : NLSProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    (nlsHessian prob x).IsSymm := by
  ext j k
  rw [Matrix.transpose_apply]
  have hf2 : ContDiff ℝ 2 (nlsObj prob) := by
    have heq : nlsObj prob = fun z ↦ (1 / 2 : ℝ) * ∑ i : Fin m, (prob.F z i) ^ 2 :=
      funext fun z ↦ nlsObj_eq_sum_sq prob z
    rw [heq]
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦ (contDiff_component prob i).pow 2)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
  have hfd_eq : fderiv ℝ (nlsObj prob) = fun z ↦ L (nlsGrad prob z) :=
    funext fun z ↦ fderiv_nlsObj prob z
  have hsecond : fderiv ℝ (fderiv ℝ (nlsObj prob)) x = L.comp (fderiv ℝ (nlsGrad prob) x) := by
    rw [hfd_eq]
    exact (L.hasFDerivAt.comp x (differentiableAt_nlsGrad prob x).hasFDerivAt).fderiv
  have hsymm := (hf2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  rw [hsecond] at hsymm
  simp only [ContinuousLinearMap.comp_apply] at hsymm
  have heval : ∀ a b : Fin n,
      L (fderiv ℝ (nlsGrad prob) x (EuclideanSpace.single a 1))
        (EuclideanSpace.single b 1) = nlsHessian prob x b a := fun a b ↦ by
    change inner ℝ (fderiv ℝ (nlsGrad prob) x (EuclideanSpace.single a 1))
      (EuclideanSpace.single b 1) = _
    rw [fderiv_nlsGrad, EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ r : Fin n, (EuclideanSpace.single b 1) r *
      ((nlsHessian prob x).mulVec fun c ↦ (EuclideanSpace.single a 1) c) r = _
    simp [Matrix.mulVec, dotProduct]
  rw [heval, heval] at hsymm
  exact hsymm

end ObjectiveCalculus

/-! ### Section 2: Structured Secant Remainder, Lemma 2.1, Safeguarding, and Remark A -/

section SecantAndLemma1

/-- First-order Taylor secant approximation `C(x_k) s_{k-1} = ȳ_{k-1} + o(‖s_{k-1}‖)` for the
second-order Hessian term as `x_{k-1} → x_k` (Section 2, Eq. (2.4)). -/
theorem isLittleO_nlsSecondHessian_secant {m n : ℕ} (prob : NLSProblem m n)
    (xCurr : EuclideanSpace ℝ (Fin n)) :
    (fun xPrev : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 ((nlsSecondHessian prob xCurr).mulVec fun k ↦ xCurr k - xPrev k) -
        yBar prob xPrev xCurr) =o[𝓝 xCurr] fun xPrev ↦ xPrev - xCurr := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcoord : ∀ j : Fin n, ∀ᶠ xPrev in 𝓝 xCurr,
      ‖((nlsSecondHessian prob xCurr).mulVec fun k ↦ xCurr k - xPrev k) j -
          yBar prob xPrev xCurr j‖ ≤ (c / (n + 1 : ℝ)) * ‖xPrev - xCurr‖ := fun j ↦ by
    have hterm : ∀ i : Fin m, ∀ᶠ xPrev in 𝓝 xCurr,
        ‖prob.F xCurr i * ((∑ k : Fin n,
          fderiv ℝ (fun z ↦ nlsJacobian prob z i j) xCurr (EuclideanSpace.single k 1) *
            (xCurr k - xPrev k)) - (nlsJacobian prob xCurr i j - nlsJacobian prob xPrev i j))‖ ≤
          (c / ((n + 1 : ℝ) * (m + 1 : ℝ))) * ‖xPrev - xCurr‖ := fun i ↦ by
      have ho := ((differentiable_nlsJacobian_entry prob i j xCurr).hasFDerivAt).isLittleO
      rw [Asymptotics.isLittleO_iff] at ho
      have hc' : 0 < c / ((n + 1 : ℝ) * (m + 1 : ℝ) * (|prob.F xCurr i| + 1)) := by positivity
      filter_upwards [ho hc'] with xPrev hxPrev
      have hlin : fderiv ℝ (fun z ↦ nlsJacobian prob z i j) xCurr (xPrev - xCurr) =
          -∑ k : Fin n, fderiv ℝ (fun z ↦ nlsJacobian prob z i j) xCurr
            (EuclideanSpace.single k 1) * (xCurr k - xPrev k) := by
        have hdiff : xPrev - xCurr =
            -∑ k : Fin n, (xCurr k - xPrev k) • EuclideanSpace.single k 1 := by
          ext r
          simp [Pi.single_apply]
        rw [hdiff, map_neg, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      have habs_diff : |(∑ k : Fin n,
          fderiv ℝ (fun z ↦ nlsJacobian prob z i j) xCurr (EuclideanSpace.single k 1) *
            (xCurr k - xPrev k)) - (nlsJacobian prob xCurr i j - nlsJacobian prob xPrev i j)| =
          ‖nlsJacobian prob xPrev i j - nlsJacobian prob xCurr i j -
            fderiv ℝ (fun z ↦ nlsJacobian prob z i j) xCurr (xPrev - xCurr)‖ := by
        rw [hlin, Real.norm_eq_abs]
        congr 1
        ring
      rw [Real.norm_eq_abs, abs_mul, habs_diff]
      calc |prob.F xCurr i| *
            ‖nlsJacobian prob xPrev i j - nlsJacobian prob xCurr i j -
              fderiv ℝ (fun z ↦ nlsJacobian prob z i j) xCurr (xPrev - xCurr)‖
          ≤ (|prob.F xCurr i| + 1) *
              ((c / ((n + 1 : ℝ) * (m + 1 : ℝ) * (|prob.F xCurr i| + 1))) * ‖xPrev - xCurr‖) :=
            mul_le_mul (by linarith [abs_nonneg (prob.F xCurr i)]) hxPrev
              (norm_nonneg _) (by positivity)
        _ = (c / ((n + 1 : ℝ) * (m + 1 : ℝ))) * ‖xPrev - xCurr‖ := by
            have hne : |prob.F xCurr i| + 1 ≠ 0 := by positivity
            field_simp [hne]
    filter_upwards [eventually_all.mpr hterm] with xPrev hxPrev
    have hdiff_j : ((nlsSecondHessian prob xCurr).mulVec fun k ↦ xCurr k - xPrev k) j -
        yBar prob xPrev xCurr j =
        ∑ i : Fin m, prob.F xCurr i * ((∑ k : Fin n,
          fderiv ℝ (fun z ↦ nlsJacobian prob z i j) xCurr (EuclideanSpace.single k 1) *
            (xCurr k - xPrev k)) - (nlsJacobian prob xCurr i j - nlsJacobian prob xPrev i j)) := by
      simp only [Matrix.mulVec, dotProduct, nlsSecondHessian_apply, yBar_apply,
        Matrix.sub_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · ring
    rw [hdiff_j]
    calc ‖∑ i : Fin m, prob.F xCurr i * ((∑ k : Fin n,
            fderiv ℝ (fun z ↦ nlsJacobian prob z i j) xCurr (EuclideanSpace.single k 1) *
              (xCurr k - xPrev k)) - (nlsJacobian prob xCurr i j - nlsJacobian prob xPrev i j))‖
        ≤ ∑ i : Fin m, ‖prob.F xCurr i * ((∑ k : Fin n,
            fderiv ℝ (fun z ↦ nlsJacobian prob z i j) xCurr (EuclideanSpace.single k 1) *
              (xCurr k - xPrev k)) - (nlsJacobian prob xCurr i j - nlsJacobian prob xPrev i j))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, (c / ((n + 1 : ℝ) * (m + 1 : ℝ))) * ‖xPrev - xCurr‖ :=
          Finset.sum_le_sum fun i _ ↦ hxPrev i
      _ = (m : ℝ) * ((c / ((n + 1 : ℝ) * (m + 1 : ℝ))) * ‖xPrev - xCurr‖) := by simp
      _ ≤ (m + 1 : ℝ) * ((c / ((n + 1 : ℝ) * (m + 1 : ℝ))) * ‖xPrev - xCurr‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (c / (n + 1 : ℝ)) * ‖xPrev - xCurr‖ := by
          have hm : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hm]
  filter_upwards [eventually_all.mpr hcoord] with xPrev hxPrev
  calc ‖WithLp.toLp 2 ((nlsSecondHessian prob xCurr).mulVec fun k ↦ xCurr k - xPrev k) -
          yBar prob xPrev xCurr‖
      ≤ ∑ j : Fin n, ‖(WithLp.toLp 2 ((nlsSecondHessian prob xCurr).mulVec
            fun k ↦ xCurr k - xPrev k) - yBar prob xPrev xCurr) j‖ :=
        euclideanSpace_norm_le_sum _
    _ ≤ ∑ _j : Fin n, (c / (n + 1 : ℝ)) * ‖xPrev - xCurr‖ :=
        Finset.sum_le_sum fun j _ ↦ hxPrev j
    _ = (n : ℝ) * ((c / (n + 1 : ℝ)) * ‖xPrev - xCurr‖) := by simp
    _ ≤ (n + 1 : ℝ) * ((c / (n + 1 : ℝ)) * ‖xPrev - xCurr‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = c * ‖xPrev - xCurr‖ := by
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn]

/-- First-order Taylor secant approximation `H(x_k) s_{k-1} = ŷ_{k-1} + ȳ_{k-1} + o(‖s_{k-1}‖)`
for the full structured Hessian as `x_{k-1} → x_k` (Section 2, Eq. (2.5)). -/
theorem isLittleO_nlsHessian_secant {m n : ℕ} (prob : NLSProblem m n)
    (xCurr : EuclideanSpace ℝ (Fin n)) :
    (fun xPrev : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 ((nlsHessian prob xCurr).mulVec fun k ↦ xCurr k - xPrev k) -
        (yHat prob xPrev xCurr + yBar prob xPrev xCurr)) =o[𝓝 xCurr] fun xPrev ↦ xPrev - xCurr := by
  have heq : (fun xPrev : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 ((nlsHessian prob xCurr).mulVec fun k ↦ xCurr k - xPrev k) -
        (yHat prob xPrev xCurr + yBar prob xPrev xCurr)) =
      fun xPrev ↦ WithLp.toLp 2 ((nlsSecondHessian prob xCurr).mulVec fun k ↦ xCurr k - xPrev k) -
        yBar prob xPrev xCurr := by
    ext xPrev j
    simp [nlsHessian_def, Matrix.add_mulVec, yHat_apply, yBar_apply]
  rw [heq]
  exact isLittleO_nlsSecondHessian_secant prob xCurr

/-- Nonnegativity of `nonnegDiagLS c s` (`-d ≤ 0`, Lemma 2.1, Eq. (2.9)). -/
theorem nonnegDiagLS_nonneg {n : ℕ} (c s : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ nonnegDiagLS c s i := by
  rw [nonnegDiagLS_apply]
  split_ifs with h
  · exact h.2.le
  · exact le_rfl

private lemma diag_ls_term_le {c_i s_i d_i : ℝ} (hd : 0 ≤ d_i) :
    ((if s_i ≠ 0 ∧ 0 < c_i / s_i then c_i / s_i else 0) * s_i - c_i) ^ 2 ≤
      (d_i * s_i - c_i) ^ 2 := by
  split_ifs with h
  · rw [div_mul_cancel₀ _ h.1, sub_self, zero_pow (by norm_num)]
    exact sq_nonneg _
  · rw [zero_mul, zero_sub, neg_sq]
    by_cases hs : s_i = 0
    · simp [hs]
    · have hle : c_i / s_i ≤ 0 := by
        push Not at h
        exact h hs
      have hdiff : (d_i * s_i - c_i) ^ 2 - c_i ^ 2 = s_i ^ 2 * d_i * (d_i - 2 * (c_i / s_i)) := by
        field_simp [hs]
        ring
      have hnonneg : 0 ≤ s_i ^ 2 * d_i * (d_i - 2 * (c_i / s_i)) := by
        have h1 : 0 ≤ s_i ^ 2 * d_i := mul_nonneg (sq_nonneg _) hd
        have h2 : 0 ≤ d_i - 2 * (c_i / s_i) := by linarith
        exact mul_nonneg h1 h2
      linarith

/-- **Lemma 2.1 (`\label{lem1}`, Eq. (2.9))**: `nonnegDiagLS c s` minimizes
`(1 / 2) ‖diag(d) s - c‖²` over all `d ∈ ℝⁿ` with `0 ≤ d`. -/
theorem nonnegDiagLS_spec {n : ℕ} (c s d : EuclideanSpace ℝ (Fin n)) (hd : ∀ i : Fin n, 0 ≤ d i) :
    (1 / 2 : ℝ) *
        ‖WithLp.toLp 2 ((Matrix.diagonal fun i ↦ nonnegDiagLS c s i).mulVec fun i ↦ s i) - c‖ ^ 2 ≤
      (1 / 2 : ℝ) *
        ‖WithLp.toLp 2 ((Matrix.diagonal fun i ↦ d i).mulVec fun i ↦ s i) - c‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
  simp only [PiLp.sub_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, nonnegDiagLS_apply]
  exact diag_ls_term_le (hd i)

/-- Uniqueness of the minimizer in **Lemma 2.1 (`\label{lem1}`)**: when every `s_i ≠ 0`, any
nonnegative `d` achieving objective at most that of `nonnegDiagLS c s` equals `nonnegDiagLS c s`. -/
theorem nonnegDiagLS_unique {n : ℕ} (c s d : EuclideanSpace ℝ (Fin n))
    (hs : ∀ i : Fin n, s i ≠ 0) (hd : ∀ i : Fin n, 0 ≤ d i)
    (hle : (1 / 2 : ℝ) *
        ‖WithLp.toLp 2 ((Matrix.diagonal fun i ↦ d i).mulVec fun i ↦ s i) - c‖ ^ 2 ≤
      (1 / 2 : ℝ) *
        ‖WithLp.toLp 2 ((Matrix.diagonal fun i ↦ nonnegDiagLS c s i).mulVec fun i ↦ s i) - c‖ ^ 2) :
    d = nonnegDiagLS c s := by
  have heq_sum : ∑ i : Fin n,
      ((if s i ≠ 0 ∧ 0 < c i / s i then c i / s i else 0) * s i - c i) ^ 2 =
      ∑ i : Fin n, (d i * s i - c i) ^ 2 := by
    have hge := nonnegDiagLS_spec c s d hd
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hge hle
    have h1 : ∑ i : Fin n, ‖(WithLp.toLp 2
        ((Matrix.diagonal fun k ↦ nonnegDiagLS c s k).mulVec fun k ↦ s k) - c) i‖ ^ 2 =
        ∑ i : Fin n, ‖(WithLp.toLp 2
        ((Matrix.diagonal fun k ↦ d k).mulVec fun k ↦ s k) - c) i‖ ^ 2 := by
      linarith
    simpa [PiLp.sub_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs,
      nonnegDiagLS_apply] using h1
  have hterm_eq : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ((if s i ≠ 0 ∧ 0 < c i / s i then c i / s i else 0) * s i - c i) ^ 2 =
        (d i * s i - c i) ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ diag_ls_term_le (hd i)).mp heq_sum
  ext i
  rw [nonnegDiagLS_apply]
  have hsq := hterm_eq i (Finset.mem_univ i)
  split_ifs at hsq ⊢ with h
  · rw [div_mul_cancel₀ _ h.1, sub_self, zero_pow (by norm_num)] at hsq
    have hzero : d i * s i - c i = 0 := by
      by_contra hne
      exact absurd hsq.symm (pow_ne_zero 2 hne)
    exact eq_div_of_mul_eq h.1 (sub_eq_zero.mp hzero)
  · rw [zero_mul, zero_sub, neg_sq] at hsq
    have hle0 : c i / s i ≤ 0 := by
      push Not at h
      exact h (hs i)
    have hprod : (s i) ^ 2 * d i * (d i - 2 * (c i / s i)) = 0 := by
      have hdiff : (d i * s i - c i) ^ 2 - c i ^ 2 = s i ^ 2 * d i * (d i - 2 * (c i / s i)) := by
        field_simp [hs i]
        ring
      linarith
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp h1 with hs2 | hd0
      · exact absurd (eq_zero_of_pow_eq_zero hs2) (hs i)
      · exact hd0
    · linarith [hd i]

end SecantAndLemma1

/-! ### Subsection 2.1: Sign-Matching Safeguards (Eqs. (2.12)–(2.15)) -/

section Safeguarding

/-- Positivity of safeguarded `ŷ_i` when `s_i > 0` (Case (ai), Eq. (2.12)). -/
theorem safeguardYHat_pos_of_pos {n : ℕ} {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (s yh : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hs : 0 < s i) :
    0 < safeguardYHat γ ρ s yh i := by
  simp only [safeguardYHat_apply, hs, ↓reduceIte]
  split_ifs with hy
  · exact mul_pos hγ (lt_max_of_lt_right hρ)
  · exact not_le.mp hy

/-- Negativity of safeguarded `ŷ_i` when `s_i < 0` (Case (bi), Eq. (2.14)). -/
theorem safeguardYHat_neg_of_neg {n : ℕ} {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (s yh : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hs : s i < 0) :
    safeguardYHat γ ρ s yh i < 0 := by
  have hnot : ¬ 0 < s i := not_lt.mpr hs.le
  simp only [safeguardYHat_apply, hnot, hs, ↓reduceIte]
  split_ifs with hy
  · have hpos : 0 < γ * max (yh i) ρ := mul_pos hγ (lt_max_of_lt_right hρ)
    linarith
  · exact not_le.mp hy

/-- Strict positivity of safeguarded quotient `ŷ_i / s_i` whenever `s_i ≠ 0`. -/
theorem safeguardYHat_div_pos {n : ℕ} {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (s yh : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hs : s i ≠ 0) :
    0 < safeguardYHat γ ρ s yh i / s i := by
  rcases lt_trichotomy (s i) 0 with hneg | hzero | hpos
  · exact div_pos_of_neg_of_neg (safeguardYHat_neg_of_neg hγ hρ s yh hneg) hneg
  · exact absurd hzero hs
  · exact div_pos (safeguardYHat_pos_of_pos hγ hρ s yh hpos) hpos

/-- Positivity of safeguarded `ȳ_i` when `s_i > 0` (Case (aii), Eq. (2.13)). -/
theorem safeguardYBar_pos_of_pos {n : ℕ} {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (s yb jfCurr jfPrev : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hs : 0 < s i) :
    0 < safeguardYBar γ ρ s yb jfCurr jfPrev i := by
  simp only [safeguardYBar_apply, hs, ↓reduceIte]
  split_ifs with hy
  · exact mul_pos hγ (lt_max_of_lt_right hρ)
  · exact not_le.mp hy

/-- Negativity of safeguarded `ȳ_i` when `s_i < 0` (Case (bii), Eq. (2.15)). -/
theorem safeguardYBar_neg_of_neg {n : ℕ} {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (s yb jfCurr jfPrev : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hs : s i < 0) :
    safeguardYBar γ ρ s yb jfCurr jfPrev i < 0 := by
  have hnot : ¬ 0 < s i := not_lt.mpr hs.le
  simp only [safeguardYBar_apply, hnot, hs, ↓reduceIte]
  split_ifs with hy
  · have hpos : 0 < γ * max (max |jfCurr i| |jfPrev i|) ρ := mul_pos hγ (lt_max_of_lt_right hρ)
    linarith
  · exact not_le.mp hy

/-- Strict positivity of safeguarded quotient `ȳ_i / s_i` whenever `s_i ≠ 0`. -/
theorem safeguardYBar_div_pos {n : ℕ} {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (s yb jfCurr jfPrev : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hs : s i ≠ 0) :
    0 < safeguardYBar γ ρ s yb jfCurr jfPrev i / s i := by
  rcases lt_trichotomy (s i) 0 with hneg | hzero | hpos
  · exact div_pos_of_neg_of_neg (safeguardYBar_neg_of_neg hγ hρ s yb jfCurr jfPrev hneg) hneg
  · exact absurd hzero hs
  · exact div_pos (safeguardYBar_pos_of_pos hγ hρ s yb jfCurr jfPrev hpos) hpos

/-- Strict positivity of `(ŷ_i + ȳ_i) / s_i` after safeguarding whenever `s_i ≠ 0`. -/
theorem safeguardYHat_add_safeguardYBar_div_pos {n : ℕ} {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (s yh yb jfCurr jfPrev : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hs : s i ≠ 0) :
    0 < (safeguardYHat γ ρ s yh i + safeguardYBar γ ρ s yb jfCurr jfPrev i) / s i := by
  rw [add_div]
  exact add_pos (safeguardYHat_div_pos hγ hρ s yh hs)
    (safeguardYBar_div_pos hγ hρ s yb jfCurr jfPrev hs)

/-- Sum of nonnegative diagonal least-squares solutions for safeguarded `ŷ` and `ȳ` equals
`(ŷ_i + ȳ_i) / s_i` when `s_i ≠ 0` (Subsection 2.2, Eq. (2.17)). -/
theorem nonnegDiagLS_safeguardYHat_add_safeguardYBar {n : ℕ} {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (s yh yb jfCurr jfPrev : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hs : s i ≠ 0) :
    nonnegDiagLS (safeguardYHat γ ρ s yh) s i +
      nonnegDiagLS (safeguardYBar γ ρ s yb jfCurr jfPrev) s i =
      (safeguardYHat γ ρ s yh i + safeguardYBar γ ρ s yb jfCurr jfPrev i) / s i := by
  have h1 := safeguardYHat_div_pos hγ hρ s yh hs
  have h2 := safeguardYBar_div_pos hγ hρ s yb jfCurr jfPrev hs
  rw [nonnegDiagLS_apply, nonnegDiagLS_apply]
  split_ifs with ha hb
  · rw [add_div]
  · exact absurd ⟨hs, h2⟩ hb
  · exact absurd ⟨hs, h1⟩ ha
  · exact absurd ⟨hs, h1⟩ ha

/-- Magnitude bound `|safeguardYHat γ ρ s yh i| ≤ max |yh i| ρ` for `γ ∈ (0, 1)`, `ρ > 0`. -/
theorem abs_safeguardYHat_le {n : ℕ} {γ ρ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ : 0 < ρ)
    (s yh : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |safeguardYHat γ ρ s yh i| ≤ max |yh i| ρ := by
  rw [safeguardYHat_apply]
  split_ifs with hs1 hy1 hs2 hy2
  · have hpos : 0 ≤ γ * max |yh i| ρ := mul_nonneg hγ0.le (le_max_of_le_right hρ.le)
    rw [abs_of_nonneg hpos]
    exact mul_le_of_le_one_left (le_max_of_le_right hρ.le) hγ1.le
  · exact le_max_left _ _
  · have hpos : 0 ≤ γ * max (yh i) ρ := mul_nonneg hγ0.le (le_max_of_le_right hρ.le)
    have hneg : -γ * max (yh i) ρ ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    have hle : γ * max (yh i) ρ ≤ max |yh i| ρ :=
      (mul_le_of_le_one_left (le_max_of_le_right hρ.le) hγ1.le).trans
        (max_le_max_right ρ (le_abs_self (yh i)))
    linarith
  · exact le_max_left _ _
  · exact le_max_left _ _

/-- Magnitude bound on `safeguardYBar` for `γ ∈ (0, 1)`, `ρ > 0`. -/
theorem abs_safeguardYBar_le {n : ℕ} {γ ρ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ : 0 < ρ)
    (s yb jfCurr jfPrev : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |safeguardYBar γ ρ s yb jfCurr jfPrev i| ≤
      max |yb i| (max (max |jfCurr i| |jfPrev i|) ρ) := by
  rw [safeguardYBar_apply]
  set M := max (max |jfCurr i| |jfPrev i|) ρ
  have hM : 0 ≤ M := le_max_of_le_right hρ.le
  split_ifs with hs1 hy1 hs2 hy2
  · rw [abs_of_nonneg (mul_nonneg hγ0.le hM)]
    exact (mul_le_of_le_one_left hM hγ1.le).trans (le_max_right _ _)
  · exact le_max_left _ _
  · have hneg : -γ * M ≤ 0 := by linarith [mul_nonneg hγ0.le hM]
    rw [abs_of_nonpos hneg]
    have hle : γ * M ≤ M := mul_le_of_le_one_left hM hγ1.le
    linarith [le_max_right |yb i| M]
  · exact le_max_left _ _
  · exact le_max_left _ _

end Safeguarding

/-! ### Subsection 2.2: Diagonal Hessian Spectral Bounds and Descent Direction -/

section DiagonalHessian

/-- Every safeguarded diagonal entry `h_k^i` lies in `[l, u]` (Eq. (2.18)). -/
theorem asdhDiag_mem_Icc {n : ℕ} {l u : ℝ} (hl1 : l ≤ 1) (hu1 : 1 ≤ u)
    (s ySafe : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    asdhDiag l u s ySafe i ∈ Icc l u := by
  rw [asdhDiag_apply]
  dsimp only
  split_ifs with hs hr1 hr2
  · exact ⟨hl1, hu1⟩
  · exact ⟨le_rfl, hl1.trans hu1⟩
  · exact ⟨hl1.trans hu1, le_rfl⟩
  · exact ⟨not_lt.mp hr1, not_lt.mp hr2⟩

/-- Every safeguarded diagonal entry `h_k^i` is strictly positive when `0 < l ≤ 1 ≤ u`. -/
theorem asdhDiag_pos {n : ℕ} {l u : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (hu1 : 1 ≤ u)
    (s ySafe : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 < asdhDiag l u s ySafe i :=
  lt_of_lt_of_le hl0 (asdhDiag_mem_Icc hl1 hu1 s ySafe i).1

/-- Symmetry of the diagonal Hessian approximation `H_k = diag(h_k)`. -/
theorem asdhHessian_isSymm {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) :
    (asdhHessian h).IsSymm := by
  rw [asdhHessian_def]
  exact Matrix.isSymm_diagonal fun i ↦ h i

/-- Positive definiteness of `H_k = diag(h_k)` when all diagonal entries `h_k^i > 0`. -/
theorem asdhHessian_posDef {n : ℕ} {h : EuclideanSpace ℝ (Fin n)} (hh : ∀ i : Fin n, 0 < h i) :
    (asdhHessian h).PosDef := by
  refine ⟨Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ rfl, fun x hx ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hx
  have hi₀_supp : i₀ ∈ x.support := Finsupp.mem_support_iff.mpr hi₀
  have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (asdhHessian h) i j * xj) =
      x.sum fun i xi ↦ h i * xi ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [Finsupp.sum_eq_single i
      (fun j _ hj ↦ by simp [asdhHessian_def, hj.symm])
      (fun _ ↦ by simp)]
    simp only [asdhHessian_def, Matrix.diagonal_apply, ↓reduceIte, star_trivial]
    ring
  rw [hquad]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hh i).le (sq_nonneg _))
    ⟨i₀, hi₀_supp, mul_pos (hh i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- `d_k = asdhDirection h g` solves `H_k d_k = -g_k` (Section 2.2, line 311). -/
theorem asdhHessian_mulVec_asdhDirection {n : ℕ} {h : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin n, h i ≠ 0) (g : EuclideanSpace ℝ (Fin n)) :
    (asdhHessian h).mulVec (fun i ↦ asdhDirection h g i) = fun i ↦ -g i := by
  ext i
  rw [asdhHessian_def, Matrix.mulVec_diagonal, asdhDirection_apply, mul_div_cancel₀ _ (hh i)]

/-- Inverse of `H_k = diag(h_k)` is `diag(1 / h_k^i)` (Remark B(ii), line 445). -/
theorem asdhHessian_inv {n : ℕ} {h : EuclideanSpace ℝ (Fin n)} (hh : ∀ i : Fin n, h i ≠ 0) :
    (asdhHessian h)⁻¹ = Matrix.diagonal fun i ↦ (h i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [asdhHessian_def, Matrix.diagonal_mul_diagonal]
  simp [Matrix.one_apply, Matrix.diagonal_apply, mul_inv_cancel₀ (hh i)]

/-- Search direction formula `d_k = -H_k⁻¹ g_k` (repaired sign in Eq. (2.20)). -/
theorem asdhDirection_eq_neg_inv_mulVec {n : ℕ} {h : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin n, h i ≠ 0) (g : EuclideanSpace ℝ (Fin n)) :
    asdhDirection h g = WithLp.toLp 2 (-((asdhHessian h)⁻¹.mulVec fun i ↦ g i)) := by
  ext i
  rw [asdhDirection_apply, asdhHessian_inv hh]
  simp [Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]

/-- Nonpositivity of `⟪g_k, d_k⟫` for `d_k = -H_k⁻¹ g_k` when `h_k^i > 0`. -/
theorem inner_grad_asdhDirection_nonpos {n : ℕ} {h : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin n, 0 < h i) (g : EuclideanSpace ℝ (Fin n)) :
    inner ℝ g (asdhDirection h g) ≤ 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, asdhDirection_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hterm : -g i / h i * g i = -((g i) ^ 2 / h i) := by ring
  rw [hterm, neg_nonpos]
  exact div_nonneg (sq_nonneg _) (hh i).le

/-- Strict descent `⟪g_k, d_k⟫ < 0` whenever `g_k ≠ 0` and `h_k^i > 0` (Section 2.2, line 354). -/
theorem inner_grad_asdhDirection_neg {n : ℕ} {h : EuclideanSpace ℝ (Fin n)}
    (hh : ∀ i : Fin n, 0 < h i) {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    inner ℝ g (asdhDirection h g) < 0 := by
  have hex : ∃ i : Fin n, g i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hg
    ext i
    exact hall i
  obtain ⟨i₀, hi₀⟩ := hex
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, asdhDirection_apply]
  have hpos : 0 < ∑ i : Fin n, (g i) ^ 2 / h i := by
    refine Finset.sum_pos' (fun i _ ↦ div_nonneg (sq_nonneg _) (hh i).le)
      ⟨i₀, Finset.mem_univ i₀, div_pos (sq_pos_of_ne_zero hi₀) (hh i₀)⟩
  have heq : ∑ i : Fin n, -g i / h i * g i = -∑ i : Fin n, (g i) ^ 2 / h i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Along `asdhRun`, every diagonal Hessian entry `(asdhRun prob p x₀ k).h i` lies in `[p.l, p.u]`
for all `k ≥ 0` (Algorithm 1, Steps 1 and 7). -/
theorem asdhRun_h_mem_Icc {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin n) :
    (asdhRun prob p x₀ k).h i ∈ Icc p.l p.u := by
  cases k with
  | zero =>
    rw [asdhRun_zero]
    exact ⟨p.l_le_one, p.one_le_u⟩
  | succ k =>
    rw [asdhRun_succ]
    exact asdhDiag_mem_Icc p.l_le_one p.one_le_u _ _ i

/-- Along `asdhRun`, every diagonal Hessian entry `(asdhRun prob p x₀ k).h i` is strictly
positive. -/
theorem asdhRun_h_pos {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin n) :
    0 < (asdhRun prob p x₀ k).h i :=
  lt_of_lt_of_le p.l_pos (asdhRun_h_mem_Icc prob p x₀ k i).1

/-- Along `asdhRun`, the diagonal Hessian approximation `H_k` is symmetric positive definite
for every `k ≥ 0`. -/
theorem asdhRun_asdhHessian_posDef {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (asdhHessian (asdhRun prob p x₀ k).h).PosDef :=
  asdhHessian_posDef (asdhRun_h_pos prob p x₀ k)

/-- Along `asdhRun`, the search direction satisfies `d_k = -H_k⁻¹ g_k` for every `k ≥ 0`. -/
theorem asdhRun_d_eq {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (asdhRun prob p x₀ k).d =
      asdhDirection (asdhRun prob p x₀ k).h
        (nlsGrad prob (asdhRun prob p x₀ k).x) := by
  cases k with
  | zero => rfl
  | succ k => rfl

end DiagonalHessian

/-! ### Nonmonotone Armijo Line Search Termination and Remark A (Eqs. (2.21)–(2.23)) -/

section NonmonotoneLineSearch

/-- Along `asdhRun`, the cumulative weight `Q_k ≥ 1` for all `k ≥ 0`. -/
theorem asdhRun_one_le_Q {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    1 ≤ (asdhRun prob p x₀ k).Q := by
  induction k with
  | zero => rw [asdhRun_zero]
  | succ k ih =>
    rw [asdhRun_succ]
    change 1 ≤ p.η k * (asdhRun prob p x₀ k).Q + 1
    have hη : 0 ≤ p.η k := p.ηMin_nonneg.trans (p.η_mem k).1
    nlinarith

/-- Along `asdhRun`, `Q_k > 0` for all `k ≥ 0`. -/
theorem asdhRun_Q_pos {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    0 < (asdhRun prob p x₀ k).Q :=
  lt_of_lt_of_le zero_lt_one (asdhRun_one_le_Q prob p x₀ k)

/-- **Finite termination of nonmonotone Armijo backtracking (Algorithm 1, Step 3)**: whenever
`f(x) ≤ P`, `θ < 1`, and `h_i > 0`, there exists a backtracking exponent `ℓ ∈ ℕ` satisfying
Eq. (2.21) with `α = (1 / 2)^ℓ`. -/
theorem exists_asdh_backtrack {m n : ℕ} (prob : NLSProblem m n)
    {θ P : ℝ} (hθ : θ < 1) (x : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n)} (hh : ∀ i : Fin n, 0 < h i)
    (hfP : nlsObj prob x ≤ P) :
    ∃ ℓ : ℕ, asdhMerit prob P x (asdhDirection h (nlsGrad prob x)) ((1 / 2 : ℝ) ^ ℓ) ≤
      asdhMerit prob P x (asdhDirection h (nlsGrad prob x)) 0 +
        θ * (1 / 2 : ℝ) ^ ℓ * inner ℝ (nlsGrad prob x) (asdhDirection h (nlsGrad prob x)) := by
  set g := nlsGrad prob x
  set d := asdhDirection h g
  by_cases hg : g = 0
  · refine ⟨0, ?_⟩
    have hd : d = 0 := by
      ext i
      simp [d, hg]
    simp [asdhMerit_of_ne_zero, hd, hfP]
  · have hdesc : inner ℝ g d < 0 := inner_grad_asdhDirection_neg hh hg
    rcases lt_or_eq_of_le hfP with hlt | heq
    · have hcont : Continuous fun t : ℝ ↦ nlsObj prob (x + t • d) :=
        (differentiable_nlsObj prob).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))
      have ht0 : Tendsto (fun ℓ : ℕ ↦ (1 / 2 : ℝ) ^ ℓ) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hlim : Tendsto (fun ℓ : ℕ ↦
          nlsObj prob (x + ((1 / 2 : ℝ) ^ ℓ) • d) - θ * (1 / 2 : ℝ) ^ ℓ * inner ℝ g d)
          atTop (𝓝 (nlsObj prob x)) := by
        have h1 := (hcont.tendsto 0).comp ht0
        have h2 : Tendsto (fun ℓ : ℕ ↦ θ * (1 / 2 : ℝ) ^ ℓ * inner ℝ g d) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds.mul ht0).mul tendsto_const_nhds)
        simpa using h1.sub h2
      obtain ⟨ℓ, hℓ⟩ := (hlim.eventually (Iio_mem_nhds hlt)).exists
      refine ⟨ℓ, ?_⟩
      rw [asdhMerit_of_ne_zero _ _ _ _ (pow_ne_zero ℓ (by norm_num)), asdhMerit_zero]
      linarith [show nlsObj prob (x + ((1 / 2 : ℝ) ^ ℓ) • d) -
        θ * (1 / 2 : ℝ) ^ ℓ * inner ℝ g d < P from hℓ]
    · have hmerit_eq : asdhMerit prob P x d = fun t : ℝ ↦ nlsObj prob (x + t • d) := by
        ext t
        by_cases ht : t = 0
        · subst ht; simp [asdhMerit_zero, heq]
        · rw [asdhMerit_of_ne_zero _ _ _ _ ht]
      rw [hmerit_eq]
      exact Optimization.exists_armijo_backtrack_of_hasDerivWithinAt
        (hasDerivWithinAt_nlsObj_line prob x d) hdesc hθ (by norm_num) (by norm_num)

/-- Accepted step size `α = asdhStepSize` satisfies the nonmonotone Armijo inequality
`f(x + α d) ≤ P + θ α ⟪g, d⟫` (Section 2.2, Eq. (2.21)). -/
theorem asdhStepSize_armijo {m n : ℕ} (prob : NLSProblem m n)
    {θ P : ℝ} (hθ : θ < 1) (x : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n)} (hh : ∀ i : Fin n, 0 < h i)
    (hfP : nlsObj prob x ≤ P) :
    nlsObj prob (x + (asdhStepSize prob θ P x (asdhDirection h (nlsGrad prob x)) (nlsGrad prob x)) •
      asdhDirection h (nlsGrad prob x)) ≤
      P + θ * asdhStepSize prob θ P x (asdhDirection h (nlsGrad prob x)) (nlsGrad prob x) *
        inner ℝ (nlsGrad prob x) (asdhDirection h (nlsGrad prob x)) := by
  have hspec := Optimization.backtrackArmijoExp_spec (exists_asdh_backtrack prob hθ x hh hfP)
  change asdhMerit prob P x (asdhDirection h (nlsGrad prob x))
      (asdhStepSize prob θ P x (asdhDirection h (nlsGrad prob x)) (nlsGrad prob x)) ≤
    asdhMerit prob P x (asdhDirection h (nlsGrad prob x)) 0 +
      θ * asdhStepSize prob θ P x (asdhDirection h (nlsGrad prob x)) (nlsGrad prob x) *
        inner ℝ (nlsGrad prob x) (asdhDirection h (nlsGrad prob x)) at hspec
  rw [asdhMerit_of_ne_zero _ _ _ _ (asdhStepSize_pos prob θ P x _ _).ne',
    asdhMerit_zero] at hspec
  exact hspec

private lemma asdhRun_alpha_pos {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    0 < (asdhRun prob p x₀ k).α := by
  cases k with
  | zero => exact asdhStepSize_pos _ _ _ _ _ _
  | succ k => exact asdhStepSize_pos _ _ _ _ _ _

/-- Along `asdhRun`, for every `k ≥ 0`:
1. `f(x_k) ≤ P_k`,
2. `0 ≤ P_k`,
3. `f(x_{k+1}) ≤ P_k + θ α_k ⟪g_k, d_k⟫` (nonmonotone Armijo condition, Eq. (2.21)), and
4. `P_{k+1} ≤ P_k`. -/
theorem asdhRun_obj_le_P_and_armijo {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    nlsObj prob (asdhRun prob p x₀ k).x ≤ (asdhRun prob p x₀ k).P ∧
      0 ≤ (asdhRun prob p x₀ k).P ∧
      nlsObj prob (asdhRun prob p x₀ (k + 1)).x ≤
        (asdhRun prob p x₀ k).P +
          p.θ * (asdhRun prob p x₀ k).α *
            inner ℝ (nlsGrad prob (asdhRun prob p x₀ k).x) (asdhRun prob p x₀ k).d ∧
      (asdhRun prob p x₀ (k + 1)).P ≤ (asdhRun prob p x₀ k).P := by
  induction k with
  | zero =>
    have hf0 : nlsObj prob (asdhRun prob p x₀ 0).x ≤ (asdhRun prob p x₀ 0).P := le_rfl
    have hP0 : 0 ≤ (asdhRun prob p x₀ 0).P := nlsObj_nonneg prob x₀
    have harm0 : nlsObj prob (asdhRun prob p x₀ 1).x ≤
        (asdhRun prob p x₀ 0).P +
          p.θ * (asdhRun prob p x₀ 0).α *
            inner ℝ (nlsGrad prob (asdhRun prob p x₀ 0).x) (asdhRun prob p x₀ 0).d :=
      asdhStepSize_armijo prob p.θ_lt_one x₀ (asdhRun_h_pos prob p x₀ 0) hf0
    have hdesc0 : inner ℝ (nlsGrad prob (asdhRun prob p x₀ 0).x) (asdhRun prob p x₀ 0).d ≤ 0 :=
      inner_grad_asdhDirection_nonpos (asdhRun_h_pos prob p x₀ 0) _
    have hterm0 : p.θ * (asdhRun prob p x₀ 0).α *
        inner ℝ (nlsGrad prob (asdhRun prob p x₀ 0).x) (asdhRun prob p x₀ 0).d ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg p.θ_pos.le (asdhRun_alpha_pos prob p x₀ 0).le) hdesc0
    have hf1_le_P0 : nlsObj prob (asdhRun prob p x₀ 1).x ≤ (asdhRun prob p x₀ 0).P := by
      linarith
    have hQ1_pos : 0 < p.η 0 * (asdhRun prob p x₀ 0).Q + 1 := asdhRun_Q_pos prob p x₀ 1
    have hη0 : 0 ≤ p.η 0 := p.ηMin_nonneg.trans (p.η_mem 0).1
    have hP1 : (asdhRun prob p x₀ 1).P ≤ (asdhRun prob p x₀ 0).P := by
      rw [asdhRun_succ]
      change (p.η 0 * (asdhRun prob p x₀ 0).Q * (asdhRun prob p x₀ 0).P +
        nlsObj prob (asdhRun prob p x₀ 1).x) / (p.η 0 * (asdhRun prob p x₀ 0).Q + 1) ≤
        (asdhRun prob p x₀ 0).P
      rw [div_le_iff₀ hQ1_pos]
      nlinarith [asdhRun_Q_pos prob p x₀ 0]
    exact ⟨hf0, hP0, harm0, hP1⟩
  | succ k ih =>
    obtain ⟨_, hPk_nonneg, harm_k, _⟩ := ih
    have hdesck : inner ℝ (nlsGrad prob (asdhRun prob p x₀ k).x) (asdhRun prob p x₀ k).d ≤ 0 := by
      rw [asdhRun_d_eq]
      exact inner_grad_asdhDirection_nonpos (asdhRun_h_pos prob p x₀ k) _
    have htermk : p.θ * (asdhRun prob p x₀ k).α *
        inner ℝ (nlsGrad prob (asdhRun prob p x₀ k).x) (asdhRun prob p x₀ k).d ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg p.θ_pos.le (asdhRun_alpha_pos prob p x₀ k).le) hdesck
    have hfk1_le_Pk : nlsObj prob (asdhRun prob p x₀ (k + 1)).x ≤ (asdhRun prob p x₀ k).P := by
      linarith
    have hQk1_pos : 0 < p.η k * (asdhRun prob p x₀ k).Q + 1 := asdhRun_Q_pos prob p x₀ (k + 1)
    have hηk : 0 ≤ p.η k := p.ηMin_nonneg.trans (p.η_mem k).1
    have hQk_nonneg : 0 ≤ (asdhRun prob p x₀ k).Q := (asdhRun_Q_pos prob p x₀ k).le
    have hmul_k : nlsObj prob (asdhRun prob p x₀ (k + 1)).x * (p.η k * (asdhRun prob p x₀ k).Q) ≤
        (asdhRun prob p x₀ k).P * (p.η k * (asdhRun prob p x₀ k).Q) :=
      mul_le_mul_of_nonneg_right hfk1_le_Pk (mul_nonneg hηk hQk_nonneg)
    have hfk1_le_Pk1 :
        nlsObj prob (asdhRun prob p x₀ (k + 1)).x ≤ (asdhRun prob p x₀ (k + 1)).P := by
      rw [asdhRun_succ]
      change nlsObj prob (asdhRun prob p x₀ (k + 1)).x ≤
        (p.η k * (asdhRun prob p x₀ k).Q * (asdhRun prob p x₀ k).P +
          nlsObj prob (asdhRun prob p x₀ (k + 1)).x) / (p.η k * (asdhRun prob p x₀ k).Q + 1)
      rw [le_div_iff₀ hQk1_pos]
      linarith
    have hPk1_nonneg : 0 ≤ (asdhRun prob p x₀ (k + 1)).P :=
      (nlsObj_nonneg prob _).trans hfk1_le_Pk1
    have harm_k1 : nlsObj prob (asdhRun prob p x₀ (k + 2)).x ≤
        (asdhRun prob p x₀ (k + 1)).P +
          p.θ * (asdhRun prob p x₀ (k + 1)).α *
            inner ℝ (nlsGrad prob (asdhRun prob p x₀ (k + 1)).x)
              (asdhRun prob p x₀ (k + 1)).d := by
      have hstep := asdhStepSize_armijo prob p.θ_lt_one (asdhRun prob p x₀ (k + 1)).x
        (asdhRun_h_pos prob p x₀ (k + 1)) hfk1_le_Pk1
      exact hstep
    have hdesck1 :
        inner ℝ (nlsGrad prob (asdhRun prob p x₀ (k + 1)).x)
          (asdhRun prob p x₀ (k + 1)).d ≤ 0 := by
      rw [asdhRun_d_eq]
      exact inner_grad_asdhDirection_nonpos (asdhRun_h_pos prob p x₀ (k + 1)) _
    have htermk1 : p.θ * (asdhRun prob p x₀ (k + 1)).α *
        inner ℝ (nlsGrad prob (asdhRun prob p x₀ (k + 1)).x)
          (asdhRun prob p x₀ (k + 1)).d ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg p.θ_pos.le (asdhRun_alpha_pos prob p x₀ (k + 1)).le) hdesck1
    have hfk2_le_Pk1 :
        nlsObj prob (asdhRun prob p x₀ (k + 2)).x ≤ (asdhRun prob p x₀ (k + 1)).P := by
      linarith
    have hQk2_pos : 0 < p.η (k + 1) * (asdhRun prob p x₀ (k + 1)).Q + 1 :=
      asdhRun_Q_pos prob p x₀ (k + 2)
    have hηk1 : 0 ≤ p.η (k + 1) := p.ηMin_nonneg.trans (p.η_mem (k + 1)).1
    have hPk2_le_Pk1 :
        (asdhRun prob p x₀ (k + 2)).P ≤ (asdhRun prob p x₀ (k + 1)).P := by
      rw [asdhRun_succ]
      change (p.η (k + 1) * (asdhRun prob p x₀ (k + 1)).Q * (asdhRun prob p x₀ (k + 1)).P +
        nlsObj prob (asdhRun prob p x₀ (k + 2)).x) /
        (p.η (k + 1) * (asdhRun prob p x₀ (k + 1)).Q + 1) ≤ (asdhRun prob p x₀ (k + 1)).P
      rw [div_le_iff₀ hQk2_pos]
      nlinarith
    exact ⟨hfk1_le_Pk1, hPk1_nonneg, harm_k1, hPk2_le_Pk1⟩

/-- **Remark A(i), first part**: `P_{k+1}` is a convex combination of `P_k` and `f(x_{k+1})`. -/
theorem asdhRun_P_succ_convex_comb {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∃ θₖ : ℝ, 0 ≤ θₖ ∧ θₖ ≤ 1 ∧
      (asdhRun prob p x₀ (k + 1)).P =
        θₖ * (asdhRun prob p x₀ k).P +
          (1 - θₖ) * nlsObj prob (asdhRun prob p x₀ (k + 1)).x := by
  let Qk := (asdhRun prob p x₀ k).Q
  let Qk1 := (asdhRun prob p x₀ (k + 1)).Q
  have hQk_pos : 0 < Qk := asdhRun_Q_pos prob p x₀ k
  have hQk1_eq : Qk1 = p.η k * Qk + 1 := rfl
  have hQk1_pos : 0 < Qk1 := asdhRun_Q_pos prob p x₀ (k + 1)
  have hηk : 0 ≤ p.η k := p.ηMin_nonneg.trans (p.η_mem k).1
  refine ⟨p.η k * Qk / Qk1, div_nonneg (mul_nonneg hηk hQk_pos.le) hQk1_pos.le, ?_, ?_⟩
  · rw [div_le_one hQk1_pos, hQk1_eq]
    linarith
  · rw [asdhRun_succ]
    change (p.η k * Qk * (asdhRun prob p x₀ k).P +
        nlsObj prob (asdhRun prob p x₀ (k + 1)).x) / Qk1 =
      (p.η k * Qk / Qk1) * (asdhRun prob p x₀ k).P +
        (1 - p.η k * Qk / Qk1) * nlsObj prob (asdhRun prob p x₀ (k + 1)).x
    have hne : Qk1 ≠ 0 := hQk1_pos.ne'
    have h1 : 1 - p.η k * Qk / Qk1 = 1 / Qk1 := by
      rw [hQk1_eq]
      field_simp [show p.η k * Qk + 1 ≠ 0 from hne]
      ring
    rw [h1]
    ring

/-- **Remark A(i), second part**: for every `k ≥ 0`, `P_k` is a convex combination of the
objective values `f(x_0), f(x_1), …, f(x_k)`. -/
theorem asdhRun_P_convex_comb_range {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∃ w : ℕ → ℝ,
      (∀ i ∈ Finset.range (k + 1), 0 ≤ w i) ∧
      (∑ i ∈ Finset.range (k + 1), w i = 1) ∧
      (asdhRun prob p x₀ k).P =
        ∑ i ∈ Finset.range (k + 1), w i * nlsObj prob (asdhRun prob p x₀ i).x := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp, ?_⟩
    simp [asdhRun_zero]
  | succ k ih =>
    obtain ⟨w, hw_nonneg, hw_sum, hPk⟩ := ih
    obtain ⟨θₖ, hθ0, hθ1, hPk1⟩ := asdhRun_P_succ_convex_comb prob p x₀ k
    let w' : ℕ → ℝ := fun i ↦ if i = k + 1 then 1 - θₖ else θₖ * w i
    refine ⟨w', fun i hi ↦ ?_, ?_, ?_⟩
    · simp only [w']
      split_ifs with h
      · exact sub_nonneg.mpr hθ1
      · rw [Finset.mem_range] at hi
        exact mul_nonneg hθ0 (hw_nonneg i (Finset.mem_range.mpr (by omega)))
    · rw [Finset.sum_range_succ]
      simp only [w', ↓reduceIte]
      have hprefix : ∑ i ∈ Finset.range (k + 1), (if i = k + 1 then 1 - θₖ else θₖ * w i) =
          θₖ * ∑ i ∈ Finset.range (k + 1), w i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      rw [hprefix, hw_sum]
      ring
    · rw [Finset.sum_range_succ]
      simp only [w', ↓reduceIte]
      have hprefix : ∑ i ∈ Finset.range (k + 1),
          (if i = k + 1 then 1 - θₖ else θₖ * w i) * nlsObj prob (asdhRun prob p x₀ i).x =
          θₖ * ∑ i ∈ Finset.range (k + 1), w i * nlsObj prob (asdhRun prob p x₀ i).x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
        ring
      rw [hprefix, ← hPk, hPk1]

/-- **Remark A(ii)**: if `η_k = 0` for all `k`, then `Q_k = 1` and `P_k = f(x_k)` for all `k`,
so the nonmonotone Armijo condition (Eq. (2.21)) reduces to standard monotone Armijo. -/
theorem asdhRun_PQ_of_eta_zero {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hη : ∀ k : ℕ, p.η k = 0) (k : ℕ) :
    (asdhRun prob p x₀ k).Q = 1 ∧
      (asdhRun prob p x₀ k).P = nlsObj prob (asdhRun prob p x₀ k).x := by
  induction k with
  | zero =>
    simp [asdhRun_zero]
  | succ k _ =>
    rw [asdhRun_succ]
    change p.η k * (asdhRun prob p x₀ k).Q + 1 = 1 ∧
      (p.η k * (asdhRun prob p x₀ k).Q * (asdhRun prob p x₀ k).P +
        nlsObj prob (asdhRun prob p x₀ (k + 1)).x) / (p.η k * (asdhRun prob p x₀ k).Q + 1) =
        nlsObj prob (asdhRun prob p x₀ (k + 1)).x
    simp [hη k]

/-- **Remark A(iii) (Eq. (2.23))**: if `η_k = 1` for all `k`, then `Q_k = k + 1` and
`P_k = ψ_k = (1 / (k + 1)) ∑_{i=0}^k f(x_i)` for all `k ≥ 0`. -/
theorem asdhRun_PQ_of_eta_one {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hη : ∀ k : ℕ, p.η k = 1) (k : ℕ) :
    (asdhRun prob p x₀ k).Q = (k : ℝ) + 1 ∧
      (asdhRun prob p x₀ k).P = avgObj prob (fun i ↦ (asdhRun prob p x₀ i).x) k := by
  induction k with
  | zero =>
    simp [asdhRun_zero, avgObj_def]
  | succ k ih =>
    obtain ⟨hQk, hPk⟩ := ih
    rw [asdhRun_succ]
    change p.η k * (asdhRun prob p x₀ k).Q + 1 = ((k + 1 : ℕ) : ℝ) + 1 ∧
      (p.η k * (asdhRun prob p x₀ k).Q * (asdhRun prob p x₀ k).P +
        nlsObj prob (asdhRun prob p x₀ (k + 1)).x) / (p.η k * (asdhRun prob p x₀ k).Q + 1) =
        avgObj prob (fun i ↦ (asdhRun prob p x₀ i).x) (k + 1)
    have hQ_succ : p.η k * (asdhRun prob p x₀ k).Q + 1 = ((k + 1 : ℕ) : ℝ) + 1 := by
      rw [hη k, hQk, Nat.cast_add, Nat.cast_one]
      ring
    refine ⟨hQ_succ, ?_⟩
    rw [hQ_succ, hη k, hQk, hPk, avgObj_def, avgObj_def, Finset.sum_range_succ (n := k + 1)]
    generalize ∑ i ∈ Finset.range (k + 1), nlsObj prob (asdhRun prob p x₀ i).x = sSum
    generalize nlsObj prob (asdhRun prob p x₀ (k + 1)).x = aVal
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast] at hk2 ⊢
    field_simp [hk1, hk2]

end NonmonotoneLineSearch

end

end

end Papers.arxiv_2002_01871
