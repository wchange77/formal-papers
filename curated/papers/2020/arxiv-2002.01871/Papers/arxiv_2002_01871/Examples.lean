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
public import Papers.arxiv_2002_01871.Convergence

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Concrete Non-Vacuity Witnesses and Formalization-Note Counterexamples

Concrete intended-domain witnesses and compiling counterexamples for Awwal, Kumam, and Mohammad
(2020), *Iterative algorithm with structured diagonal Hessian approximation for solving nonlinear
least squares problems* (`arXiv:2002.01871v1`):

- **Intended-domain non-vacuity witness** (`witnessProblem`, `witnessX₀`, `witnessAssumptions`,
  `witnessParams`): an overdetermined (`m = 3 > n = 2`), nonzero-residual, genuinely nonlinear
  least-squares problem `F(x₀, x₁) = (x₀ - 1, x₁ - 1, x₀² + x₁² + 1)ᵀ` with `‖F(x)‖ ≥ 1`
  everywhere, jointly inhabiting `ASDHAssumptions` (Assumptions A1 and A2 with `ω = 1`, `L₁ = 2`,
  `L₂ = 3`) and `ASDHParams` with `ηMax < 1`.
- **Counterexample 1 (`nlspaper1.tex:351`, Eq. (2.20))**: on `witnessProblem` at `witnessX₀`,
  the literal printed formula `d_k = H_k⁻¹ g_k` (omitting the minus sign from `H_k d_k = -g_k`)
  produces a strict ascent direction (`⟪g₀, d_lit⟫ = 2 > 0`), violating Lemma 3.1 (`g_kᵀ d_k ≤
  -m₁ ‖g_k‖²`) and causing the nonmonotone Armijo line search to fail for every step size `α > 0`.
- **Counterexample 2 (`nlspaper1.tex:378`, Eq. (2.23))**: on `witnessProblem` at `witnessX₀`
  with `η_k ≡ 1`, the literal printed formula `ψ_k = (1 / (k + 1)) ∑_{i=1}^k f(x_i)` (starting at
  `i = 1` instead of `i = 0`) evaluates to `0` at `k = 0`, whereas `P₀ = f(x₀) = 3 / 2 > 0`,
  refuting both Remark A(iii) (`P_k = ψ_k`) and Lemma 3.2 (`f(x_k) ≤ P_k ≤ ψ_k`) at `k = 0`.
- **Algorithm component benchmarks**: concrete verification of `nonnegDiagLS`, `safeguardYHat`,
  and `asdhDiag` on positive, sign-flip, zero-step, and out-of-bounds inputs.
-/

namespace Papers.arxiv_2002_01871

open scoped InnerProductSpace Matrix

public section

noncomputable section

/-! ### 1. Overdetermined Nonzero-Residual Nonlinear Least-Squares Witness -/

/-- Concrete overdetermined (`m = 3 > n = 2`) nonlinear residual `F : ℝ² → ℝ³` given by
`F(x₀, x₁) = (x₀ - 1, x₁ - 1, x₀² + x₁² + 1)ᵀ`. Because `F₂(x) ≥ 1`, this is a genuinely
nonzero-residual problem (`C(x) ≠ 0`) with bounded sublevel sets. -/
def witnessResidual (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 - 1, x 1 - 1, (x 0) ^ 2 + (x 1) ^ 2 + 1]

theorem witnessResidual_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessResidual x = WithLp.toLp 2 ![x 0 - 1, x 1 - 1, (x 0) ^ 2 + (x 1) ^ 2 + 1] := by
  rfl

@[simp]
theorem witnessResidual_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    witnessResidual x 0 = x 0 - 1 := by
  simp [witnessResidual]

@[simp]
theorem witnessResidual_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    witnessResidual x 1 = x 1 - 1 := by
  simp [witnessResidual]

@[simp]
theorem witnessResidual_apply_two (x : EuclideanSpace ℝ (Fin 2)) :
    witnessResidual x 2 = (x 0) ^ 2 + (x 1) ^ 2 + 1 := by
  simp [witnessResidual]

private lemma contDiff_witnessResidual : ContDiff ℝ 2 witnessResidual := by
  apply contDiff_piLp' 2
  intro i
  fin_cases i
  · dsimp [witnessResidual]
    fun_prop
  · dsimp [witnessResidual]
    fun_prop
  · dsimp [witnessResidual]
    fun_prop

/-- Concrete `NLSProblem 3 2` instance for `witnessResidual`. -/
def witnessProblem : NLSProblem 3 2 where
  F := witnessResidual
  contDiff_F := contDiff_witnessResidual

@[simp]
theorem witnessProblem_F : witnessProblem.F = witnessResidual := by
  rfl

private lemma hasFDerivAt_coord_fin2 (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt

private lemma fderiv_witness_zero (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - 1) x = EuclideanSpace.proj (𝕜 := ℝ) 0 :=
  ((hasFDerivAt_coord_fin2 x 0).sub_const 1).fderiv

private lemma fderiv_witness_one (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 - 1) x = EuclideanSpace.proj (𝕜 := ℝ) 1 :=
  ((hasFDerivAt_coord_fin2 x 1).sub_const 1).fderiv

private lemma fderiv_witness_two (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2 + (z 1) ^ 2 + 1) x =
      (2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1 := by
  have h0sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 0)
      (x 0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + x 0 • EuclideanSpace.proj (𝕜 := ℝ) 0) x :=
    (hasFDerivAt_coord_fin2 x 0).mul (hasFDerivAt_coord_fin2 x 0)
  have h1sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * z 1)
      (x 1 • EuclideanSpace.proj (𝕜 := ℝ) 1 + x 1 • EuclideanSpace.proj (𝕜 := ℝ) 1) x :=
    (hasFDerivAt_coord_fin2 x 1).mul (hasFDerivAt_coord_fin2 x 1)
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2 + (z 1) ^ 2 + 1)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    convert (h0sq.add h1sq).add_const (1 : ℝ) using 1
    · ext z; simp only [Pi.add_apply, sq]
    · ext v; simp; ring
  exact hsum.fderiv

/-- Exact Jacobian matrix `J(x) ∈ ℝ^{3 × 2}` of `witnessProblem` at any `x ∈ ℝ²`. -/
@[simp]
theorem nlsJacobian_witnessProblem (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) (j : Fin 2) :
    nlsJacobian witnessProblem x i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 1
      | 2, 0 => 2 * x 0
      | 2, 1 => 2 * x 1 := by
  rw [nlsJacobian_apply]
  fin_cases i <;> fin_cases j
  · simp [fderiv_witness_zero]
  · simp [fderiv_witness_zero]
  · simp [fderiv_witness_one]
  · simp [fderiv_witness_one]
  · dsimp [witnessProblem, witnessResidual]
    rw [fderiv_witness_two]; simp
  · dsimp [witnessProblem, witnessResidual]
    rw [fderiv_witness_two]; simp

/-- Exact gradient `g(x) = J(x)ᵀ F(x)` of `witnessProblem` at any `x ∈ ℝ²`. -/
theorem nlsGrad_witnessProblem_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    nlsGrad witnessProblem x j =
      (x j - 1) + 2 * x j * ((x 0) ^ 2 + (x 1) ^ 2 + 1) := by
  rw [nlsGrad_apply, Fin.sum_univ_three]
  fin_cases j <;> simp

/-- Uniform nonzero-residual lower bound `1 ≤ ‖F(x)‖` for every `x ∈ ℝ²`, showing
`witnessProblem` is genuinely nonzero-residual everywhere. -/
theorem norm_witnessProblem_F_ge_one (x : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ ‖witnessProblem.F x‖ := by
  have hsq : 1 ≤ ‖witnessProblem.F x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [witnessProblem_F, witnessResidual_apply_zero, witnessResidual_apply_one,
      witnessResidual_apply_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 1),
      sq_nonneg ((x 0) ^ 2 + (x 1) ^ 2), sq_nonneg (x 0), sq_nonneg (x 1)]
  nlinarith [norm_nonneg (witnessProblem.F x)]

/-- Nontrivial second-order Hessian entry `C(x)₀₀ = 2(x₀² + x₁² + 1) ≥ 2 > 0` for
`witnessProblem` (Eq. (1.3)), distinguishing it from zero-residual problems where `C(x*) = 0`. -/
theorem nlsSecondHessian_witnessProblem_zero_zero (x : EuclideanSpace ℝ (Fin 2)) :
    nlsSecondHessian witnessProblem x 0 0 = 2 * ((x 0) ^ 2 + (x 1) ^ 2 + 1) := by
  rw [nlsSecondHessian_apply, Fin.sum_univ_three]
  simp only [witnessProblem_F, witnessResidual_apply_zero, witnessResidual_apply_one,
    witnessResidual_apply_two, nlsJacobian_witnessProblem]
  have hd :
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 0) x =
        (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 :=
    ((hasFDerivAt_coord_fin2 x 0).const_mul (2 : ℝ)).fderiv
  rw [hd]
  simp; ring

/-! ### 2. Initial Point and Joint Non-Vacuity of Assumptions A1 & A2 -/

/-- Initial point `x₀ = (0, 0) ∈ ℝ²` for the non-vacuity and errata counterexamples. -/
def witnessX₀ : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 0]

@[simp]
theorem witnessX₀_apply (j : Fin 2) : witnessX₀ j = 0 := by
  fin_cases j <;> simp [witnessX₀]

/-- Objective value `f(x₀) = 3 / 2 > 0` at `x₀ = (0, 0)`. -/
@[simp]
theorem nlsObj_witnessX₀ : nlsObj witnessProblem witnessX₀ = 3 / 2 := by
  rw [nlsObj_def, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, witnessProblem_F, witnessResidual_apply_zero,
    witnessResidual_apply_one, witnessResidual_apply_two, witnessX₀_apply, Real.norm_eq_abs,
    sq_abs]
  norm_num

/-- Nonzero initial gradient `g(x₀) = (-1, -1)ᵀ` at `x₀ = (0, 0)`. -/
theorem nlsGrad_witnessX₀_apply (j : Fin 2) : nlsGrad witnessProblem witnessX₀ j = -1 := by
  rw [nlsGrad_witnessProblem_apply]
  simp

private lemma levelSet_witness_coord_sq_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ levelSet witnessProblem witnessX₀) :
    (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := by
  rw [mem_levelSet_iff, nlsObj_witnessX₀, nlsObj_def, EuclideanSpace.norm_sq_eq] at hx
  simp only [Fin.sum_univ_three, witnessProblem_F, witnessResidual_apply_zero,
    witnessResidual_apply_one, witnessResidual_apply_two, Real.norm_eq_abs, sq_abs] at hx
  have hsq1 : 0 ≤ (x 0 - 1) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (x 1 - 1) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ ((x 0) ^ 2 + (x 1) ^ 2) ^ 2 := sq_nonneg _
  nlinarith

/-- Boundedness of the sublevel set `𝒟 = {x ∈ ℝ² | f(x) ≤ f(x₀)}` with radius `ω = 1`
(Assumption A1). -/
theorem mem_levelSet_witness_norm_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ levelSet witnessProblem witnessX₀) :
    ‖x‖ ≤ 1 := by
  have hcoord := levelSet_witness_coord_sq_le hx
  have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg x]

/-- Global `2`-Lipschitz bound on the Jacobian `J(x)` of `witnessProblem` in the induced
Euclidean operator 2-norm (`L₁ = 2` in Assumption A2). -/
theorem matrixTwoNorm_jacobian_sub_witness (x y : EuclideanSpace ℝ (Fin 2)) :
    matrixTwoNorm (nlsJacobian witnessProblem x - nlsJacobian witnessProblem y) ≤
      2 * ‖x - y‖ := by
  rw [matrixTwoNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hnorm_v : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_xy : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hnorm_av :
      ‖Matrix.toEuclideanLin (nlsJacobian witnessProblem x - nlsJacobian witnessProblem y) v‖ ^ 2 =
        4 * ((x 0 - y 0) * v 0 + (x 1 - y 1) * v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.sub_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, nlsJacobian_witnessProblem, Real.norm_eq_abs, sq_abs]
    ring
  have hcs :
      ((x 0 - y 0) * v 0 + (x 1 - y 1) * v 1) ^ 2 ≤
        ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * ((v 0) ^ 2 + (v 1) ^ 2) := by
    nlinarith [sq_nonneg ((x 0 - y 0) * v 1 - (x 1 - y 1) * v 0)]
  let A := nlsJacobian witnessProblem x - nlsJacobian witnessProblem y
  have hsq :
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap v‖ ^ 2 ≤ (2 * ‖x - y‖ * ‖v‖) ^ 2 := by
    change ‖Matrix.toEuclideanLin A v‖ ^ 2 ≤ (2 * ‖x - y‖ * ‖v‖) ^ 2
    nlinarith
  have hlhs : 0 ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap v‖ := norm_nonneg _
  have hrhs : 0 ≤ 2 * ‖x - y‖ * ‖v‖ := by positivity
  nlinarith

/-- `3`-Lipschitz bound on the residual `F(x)` of `witnessProblem` across the sublevel set `𝒟`
(`L₂ = 3` in Assumption A2). -/
theorem norm_residual_sub_witness {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ levelSet witnessProblem witnessX₀)
    (hy : y ∈ levelSet witnessProblem witnessX₀) :
    ‖witnessProblem.F x - witnessProblem.F y‖ ≤ 3 * ‖x - y‖ := by
  have hx1 := levelSet_witness_coord_sq_le hx
  have hy1 := levelSet_witness_coord_sq_le hy
  have hnorm_xy : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hdiff2 :
      ((x 0) ^ 2 + (x 1) ^ 2 + 1) - ((y 0) ^ 2 + (y 1) ^ 2 + 1) =
        (x 0 + y 0) * (x 0 - y 0) + (x 1 + y 1) * (x 1 - y 1) := by
    ring
  have hcs :
      ((x 0 + y 0) * (x 0 - y 0) + (x 1 + y 1) * (x 1 - y 1)) ^ 2 ≤
        ((x 0 + y 0) ^ 2 + (x 1 + y 1) ^ 2) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    nlinarith [sq_nonneg ((x 0 + y 0) * (x 1 - y 1) - (x 1 + y 1) * (x 0 - y 0))]
  have hsum_sq : (x 0 + y 0) ^ 2 + (x 1 + y 1) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hnorm_f :
      ‖witnessProblem.F x - witnessProblem.F y‖ ^ 2 ≤ (3 * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, witnessProblem_F, witnessResidual_apply_zero,
      witnessResidual_apply_one, witnessResidual_apply_two, Real.norm_eq_abs, sq_abs]
    have h0 : (x 0 - 1) - (y 0 - 1) = x 0 - y 0 := by ring
    have h1 : (x 1 - 1) - (y 1 - 1) = x 1 - y 1 := by ring
    rw [h0, h1, hdiff2]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  nlinarith [norm_nonneg (witnessProblem.F x - witnessProblem.F y), norm_nonneg (x - y)]

/-- Joint witness inhabiting standing convergence assumptions A1 and A2 (`ω = 1`, `L₁ = 2`,
`L₂ = 3`) on the overdetermined nonzero-residual nonlinear least-squares problem
`witnessProblem` from `witnessX₀`. -/
def witnessAssumptions : ASDHAssumptions witnessProblem witnessX₀ where
  ω := 1
  ω_pos := by norm_num
  levelSet_bdd _ hx := mem_levelSet_witness_norm_le hx
  L₁ := 2
  L₂ := 3
  L₁_pos := by norm_num
  L₂_pos := by norm_num
  jacobian_lipschitz x _ y _ := matrixTwoNorm_jacobian_sub_witness x y
  residual_lipschitz _ hx _ hy := norm_residual_sub_witness hx hy

/-- Non-vacuity theorem confirming `ASDHAssumptions witnessProblem witnessX₀` is inhabited. -/
theorem nonempty_asdhAssumptions_witness :
    Nonempty (ASDHAssumptions witnessProblem witnessX₀) :=
  ⟨witnessAssumptions⟩

/-- Concrete hyperparameter witness for Algorithm 1 (ASDH) with `η_k = 1 / 2 ∈ [1 / 10, 17 / 20]`
satisfying `ηMax < 1`. -/
def witnessParams : ASDHParams where
  γ := 1 / 5
  θ := 1 / 10
  ηMin := 1 / 10
  ηMax := 17 / 20
  l := 1 / 10
  u := 10
  ρ := 1 / 10000
  η _ := 1 / 2
  γ_pos := by norm_num
  γ_lt_one := by norm_num
  θ_pos := by norm_num
  θ_lt_one := by norm_num
  ηMin_nonneg := by norm_num
  ηMin_le_ηMax := by norm_num
  ηMax_le_one := by norm_num
  l_pos := by norm_num
  l_le_one := by norm_num
  one_le_u := by norm_num
  ρ_pos := by norm_num
  η_mem _ := ⟨by norm_num, by norm_num⟩

/-- `witnessParams` satisfies the strong convergence condition `ηMax < 1` of Theorem 3.4. -/
theorem witnessParams_etaMax_lt_one : witnessParams.ηMax < 1 := by
  dsimp [witnessParams]
  norm_num

/-- At `k = 0` on `witnessProblem` from `witnessX₀`, the repaired search direction
`d₀ = -H₀⁻¹ g₀ = (1, 1)ᵀ` achieves strict descent `⟪g₀, d₀⟫ = -2 < 0`. -/
theorem asdhRun_witness_zero_descent :
    inner ℝ (nlsGrad witnessProblem witnessX₀)
      (asdhRun witnessProblem witnessParams witnessX₀ 0).d = -2 := by
  rw [asdhRun_zero, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [asdhDirection_apply, nlsGrad_witnessX₀_apply, RCLike.inner_apply, conj_trivial]
  norm_num

/-! ### 3. Counterexample 1: Sign Error in Eq. (2.20) (`nlspaper1.tex:351`) -/

/-- Literal printed search direction `d_k = H_k⁻¹ g_k` from `nlspaper1.tex:351`, Eq. (2.20), which
omits the minus sign present in `H_k d_k = -g_k` (`nlspaper1.tex:311`) and in the proof of Lemma
3.1 (`nlspaper1.tex:481`). -/
def literalDirectionEq23 {n : ℕ}
    (h g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ g i / h i

@[simp]
theorem literalDirectionEq23_apply {n : ℕ}
    (h g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    literalDirectionEq23 h g i = g i / h i := by
  simp [literalDirectionEq23]

/-- **Erratum 1 counterexample (`nlspaper1.tex:351`, Eq. (2.20))**: on `witnessProblem` at
`witnessX₀` (where all standing assumptions `ASDHAssumptions` hold), the literal un-negated
formula `d₀ = H₀⁻¹ g₀` yields `⟪g₀, d₀⟫ = 2 > 0` (strict ascent), contradicting Lemma 3.1
(`g_kᵀ d_k ≤ -m₁ ‖g_k‖²` for every `m₁ > 0`). -/
theorem erratum_eq23_literal_ascent :
    let h₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1
    let g₀ := nlsGrad witnessProblem witnessX₀
    inner ℝ g₀ (literalDirectionEq23 h₀ g₀) = 2 := by
  dsimp only
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [literalDirectionEq23_apply, nlsGrad_witnessX₀_apply, RCLike.inner_apply, conj_trivial]
  norm_num

/-- **Erratum 1 line-search failure (`nlspaper1.tex:351`, Eq. (2.20))**: under the literal
un-negated direction `d₀ = H₀⁻¹ g₀` on `witnessProblem` at `witnessX₀`, the nonmonotone Armijo
`f(x₀ + α d₀) ≤ P₀ + θ α ⟪g₀, d₀⟫` fails for every `α > 0` and every `θ ∈ (0, 1)`. -/
theorem erratum_eq23_literal_armijo_fails {α θ : ℝ} (hα : 0 < α) (hθ : θ < 1) :
    let h₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1
    let g₀ := nlsGrad witnessProblem witnessX₀
    let dLit := literalDirectionEq23 h₀ g₀
    nlsObj witnessProblem witnessX₀ + θ * α * inner ℝ g₀ dLit <
      nlsObj witnessProblem (witnessX₀ + α • dLit) := by
  dsimp only
  rw [erratum_eq23_literal_ascent, nlsObj_witnessX₀, nlsObj_def, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, witnessProblem_F,
    witnessResidual_apply_zero, witnessResidual_apply_one, witnessResidual_apply_two,
    witnessX₀_apply, literalDirectionEq23_apply, nlsGrad_witnessX₀_apply, Real.norm_eq_abs,
    sq_abs]
  have hobj :
      (1 / 2 : ℝ) * ((0 + α * (-1 / 1) - 1) ^ 2 + (0 + α * (-1 / 1) - 1) ^ 2 +
        ((0 + α * (-1 / 1)) ^ 2 + (0 + α * (-1 / 1)) ^ 2 + 1) ^ 2) =
        3 / 2 + 2 * α + 3 * α ^ 2 + 2 * α ^ 4 := by
    ring
  rw [hobj]
  nlinarith [sq_nonneg α, sq_nonneg (α ^ 2)]

/-! ### 4. Counterexample 2: Lower Summation Index in Eq. (2.23) (`nlspaper1.tex:378`) -/

/-- Literal printed average objective `ψ_k = (1 / (k + 1)) ∑_{i=1}^k f(x_i)` from
`nlspaper1.tex:378`, Eq. (2.23), whose lower summation index starts at `i = 1` instead of
`i = 0`. -/
def literalPsiEq26 {m n : ℕ} (prob : NLSProblem m n)
    (xs : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.Ico 1 (k + 1), nlsObj prob (xs i)

@[simp]
theorem literalPsiEq26_zero {m n : ℕ} (prob : NLSProblem m n)
    (xs : ℕ → EuclideanSpace ℝ (Fin n)) :
    literalPsiEq26 prob xs 0 = 0 := by
  simp [literalPsiEq26]

/-- Concrete `ASDHParams` with constant nonmonotone weights `η_k ≡ 1` (Remark A(iii)). -/
def witnessParamsEtaOne : ASDHParams where
  γ := 1 / 5
  θ := 1 / 1000
  ηMin := 0
  ηMax := 1
  l := 1 / 100
  u := 100
  ρ := 1 / 10000
  η := fun _ ↦ 1
  γ_pos := by norm_num
  γ_lt_one := by norm_num
  θ_pos := by norm_num
  θ_lt_one := by norm_num
  ηMin_nonneg := by norm_num
  ηMin_le_ηMax := by norm_num
  ηMax_le_one := by norm_num
  l_pos := by norm_num
  l_le_one := by norm_num
  one_le_u := by norm_num
  ρ_pos := by norm_num
  η_mem := fun _ ↦ ⟨by norm_num, le_rfl⟩

/-- **Erratum 2 counterexample (`nlspaper1.tex:378`, Eq. (2.23))**: on `witnessProblem` starting at
`witnessX₀` with `η_k ≡ 1`, we have `P₀ = 3 / 2` whereas the literal `ψ₀` starting at `i = 1`
equals `0`, refuting both Remark A(iii) (`P_k = ψ_k`) and Lemma 3.2 (`f(x_k) ≤ P_k ≤ ψ_k`) at
`k = 0`. -/
theorem erratum_eq26_counterexample :
    let xs := fun k ↦ (asdhRun witnessProblem witnessParamsEtaOne witnessX₀ k).x
    (∀ k : ℕ, witnessParamsEtaOne.η k = 1) ∧
      literalPsiEq26 witnessProblem xs 0 <
        (asdhRun witnessProblem witnessParamsEtaOne witnessX₀ 0).P ∧
      (asdhRun witnessProblem witnessParamsEtaOne witnessX₀ 0).P = 3 / 2 := by
  dsimp only
  refine ⟨fun _ ↦ rfl, ?_, ?_⟩
  · rw [literalPsiEq26_zero, asdhRun_zero, nlsObj_witnessX₀]
    norm_num
  · rw [asdhRun_zero, nlsObj_witnessX₀]

/-- Contrast with the repaired lower summation index `i = 0` (`avgObj` in `Defs.lean`), for which
`avgObj witnessProblem xs 0 = P₀ = 3 / 2` holds identically. -/
theorem repaired_avgObj_witness_zero (p : ASDHParams) :
    let xs := fun k ↦ (asdhRun witnessProblem p witnessX₀ k).x
    avgObj witnessProblem xs 0 = (asdhRun witnessProblem p witnessX₀ 0).P := by
  dsimp only
  rw [avgObj_def]
  simp [Finset.range_one, asdhRun_zero]

/-- Instantiation of Theorem 3.4 (`asdh_global_convergence`) on the overdetermined nonzero-residual
nonlinear least-squares witness `witnessProblem` with `witnessParams` (`ηMax = 17/20 < 1`): the
iterates remain in `levelSet witnessProblem witnessX₀` and `‖g_k‖ → 0` as `k → ∞`. -/
theorem witness_asdh_global_convergence :
    (∀ k : ℕ, (asdhRun witnessProblem witnessParams witnessX₀ k).x ∈
      levelSet witnessProblem witnessX₀) ∧
    Filter.Tendsto
      (fun k : ℕ ↦ ‖nlsGrad witnessProblem (asdhRun witnessProblem witnessParams witnessX₀ k).x‖)
      Filter.atTop (nhds 0) := by
  have h := asdh_global_convergence witnessProblem witnessParams witnessX₀ witnessAssumptions
  exact ⟨h.1, h.2.2 witnessParams_etaMax_lt_one⟩

/-! ### 5. Component Benchmarks for Lemma 2.1, Safeguarding, and Spectral Clamping -/

/-- Benchmark check on `nonnegDiagLS` (Lemma 2.1): a negative ratio `c₀ / s₀ = -1` projects to `0`,
while a positive ratio `c₁ / s₁ = 2` is preserved. -/
theorem nonnegDiagLS_benchmark :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 6]
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    nonnegDiagLS c s 0 = 0 ∧ nonnegDiagLS c s 1 = 2 := by
  dsimp only
  constructor <;> simp [nonnegDiagLS_apply]; norm_num

/-- Benchmark check on `safeguardYHat` (Eqs. (2.12) and (2.14)): sign-mismatched components are
replaced by `±γ max(|ŷ_i|, ρ)` matching the sign of `s_i`. -/
theorem safeguardYHat_benchmark :
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    let yh : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3, 4]
    safeguardYHat (1 / 5) (1 / 10) s yh 0 = 3 / 5 ∧
      safeguardYHat (1 / 5) (1 / 10) s yh 1 = -(4 / 5) := by
  dsimp only
  constructor <;> simp [safeguardYHat_apply] <;> norm_num

/-- Benchmark check on `asdhDiag` (Eq. (2.18)): ratios below `l` clamp to `l`, ratios above `u`
clamp to `u`, and zero step coordinates `s_i = 0` default to `1`. -/
theorem asdhDiag_benchmark :
    let s : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 0]
    let ySafe : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 5, 30, 5]
    asdhDiag (1 / 2) 10 s ySafe 0 = 1 / 2 ∧
      asdhDiag (1 / 2) 10 s ySafe 1 = 10 ∧
      asdhDiag (1 / 2) 10 s ySafe 2 = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> simp [asdhDiag_apply] <;> norm_num

end

end

end Papers.arxiv_2002_01871
