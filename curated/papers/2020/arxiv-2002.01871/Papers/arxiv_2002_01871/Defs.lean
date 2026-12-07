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

public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.Diagonal

/-!
# Core Definitions for the ASDH Nonlinear Least-Squares Method

Definitions for Awwal, Kumam, and Mohammad (2020), *Iterative algorithm with structured diagonal
Hessian approximation for solving nonlinear least squares problems* (`arXiv:2002.01871v1`):

- Nonlinear least-squares objective `nlsObj` (`f(x) = (1/2) ‖F(x)‖²`, Eq. (1.1)), Jacobian
  `nlsJacobian`, induced 2-norm `matrixTwoNorm`, gradient `nlsGrad` (`J(x)ᵀ F(x)`, Eq. (1.2)), and
  structured Hessian `nlsHessian` (`J(x)ᵀ J(x) + C(x)`, Eq. (1.3)).
- Structured secant components `yHat` and `yBar` (Eq. (2.7)), closed-form nonnegative diagonal
  least-squares solution `nonnegDiagLS` (Lemma 2.1, Eq. (2.9)), and sign-matching safeguards
  `safeguardYHat` and `safeguardYBar` (Eqs. (2.12)–(2.15)).
- Safeguarded diagonal Hessian update `asdhDiag` (Eq. (2.18)), search direction `asdhDirection`
  (repaired Eq. (2.20), `d_k = -H_k⁻¹ g_k`), Zhang–Hager nonmonotone Armijo backtracking
  `asdhBacktrackExp` / `asdhStepSize`, and full Algorithm 1 iteration `asdhRun`.
- Standing convergence hypotheses `ASDHAssumptions` (Assumptions A1 and A2).
-/

namespace Papers.arxiv_2002_01871

open scoped InnerProductSpace Matrix

@[expose] public section

noncomputable section

/-- Twice continuously differentiable residual map `F : ℝⁿ → ℝᵐ` defining the nonlinear
least-squares problem `min_{x ∈ ℝⁿ} (1/2) ‖F(x)‖²` (Section 1, Eq. (1.1)). -/
structure NLSProblem (m n : ℕ) where
  /-- Residual vector function `F : ℝⁿ → ℝᵐ`. -/
  F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  /-- Twice continuous differentiability of `F` on `ℝⁿ`. -/
  contDiff_F : ContDiff ℝ 2 F

/-- Induced Euclidean operator 2-norm `‖A‖₂ = sup_{‖v‖₂ = 1} ‖A v‖₂` of `A ∈ ℝ^{m × n}`
(Section 1, line 137). -/
def matrixTwoNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

theorem matrixTwoNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixTwoNorm A = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ := rfl

@[simp]
theorem matrixTwoNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixTwoNorm A := norm_nonneg _

theorem norm_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin A v‖ ≤ matrixTwoNorm A * ‖v‖ :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm v

/-- Nonlinear least-squares objective `f(x) = (1 / 2) * ‖F(x)‖²` (Eq. (1.1)). -/
def nlsObj {m n : ℕ} (prob : NLSProblem m n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖prob.F x‖ ^ 2

theorem nlsObj_def {m n : ℕ} (prob : NLSProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    nlsObj prob x = (1 / 2 : ℝ) * ‖prob.F x‖ ^ 2 := rfl

@[simp]
theorem nlsObj_nonneg {m n : ℕ} (prob : NLSProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ nlsObj prob x := by
  rw [nlsObj_def]; positivity

/-- Jacobian matrix `J(x) ∈ ℝ^{m × n}` of `F` at `x`, with `(i, j)`-entry `∂F_i/∂x_j(x)`. -/
def nlsJacobian {m n : ℕ} (prob : NLSProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ fderiv ℝ (fun z ↦ prob.F z i) x (EuclideanSpace.single j 1)

theorem nlsJacobian_apply {m n : ℕ} (prob : NLSProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    nlsJacobian prob x i j = fderiv ℝ (fun z ↦ prob.F z i) x (EuclideanSpace.single j 1) := rfl

/-- Structured gradient `g(x) = J(x)ᵀ F(x)` of `f(x) = (1/2) ‖F(x)‖²` (Eq. (1.2)). -/
def nlsGrad {m n : ℕ} (prob : NLSProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((nlsJacobian prob x)ᵀ.mulVec fun i ↦ prob.F x i)

@[simp]
theorem nlsGrad_apply {m n : ℕ} (prob : NLSProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    nlsGrad prob x j = ∑ i : Fin m, nlsJacobian prob x i j * prob.F x i := by
  simp [nlsGrad, Matrix.mulVec, dotProduct]

/-- Second-order Hessian term `C(x) = ∑_{i=1}^m F_i(x) ∇² F_i(x) ∈ ℝ^{n × n}` (Eq. (1.3)). -/
def nlsSecondHessian {m n : ℕ} (prob : NLSProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun j k ↦ ∑ i : Fin m,
    prob.F x i * fderiv ℝ (fun z ↦ nlsJacobian prob z i j) x (EuclideanSpace.single k 1)

theorem nlsSecondHessian_apply {m n : ℕ} (prob : NLSProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    nlsSecondHessian prob x j k = ∑ i : Fin m,
      prob.F x i * fderiv ℝ (fun z ↦ nlsJacobian prob z i j) x (EuclideanSpace.single k 1) := rfl

/-- Full structured Hessian `H(x) = J(x)ᵀ J(x) + C(x)` of `f(x)` (Eq. (1.3)). -/
def nlsHessian {m n : ℕ} (prob : NLSProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (nlsJacobian prob x)ᵀ * nlsJacobian prob x + nlsSecondHessian prob x

theorem nlsHessian_def {m n : ℕ} (prob : NLSProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) :
    nlsHessian prob x = (nlsJacobian prob x)ᵀ * nlsJacobian prob x + nlsSecondHessian prob x := rfl

/-- First structured secant vector `ŷ_{k-1} = J_kᵀ J_k s_{k-1}` (Eq. (2.7)). -/
def yHat {m n : ℕ} (prob : NLSProblem m n)
    (xPrev xCurr : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2
    (((nlsJacobian prob xCurr)ᵀ * nlsJacobian prob xCurr).mulVec fun j ↦ xCurr j - xPrev j)

theorem yHat_apply {m n : ℕ} (prob : NLSProblem m n)
    (xPrev xCurr : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    yHat prob xPrev xCurr i =
      (((nlsJacobian prob xCurr)ᵀ * nlsJacobian prob xCurr).mulVec fun j ↦ xCurr j - xPrev j) i :=
  rfl

/-- Second structured secant vector `ȳ_{k-1} = (J_k - J_{k-1})ᵀ F_k` (Eq. (2.7)). -/
def yBar {m n : ℕ} (prob : NLSProblem m n)
    (xPrev xCurr : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2
    ((nlsJacobian prob xCurr - nlsJacobian prob xPrev)ᵀ.mulVec fun i ↦ prob.F xCurr i)

theorem yBar_apply {m n : ℕ} (prob : NLSProblem m n)
    (xPrev xCurr : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    yBar prob xPrev xCurr i =
      ((nlsJacobian prob xCurr - nlsJacobian prob xPrev)ᵀ.mulVec fun r ↦ prob.F xCurr r) i :=
  rfl

/-- Closed-form minimizer of `min_{d ≥ 0} (1/2) ‖diag(d) s - c‖²` (Lemma 2.1, Eq. (2.9)). -/
def nonnegDiagLS {n : ℕ}
    (c s : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if s i ≠ 0 ∧ 0 < c i / s i then c i / s i else 0

@[simp]
theorem nonnegDiagLS_apply {n : ℕ}
    (c s : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nonnegDiagLS c s i = if s i ≠ 0 ∧ 0 < c i / s i then c i / s i else 0 := rfl

/-- Sign-matching safeguard for `ŷ_{k-1}` (Cases (ai) and (bi), Eqs. (2.12) and (2.14)). -/
def safeguardYHat {n : ℕ} (γ ρ : ℝ)
    (s yh : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if 0 < s i then
      if yh i ≤ 0 then γ * max |yh i| ρ else yh i
    else if s i < 0 then
      if 0 ≤ yh i then -γ * max (yh i) ρ else yh i
    else
      yh i

@[simp]
theorem safeguardYHat_apply {n : ℕ} (γ ρ : ℝ)
    (s yh : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    safeguardYHat γ ρ s yh i =
      if 0 < s i then
        if yh i ≤ 0 then γ * max |yh i| ρ else yh i
      else if s i < 0 then
        if 0 ≤ yh i then -γ * max (yh i) ρ else yh i
      else
        yh i := rfl

/-- Sign-matching safeguard for `ȳ_{k-1}` (Cases (aii) and (bii), Eqs. (2.13) and (2.15)), where
`jfCurr = J_kᵀ F_k` and `jfPrev = J_{k-1}ᵀ F_k`. -/
def safeguardYBar {n : ℕ} (γ ρ : ℝ)
    (s yb jfCurr jfPrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if 0 < s i then
      if yb i ≤ 0 then γ * max (max |jfCurr i| |jfPrev i|) ρ else yb i
    else if s i < 0 then
      if 0 ≤ yb i then -γ * max (max |jfCurr i| |jfPrev i|) ρ else yb i
    else
      yb i

@[simp]
theorem safeguardYBar_apply {n : ℕ} (γ ρ : ℝ)
    (s yb jfCurr jfPrev : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    safeguardYBar γ ρ s yb jfCurr jfPrev i =
      if 0 < s i then
        if yb i ≤ 0 then γ * max (max |jfCurr i| |jfPrev i|) ρ else yb i
      else if s i < 0 then
        if 0 ≤ yb i then -γ * max (max |jfCurr i| |jfPrev i|) ρ else yb i
      else
        yb i := rfl

/-- Safeguarded diagonal Hessian entries `h_k^i ∈ [l, u]` (Eq. (2.18)). -/
def asdhDiag {n : ℕ} (l u : ℝ)
    (s ySafe : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if s i = 0 then 1
    else
      let r := ySafe i / s i
      if r < l then l else if u < r then u else r

@[simp]
theorem asdhDiag_apply {n : ℕ} (l u : ℝ)
    (s ySafe : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    asdhDiag l u s ySafe i =
      if s i = 0 then 1
      else
        let r := ySafe i / s i
        if r < l then l else if u < r then u else r := rfl

/-- Diagonal Hessian approximation `H_k = diag(h_k)` (Eq. (2.16)). -/
def asdhHessian {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ h i

theorem asdhHessian_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) :
    asdhHessian h = Matrix.diagonal fun i ↦ h i := rfl

/-- Search direction `d_k = -H_k⁻¹ g_k` solving `H_k d_k = -g_k` (line 311; repaired sign in
Eq. (2.20)). -/
def asdhDirection {n : ℕ}
    (h g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ -g i / h i

@[simp]
theorem asdhDirection_apply {n : ℕ}
    (h g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    asdhDirection h g i = -g i / h i := rfl

/-- Hyperparameters and nonmonotone weight schedule for Algorithm 1 (ASDH, Step 0, Eq. (2.22)). -/
structure ASDHParams where
  /-- Safeguard shrinking parameter `γ ∈ (0, 1)`. -/
  γ : ℝ
  /-- Armijo sufficient-decrease parameter `θ ∈ (0, 1)`. -/
  θ : ℝ
  /-- Lower bound on nonmonotone weights `η_k`. -/
  ηMin : ℝ
  /-- Upper bound on nonmonotone weights `η_k`. -/
  ηMax : ℝ
  /-- Lower spectral safeguard `l > 0`, `l ≤ 1`. -/
  l : ℝ
  /-- Upper spectral safeguard `u ≥ 1`. -/
  u : ℝ
  /-- Safeguard positivity floor `ρ > 0`. -/
  ρ : ℝ
  /-- Nonmonotone weight sequence `η_k ∈ [η_min, η_max]`. -/
  η : ℕ → ℝ
  γ_pos : 0 < γ
  γ_lt_one : γ < 1
  θ_pos : 0 < θ
  θ_lt_one : θ < 1
  ηMin_nonneg : 0 ≤ ηMin
  ηMin_le_ηMax : ηMin ≤ ηMax
  ηMax_le_one : ηMax ≤ 1
  l_pos : 0 < l
  l_le_one : l ≤ 1
  one_le_u : 1 ≤ u
  ρ_pos : 0 < ρ
  η_mem : ∀ k : ℕ, η k ∈ Set.Icc ηMin ηMax

/-- Iteration state `(x_k, h_k, d_k, α_k, P_k, Q_k)` of Algorithm 1 (ASDH). -/
structure ASDHState (n : ℕ) where
  /-- Current iterate `x_k ∈ ℝⁿ`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Diagonal entries `h_k` of the Hessian approximation `H_k`. -/
  h : EuclideanSpace ℝ (Fin n)
  /-- Search direction `d_k = -H_k⁻¹ g_k`. -/
  d : EuclideanSpace ℝ (Fin n)
  /-- Accepted Armijo step size `α_k > 0`. -/
  α : ℝ
  /-- Zhang–Hager nonmonotone reference value `P_k`. -/
  P : ℝ
  /-- Zhang–Hager cumulative weight `Q_k`. -/
  Q : ℝ

/-- Nonmonotone Armijo line-search merit function along ray `α ↦ x + α • d`, anchored at
`φ(0) = P` so `φ(α) ≤ φ(0) + θ * α * ⟪g, d⟫` encodes Eq. (2.21). -/
def asdhMerit {m n : ℕ} (prob : NLSProblem m n) (P : ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) : ℝ :=
  if α = 0 then P else nlsObj prob (x + α • d)

@[simp]
theorem asdhMerit_zero {m n : ℕ} (prob : NLSProblem m n) (P : ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    asdhMerit prob P x d 0 = P := by simp [asdhMerit]

theorem asdhMerit_of_ne_zero {m n : ℕ} (prob : NLSProblem m n) (P : ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ≠ 0) :
    asdhMerit prob P x d α = nlsObj prob (x + α • d) := by simp [asdhMerit, hα]

/-- Backtracking halving exponent `ℓ` for the nonmonotone Armijo condition (Step 3). -/
def asdhBacktrackExp {m n : ℕ} (prob : NLSProblem m n) (θ P : ℝ)
    (x d g : EuclideanSpace ℝ (Fin n)) : ℕ :=
  Optimization.backtrackArmijoExp (asdhMerit prob P x d) (1 / 2) θ (inner ℝ g d)

/-- Accepted nonmonotone Armijo step length `α_k = (1/2)^ℓ` (Steps 3–4). -/
def asdhStepSize {m n : ℕ} (prob : NLSProblem m n) (θ P : ℝ)
    (x d g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) ^ asdhBacktrackExp prob θ P x d g

theorem asdhStepSize_pos {m n : ℕ} (prob : NLSProblem m n) (θ P : ℝ)
    (x d g : EuclideanSpace ℝ (Fin n)) :
    0 < asdhStepSize prob θ P x d g := by
  rw [asdhStepSize]; positivity

theorem asdhStepSize_le_one {m n : ℕ} (prob : NLSProblem m n) (θ P : ℝ)
    (x d g : EuclideanSpace ℝ (Fin n)) :
    asdhStepSize prob θ P x d g ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- Single transition step `k ↦ k + 1` of Algorithm 1 (ASDH, Steps 4–9). -/
def asdhNextState {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (k : ℕ) (st : ASDHState n) : ASDHState n :=
  let xNext := st.x + st.α • st.d
  let s := st.α • st.d
  let yhSafe := safeguardYHat p.γ p.ρ s (yHat prob st.x xNext)
  let jfCurr : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 ((nlsJacobian prob xNext)ᵀ.mulVec fun i ↦ prob.F xNext i)
  let jfPrev : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 ((nlsJacobian prob st.x)ᵀ.mulVec fun i ↦ prob.F xNext i)
  let ybSafe := safeguardYBar p.γ p.ρ s (yBar prob st.x xNext) jfCurr jfPrev
  let hNext := asdhDiag p.l p.u s (yhSafe + ybSafe)
  let gNext := nlsGrad prob xNext
  let dNext := asdhDirection hNext gNext
  let QNext := p.η k * st.Q + 1
  let PNext := (p.η k * st.Q * st.P + nlsObj prob xNext) / QNext
  let αNext := asdhStepSize prob p.θ PNext xNext dNext gNext
  { x := xNext, h := hNext, d := dNext, α := αNext, P := PNext, Q := QNext }

/-- Full sequence of iterates `k ↦ ASDHState n` generated by Algorithm 1 (ASDH) from `x₀`. -/
def asdhRun {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → ASDHState n
  | 0 =>
    let h₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ 1
    let g₀ := nlsGrad prob x₀
    let d₀ := asdhDirection h₀ g₀
    let P₀ := nlsObj prob x₀
    { x := x₀, h := h₀, d := d₀, α := asdhStepSize prob p.θ P₀ x₀ d₀ g₀, P := P₀, Q := 1 }
  | k + 1 => asdhNextState prob p k (asdhRun prob p x₀ k)

theorem asdhRun_zero {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    asdhRun prob p x₀ 0 =
      let h₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ 1
      let g₀ := nlsGrad prob x₀
      let d₀ := asdhDirection h₀ g₀
      let P₀ := nlsObj prob x₀
      { x := x₀, h := h₀, d := d₀, α := asdhStepSize prob p.θ P₀ x₀ d₀ g₀, P := P₀, Q := 1 } :=
  rfl

theorem asdhRun_succ {m n : ℕ} (prob : NLSProblem m n) (p : ASDHParams)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    asdhRun prob p x₀ (k + 1) = asdhNextState prob p k (asdhRun prob p x₀ k) := rfl

/-- Average objective `ψ_k = (1 / (k + 1)) ∑_{i=0}^k f(x_i)` (repaired lower index `i = 0` in
Eq. (2.23) so `P_k ≤ ψ_k` in Lemma 3.2 and `P_k = ψ_k` for `η_k ≡ 1` hold for all `k ≥ 0`). -/
def avgObj {m n : ℕ} (prob : NLSProblem m n)
    (xs : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.range (k + 1), nlsObj prob (xs i)

theorem avgObj_def {m n : ℕ} (prob : NLSProblem m n)
    (xs : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgObj prob xs k = (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.range (k + 1), nlsObj prob (xs i) :=
  rfl

/-- Sublevel set `𝒟 = {x ∈ ℝⁿ | f(x) ≤ f(x₀)}` (Assumption A1, line 452). -/
def levelSet {m n : ℕ} (prob : NLSProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | nlsObj prob x ≤ nlsObj prob x₀}

theorem mem_levelSet_iff {m n : ℕ} (prob : NLSProblem m n)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    x ∈ levelSet prob x₀ ↔ nlsObj prob x ≤ nlsObj prob x₀ := Iff.rfl

@[simp]
theorem self_mem_levelSet {m n : ℕ} (prob : NLSProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    x₀ ∈ levelSet prob x₀ := by
  rw [mem_levelSet_iff]

/-- Standing convergence assumptions A1 and A2 (Section 3, lines 452–460). -/
structure ASDHAssumptions {m n : ℕ} (prob : NLSProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) where
  /-- Bound `ω > 0` on `𝒟` (Assumption A1). -/
  ω : ℝ
  ω_pos : 0 < ω
  levelSet_bdd : ∀ x ∈ levelSet prob x₀, ‖x‖ ≤ ω
  /-- Lipschitz constant `L₁ > 0` for `J` on `𝒟` (Assumption A2). -/
  L₁ : ℝ
  /-- Lipschitz constant `L₂ > 0` for `F` on `𝒟` (Assumption A2). -/
  L₂ : ℝ
  L₁_pos : 0 < L₁
  L₂_pos : 0 < L₂
  jacobian_lipschitz : ∀ x ∈ levelSet prob x₀, ∀ y ∈ levelSet prob x₀,
    matrixTwoNorm (nlsJacobian prob x - nlsJacobian prob y) ≤ L₁ * ‖x - y‖
  residual_lipschitz : ∀ x ∈ levelSet prob x₀, ∀ y ∈ levelSet prob x₀,
    ‖prob.F x - prob.F y‖ ≤ L₂ * ‖x - y‖

end

end

end Papers.arxiv_2002_01871
