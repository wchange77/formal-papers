module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew J. H. Wright, "Enhancing Neural Network Differential Equation Solvers", arXiv:2301.13146
(v1), https://arxiv.org/abs/2301.13146. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Recursive Error Correction for Neural Network Differential Equation Solvers

Formalization of Section 3.3 (Error correction) and the Section 5 forward-pass complexity analysis
of Matthew J. H. Wright, *Enhancing Neural Network Differential Equation Solvers*,
`arXiv:2301.13146v1`, under standard Lean axioms.

We formalize the concrete residual identities for the Poisson and Poisson-Boltzmann operators on
`EuclideanSpace ℝ (Fin d)`, the general recursive operator decomposition
$\mathbf{F}_0[\phi] = \mathbf{A}[\phi] + \mathbf{B}[\phi] + \mathbf{C}$ and its $k$-th error
correction $\mathbf{F}_k$, the telescoping identity
$\mathbf{F}_k[u] = \mathbf{F}_0[\sum_{j < k} \mathcal{N}_j + u]$, the empirical loss $\mathcal{L}_k$
under Dirichlet boundary data, the concrete $C^2(\mathbb{R}^d, \mathbb{R})$ submodule instantiation
for Poisson's equation, the Euclidean inverse function theorem, locally guarded residual-to-error
convergence and Lipschitz big-$O$ bounds together with a smooth global counterexample when the
domain-neighborhood guard is omitted, and the uncached versus cached forward-pass counts.

## Main declarations

* `Papers.«arxiv-2301.13146».poissonResidualOp`,
  `Papers.«arxiv-2301.13146».poissonResidualOp_error`,
  `Papers.«arxiv-2301.13146».poissonBoltzmannOp`,
  `Papers.«arxiv-2301.13146».poissonBoltzmannOp_error`: concrete residual identities for the
  Poisson and semilinear Poisson-Boltzmann operators on $\mathbb{R}^d$.
* `Papers.«arxiv-2301.13146».initialDiffOp`, `Papers.«arxiv-2301.13146».prefixApproxSum`,
  `Papers.«arxiv-2301.13146».cumulativeApprox`, `Papers.«arxiv-2301.13146».errorSeq`,
  `Papers.«arxiv-2301.13146».errorCorrectionOp`: abstract linear-plus-nonlinear differential
  operator recursion, cumulative network approximations $\mathcal{N}^{(K)}$, exact error sequence
  $\phi_k$, and recursive error-correction operators $\mathbf{F}_k$.
* `Papers.«arxiv-2301.13146».errorCorrectionOp_eq_initialDiffOp_shift`,
  `Papers.«arxiv-2301.13146».errorCorrectionOp_apply_net_eq_initialDiffOp_cumulativeApprox`,
  `Papers.«arxiv-2301.13146».errorCorrectionOp_errorSeq_eq_zero`,
  `Papers.«arxiv-2301.13146».errorCorrectionOp_eq_zero_iff_of_unique`,
  `Papers.«arxiv-2301.13146».errorCorrectionOp_zero_nonlinear`: master telescoping identity,
  cumulative residual identity $\mathbf{F}_k[\mathcal{N}_k] = \mathbf{F}_0[\mathcal{N}^{(k)}]$,
  exactness and uniqueness transfer to $\phi_k$, and simplification in the purely linear case
  $\mathbf{B} = 0$.
* `Papers.«arxiv-2301.13146».errorCorrectionLoss`,
  `Papers.«arxiv-2301.13146».errorCorrectionLoss_nonneg`,
  `Papers.«arxiv-2301.13146».errorCorrectionLoss_eq_zero_iff`,
  `Papers.«arxiv-2301.13146».errorCorrectionLoss_cumulativeApprox_eq`: empirical
  interior-plus-boundary squared loss $\mathcal{L}_k$ and its nonnegativity and vanishing
  characterization.
* `Papers.«arxiv-2301.13146».contDiffTwoSubmodule`,
  `Papers.«arxiv-2301.13146».laplacianLinearMap`,
  `Papers.«arxiv-2301.13146».errorCorrectionOp_laplacianLinearMap_succ`,
  `Papers.«arxiv-2301.13146».laplacian_errorSeq_succ_eq_neg_errorCorrectionOp`: genuine
  $C^2(\mathbb{R}^d, \mathbb{R})$ submodule instantiation recovering the $(k+1)$-th error equation
  as Poisson's equation with forcing term $-\mathbf{F}_k[\mathcal{N}_k]$.
* `Papers.«arxiv-2301.13146».exists_local_inverse_contDiffOn`: local $C^1$ inverse function
  theorem on $\mathbb{R}^n$ with two-sided Jacobian inversion.
* `Papers.«arxiv-2301.13146».rationalBumpLinear`,
  `Papers.«arxiv-2301.13146».rationalBumpNonlinear`,
  `Papers.«arxiv-2301.13146».rationalBumpOp`,
  `Papers.«arxiv-2301.13146».counterexample_global_residual_convergence`: smooth operator
  $u \mapsto u / (1 + u^2)$ with unique global zero $0$ and unit derivative at $0$ whose residual
  vanishes along $N_m = m + 1$ while $N_m \not\to 0$.
* `Papers.«arxiv-2301.13146».tendsto_of_tendsto_initialDiffOp_zero_on_nhds`,
  `Papers.«arxiv-2301.13146».tendsto_of_tendsto_initialDiffOp_zero_on_nhds_euclidean`,
  `Papers.«arxiv-2301.13146».tendsto_and_abs_cumulativeApprox_sub_le_errorCorrectionOp`,
  `Papers.«arxiv-2301.13146».tendsto_and_norm_cumulativeApprox_sub_le_errorCorrectionOp`,
  `Papers.«arxiv-2301.13146».witness_errorCorrection_corollaries`: locally guarded residual
  convergence, local Lipschitz / asymptotic $\mathcal{O}(|\mathbf{F}_k[\mathcal{N}_k]|)$ error
  bounds on $\mathbb{R}$ and $\mathbb{R}^n$, and a joint-hypothesis non-degenerate witness.
* `Papers.«arxiv-2301.13146».uncachedForwardPasses`,
  `Papers.«arxiv-2301.13146».cachedForwardPasses`,
  `Papers.«arxiv-2301.13146».two_mul_uncachedForwardPasses`,
  `Papers.«arxiv-2301.13146».uncachedForwardPasses_bounds`,
  `Papers.«arxiv-2301.13146».cachedForwardPasses_eq`: exact and quadratic/linear complexity bounds
  for uncached and cached forward passes across orders $0, \dots, k$.

## Source correspondence

* Section 3.3, unnumbered displays (`main.tex` lines 271–312): `poissonResidualOp`,
  `poissonResidualOp_error`, `poissonBoltzmannOp`, `poissonBoltzmannOp_error`.
* Section 3.3, `\label{F0}` (`main.tex` lines 318–322): `initialDiffOp`.
* Section 3.3, Theorem 5 `\label{IVT}` (`main.tex` lines 326–331):
  `exists_local_inverse_contDiffOn`.
* Section 3.3, Corollary 6 `\label{cor1}` (`main.tex` lines 333–345):
  `tendsto_of_tendsto_initialDiffOp_zero_on_nhds`,
  `tendsto_of_tendsto_initialDiffOp_zero_on_nhds_euclidean`,
  `counterexample_global_residual_convergence`, `witness_errorCorrection_corollaries`.
* Section 3.3, `\label{Fk}` & Remark (`main.tex` lines 380–388, 434): `prefixApproxSum`,
  `cumulativeApprox`, `errorSeq`, `errorCorrectionOp`, `errorCorrectionOp_eq_initialDiffOp_shift`,
  `errorCorrectionOp_apply_net_eq_initialDiffOp_cumulativeApprox`,
  `errorCorrectionOp_errorSeq_eq_zero`, `errorCorrectionOp_eq_zero_iff_of_unique`.
* Section 3.3, Corollary 7 `\label{cor2}` (`main.tex` lines 390–417):
  `tendsto_and_abs_cumulativeApprox_sub_le_errorCorrectionOp`,
  `tendsto_and_norm_cumulativeApprox_sub_le_errorCorrectionOp`,
  `counterexample_global_residual_convergence`, `witness_errorCorrection_corollaries`.
* Section 3.3, `\label{Lk}` (`main.tex` lines 419–425): `errorCorrectionLoss`,
  `errorCorrectionLoss_nonneg`, `errorCorrectionLoss_eq_zero_iff`,
  `errorCorrectionLoss_cumulativeApprox_eq`.
* Section 3.3, Poisson specialization (`main.tex` lines 440–447):
  `errorCorrectionOp_zero_nonlinear`, `contDiffTwoSubmodule`, `laplacianLinearMap`,
  `errorCorrectionOp_laplacianLinearMap_succ`, `laplacian_errorSeq_succ_eq_neg_errorCorrectionOp`.
* Section 5, Discussion (`main.tex` lines 598–599): `uncachedForwardPasses`,
  `cachedForwardPasses`, `two_mul_uncachedForwardPasses`, `uncachedForwardPasses_bounds`,
  `cachedForwardPasses_eq`.
-/

public section
noncomputable section

namespace Papers.arxiv_2301_13146

open scoped ContDiff Laplacian InnerProductSpace Asymptotics Topology

/-! ### Concrete PDE residual identities -/

section ConcretePDEResiduals

/-- Pointwise residual operator $\mathbf{F}[u](x) = \Delta u(x) - f(x)$ for Poisson's equation
$\Delta u = f$ on `EuclideanSpace ℝ (Fin d)`. -/
def poissonResidualOp {d : ℕ} (f u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ u x - f x

theorem poissonResidualOp_def {d : ℕ} (f u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : poissonResidualOp f u x = Δ u x - f x := by rfl

/-- Pointwise error equation for Poisson's residual operator: if $\phi$ and $N$ are $C^2$ at $x$
and $\Delta \phi(x) - f(x) = 0$, then the residual of $N$ satisfies
$\mathbf{F}[N](x) = -\Delta(\phi - N)(x)$, equivalently
$\mathbf{F}[N](x) + \Delta(\phi - N)(x) = 0$. -/
theorem poissonResidualOp_error {d : ℕ} {f φ N : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) (hN : ContDiffAt ℝ 2 N x)
    (hsol : poissonResidualOp f φ x = 0) :
    poissonResidualOp f N x = -Δ (φ - N) x ∧
      poissonResidualOp f N x + Δ (φ - N) x = 0 := by
  have hsub : Δ (φ - N) x = Δ φ x - Δ N x := hφ.laplacian_sub hN
  rw [poissonResidualOp_def] at hsol ⊢
  rw [hsub]
  constructor <;> linarith

/-- Pointwise residual operator $\mathbf{G}[u](x) = \Delta u(x) + \sinh(u(x)) - f(x)$ for the
nonlinear Poisson-Boltzmann equation $\Delta u + \sinh u = f$ on `EuclideanSpace ℝ (Fin d)`. -/
def poissonBoltzmannOp {d : ℕ} (f u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ u x + Real.sinh (u x) - f x

theorem poissonBoltzmannOp_def {d : ℕ} (f u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    poissonBoltzmannOp f u x = Δ u x + Real.sinh (u x) - f x := by rfl

/-- Pointwise error equation for the nonlinear Poisson-Boltzmann operator: if $\phi$ and $N$ are
$C^2$ at $x$ and $\mathbf{G}[\phi](x) = 0$, then with $\phi_\varepsilon = \phi - N$ one has
$\mathbf{G}[N](x) = -\Delta(\phi - N)(x) + \sinh(N(x)) - \sinh(N(x) + (\phi - N)(x))$. -/
theorem poissonBoltzmannOp_error {d : ℕ} {f φ N : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) (hN : ContDiffAt ℝ 2 N x)
    (hsol : poissonBoltzmannOp f φ x = 0) :
    poissonBoltzmannOp f N x =
      -Δ (φ - N) x + Real.sinh (N x) - Real.sinh (N x + (φ - N) x) := by
  have hsub : Δ (φ - N) x = Δ φ x - Δ N x := hφ.laplacian_sub hN
  have harg : N x + (φ - N) x = φ x := by
    simp only [Pi.sub_apply]
    ring
  rw [poissonBoltzmannOp_def] at hsol ⊢
  rw [hsub, harg]
  linarith

end ConcretePDEResiduals

/-! ### Cumulative approximations and exact error sequence -/

section ErrorSequences

variable {U : Type*} [AddCommGroup U]

/-- Prefix sum $\sum_{j=0}^{k-1} \mathcal{N}_j$ of the first $k$ approximations in a sequence
`nets : ℕ → U` (equal to $0$ when $k = 0$). -/
def prefixApproxSum (nets : ℕ → U) (k : ℕ) : U :=
  ∑ j ∈ Finset.range k, nets j

theorem prefixApproxSum_def (nets : ℕ → U) (k : ℕ) :
    prefixApproxSum nets k = ∑ j ∈ Finset.range k, nets j := by rfl

@[simp, grind =]
theorem prefixApproxSum_zero (nets : ℕ → U) : prefixApproxSum nets 0 = 0 := by
  simp [prefixApproxSum]

/-- Step recurrence `prefixApproxSum nets (k + 1) = prefixApproxSum nets k + nets k`. -/
theorem prefixApproxSum_succ (nets : ℕ → U) (k : ℕ) :
    prefixApproxSum nets (k + 1) = prefixApproxSum nets k + nets k := by
  simp [prefixApproxSum, Finset.sum_range_succ]

/-- Cumulative $K$-th order error-corrected approximation
$\mathcal{N}^{(K)} = \sum_{j=0}^K \mathcal{N}_j$. -/
def cumulativeApprox (nets : ℕ → U) (K : ℕ) : U :=
  ∑ j ∈ Finset.range (K + 1), nets j

theorem cumulativeApprox_def (nets : ℕ → U) (K : ℕ) :
    cumulativeApprox nets K = ∑ j ∈ Finset.range (K + 1), nets j := by rfl

@[simp, grind =]
theorem prefixApproxSum_succ_eq_cumulativeApprox (nets : ℕ → U) (k : ℕ) :
    prefixApproxSum nets (k + 1) = cumulativeApprox nets k := by rfl

@[simp, grind =]
theorem cumulativeApprox_zero (nets : ℕ → U) : cumulativeApprox nets 0 = nets 0 := by
  simp [cumulativeApprox]

@[simp, grind =]
theorem cumulativeApprox_succ (nets : ℕ → U) (k : ℕ) :
    cumulativeApprox nets (k + 1) = cumulativeApprox nets k + nets (k + 1) := by
  simp [cumulativeApprox, Finset.sum_range_succ]

/-- Recursive sequence of exact residual errors: $\phi_0 = \phi$ and
$\phi_{k+1} = \phi_k - \mathcal{N}_k$. -/
def errorSeq (φ : U) (nets : ℕ → U) : ℕ → U
  | 0 => φ
  | k + 1 => errorSeq φ nets k - nets k

@[simp, grind =]
theorem errorSeq_zero (φ : U) (nets : ℕ → U) : errorSeq φ nets 0 = φ := by rfl

@[simp, grind =]
theorem errorSeq_succ (φ : U) (nets : ℕ → U) (k : ℕ) :
    errorSeq φ nets (k + 1) = errorSeq φ nets k - nets k := by rfl

/-- Closed-form identity $\phi_k = \phi - \sum_{j=0}^{k-1} \mathcal{N}_j$ expressing the $k$-th
error as the true solution minus the partial sum of previous approximations. -/
theorem errorSeq_eq_sub_prefixApproxSum (φ : U) (nets : ℕ → U) (k : ℕ) :
    errorSeq φ nets k = φ - prefixApproxSum nets k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [errorSeq_succ, ih, prefixApproxSum_succ]
    abel

/-- Closed-form identity $\phi_{k+1} = \phi - \mathcal{N}^{(k)}$ expressing the $(k+1)$-th error as
the true solution minus the $k$-th cumulative approximation. -/
theorem errorSeq_succ_eq_sub_cumulativeApprox (φ : U) (nets : ℕ → U) (k : ℕ) :
    errorSeq φ nets (k + 1) = φ - cumulativeApprox nets k := by
  rw [errorSeq_eq_sub_prefixApproxSum, prefixApproxSum_succ_eq_cumulativeApprox]

/-- Decomposition $\sum_{j=0}^{k-1} \mathcal{N}_j + \phi_k = \phi$ of the true solution into the
initial partial approximation sum and the $k$-th exact error. -/
theorem prefixApproxSum_add_errorSeq (φ : U) (nets : ℕ → U) (k : ℕ) :
    prefixApproxSum nets k + errorSeq φ nets k = φ := by
  rw [errorSeq_eq_sub_prefixApproxSum]
  abel

/-- Decomposition $\mathcal{N}^{(k)} + \phi_{k+1} = \phi$ of the true solution into the $k$-th
cumulative approximation and the $(k+1)$-th exact error. -/
theorem cumulativeApprox_add_errorSeq_succ (φ : U) (nets : ℕ → U) (k : ℕ) :
    cumulativeApprox nets k + errorSeq φ nets (k + 1) = φ := by
  rw [errorSeq_succ_eq_sub_cumulativeApprox]
  abel

end ErrorSequences

/-! ### General recursive error-correction operator -/

section OperatorRecursion

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

/-- Initial differential equation operator $\mathbf{F}_0[u] = \mathbf{A}[u] + \mathbf{B}[u] +
\mathbf{C}$ decomposed into an $\mathbb{R}$-linear operator `A`, a possibly nonlinear map `B`, and a
constant term `C`. -/
def initialDiffOp (A : U →ₗ[ℝ] V) (B : U → V) (C : V) (u : U) : V :=
  A u + B u + C

theorem initialDiffOp_def (A : U →ₗ[ℝ] V) (B : U → V) (C : V) (u : U) :
    initialDiffOp A B C u = A u + B u + C := by rfl

/-- Recursive family of error-correction operators $\mathbf{F}_k : U \to V$ defined by
$\mathbf{F}_0 = \mathrm{initialDiffOp}\;A\;B\;C$ and
$\mathbf{F}_{k+1}[u] = \mathbf{F}_k[\mathcal{N}_k] + \mathbf{A}[u] - \mathbf{B}[\mathcal{N}^{(k)}]
+ \mathbf{B}[\mathcal{N}^{(k)} + u]$. -/
def errorCorrectionOp (A : U →ₗ[ℝ] V) (B : U → V) (C : V) (nets : ℕ → U) : ℕ → U → V
  | 0 => initialDiffOp A B C
  | k + 1 => fun u ↦
      errorCorrectionOp A B C nets k (nets k) + A u - B (cumulativeApprox nets k) +
        B (cumulativeApprox nets k + u)

/-- At stage `0`, `errorCorrectionOp` agrees with `initialDiffOp A B C`. -/
theorem errorCorrectionOp_zero (A : U →ₗ[ℝ] V) (B : U → V) (C : V) (nets : ℕ → U) :
    errorCorrectionOp A B C nets 0 = initialDiffOp A B C := by rfl

theorem errorCorrectionOp_zero_apply (A : U →ₗ[ℝ] V) (B : U → V) (C : V) (nets : ℕ → U) (u : U) :
    errorCorrectionOp A B C nets 0 u = initialDiffOp A B C u := by rfl

theorem errorCorrectionOp_succ_apply (A : U →ₗ[ℝ] V) (B : U → V) (C : V) (nets : ℕ → U) (k : ℕ)
    (u : U) :
    errorCorrectionOp A B C nets (k + 1) u =
      errorCorrectionOp A B C nets k (nets k) + A u - B (cumulativeApprox nets k) +
        B (cumulativeApprox nets k + u) := by rfl

/-- Master telescoping identity for the recursive error-correction operator: for every order $k$ and
argument $u$, $\mathbf{F}_k[u] = \mathbf{F}_0\bigl[\sum_{j=0}^{k-1} \mathcal{N}_j + u\bigr]$. -/
theorem errorCorrectionOp_eq_initialDiffOp_shift (A : U →ₗ[ℝ] V) (B : U → V) (C : V)
    (nets : ℕ → U) (k : ℕ) (u : U) :
    errorCorrectionOp A B C nets k u = initialDiffOp A B C (prefixApproxSum nets k + u) := by
  induction k generalizing u with
  | zero =>
    simp [errorCorrectionOp_zero_apply]
  | succ k ih =>
    have hnet : errorCorrectionOp A B C nets k (nets k) =
        initialDiffOp A B C (cumulativeApprox nets k) := by
      rw [ih (nets k), ← prefixApproxSum_succ, prefixApproxSum_succ_eq_cumulativeApprox]
    rw [errorCorrectionOp_succ_apply, hnet, prefixApproxSum_succ_eq_cumulativeApprox]
    simp only [initialDiffOp_def, map_add]
    abel

/-- Evaluating the $k$-th error-correction operator at the $k$-th network approximation equals the
initial operator evaluated at the $k$-th cumulative approximation:
$\mathbf{F}_k[\mathcal{N}_k] = \mathbf{F}_0[\mathcal{N}^{(k)}]$. -/
@[simp, grind =]
theorem errorCorrectionOp_apply_net_eq_initialDiffOp_cumulativeApprox (A : U →ₗ[ℝ] V) (B : U → V)
    (C : V) (nets : ℕ → U) (k : ℕ) :
    errorCorrectionOp A B C nets k (nets k) = initialDiffOp A B C (cumulativeApprox nets k) := by
  rw [errorCorrectionOp_eq_initialDiffOp_shift, ← prefixApproxSum_succ,
    prefixApproxSum_succ_eq_cumulativeApprox]

/-- Evaluating $\mathbf{F}_k$ at the $k$-th exact error $\phi_k$ recovers $\mathbf{F}_0[\phi]$. -/
theorem errorCorrectionOp_errorSeq_eq_initialDiffOp (A : U →ₗ[ℝ] V) (B : U → V) (C : V) (φ : U)
    (nets : ℕ → U) (k : ℕ) :
    errorCorrectionOp A B C nets k (errorSeq φ nets k) = initialDiffOp A B C φ := by
  rw [errorCorrectionOp_eq_initialDiffOp_shift, prefixApproxSum_add_errorSeq]

/-- Exactness transfer: if $\phi$ solves $\mathbf{F}_0[\phi] = 0$, then the $k$-th exact error
$\phi_k$ solves $\mathbf{F}_k[\phi_k] = 0$ for every $k$. -/
theorem errorCorrectionOp_errorSeq_eq_zero {A : U →ₗ[ℝ] V} {B : U → V} {C : V} {φ : U}
    {nets : ℕ → U} {k : ℕ} (hφ : initialDiffOp A B C φ = 0) :
    errorCorrectionOp A B C nets k (errorSeq φ nets k) = 0 := by
  rw [errorCorrectionOp_errorSeq_eq_initialDiffOp, hφ]

/-- Uniqueness transfer: if $\phi$ is the unique zero of $\mathbf{F}_0$, then $\phi_k$ is the
unique zero of $\mathbf{F}_k$ for every $k$. -/
theorem errorCorrectionOp_eq_zero_iff_of_unique {A : U →ₗ[ℝ] V} {B : U → V} {C : V} {φ : U}
    {nets : ℕ → U} {k : ℕ} {u : U} (huniq : ∀ w, initialDiffOp A B C w = 0 ↔ w = φ) :
    errorCorrectionOp A B C nets k u = 0 ↔ u = errorSeq φ nets k := by
  rw [errorCorrectionOp_eq_initialDiffOp_shift, huniq, errorSeq_eq_sub_prefixApproxSum]
  constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel

/-- In the purely linear case $\mathbf{B} = 0$, the $(k+1)$-th error-correction operator reduces to
$\mathbf{F}_{k+1}[u] = \mathbf{F}_k[\mathcal{N}_k] + \mathbf{A}[u]$. -/
@[simp, grind =]
theorem errorCorrectionOp_zero_nonlinear (A : U →ₗ[ℝ] V) (C : V) (nets : ℕ → U) (k : ℕ) (u : U) :
    errorCorrectionOp A 0 C nets (k + 1) u =
      errorCorrectionOp A 0 C nets k (nets k) + A u := by
  simp [errorCorrectionOp_succ_apply]

end OperatorRecursion

/-! ### Empirical loss and $C^2(\mathbb{R}^d, \mathbb{R})$ Poisson instantiation -/

section LossAndPoissonSpecialization

/-- Empirical squared residual-plus-boundary loss for the $k$-th error-correction stage on interior
collocation points `x : Fin M → EuclideanSpace ℝ (Fin d)` and Dirichlet boundary sample points
`y : Fin N_b → EuclideanSpace ℝ (Fin d)` with boundary data `g` and prior cumulative approximation
`prevApprox`. -/
def errorCorrectionLoss {d M N_b : ℕ}
    (Fk_residual Nk g prevApprox : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin d))
    (y : Fin N_b → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (M : ℝ)) * (∑ i : Fin M, (Fk_residual (x i)) ^ 2) +
    (1 / (N_b : ℝ)) * ∑ j : Fin N_b, (Nk (y j) - (g (y j) - prevApprox (y j))) ^ 2

theorem errorCorrectionLoss_def {d M N_b : ℕ}
    (Fk_residual Nk g prevApprox : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin d))
    (y : Fin N_b → EuclideanSpace ℝ (Fin d)) :
    errorCorrectionLoss Fk_residual Nk g prevApprox x y =
      (1 / (M : ℝ)) * (∑ i : Fin M, (Fk_residual (x i)) ^ 2) +
        (1 / (N_b : ℝ)) * ∑ j : Fin N_b, (Nk (y j) - (g (y j) - prevApprox (y j))) ^ 2 := by rfl

/-- The empirical error-correction loss is nonnegative for all sample sizes and functions. -/
theorem errorCorrectionLoss_nonneg {d M N_b : ℕ}
    (Fk_residual Nk g prevApprox : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin d))
    (y : Fin N_b → EuclideanSpace ℝ (Fin d)) :
    0 ≤ errorCorrectionLoss Fk_residual Nk g prevApprox x y := by
  rw [errorCorrectionLoss_def]
  positivity

/-- If the PDE residual vanishes at every interior collocation point and `Nk` matches the residual
Dirichlet data `g - prevApprox` at every boundary sample point, then `errorCorrectionLoss` is
zero. -/
theorem errorCorrectionLoss_eq_zero_of_pointwise {d M N_b : ℕ}
    {Fk_residual Nk g prevApprox : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : Fin M → EuclideanSpace ℝ (Fin d)} {y : Fin N_b → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin M, Fk_residual (x i) = 0)
    (hy : ∀ j : Fin N_b, Nk (y j) = g (y j) - prevApprox (y j)) :
    errorCorrectionLoss Fk_residual Nk g prevApprox x y = 0 := by
  simp [errorCorrectionLoss_def, hx, hy]

/-- For positive interior and boundary batch sizes (`0 < M` and `0 < N_b`), `errorCorrectionLoss`
vanishes if and only if the residual vanishes at every interior sample point and `Nk` equals
`g - prevApprox` at every boundary sample point. -/
theorem errorCorrectionLoss_eq_zero_iff {d M N_b : ℕ}
    {Fk_residual Nk g prevApprox : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : Fin M → EuclideanSpace ℝ (Fin d)} {y : Fin N_b → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hN : 0 < N_b) :
    errorCorrectionLoss Fk_residual Nk g prevApprox x y = 0 ↔
      (∀ i : Fin M, Fk_residual (x i) = 0) ∧
        (∀ j : Fin N_b, Nk (y j) = g (y j) - prevApprox (y j)) := by
  constructor
  · intro hloss
    rw [errorCorrectionLoss_def] at hloss
    have hMpos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    have hNpos : (0 : ℝ) < 1 / (N_b : ℝ) := by positivity
    have hsum1_nonneg : 0 ≤ ∑ i : Fin M, (Fk_residual (x i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum2_nonneg : 0 ≤ ∑ j : Fin N_b, (Nk (y j) - (g (y j) - prevApprox (y j))) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1_zero : (1 / (M : ℝ)) * (∑ i : Fin M, (Fk_residual (x i)) ^ 2) = 0 := by
      nlinarith [mul_nonneg hMpos.le hsum1_nonneg, mul_nonneg hNpos.le hsum2_nonneg]
    have h2_zero :
        (1 / (N_b : ℝ)) * (∑ j : Fin N_b, (Nk (y j) - (g (y j) - prevApprox (y j))) ^ 2) = 0 := by
      nlinarith [mul_nonneg hMpos.le hsum1_nonneg, mul_nonneg hNpos.le hsum2_nonneg]
    have hsum1 : ∑ i : Fin M, (Fk_residual (x i)) ^ 2 = 0 :=
      (mul_eq_zero.mp h1_zero).resolve_left hMpos.ne'
    have hsum2 : ∑ j : Fin N_b, (Nk (y j) - (g (y j) - prevApprox (y j))) ^ 2 = 0 :=
      (mul_eq_zero.mp h2_zero).resolve_left hNpos.ne'
    have hall1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum1
    have hall2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum2
    refine ⟨fun i ↦ sq_eq_zero_iff.mp (hall1 i (Finset.mem_univ i)), fun j ↦ ?_⟩
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall2 j (Finset.mem_univ j)))
  · rintro ⟨hx, hy⟩
    exact errorCorrectionLoss_eq_zero_of_pointwise hx hy

/-- When the exact solution $\phi$ satisfies the Dirichlet boundary condition $\phi(y_j) = g(y_j)$
on the boundary sample `y`, the boundary discrepancy against `cumulativeApprox nets k` in
`errorCorrectionLoss` coincides with the discrepancy against the $(k+1)$-th exact error
`errorSeq φ nets (k + 1)`. -/
theorem errorCorrectionLoss_cumulativeApprox_eq {d M N_b : ℕ}
    {Fk_residual φ g : EuclideanSpace ℝ (Fin d) → ℝ}
    {nets : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {k : ℕ}
    {x : Fin M → EuclideanSpace ℝ (Fin d)} {y : Fin N_b → EuclideanSpace ℝ (Fin d)}
    (hbc : ∀ j : Fin N_b, φ (y j) = g (y j)) :
    errorCorrectionLoss Fk_residual (nets (k + 1)) g (cumulativeApprox nets k) x y =
      (1 / (M : ℝ)) * (∑ i : Fin M, (Fk_residual (x i)) ^ 2) +
        (1 / (N_b : ℝ)) *
          ∑ j : Fin N_b, (nets (k + 1) (y j) - errorSeq φ nets (k + 1) (y j)) ^ 2 := by
  rw [errorCorrectionLoss_def, errorSeq_succ_eq_sub_cumulativeApprox]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.sub_apply, hbc j]

/-- Real vector subspace $C^2(\mathbb{R}^d, \mathbb{R})$ of twice continuously differentiable
scalar functions on `EuclideanSpace ℝ (Fin d)`. -/
def contDiffTwoSubmodule (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {u | ContDiff ℝ 2 u}
  zero_mem' := by change ContDiff ℝ 2 (fun _ ↦ (0 : ℝ)); exact contDiff_const
  add_mem' {a b} ha hb := by change ContDiff ℝ 2 (fun x ↦ a x + b x); exact ha.add hb
  smul_mem' c {u} hu := by change ContDiff ℝ 2 (fun y ↦ c • u y); exact hu.const_smul c

@[simp, grind =]
theorem mem_contDiffTwoSubmodule_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    u ∈ contDiffTwoSubmodule d ↔ ContDiff ℝ 2 u := by simp [contDiffTwoSubmodule]

/-- The Laplacian $\Delta : C^2(\mathbb{R}^d, \mathbb{R}) \to (\mathbb{R}^d \to \mathbb{R})$ as a
genuine $\mathbb{R}$-linear map on `contDiffTwoSubmodule d`. -/
def laplacianLinearMap (d : ℕ) : contDiffTwoSubmodule d →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) where
  toFun u := Δ u.1
  map_add' u v := by
    ext x
    exact (mem_contDiffTwoSubmodule_iff.mp u.2).contDiffAt.laplacian_add
      (mem_contDiffTwoSubmodule_iff.mp v.2).contDiffAt
  map_smul' c u := by
    ext x
    exact InnerProductSpace.laplacian_smul c (mem_contDiffTwoSubmodule_iff.mp u.2).contDiffAt

theorem laplacianLinearMap_def (d : ℕ) (u : contDiffTwoSubmodule d) :
    laplacianLinearMap d u = Δ u.1 := by rfl

@[simp, grind =]
theorem laplacianLinearMap_apply {d : ℕ} (u : contDiffTwoSubmodule d) :
    laplacianLinearMap d u = Δ u.1 := by rfl

/-- On `contDiffTwoSubmodule d`, `initialDiffOp (laplacianLinearMap d) 0 (-f)` coincides pointwise
with `poissonResidualOp f`. -/
theorem initialDiffOp_laplacianLinearMap_eq_poissonResidualOp {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : contDiffTwoSubmodule d) :
    initialDiffOp (laplacianLinearMap d) 0 (-f) u = poissonResidualOp f u.1 := by
  ext x
  simp [initialDiffOp_def, poissonResidualOp_def, sub_eq_add_neg]

/-- Specialization of the recursive error-correction operator to Poisson's equation on
$C^2(\mathbb{R}^d, \mathbb{R})$:
$\mathbf{F}_{k+1}[u] = \mathbf{F}_k[\mathcal{N}_k] + \Delta u$. -/
theorem errorCorrectionOp_laplacianLinearMap_succ {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (nets : ℕ → contDiffTwoSubmodule d) (k : ℕ)
    (u : contDiffTwoSubmodule d) :
    errorCorrectionOp (laplacianLinearMap d) 0 (-f) nets (k + 1) u =
      errorCorrectionOp (laplacianLinearMap d) 0 (-f) nets k (nets k) + Δ u.1 := by
  rw [errorCorrectionOp_zero_nonlinear, laplacianLinearMap_apply]

/-- If $\phi \in C^2(\mathbb{R}^d, \mathbb{R})$ solves Poisson's equation $\Delta \phi = f$, then
for every sequence of $C^2$ network approximations `nets` and every stage $k$, the $(k+1)$-th exact
error $\phi_{k+1}$ solves Poisson's equation
$\Delta \phi_{k+1} = -\mathbf{F}_k[\mathcal{N}_k]$. -/
theorem laplacian_errorSeq_succ_eq_neg_errorCorrectionOp {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {φ : contDiffTwoSubmodule d}
    (nets : ℕ → contDiffTwoSubmodule d) (k : ℕ) (hφ : Δ φ.1 = f) :
    Δ (errorSeq φ nets (k + 1)).1 =
      -errorCorrectionOp (laplacianLinearMap d) 0 (-f) nets k (nets k) := by
  have hinit : initialDiffOp (laplacianLinearMap d) 0 (-f) φ = 0 := by
    simp [initialDiffOp_def, hφ]
  have hzero :
      errorCorrectionOp (laplacianLinearMap d) 0 (-f) nets (k + 1)
        (errorSeq φ nets (k + 1)) = 0 :=
    errorCorrectionOp_errorSeq_eq_zero hinit
  rw [errorCorrectionOp_laplacianLinearMap_succ] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

end LossAndPoissonSpecialization

/-! ### Inverse function theorem and local residual-to-error bounds -/

section InverseFunctionAndCorollaries

private lemma exists_local_inverse_contDiffOn_banach
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {S : Set E} {xStar : E}
    (hS : IsOpen S) (hx : xStar ∈ S) (hg : ContDiffOn ℝ 1 g S)
    (hDg : (fderiv ℝ g xStar).IsInvertible) :
    ∃ (U : Set E) (V : Set F) (ginv : F → E),
      IsOpen U ∧ U ⊆ S ∧ xStar ∈ U ∧ IsOpen V ∧ g xStar ∈ V ∧
        Set.BijOn g U V ∧ Set.MapsTo ginv V U ∧
        (∀ x ∈ U, ginv (g x) = x) ∧ (∀ y ∈ V, g (ginv y) = y) ∧
        ContDiffOn ℝ 1 ginv V ∧
        ∀ y ∈ V,
          (fderiv ℝ g (ginv y)).comp (fderiv ℝ ginv y) = ContinuousLinearMap.id ℝ F ∧
            (fderiv ℝ ginv y).comp (fderiv ℝ g (ginv y)) = ContinuousLinearMap.id ℝ E := by
  obtain ⟨e, he⟩ := hDg
  obtain ⟨Θ, hΘ, hxΘ, hΘS, hΘsymm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hg hS hx le_rfl he
  refine ⟨Θ.source, Θ.target, Θ.symm, Θ.open_source, hΘS, hxΘ, Θ.open_target,
    hΘ ▸ Θ.map_source hxΘ, hΘ ▸ Θ.bijOn, Θ.mapsTo_symm,
    fun x hxU ↦ hΘ ▸ Θ.left_inv hxU, fun y hyV ↦ hΘ ▸ Θ.right_inv hyV, hΘsymm, ?_⟩
  intro y hyV
  have hxU : Θ.symm y ∈ Θ.source := Θ.map_target hyV
  have hgy : g (Θ.symm y) = y := hΘ ▸ Θ.right_inv hyV
  have hdiff_symm : DifferentiableAt ℝ Θ.symm y :=
    (hΘsymm.contDiffAt (Θ.open_target.mem_nhds hyV)).differentiableAt one_ne_zero
  have hdiff_g : DifferentiableAt ℝ g (Θ.symm y) :=
    (hg.contDiffAt (hS.mem_nhds (hΘS hxU))).differentiableAt one_ne_zero
  constructor
  · have hd₁ : HasFDerivAt (g ∘ Θ.symm)
        ((fderiv ℝ g (Θ.symm y)).comp (fderiv ℝ Θ.symm y)) y :=
      hdiff_g.hasFDerivAt.comp y hdiff_symm.hasFDerivAt
    have hev₁ : g ∘ Θ.symm =ᶠ[𝓝 y] id :=
      Filter.eventually_of_mem (Θ.open_target.mem_nhds hyV) fun w hw ↦ by
        simp [Function.comp_apply, ← hΘ, Θ.right_inv hw]
    exact (hd₁.congr_of_eventuallyEq hev₁.symm).unique (hasFDerivAt_id y)
  · have hd₂ : HasFDerivAt (Θ.symm ∘ g)
        ((fderiv ℝ Θ.symm y).comp (fderiv ℝ g (Θ.symm y))) (Θ.symm y) := by
      have hsymm_at : HasFDerivAt Θ.symm (fderiv ℝ Θ.symm y) (g (Θ.symm y)) := by
        rw [hgy]
        exact hdiff_symm.hasFDerivAt
      exact hsymm_at.comp (Θ.symm y) hdiff_g.hasFDerivAt
    have hev₂ : Θ.symm ∘ g =ᶠ[𝓝 (Θ.symm y)] id :=
      Filter.eventually_of_mem (Θ.open_source.mem_nhds hxU) fun z hz ↦ by
        simp [Function.comp_apply, ← hΘ, Θ.left_inv hz]
    exact (hd₂.congr_of_eventuallyEq hev₂.symm).unique (hasFDerivAt_id (Θ.symm y))

/-- Inverse function theorem on `EuclideanSpace ℝ (Fin n)`: if `F` is $C^1$ on an open set `S`
containing `xStar` and `fderiv ℝ F xStar` is invertible, then there exist open neighborhoods
`U ⊆ S` of `xStar` and `V` of `F xStar` together with a $C^1$ local inverse `Finv : ℝ^n → ℝ^n` on
`V` such that `F` maps `U` bijectively onto `V`, `Finv` inverts `F` on `U` and `V`, and
`fderiv ℝ Finv y` is the two-sided inverse of `fderiv ℝ F (Finv y)` for every `y ∈ V`. -/
theorem exists_local_inverse_contDiffOn {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    (hS : IsOpen S) (hx : xStar ∈ S) (hF : ContDiffOn ℝ 1 F S)
    (hDF : (fderiv ℝ F xStar).IsInvertible) :
    ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
      (Finv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ U ⊆ S ∧ xStar ∈ U ∧ IsOpen V ∧ F xStar ∈ V ∧
        Set.BijOn F U V ∧ Set.MapsTo Finv V U ∧
        (∀ x ∈ U, Finv (F x) = x) ∧ (∀ y ∈ V, F (Finv y) = y) ∧
        ContDiffOn ℝ 1 Finv V ∧
        ∀ y ∈ V,
          (fderiv ℝ F (Finv y)).comp (fderiv ℝ Finv y) =
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧
            (fderiv ℝ Finv y).comp (fderiv ℝ F (Finv y)) =
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
  exists_local_inverse_contDiffOn_banach hS hx hF hDF

private lemma isInvertible_fderiv_real_of_deriv_ne_zero {f : ℝ → ℝ} {x : ℝ}
    (hd : deriv f x ≠ 0) : (fderiv ℝ f x).IsInvertible := by
  have heq : fderiv ℝ f x = deriv f x • ContinuousLinearMap.id ℝ ℝ := by
    ext1
    simp [mul_comm]
  rw [heq]
  exact ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 (deriv f x) hd), by ext1; simp⟩

/-- Linear part $u \mapsto u$ of the smooth rational bump counterexample on $\mathbb{R}$. -/
def rationalBumpLinear : ℝ →ₗ[ℝ] ℝ := LinearMap.id

theorem rationalBumpLinear_def : rationalBumpLinear = LinearMap.id := by rfl

@[simp, grind =]
theorem rationalBumpLinear_apply (u : ℝ) : rationalBumpLinear u = u := by rfl

/-- Nonlinear part $u \mapsto -u^3 / (1 + u^2)$ of the smooth rational bump counterexample operator
on $\mathbb{R}$. -/
def rationalBumpNonlinear (u : ℝ) : ℝ := -u ^ 3 / (1 + u ^ 2)

theorem rationalBumpNonlinear_def (u : ℝ) :
    rationalBumpNonlinear u = -u ^ 3 / (1 + u ^ 2) := by rfl

/-- Smooth operator $\mathbf{F}_0[u] = u - u^3 / (1 + u^2)$ built via `initialDiffOp` with unique
global zero $0$ and decaying tail $u / (1 + u^2) \to 0$ as $|u| \to \infty$. -/
def rationalBumpOp : ℝ → ℝ := initialDiffOp rationalBumpLinear rationalBumpNonlinear 0

theorem rationalBumpOp_def :
    rationalBumpOp = initialDiffOp rationalBumpLinear rationalBumpNonlinear 0 := by rfl

/-- Explicit rational formula $\mathbf{F}_0[u] = u / (1 + u^2)$ for `rationalBumpOp`. -/
theorem rationalBumpOp_eq (u : ℝ) : rationalBumpOp u = u / (1 + u ^ 2) := by
  have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
  rw [rationalBumpOp_def, initialDiffOp_def, rationalBumpLinear_apply, rationalBumpNonlinear_def,
    add_zero]
  field_simp [hpos.ne']
  ring

/-- `rationalBumpOp` is globally $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_rationalBumpOp : ContDiff ℝ ∞ rationalBumpOp := by
  have hfun : rationalBumpOp = fun u : ℝ ↦ u / (1 + u ^ 2) := funext rationalBumpOp_eq
  rw [hfun]
  exact contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun u ↦ by positivity

/-- `rationalBumpOp` has $0$ as its unique global zero on $\mathbb{R}$. -/
@[simp, grind =]
theorem rationalBumpOp_eq_zero_iff (u : ℝ) : rationalBumpOp u = 0 ↔ u = 0 := by
  rw [rationalBumpOp_eq, div_eq_zero_iff]
  have hpos : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  simp [hpos]

private lemma hasDerivAt_rationalBumpOp_zero : HasDerivAt rationalBumpOp 1 0 := by
  rw [funext rationalBumpOp_eq]
  simpa using (hasDerivAt_id (0 : ℝ)).fun_div ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1)
    (by positivity)

/-- `rationalBumpOp` has unit derivative at its unique zero $0$. -/
@[simp, grind =]
theorem deriv_rationalBumpOp_zero : deriv rationalBumpOp 0 = 1 :=
  hasDerivAt_rationalBumpOp_zero.deriv

/-- The Fréchet derivative of `rationalBumpOp` at $0$ is invertible. -/
theorem isInvertible_fderiv_rationalBumpOp_zero : (fderiv ℝ rationalBumpOp 0).IsInvertible :=
  isInvertible_fderiv_real_of_deriv_ne_zero (by simp)

/-- Global counterexample showing why domain localization is essential for residual-to-error
convergence and Lipschitz residual bounds: `rationalBumpOp` is $C^\infty$ on $\mathbb{R}$, has
unique global zero $\phi^* = 0$, and has invertible derivative at $0$ (`deriv = 1`), yet along
$N_m = m + 1$ the residuals $\mathbf{F}_0[N_m] \to 0$ (hence eventually enter every neighborhood of
$0$ in $\mathbb{R}$) while $N_m \not\to 0$ and no constant $\alpha \ge 0$ satisfies
$|N_m - 0| \le \alpha |\mathbf{F}_k[N_m]|$ across $m \in \mathbb{N}$. -/
theorem counterexample_global_residual_convergence :
    let N_seq : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
    (∀ u : ℝ, rationalBumpOp u = u / (1 + u ^ 2)) ∧
      ContDiff ℝ ∞ rationalBumpOp ∧
      (∀ u : ℝ, rationalBumpOp u = 0 ↔ u = 0) ∧
      deriv rationalBumpOp 0 = 1 ∧
      (fderiv ℝ rationalBumpOp 0).IsInvertible ∧
      Filter.Tendsto (fun m ↦ rationalBumpOp (N_seq m)) Filter.atTop (𝓝 0) ∧
      (∀ V ∈ 𝓝 (0 : ℝ), ∀ᶠ m in Filter.atTop, rationalBumpOp (N_seq m) ∈ V) ∧
      ¬ Filter.Tendsto N_seq Filter.atTop (𝓝 0) ∧
      ∀ k : ℕ, ¬ ∃ α ≥ (0 : ℝ), ∀ m : ℕ,
        |N_seq m - 0| ≤
          α * |errorCorrectionOp rationalBumpLinear rationalBumpNonlinear 0 (fun _ ↦ 0) k
                (N_seq m)| := by
  intro N_seq
  have htend_res : Filter.Tendsto (fun m ↦ rationalBumpOp (N_seq m)) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun m ↦ ?_) (fun m ↦ ?_)
    · rw [rationalBumpOp_eq]
      positivity
    · rw [rationalBumpOp_eq]
      have hm : (0 : ℝ) < N_seq m := by dsimp [N_seq]; positivity
      calc N_seq m / (1 + N_seq m ^ 2)
        _ ≤ N_seq m / N_seq m ^ 2 := by
          gcongr
          linarith
        _ = 1 / ((m : ℝ) + 1) := by
          dsimp [N_seq]
          rw [sq]
          field_simp [hm.ne']
  have hnot_tend : ¬ Filter.Tendsto N_seq Filter.atTop (𝓝 0) := by
    intro h
    have hev : ∀ᶠ m : ℕ in Filter.atTop, N_seq m < 1 := h.eventually (Iio_mem_nhds zero_lt_one)
    obtain ⟨m, hm⟩ := hev.exists
    dsimp [N_seq] at hm
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hnot_lip : ∀ k : ℕ, ¬ ∃ α ≥ (0 : ℝ), ∀ m : ℕ,
      |N_seq m - 0| ≤
        α * |errorCorrectionOp rationalBumpLinear rationalBumpNonlinear 0 (fun _ ↦ 0) k
              (N_seq m)| := by
    intro k ⟨α, hα, hbound⟩
    have hprefix_zero : prefixApproxSum (fun _ : ℕ ↦ (0 : ℝ)) k = 0 := by
      simp [prefixApproxSum]
    let m : ℕ := Nat.ceil α
    have hm_ge : α ≤ (m : ℝ) := Nat.le_ceil α
    have hm_pos : (0 : ℝ) < N_seq m := by dsimp [N_seq]; positivity
    have hden_pos : (0 : ℝ) < 1 + N_seq m ^ 2 := by positivity
    have hbm := hbound m
    rw [errorCorrectionOp_eq_initialDiffOp_shift, hprefix_zero, zero_add, ← rationalBumpOp_def,
      rationalBumpOp_eq, sub_zero, abs_of_pos hm_pos, abs_of_pos (div_pos hm_pos hden_pos)] at hbm
    have hmul : N_seq m * (1 + N_seq m ^ 2) ≤ α * N_seq m := by
      have h := mul_le_mul_of_nonneg_right hbm hden_pos.le
      rwa [mul_div_assoc', div_mul_cancel₀ _ hden_pos.ne'] at h
    have hcancel : 1 + N_seq m ^ 2 ≤ α := le_of_mul_le_mul_left ?_ hm_pos
    · have hNm_ge : α + 1 ≤ N_seq m := by dsimp [N_seq]; linarith
      nlinarith [sq_nonneg α]
    · linarith
  exact ⟨rationalBumpOp_eq, contDiff_rationalBumpOp, rationalBumpOp_eq_zero_iff,
    deriv_rationalBumpOp_zero, isInvertible_fderiv_rationalBumpOp_zero, htend_res,
    fun _ hV ↦ htend_res.eventually hV, hnot_tend, hnot_lip⟩

private lemma tendsto_of_tendsto_initialDiffOp_zero_on_nhds_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : E →ₗ[ℝ] E} {B : E → E} {C φStar : E} {S : Set E}
    (hS : IsOpen S) (hφ : φStar ∈ S) (hF : ContDiffOn ℝ 1 (initialDiffOp A B C) S)
    (hDF : (fderiv ℝ (initialDiffOp A B C) φStar).IsInvertible)
    (hzero : initialDiffOp A B C φStar = 0) :
    ∃ U V : Set E,
      IsOpen U ∧ φStar ∈ U ∧ U ⊆ S ∧ IsOpen V ∧ (0 : E) ∈ V ∧
        Set.BijOn (initialDiffOp A B C) U V ∧
        ∀ {ι : Type*} {l : Filter ι} {N : ι → E},
          (∀ᶠ i in l, N i ∈ U) →
            Filter.Tendsto (fun i ↦ initialDiffOp A B C (N i)) l (𝓝 0) →
              Filter.Tendsto N l (𝓝 φStar) := by
  obtain ⟨U, V, Finv, hU, hUS, hφU, hV, hFV, hbij, _, hleft, _, hFinv, _⟩ :=
    exists_local_inverse_contDiffOn_banach hS hφ hF hDF
  have h0V : (0 : E) ∈ V := hzero ▸ hFV
  have hFinv0 : Finv 0 = φStar := hzero ▸ hleft φStar hφU
  have hcont0 : ContinuousAt Finv 0 := hFinv.continuousOn.continuousAt (hV.mem_nhds h0V)
  refine ⟨U, V, hU, hφU, hUS, hV, h0V, hbij, fun hNU hFN ↦ ?_⟩
  exact (hFinv0 ▸ hcont0.tendsto.comp hFN).congr' (hNU.mono fun i hi ↦ hleft _ hi)

/-- Locally guarded residual-to-solution convergence on `EuclideanSpace ℝ (Fin n)`: if
`initialDiffOp A B C` is $C^1$ on an open set `S` containing a zero `φStar` with invertible Fréchet
derivative at `φStar`, then there exist open neighborhoods `U ⊆ S` of `φStar` and `V` of `0` mapped
bijectively onto one another such that any family `N` eventually in `U` whose residuals converge to
`0` converges to `φStar`. -/
theorem tendsto_of_tendsto_initialDiffOp_zero_on_nhds_euclidean {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {C φStar : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsOpen S) (hφ : φStar ∈ S)
    (hF : ContDiffOn ℝ 1 (initialDiffOp A B C) S)
    (hDF : (fderiv ℝ (initialDiffOp A B C) φStar).IsInvertible)
    (hzero : initialDiffOp A B C φStar = 0) :
    ∃ U V : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ φStar ∈ U ∧ U ⊆ S ∧ IsOpen V ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ V ∧
        Set.BijOn (initialDiffOp A B C) U V ∧
        ∀ {ι : Type*} {l : Filter ι} {N : ι → EuclideanSpace ℝ (Fin n)},
          (∀ᶠ i in l, N i ∈ U) →
            Filter.Tendsto (fun i ↦ initialDiffOp A B C (N i)) l (𝓝 0) →
              Filter.Tendsto N l (𝓝 φStar) :=
  tendsto_of_tendsto_initialDiffOp_zero_on_nhds_banach hS hφ hF hDF hzero

/-- Locally guarded one-dimensional residual-to-solution convergence: if `initialDiffOp A B C` is
$C^1$ on an open subset `S ⊆ ℝ` containing a zero `φStar` and has nonzero derivative at `φStar`,
then there exist open neighborhoods `U ⊆ S` of `φStar` and `V` of `0` with
`Set.BijOn (initialDiffOp A B C) U V` such that any family `N` eventually in `U` with
`initialDiffOp A B C (N i) → 0` satisfies `N i → φStar`. -/
theorem tendsto_of_tendsto_initialDiffOp_zero_on_nhds
    {A : ℝ →ₗ[ℝ] ℝ} {B : ℝ → ℝ} {C φStar : ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hφ : φStar ∈ S)
    (hF : ContDiffOn ℝ 1 (initialDiffOp A B C) S)
    (hderiv : deriv (initialDiffOp A B C) φStar ≠ 0)
    (hzero : initialDiffOp A B C φStar = 0) :
    ∃ U V : Set ℝ,
      IsOpen U ∧ φStar ∈ U ∧ U ⊆ S ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
        Set.BijOn (initialDiffOp A B C) U V ∧
        ∀ {ι : Type*} {l : Filter ι} {N : ι → ℝ},
          (∀ᶠ i in l, N i ∈ U) →
            Filter.Tendsto (fun i ↦ initialDiffOp A B C (N i)) l (𝓝 0) →
              Filter.Tendsto N l (𝓝 φStar) :=
  tendsto_of_tendsto_initialDiffOp_zero_on_nhds_banach hS hφ hF
    (isInvertible_fderiv_real_of_deriv_ne_zero hderiv) hzero

private lemma exists_nhds_tendsto_and_norm_sub_le_errorCorrectionOp_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {A : E →ₗ[ℝ] E} {B : E → E} {C φ : E} {nets : ℕ → E} {k : ℕ} {S : Set E}
    (hzero : initialDiffOp A B C φ = 0) (hS : IsOpen S) (hφkS : errorSeq φ nets k ∈ S)
    (hFk : ContDiffOn ℝ 1 (errorCorrectionOp A B C nets k) S)
    (hDFk : (fderiv ℝ (errorCorrectionOp A B C nets k) (errorSeq φ nets k)).IsInvertible) :
    ∃ (W : Set E) (α : ℝ),
      IsOpen W ∧ errorSeq φ nets k ∈ W ∧ W ⊆ S ∧ 0 < α ∧
        (∀ {ι : Type*} {l : Filter ι} {N_k : ι → E},
          (∀ᶠ i in l, N_k i ∈ W) →
            Filter.Tendsto (fun i ↦ errorCorrectionOp A B C nets k (N_k i)) l (𝓝 0) →
              Filter.Tendsto N_k l (𝓝 (errorSeq φ nets k))) ∧
        (∀ u ∈ W,
          ‖(prefixApproxSum nets k + u) - φ‖ ≤ α * ‖errorCorrectionOp A B C nets k u‖) ∧
        (nets k ∈ W →
          ‖cumulativeApprox nets k - φ‖ ≤ α * ‖errorCorrectionOp A B C nets k (nets k)‖) ∧
        ((fun u ↦ (prefixApproxSum nets k + u) - φ) =O[𝓝 (errorSeq φ nets k)]
          errorCorrectionOp A B C nets k) := by
  set φ_k := errorSeq φ nets k
  set F_k := errorCorrectionOp A B C nets k
  have hFk_zero : F_k φ_k = 0 := errorCorrectionOp_errorSeq_eq_zero hzero
  obtain ⟨U, V, Finv, hU, hUS, hφkU, hV, hFkV, _, _, hleft, _, hFinv, _⟩ :=
    exists_local_inverse_contDiffOn_banach hS hφkS hFk hDFk
  have h0V : (0 : E) ∈ V := hFk_zero ▸ hFkV
  have hFinv0 : Finv 0 = φ_k := by
    rw [← hFk_zero]
    exact hleft φ_k hφkU
  obtain ⟨r, hr_pos, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds h0V)
  obtain ⟨K, hK⟩ := (hFinv.mono hrV).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E) r) (isCompact_closedBall (0 : E) r)
  let W : Set E := U ∩ F_k ⁻¹' Metric.ball (0 : E) r
  let α : ℝ := (K : ℝ) + 1
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hFk_contU : ContinuousOn F_k U := hFk.continuousOn.mono hUS
  have hW_open : IsOpen W := hFk_contU.isOpen_inter_preimage hU Metric.isOpen_ball
  have hφkW : φ_k ∈ W := ⟨hφkU, by simp [hFk_zero, hr_pos]⟩
  have hWS : W ⊆ S := Set.inter_subset_left.trans hUS
  have hcont0 : ContinuousAt Finv 0 := hFinv.continuousOn.continuousAt (hV.mem_nhds h0V)
  have hbound : ∀ u ∈ W, ‖(prefixApproxSum nets k + u) - φ‖ ≤ α * ‖F_k u‖ := by
    intro u ⟨huU, huBall⟩
    have hshift : (prefixApproxSum nets k + u) - φ = u - φ_k := by
      dsimp [φ_k]
      rw [errorSeq_eq_sub_prefixApproxSum]
      abel
    have hFu_cb : F_k u ∈ Metric.closedBall (0 : E) r := Metric.ball_subset_closedBall huBall
    have h0_cb : (0 : E) ∈ Metric.closedBall (0 : E) r := Metric.mem_closedBall_self hr_pos.le
    have hdist := hK.dist_le_mul (F_k u) hFu_cb 0 h0_cb
    rw [hleft u huU, hFinv0, dist_eq_norm, dist_zero_right] at hdist
    rw [hshift]
    calc ‖u - φ_k‖
      _ ≤ (K : ℝ) * ‖F_k u‖ := hdist
      _ ≤ ((K : ℝ) + 1) * ‖F_k u‖ := by nlinarith [norm_nonneg (F_k u)]
  refine ⟨W, α, hW_open, hφkW, hWS, hα_pos, ?_, hbound, ?_, ?_⟩
  · intro ι l N_k hNW hFN
    have hcomp : Filter.Tendsto (fun i ↦ Finv (F_k (N_k i))) l (𝓝 φ_k) := by
      rw [← hFinv0]
      exact hcont0.tendsto.comp hFN
    exact hcomp.congr' (hNW.mono fun i hi ↦ hleft (N_k i) hi.1)
  · intro hnetW
    have hb := hbound (nets k) hnetW
    rwa [← prefixApproxSum_succ, prefixApproxSum_succ_eq_cumulativeApprox] at hb
  · exact Asymptotics.IsBigO.of_bound α
      (Filter.eventually_of_mem (hW_open.mem_nhds hφkW) fun u hu ↦ hbound u hu)

/-- Locally guarded $k$-th stage residual convergence and local Lipschitz / big-$O$ cumulative
error bound on $\mathbb{R}$: if $\mathbf{F}_0[\phi] = 0$ and the $k$-th error-correction operator
$\mathbf{F}_k$ is $C^1$ on an open set `S` containing $\phi_k = \text{errorSeq }\phi\text{ nets }k$
with nonzero derivative at $\phi_k$, then there exist an open neighborhood `W ⊆ S` of $\phi_k$ and
a constant $\alpha > 0$ such that:
1. every family `N_k` eventually in `W` with $\mathbf{F}_k[N_k] \to 0$ satisfies $N_k \to \phi_k$;
2. for every $u \in W$, $|(\sum_{j < k} \mathcal{N}_j + u) - \phi| \le \alpha |\mathbf{F}_k[u]|$
   (and $|\mathcal{N}^{(k)} - \phi| \le \alpha |\mathbf{F}_k[\mathcal{N}_k]|$ when
   $\mathcal{N}_k \in W$);
3. $u \mapsto (\sum_{j < k} \mathcal{N}_j + u) - \phi$ is $\mathcal{O}(\mathbf{F}_k)$ on
   $\mathcal{N}(\phi_k)$. -/
theorem tendsto_and_abs_cumulativeApprox_sub_le_errorCorrectionOp
    {A : ℝ →ₗ[ℝ] ℝ} {B : ℝ → ℝ} {C φ : ℝ} {nets : ℕ → ℝ} {k : ℕ} {S : Set ℝ}
    (hzero : initialDiffOp A B C φ = 0) (hS : IsOpen S) (hφkS : errorSeq φ nets k ∈ S)
    (hFk : ContDiffOn ℝ 1 (errorCorrectionOp A B C nets k) S)
    (hderiv : deriv (errorCorrectionOp A B C nets k) (errorSeq φ nets k) ≠ 0) :
    ∃ (W : Set ℝ) (α : ℝ),
      IsOpen W ∧ errorSeq φ nets k ∈ W ∧ W ⊆ S ∧ 0 < α ∧
        (∀ {ι : Type*} {l : Filter ι} {N_k : ι → ℝ},
          (∀ᶠ i in l, N_k i ∈ W) →
            Filter.Tendsto (fun i ↦ errorCorrectionOp A B C nets k (N_k i)) l (𝓝 0) →
              Filter.Tendsto N_k l (𝓝 (errorSeq φ nets k))) ∧
        (∀ u ∈ W,
          |(prefixApproxSum nets k + u) - φ| ≤ α * |errorCorrectionOp A B C nets k u|) ∧
        (nets k ∈ W →
          |cumulativeApprox nets k - φ| ≤ α * |errorCorrectionOp A B C nets k (nets k)|) ∧
        ((fun u ↦ (prefixApproxSum nets k + u) - φ) =O[𝓝 (errorSeq φ nets k)]
          errorCorrectionOp A B C nets k) := by
  obtain ⟨W, α, hW_open, hφkW, hWS, hα_pos, hlim, hbound, hcum, hbigO⟩ :=
    exists_nhds_tendsto_and_norm_sub_le_errorCorrectionOp_banach hzero hS hφkS hFk
      (isInvertible_fderiv_real_of_deriv_ne_zero hderiv)
  refine ⟨W, α, hW_open, hφkW, hWS, hα_pos, hlim, ?_, ?_, hbigO⟩
  · simpa only [Real.norm_eq_abs] using hbound
  · simpa only [Real.norm_eq_abs] using hcum

/-- Euclidean `ℝ^n` generalization of `tendsto_and_abs_cumulativeApprox_sub_le_errorCorrectionOp`
under invertibility of `fderiv ℝ (errorCorrectionOp A B C nets k) (errorSeq φ nets k)`. -/
theorem tendsto_and_norm_cumulativeApprox_sub_le_errorCorrectionOp {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {C φ : EuclideanSpace ℝ (Fin n)} {nets : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hzero : initialDiffOp A B C φ = 0) (hS : IsOpen S) (hφkS : errorSeq φ nets k ∈ S)
    (hFk : ContDiffOn ℝ 1 (errorCorrectionOp A B C nets k) S)
    (hDFk : (fderiv ℝ (errorCorrectionOp A B C nets k) (errorSeq φ nets k)).IsInvertible) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ),
      IsOpen W ∧ errorSeq φ nets k ∈ W ∧ W ⊆ S ∧ 0 < α ∧
        (∀ {ι : Type*} {l : Filter ι} {N_k : ι → EuclideanSpace ℝ (Fin n)},
          (∀ᶠ i in l, N_k i ∈ W) →
            Filter.Tendsto (fun i ↦ errorCorrectionOp A B C nets k (N_k i)) l (𝓝 0) →
              Filter.Tendsto N_k l (𝓝 (errorSeq φ nets k))) ∧
        (∀ u ∈ W,
          ‖(prefixApproxSum nets k + u) - φ‖ ≤ α * ‖errorCorrectionOp A B C nets k u‖) ∧
        (nets k ∈ W →
          ‖cumulativeApprox nets k - φ‖ ≤ α * ‖errorCorrectionOp A B C nets k (nets k)‖) ∧
        ((fun u ↦ (prefixApproxSum nets k + u) - φ) =O[𝓝 (errorSeq φ nets k)]
          errorCorrectionOp A B C nets k) :=
  exists_nhds_tendsto_and_norm_sub_le_errorCorrectionOp_banach hzero hS hφkS hFk hDFk

/-- Unconditional non-degenerate joint-hypothesis witness instantiating both
`tendsto_of_tendsto_initialDiffOp_zero_on_nhds` on `rationalBumpOp` at `0` on `Set.univ` and
`tendsto_and_abs_cumulativeApprox_sub_le_errorCorrectionOp` at stage `1` with nontrivial prior
approximation `nets _ = 1 / 2` (so `errorSeq 0 nets 1 = -1 / 2` and the shifted derivative at
`-1 / 2` equals `1 ≠ 0`). -/
theorem witness_errorCorrection_corollaries :
    let nets : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let F1 : ℝ → ℝ := errorCorrectionOp rationalBumpLinear rationalBumpNonlinear 0 nets 1
    (errorSeq (0 : ℝ) nets 1 = -(1 / 2 : ℝ) ∧ deriv F1 (errorSeq (0 : ℝ) nets 1) = 1) ∧
      (∃ U V : Set ℝ,
        IsOpen U ∧ (0 : ℝ) ∈ U ∧ U ⊆ Set.univ ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
          Set.BijOn rationalBumpOp U V ∧
          ∀ {ι : Type*} {l : Filter ι} {N : ι → ℝ},
            (∀ᶠ i in l, N i ∈ U) →
              Filter.Tendsto (fun i ↦ rationalBumpOp (N i)) l (𝓝 0) →
                Filter.Tendsto N l (𝓝 0)) ∧
      (∃ (W : Set ℝ) (α : ℝ),
        IsOpen W ∧ errorSeq (0 : ℝ) nets 1 ∈ W ∧ W ⊆ Set.univ ∧ 0 < α ∧
          (∀ {ι : Type*} {l : Filter ι} {N_1 : ι → ℝ},
            (∀ᶠ i in l, N_1 i ∈ W) →
              Filter.Tendsto (fun i ↦ F1 (N_1 i)) l (𝓝 0) →
                Filter.Tendsto N_1 l (𝓝 (errorSeq (0 : ℝ) nets 1))) ∧
          (∀ u ∈ W, |(prefixApproxSum nets 1 + u) - 0| ≤ α * |F1 u|) ∧
          (nets 1 ∈ W → |cumulativeApprox nets 1 - 0| ≤ α * |F1 (nets 1)|) ∧
          ((fun u ↦ (prefixApproxSum nets 1 + u) - 0) =O[𝓝 (errorSeq (0 : ℝ) nets 1)] F1)) := by
  intro nets F1
  have hzero : initialDiffOp rationalBumpLinear rationalBumpNonlinear 0 0 = 0 := by
    rw [← rationalBumpOp_def]
    simp
  have hF0 : ContDiffOn ℝ 1 rationalBumpOp Set.univ :=
    (contDiff_rationalBumpOp.of_le (by simp)).contDiffOn
  have hderiv0 : deriv rationalBumpOp 0 ≠ 0 := by simp
  have herr : errorSeq (0 : ℝ) nets 1 = -(1 / 2 : ℝ) := by
    simp [nets]
  have hF1_eq : F1 = fun u : ℝ ↦ rationalBumpOp ((1 / 2 : ℝ) + u) := by
    funext u
    dsimp [F1]
    rw [errorCorrectionOp_eq_initialDiffOp_shift, ← rationalBumpOp_def, prefixApproxSum_succ,
      prefixApproxSum_zero, zero_add]
  have hF1_smooth : ContDiffOn ℝ 1 F1 Set.univ := by
    rw [hF1_eq]
    exact ((contDiff_rationalBumpOp.of_le (by simp)).comp
      (contDiff_const.add contDiff_id)).contDiffOn
  have hderiv1_eq : deriv F1 (errorSeq (0 : ℝ) nets 1) = 1 := by
    rw [hF1_eq, herr]
    have hadd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) + u) 1 (-(1 / 2 : ℝ)) := by
      simpa using (hasDerivAt_id (-(1 / 2 : ℝ))).const_add (1 / 2 : ℝ)
    have houter : HasDerivAt rationalBumpOp 1 ((1 / 2 : ℝ) + -(1 / 2 : ℝ)) := by
      simpa using hasDerivAt_rationalBumpOp_zero
    simpa [Function.comp_def] using (houter.comp (-(1 / 2 : ℝ)) hadd).deriv
  have hderiv1 : deriv F1 (errorSeq (0 : ℝ) nets 1) ≠ 0 := by
    rw [hderiv1_eq]
    exact one_ne_zero
  refine ⟨⟨herr, hderiv1_eq⟩, ?_, ?_⟩
  · exact tendsto_of_tendsto_initialDiffOp_zero_on_nhds isOpen_univ (Set.mem_univ 0) hF0 hderiv0
      hzero
  · exact tendsto_and_abs_cumulativeApprox_sub_le_errorCorrectionOp hzero isOpen_univ
      (Set.mem_univ _) hF1_smooth hderiv1

end InverseFunctionAndCorollaries

/-! ### Forward-pass time complexity -/

section ForwardPassComplexity

/-- Total number of network forward passes across stages $j = 0, \dots, k$ when batches are freshly
sampled at every step ($E$ epochs of batch size $B$ per stage, with $j + 1$ network evaluations per
step at stage $j$). -/
def uncachedForwardPasses (E B k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), E * B * (j + 1)

theorem uncachedForwardPasses_def (E B k : ℕ) :
    uncachedForwardPasses E B k = ∑ j ∈ Finset.range (k + 1), E * B * (j + 1) := by rfl

/-- Total number of network forward passes across stages $j = 0, \dots, k$ when identical batches
are reused across stages and prior residuals $\mathbf{F}_{j-1}[\mathcal{N}_{j-1}]$ are cached in
memory ($E \cdot B$ evaluations per stage). -/
def cachedForwardPasses (E B k : ℕ) : ℕ :=
  ∑ _j ∈ Finset.range (k + 1), E * B

theorem cachedForwardPasses_def (E B k : ℕ) :
    cachedForwardPasses E B k = ∑ _j ∈ Finset.range (k + 1), E * B := by rfl

/-- Closed-form arithmetic-series identity
$2 \cdot \mathrm{uncachedForwardPasses}(E, B, k) = E B (k + 1)(k + 2)$. -/
theorem two_mul_uncachedForwardPasses (E B k : ℕ) :
    2 * uncachedForwardPasses E B k = E * B * (k + 1) * (k + 2) := by
  induction k with
  | zero =>
    simp [uncachedForwardPasses]
    ring
  | succ k ih =>
    rw [uncachedForwardPasses_def, Finset.sum_range_succ, ← uncachedForwardPasses_def, mul_add, ih]
    ring

/-- Tight two-sided quadratic bounds
$\frac{1}{2} E B (k + 1)^2 \le \mathrm{uncachedForwardPasses}(E, B, k) \le E B (k + 1)^2$
establishing $\Theta(E B (k + 1)^2)$ uncached forward-pass complexity. -/
theorem uncachedForwardPasses_bounds (E B k : ℕ) :
    E * B * (k + 1) ^ 2 ≤ 2 * uncachedForwardPasses E B k ∧
      uncachedForwardPasses E B k ≤ E * B * (k + 1) ^ 2 := by
  have htwo := two_mul_uncachedForwardPasses E B k
  constructor
  · rw [htwo, sq, ← mul_assoc]
    exact Nat.mul_le_mul_left (E * B * (k + 1)) (Nat.le_add_right (k + 1) 1)
  · have hquad : (k + 1) * (k + 2) ≤ 2 * (k + 1) ^ 2 := by nlinarith
    have hmul : 2 * uncachedForwardPasses E B k ≤ 2 * (E * B * (k + 1) ^ 2) := calc
      2 * uncachedForwardPasses E B k = E * B * ((k + 1) * (k + 2)) := by rw [htwo, mul_assoc]
      _ ≤ E * B * (2 * (k + 1) ^ 2) := Nat.mul_le_mul_left (E * B) hquad
      _ = 2 * (E * B * (k + 1) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hmul zero_lt_two

/-- Exact linear forward-pass count $\mathrm{cachedForwardPasses}(E, B, k) = E B (k + 1)$ when
batches and prior stage residuals are cached. -/
@[simp, grind =]
theorem cachedForwardPasses_eq (E B k : ℕ) :
    cachedForwardPasses E B k = E * B * (k + 1) := by
  simp [cachedForwardPasses, Nat.mul_comm]

end ForwardPassComplexity

end Papers.arxiv_2301_13146
end
end
