module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.Transformer.Attention
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Shared Definitions for Sequence Models and Least-Squares Algorithms

This module defines the shared mathematical objects and foundational algebraic identities for
`arXiv:2503.12295v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.12295».vecToPoly`, `Papers.«arxiv-2503.12295».polyToVec`,
  `Papers.«arxiv-2503.12295».acyclicVecConv`, `Papers.«arxiv-2503.12295».cyclicVecConv`,
  `Papers.«arxiv-2503.12295».acyclicConv`, `Papers.«arxiv-2503.12295».cyclicConv`,
  `Papers.«arxiv-2503.12295».acyclicVecConv_eq_polyToVec_mod`: polynomial-vector correspondence
  and acyclic/cyclic vector and columnwise matrix convolutions.
* `Papers.«arxiv-2503.12295».univarPolySpace`, `Papers.«arxiv-2503.12295».multivarPolySpace`,
  `Papers.«arxiv-2503.12295».matSupNorm`, `Papers.«arxiv-2503.12295».IsUnivarSmooth`,
  `Papers.«arxiv-2503.12295».IsMultivarUnmixedSmooth`,
  `Papers.«arxiv-2503.12295».IsMultivarMixedSmooth`, `Papers.«arxiv-2503.12295».pointwiseLift`,
  `Papers.«arxiv-2503.12295».multivarLift`: polynomial spaces, matrix infinity norm, and
  univariate/multivariate smoothness predicates on hypercubes.
* `Papers.«arxiv-2503.12295».StepGate`, `Papers.«arxiv-2503.12295».LayeredCircuit`,
  `Papers.«arxiv-2503.12295».IsCircuitOfType`: fan-in-at-most-2 layered arithmetic circuits.
* `Papers.«arxiv-2503.12295».IsButterflyFactor`, `Papers.«arxiv-2503.12295».IsButterflyFactorMat`,
  `Papers.«arxiv-2503.12295».IsButterflyMat`, `Papers.«arxiv-2503.12295».InKaleidoscope`:
  butterfly matrices (with recursive-product equivalence) and the Kaleidoscope hierarchy.
* `Papers.«arxiv-2503.12295».BaseConvLayer`, `Papers.«arxiv-2503.12295».FullBaseConvLayer`,
  `Papers.«arxiv-2503.12295».BaseConvNetwork`, `Papers.«arxiv-2503.12295».shiftDown`,
  `Papers.«arxiv-2503.12295».shiftUp`, `Papers.«arxiv-2503.12295».rememberMap`: gated
  convolution layers, stacked networks, and sequence shift/remember primitives.
* `Papers.«arxiv-2503.12295».readPrim`, `Papers.«arxiv-2503.12295».linearPrim`,
  `Papers.«arxiv-2503.12295».multiplyPrim`, `Papers.«arxiv-2503.12295».squarePrim`,
  `Papers.«arxiv-2503.12295».CausalSoftmaxAttention`, `Papers.«arxiv-2503.12295».lsLoss`,
  `Papers.«arxiv-2503.12295».lsGrad`, `Papers.«arxiv-2503.12295».lsGDIterate`,
  `Papers.«arxiv-2503.12295».newtonSchulzStep`, `Papers.«arxiv-2503.12295».minibatchCosSim`:
  linear algebra primitives, causal softmax attention, and least-squares optimization operators.

## Source correspondence

* `appendix/theorems/definitions.tex` (`def:multivar-polynomial`, `def:pointwise-error-matrices`,
  `def:smoothfunc`, `def:multivar-smoothfunc-map-to-single-value`, `def: circuit-tuple`,
  `def:bfactor`, `def:bmatrix`, `def: kaleidoscope`, `def:bc`).
* `sections/attn_expressivity.tex`, `sections/convs_theory.tex`
  (`eqn:baseconv_parameterization_mainpaper`, `eqn:gd_iterate`), `sections/step-by-step.tex`
  (`eqn:gd_kiter_task`, `eqn:gradient_variance_metric`), `appendix/background.tex`
  (`eqn:ls_loss`), `appendix/primitives.tex` (`eq:BaseConv-appendix`),
  `appendix/theorems/attn/softmax_attn_square.tex`, and `appendix/theorems/jackson.tex`
  (`def:pointwise-function`, `def:multivar-smoothfunc-f`).

## Mathematical notes

None in definitions; both pure-coordinate (`IsMultivarUnmixedSmooth`) and full Fréchet
(`IsMultivarMixedSmooth`) multivariate smoothness predicates are provided for downstream analysis.
-/

public section

namespace Papers.arxiv_2503_12295

open Matrix Polynomial
open scoped Matrix

/-! ### 1. Polynomial-Vector Correspondence and Convolutions -/

/-- Maps a length-`n` vector `u` over a semiring `R` to the polynomial `∑ i, u_i X^i`. -/
noncomputable def vecToPoly {R : Type*} [Semiring R] {n : ℕ} (u : Fin n → R) : Polynomial R :=
  ∑ i : Fin n, Polynomial.C (u i) * Polynomial.X ^ (i : ℕ)

theorem vecToPoly_def {R : Type*} [Semiring R] {n : ℕ} (u : Fin n → R) :
    vecToPoly u = ∑ i : Fin n, Polynomial.C (u i) * Polynomial.X ^ (i : ℕ) := by rfl

@[simp, grind =] theorem coeff_vecToPoly {R : Type*} [Semiring R] {n : ℕ}
    (u : Fin n → R) (k : ℕ) :
    (vecToPoly u).coeff k = if hk : k < n then u ⟨k, hk⟩ else 0 := by
  rw [vecToPoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right (fun h ↦ hb (Fin.ext h.symm))
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (fun h : k = (b : ℕ) ↦ hk (h ▸ b.isLt))

@[simp, grind =] theorem vecToPoly_zero {R : Type*} [Semiring R] {n : ℕ} :
    vecToPoly (0 : Fin n → R) = 0 := by ext k; simp

/-- `vecToPoly` preserves vector addition. -/
theorem vecToPoly_add {R : Type*} [Semiring R] {n : ℕ} (u v : Fin n → R) :
    vecToPoly (u + v) = vecToPoly u + vecToPoly v := by
  ext k; simp only [coeff_vecToPoly, Pi.add_apply, coeff_add]; split_ifs <;> simp

/-- Extracts the first `n` coefficients of a polynomial `p` as a vector in `Fin n → R`. -/
def polyToVec {R : Type*} [Semiring R] (n : ℕ) (p : Polynomial R) : Fin n → R :=
  fun i ↦ p.coeff (i : ℕ)

theorem polyToVec_def {R : Type*} [Semiring R] (n : ℕ) (p : Polynomial R) :
    polyToVec n p = fun i : Fin n ↦ p.coeff (i : ℕ) := by rfl

@[simp, grind =] theorem polyToVec_apply {R : Type*} [Semiring R] (n : ℕ)
    (p : Polynomial R) (i : Fin n) : polyToVec n p i = p.coeff (i : ℕ) := by rfl

@[simp, grind =] theorem polyToVec_vecToPoly {R : Type*} [Semiring R] {n : ℕ} (u : Fin n → R) :
    polyToVec n (vecToPoly u) = u := by ext i; simp [i.isLt]

@[simp, grind =] theorem polyToVec_zero {R : Type*} [Semiring R] (n : ℕ) :
    polyToVec n (0 : Polynomial R) = 0 := by ext i; simp

/-- `polyToVec` preserves polynomial addition. -/
theorem polyToVec_add {R : Type*} [Semiring R] (n : ℕ) (p q : Polynomial R) :
    polyToVec n (p + q) = polyToVec n p + polyToVec n q := by ext i; simp

/-- Causal (acyclic) truncated convolution `(h * u)_i = ∑_{k=0}^i h_k u_{i - k}` on `Fin n → R`. -/
def acyclicVecConv {R : Type*} [Semiring R] {n : ℕ} (h u : Fin n → R) : Fin n → R :=
  fun i : Fin n ↦ ∑ k : Fin ((i : ℕ) + 1),
    h ⟨(k : ℕ), Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩ *
      u ⟨(i : ℕ) - (k : ℕ), Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

theorem acyclicVecConv_def {R : Type*} [Semiring R] {n : ℕ} (h u : Fin n → R) :
    acyclicVecConv h u = fun i : Fin n ↦ ∑ k : Fin ((i : ℕ) + 1),
      h ⟨(k : ℕ), Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩ *
        u ⟨(i : ℕ) - (k : ℕ), Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by rfl

@[simp, grind =] theorem acyclicVecConv_apply {R : Type*} [Semiring R] {n : ℕ}
    (h u : Fin n → R) (i : Fin n) :
    acyclicVecConv h u i = ∑ k : Fin ((i : ℕ) + 1),
      h ⟨(k : ℕ), Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩ *
        u ⟨(i : ℕ) - (k : ℕ), Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by rfl

@[simp, grind =] theorem acyclicVecConv_zero_left {R : Type*} [Semiring R] {n : ℕ}
    (u : Fin n → R) : acyclicVecConv (0 : Fin n → R) u = 0 := by ext i; simp

@[simp, grind =] theorem acyclicVecConv_zero_right {R : Type*} [Semiring R] {n : ℕ}
    (h : Fin n → R) : acyclicVecConv h (0 : Fin n → R) = 0 := by ext i; simp

@[simp, grind =] theorem acyclicVecConv_add_left {R : Type*} [Semiring R] {n : ℕ}
    (h₁ h₂ u : Fin n → R) :
    acyclicVecConv (h₁ + h₂) u = acyclicVecConv h₁ u + acyclicVecConv h₂ u := by
  ext i; simp [add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem acyclicVecConv_add_right {R : Type*} [Semiring R] {n : ℕ}
    (h u₁ u₂ : Fin n → R) :
    acyclicVecConv h (u₁ + u₂) = acyclicVecConv h u₁ + acyclicVecConv h u₂ := by
  ext i; simp [mul_add, Finset.sum_add_distrib]

/-- Acyclic convolution of length-`n` vectors equals polynomial multiplication modulo `X^n`. -/
theorem acyclicVecConv_eq_polyToVec_mod {R : Type*} [CommRing R] {n : ℕ} (h u : Fin n → R) :
    acyclicVecConv h u = polyToVec n ((vecToPoly h * vecToPoly u) %ₘ Polynomial.X ^ n) := by
  ext i
  have hdiv := Polynomial.modByMonic_add_div (vecToPoly h * vecToPoly u) (Polynomial.X ^ n)
  have hcoeff : ((vecToPoly h * vecToPoly u) %ₘ Polynomial.X ^ n).coeff (i : ℕ) =
      (vecToPoly h * vecToPoly u).coeff (i : ℕ) := by
    have h1 := congrArg (fun p : Polynomial R ↦ p.coeff (i : ℕ)) hdiv
    rw [coeff_add, coeff_X_pow_mul', ite_eq_right (Nat.not_le.mpr i.isLt), add_zero] at h1
    exact h1
  rw [polyToVec_apply, hcoeff, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, acyclicVecConv_apply,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt]

/-- Cyclic convolution `(h ⊛ u)_i = ∑_{k=0}^{n-1} h_k u_{(i + n - k) mod n}` on `Fin n → R`. -/
def cyclicVecConv {R : Type*} [Semiring R] {n : ℕ} (h u : Fin n → R) : Fin n → R :=
  fun i : Fin n ↦ ∑ k : Fin n,
    h k * u ⟨((i : ℕ) + n - (k : ℕ)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem cyclicVecConv_def {R : Type*} [Semiring R] {n : ℕ} (h u : Fin n → R) :
    cyclicVecConv h u = fun i : Fin n ↦ ∑ k : Fin n,
      h k * u ⟨((i : ℕ) + n - (k : ℕ)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by rfl

@[simp, grind =] theorem cyclicVecConv_apply {R : Type*} [Semiring R] {n : ℕ}
    (h u : Fin n → R) (i : Fin n) :
    cyclicVecConv h u i = ∑ k : Fin n,
      h k * u ⟨((i : ℕ) + n - (k : ℕ)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by rfl

@[simp, grind =] theorem cyclicVecConv_zero_left {R : Type*} [Semiring R] {n : ℕ}
    (u : Fin n → R) : cyclicVecConv (0 : Fin n → R) u = 0 := by ext i; simp

@[simp, grind =] theorem cyclicVecConv_zero_right {R : Type*} [Semiring R] {n : ℕ}
    (h : Fin n → R) : cyclicVecConv h (0 : Fin n → R) = 0 := by ext i; simp

@[simp, grind =] theorem cyclicVecConv_add_left {R : Type*} [Semiring R] {n : ℕ}
    (h₁ h₂ u : Fin n → R) :
    cyclicVecConv (h₁ + h₂) u = cyclicVecConv h₁ u + cyclicVecConv h₂ u := by
  ext i; simp [add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem cyclicVecConv_add_right {R : Type*} [Semiring R] {n : ℕ}
    (h u₁ u₂ : Fin n → R) :
    cyclicVecConv h (u₁ + u₂) = cyclicVecConv h u₁ + cyclicVecConv h u₂ := by
  ext i; simp [mul_add, Finset.sum_add_distrib]

/-- Columnwise causal (acyclic) convolution of two `N × D` real matrices. -/
def acyclicConv {N D : ℕ} (H u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun i j ↦ acyclicVecConv (fun k ↦ H k j) (fun k ↦ u k j) i

theorem acyclicConv_def {N D : ℕ} (H u : Matrix (Fin N) (Fin D) ℝ) :
    acyclicConv H u = Matrix.of fun i j ↦ acyclicVecConv (fun k ↦ H k j) (fun k ↦ u k j) i := by
  rfl

@[simp, grind =] theorem acyclicConv_apply {N D : ℕ} (H u : Matrix (Fin N) (Fin D) ℝ)
    (i : Fin N) (j : Fin D) :
    acyclicConv H u i j = acyclicVecConv (fun k ↦ H k j) (fun k ↦ u k j) i := by rfl

@[simp, grind =] theorem acyclicConv_zero_left {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    acyclicConv 0 u = 0 := by ext i j; simp [acyclicConv_apply]

@[simp, grind =] theorem acyclicConv_zero_right {N D : ℕ} (H : Matrix (Fin N) (Fin D) ℝ) :
    acyclicConv H 0 = 0 := by ext i j; simp [acyclicConv_apply]

@[simp, grind =] theorem acyclicConv_add_left {N D : ℕ} (H₁ H₂ u : Matrix (Fin N) (Fin D) ℝ) :
    acyclicConv (H₁ + H₂) u = acyclicConv H₁ u + acyclicConv H₂ u := by
  ext i j; simp [acyclicConv_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem acyclicConv_add_right {N D : ℕ} (H u₁ u₂ : Matrix (Fin N) (Fin D) ℝ) :
    acyclicConv H (u₁ + u₂) = acyclicConv H u₁ + acyclicConv H u₂ := by
  ext i j; simp [acyclicConv_apply, mul_add, Finset.sum_add_distrib]

/-- Columnwise cyclic convolution of two `N × D` real matrices. -/
def cyclicConv {N D : ℕ} (H u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun i j ↦ cyclicVecConv (fun k ↦ H k j) (fun k ↦ u k j) i

theorem cyclicConv_def {N D : ℕ} (H u : Matrix (Fin N) (Fin D) ℝ) :
    cyclicConv H u = Matrix.of fun i j ↦ cyclicVecConv (fun k ↦ H k j) (fun k ↦ u k j) i := by rfl

@[simp, grind =] theorem cyclicConv_apply {N D : ℕ} (H u : Matrix (Fin N) (Fin D) ℝ)
    (i : Fin N) (j : Fin D) :
    cyclicConv H u i j = cyclicVecConv (fun k ↦ H k j) (fun k ↦ u k j) i := by rfl

@[simp, grind =] theorem cyclicConv_zero_left {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    cyclicConv 0 u = 0 := by ext i j; simp [cyclicConv_apply]

@[simp, grind =] theorem cyclicConv_zero_right {N D : ℕ} (H : Matrix (Fin N) (Fin D) ℝ) :
    cyclicConv H 0 = 0 := by ext i j; simp [cyclicConv_apply]

@[simp, grind =] theorem cyclicConv_add_left {N D : ℕ} (H₁ H₂ u : Matrix (Fin N) (Fin D) ℝ) :
    cyclicConv (H₁ + H₂) u = cyclicConv H₁ u + cyclicConv H₂ u := by
  ext i j; simp [cyclicConv_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem cyclicConv_add_right {N D : ℕ} (H u₁ u₂ : Matrix (Fin N) (Fin D) ℝ) :
    cyclicConv H (u₁ + u₂) = cyclicConv H u₁ + cyclicConv H u₂ := by
  ext i j; simp [cyclicConv_apply, mul_add, Finset.sum_add_distrib]

/-! ### 2. Polynomial Spaces, Infinity Norms, and Smoothness -/

/-- Space of real univariate polynomials of degree at most `d`. -/
noncomputable abbrev univarPolySpace (d : ℕ) : Submodule ℝ (Polynomial ℝ) :=
  Polynomial.degreeLE ℝ d

/-- Space of real `n`-variate polynomials of total degree at most `d`. -/
noncomputable abbrev multivarPolySpace (n d : ℕ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin n) ℝ d

/-- Entrywise `ℓ_∞` norm `max_{i, j} |M_{i, j}|` of an `N × D` real matrix (`0` when empty). -/
def matSupNorm {N D : ℕ} (M : Matrix (Fin N) (Fin D) ℝ) : ℝ :=
  Finset.fold max 0 (fun p : Fin N × Fin D ↦ |M p.1 p.2|) Finset.univ

theorem matSupNorm_def {N D : ℕ} (M : Matrix (Fin N) (Fin D) ℝ) :
    matSupNorm M = Finset.fold max 0 (fun p : Fin N × Fin D ↦ |M p.1 p.2|) Finset.univ := by rfl

private theorem fold_max_zero_le_iff {α : Type*} (s : Finset α) (f : α → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    Finset.fold max 0 f s ≤ B ↔ ∀ a ∈ s, f a ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hB]
  | insert a s ha ih => simp [Finset.fold_insert ha, ih]

/-- For nonnegative `B`, `matSupNorm M ≤ B` holds iff all entries satisfy `|M i j| ≤ B`. -/
theorem matSupNorm_le_iff {N D : ℕ} (M : Matrix (Fin N) (Fin D) ℝ) {B : ℝ} (hB : 0 ≤ B) :
    matSupNorm M ≤ B ↔ ∀ (i : Fin N) (j : Fin D), |M i j| ≤ B := by
  rw [matSupNorm_def, fold_max_zero_le_iff _ _ hB]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- The entrywise infinity norm of a matrix is always nonnegative. -/
theorem matSupNorm_nonneg {N D : ℕ} (M : Matrix (Fin N) (Fin D) ℝ) : 0 ≤ matSupNorm M := by
  classical
  suffices ∀ s : Finset (Fin N × Fin D), 0 ≤ Finset.fold max 0 (fun p ↦ |M p.1 p.2|) s from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.fold_insert ha, ih]

/-- Every matrix entry has absolute value bounded by `matSupNorm M`. -/
theorem abs_entry_le_matSupNorm {N D : ℕ} (M : Matrix (Fin N) (Fin D) ℝ)
    (i : Fin N) (j : Fin D) : |M i j| ≤ matSupNorm M :=
  ((matSupNorm_le_iff M (matSupNorm_nonneg M)).mp le_rfl) i j

@[simp, grind =] theorem matSupNorm_zero {N D : ℕ} :
    matSupNorm (0 : Matrix (Fin N) (Fin D) ℝ) = 0 :=
  le_antisymm ((matSupNorm_le_iff _ le_rfl).mpr fun _ _ ↦ by simp) (matSupNorm_nonneg 0)

@[simp, grind =] theorem matSupNorm_neg {N D : ℕ} (M : Matrix (Fin N) (Fin D) ℝ) :
    matSupNorm (-M) = matSupNorm M := by simp only [matSupNorm_def, Matrix.neg_apply, abs_neg]

/-- The closed unit hypercube `[-1, 1]^n` in `Fin n → ℝ`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}

theorem unitCube_def (n : ℕ) : unitCube n = {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := by rfl

@[simp, grind =] theorem mem_unitCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitCube n ↔ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- The closed unit hypercube `[-1, 1]^{N × D}` of `N × D` real matrices. -/
def matUnitCube (N D : ℕ) : Set (Matrix (Fin N) (Fin D) ℝ) :=
  {u | ∀ i j, u i j ∈ Set.Icc (-1 : ℝ) 1}

theorem matUnitCube_def (N D : ℕ) :
    matUnitCube N D = {u | ∀ i j, u i j ∈ Set.Icc (-1 : ℝ) 1} := by rfl

@[simp, grind =] theorem mem_matUnitCube_iff {N D : ℕ} {u : Matrix (Fin N) (Fin D) ℝ} :
    u ∈ matUnitCube N D ↔ ∀ i j, u i j ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Univariate `(k, L)`-smoothness on `[-1, 1]`: `C^k` regularity and `|f^{(k)}(x)| ≤ L`. -/
def IsUnivarSmooth (k : ℕ) (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ k f (Set.Icc (-1 : ℝ) 1) ∧
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |iteratedDerivWithin k f (Set.Icc (-1 : ℝ) 1) x| ≤ L

theorem isUnivarSmooth_def (k : ℕ) (L : ℝ) (f : ℝ → ℝ) :
    IsUnivarSmooth k L f = (ContDiffOn ℝ k f (Set.Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |iteratedDerivWithin k f (Set.Icc (-1 : ℝ) 1) x| ≤ L) := by rfl

@[simp, grind =] theorem isUnivarSmooth_iff {k : ℕ} {L : ℝ} {f : ℝ → ℝ} :
    IsUnivarSmooth k L f ↔ ContDiffOn ℝ k f (Set.Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |iteratedDerivWithin k f (Set.Icc (-1 : ℝ) 1) x| ≤ L := by rfl

/-- One-dimensional slice `t ↦ f(x[m := t])` of `f : (Fin n → ℝ) → ℝ` along coordinate `m`. -/
def coordSlice {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (m : Fin n) (t : ℝ) : ℝ :=
  f (Function.update x m t)

theorem coordSlice_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (m : Fin n) :
    coordSlice f x m = fun t ↦ f (Function.update x m t) := by rfl

@[simp, grind =] theorem coordSlice_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (m : Fin n) (t : ℝ) : coordSlice f x m t = f (Function.update x m t) := by rfl

/-- Multivariate `(k, L)`-smoothness on `[-1, 1]^n` via unmixed `k`-th coordinate partials. -/
def IsMultivarUnmixedSmooth {n : ℕ} (k : ℕ) (L : ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ k f (unitCube n) ∧ ∀ (m : Fin n) (x : Fin n → ℝ), x ∈ unitCube n →
    |iteratedDerivWithin k (coordSlice f x m) (Set.Icc (-1 : ℝ) 1) (x m)| ≤ L

theorem isMultivarUnmixedSmooth_def {n : ℕ} (k : ℕ) (L : ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsMultivarUnmixedSmooth k L f = (ContDiffOn ℝ k f (unitCube n) ∧
      ∀ (m : Fin n) (x : Fin n → ℝ), x ∈ unitCube n →
        |iteratedDerivWithin k (coordSlice f x m) (Set.Icc (-1 : ℝ) 1) (x m)| ≤ L) := by rfl

@[simp, grind =] theorem isMultivarUnmixedSmooth_iff {n : ℕ} {k : ℕ} {L : ℝ}
    {f : (Fin n → ℝ) → ℝ} :
    IsMultivarUnmixedSmooth k L f ↔ ContDiffOn ℝ k f (unitCube n) ∧
      ∀ (m : Fin n) (x : Fin n → ℝ), x ∈ unitCube n →
        |iteratedDerivWithin k (coordSlice f x m) (Set.Icc (-1 : ℝ) 1) (x m)| ≤ L := by rfl

/-- Multivariate `(k, L)`-smoothness on `[-1, 1]^n` via bounded `k`-th Fréchet derivative norm. -/
def IsMultivarMixedSmooth {n : ℕ} (k : ℕ) (L : ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ k f (unitCube n) ∧
    ∀ x ∈ unitCube n, ‖iteratedFDerivWithin ℝ k f (unitCube n) x‖ ≤ L

theorem isMultivarMixedSmooth_def {n : ℕ} (k : ℕ) (L : ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsMultivarMixedSmooth k L f = (ContDiffOn ℝ k f (unitCube n) ∧
      ∀ x ∈ unitCube n, ‖iteratedFDerivWithin ℝ k f (unitCube n) x‖ ≤ L) := by rfl

@[simp, grind =] theorem isMultivarMixedSmooth_iff {n : ℕ} {k : ℕ} {L : ℝ}
    {f : (Fin n → ℝ) → ℝ} :
    IsMultivarMixedSmooth k L f ↔ ContDiffOn ℝ k f (unitCube n) ∧
      ∀ x ∈ unitCube n, ‖iteratedFDerivWithin ℝ k f (unitCube n) x‖ ≤ L := by rfl

/-- Entrywise application of a scalar map `fBar : ℝ → ℝ` to an `N × D` real matrix. -/
def pointwiseLift {N D : ℕ} (fBar : ℝ → ℝ) (u : Matrix (Fin N) (Fin D) ℝ) :
    Matrix (Fin N) (Fin D) ℝ := Matrix.of fun i j ↦ fBar (u i j)

theorem pointwiseLift_def {N D : ℕ} (fBar : ℝ → ℝ) (u : Matrix (Fin N) (Fin D) ℝ) :
    pointwiseLift fBar u = Matrix.of fun i j ↦ fBar (u i j) := by rfl

@[simp, grind =] theorem pointwiseLift_apply {N D : ℕ} (fBar : ℝ → ℝ)
    (u : Matrix (Fin N) (Fin D) ℝ) (i : Fin N) (j : Fin D) :
    pointwiseLift fBar u i j = fBar (u i j) := by rfl

/-- Row-major flattening of an `N × D` matrix into `Fin (N * D) → ℝ` via `finProdFinEquiv`. -/
def flattenMat {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) : Fin (N * D) → ℝ :=
  fun k ↦ u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem flattenMat_def {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    flattenMat u = fun k ↦ u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

@[simp, grind =] theorem flattenMat_apply {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ)
    (k : Fin (N * D)) : flattenMat u k = u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
  by rfl

/-- Reshapes a vector in `Fin (N * D) → ℝ` back into an `N × D` matrix via `finProdFinEquiv`. -/
def unflattenVec {N D : ℕ} (v : Fin (N * D) → ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

theorem unflattenVec_def {N D : ℕ} (v : Fin (N * D) → ℝ) :
    unflattenVec v = Matrix.of fun i j ↦ v (finProdFinEquiv (i, j)) := by rfl

@[simp, grind =] theorem unflattenVec_apply {N D : ℕ} (v : Fin (N * D) → ℝ)
    (i : Fin N) (j : Fin D) : unflattenVec v i j = v (finProdFinEquiv (i, j)) := by rfl

@[simp, grind =] theorem unflattenVec_flattenMat {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    unflattenVec (flattenMat u) = u := by ext i j; simp

@[simp, grind =] theorem flattenMat_unflattenVec {N D : ℕ} (v : Fin (N * D) → ℝ) :
    flattenMat (unflattenVec v) = v := by
  ext k; rw [flattenMat_apply, unflattenVec_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- `flattenMat u` lies in `unitCube (N * D)` if and only if `u` lies in `matUnitCube N D`. -/
@[grind =] theorem flattenMat_mem_unitCube_iff {N D : ℕ} {u : Matrix (Fin N) (Fin D) ℝ} :
    flattenMat u ∈ unitCube (N * D) ↔ u ∈ matUnitCube N D := by
  simp only [mem_unitCube_iff, mem_matUnitCube_iff, flattenMat_apply]
  exact ⟨fun h i j ↦ by simpa using h (finProdFinEquiv (i, j)),
    fun h k ↦ h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2⟩

/-- Multivariate matrix map sending `u` to `(i, j) ↦ fBar i j (flattenMat u)`. -/
def multivarLift {N D : ℕ} (fBar : Fin N → Fin D → (Fin (N * D) → ℝ) → ℝ)
    (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun i j ↦ fBar i j (flattenMat u)

theorem multivarLift_def {N D : ℕ} (fBar : Fin N → Fin D → (Fin (N * D) → ℝ) → ℝ)
    (u : Matrix (Fin N) (Fin D) ℝ) :
    multivarLift fBar u = Matrix.of fun i j ↦ fBar i j (flattenMat u) := by rfl

@[simp, grind =] theorem multivarLift_apply {N D : ℕ}
    (fBar : Fin N → Fin D → (Fin (N * D) → ℝ) → ℝ) (u : Matrix (Fin N) (Fin D) ℝ)
    (i : Fin N) (j : Fin D) : multivarLift fBar u i j = fBar i j (flattenMat u) := by rfl

/-! ### 3. Layered Arithmetic Circuits -/

/-- Single gate operation of fan-in at most `2` reading from a layer of width `w`. -/
inductive StepGate (w : ℕ) where
  /-- Constant real value (zero incoming wires). -/
  | const (c : ℝ)
  /-- Pass-through copy wire from index `u` in the preceding layer (one incoming wire). -/
  | copy (u : Fin w)
  /-- Addition gate summing indices `u` and `v` in the preceding layer (two incoming wires). -/
  | add (u v : Fin w)
  /-- Multiplication gate multiplying indices `u` and `v` in the preceding layer (two wires). -/
  | mul (u v : Fin w)

/-- Evaluates a single `StepGate` on a vector of preceding-layer activations `vals`. -/
def StepGate.eval {w : ℕ} (g : StepGate w) (vals : Fin w → ℝ) : ℝ :=
  match g with
  | .const c => c
  | .copy u => vals u
  | .add u v => vals u + vals v
  | .mul u v => vals u * vals v

@[simp, grind =] theorem StepGate.eval_const {w : ℕ} (c : ℝ) (vals : Fin w → ℝ) :
    (StepGate.const c).eval vals = c := by rfl
@[simp, grind =] theorem StepGate.eval_copy {w : ℕ} (u : Fin w) (vals : Fin w → ℝ) :
    (StepGate.copy u).eval vals = vals u := by rfl
@[simp, grind =] theorem StepGate.eval_add {w : ℕ} (u v : Fin w) (vals : Fin w → ℝ) :
    (StepGate.add u v).eval vals = vals u + vals v := by rfl
@[simp, grind =] theorem StepGate.eval_mul {w : ℕ} (u v : Fin w) (vals : Fin w → ℝ) :
    (StepGate.mul u v).eval vals = vals u * vals v := by rfl

/-- Number of incoming wires to `g`: `0` for `const`, `1` for `copy`, and `2` for `add`/`mul`. -/
def StepGate.wireCount {w : ℕ} (g : StepGate w) : ℕ :=
  match g with | .const _ => 0 | .copy _ => 1 | .add _ _ => 2 | .mul _ _ => 2

@[simp, grind =] theorem StepGate.wireCount_const {w : ℕ} (c : ℝ) :
    (StepGate.const (w := w) c).wireCount = 0 := by rfl
@[simp, grind =] theorem StepGate.wireCount_copy {w : ℕ} (u : Fin w) :
    (StepGate.copy u).wireCount = 1 := by rfl
@[simp, grind =] theorem StepGate.wireCount_add {w : ℕ} (u v : Fin w) :
    (StepGate.add u v).wireCount = 2 := by rfl
@[simp, grind =] theorem StepGate.wireCount_mul {w : ℕ} (u v : Fin w) :
    (StepGate.mul u v).wireCount = 2 := by rfl

/-- Indicator (`1` or `0`) whether `g` is an active arithmetic (`add` or `mul`) gate. -/
def StepGate.gateCount {w : ℕ} (g : StepGate w) : ℕ :=
  match g with | .const _ => 0 | .copy _ => 0 | .add _ _ => 1 | .mul _ _ => 1

/-- Concrete layered arithmetic circuit of fan-in at most `2` from `Fin nIn → ℝ` to `Fin nOut → ℝ`.
-/
structure LayeredCircuit (nIn nOut : ℕ) where
  /-- Number of sequential gate layers. -/
  depth : ℕ
  /-- Number of wires maintained per layer. -/
  width : ℕ
  /-- Layer-`0` initialization assigning each slot a constant `Sum.inl c` or input `Sum.inr i`. -/
  init : Fin width → ℝ ⊕ Fin nIn
  /-- Gate operations for each layer `t : Fin depth` and slot `j : Fin width`. -/
  steps : Fin depth → Fin width → StepGate width
  /-- Output wire indices read from the final layer. -/
  outputs : Fin nOut → Fin width

/-- Layer-`0` values of `C` on input vector `x`. -/
def LayeredCircuit.initVals {nIn nOut : ℕ} (C : LayeredCircuit nIn nOut)
    (x : Fin nIn → ℝ) : Fin C.width → ℝ := fun j ↦ Sum.elim id x (C.init j)

theorem LayeredCircuit.initVals_def {nIn nOut : ℕ} (C : LayeredCircuit nIn nOut)
    (x : Fin nIn → ℝ) : C.initVals x = fun j ↦ Sum.elim id x (C.init j) := by rfl

@[simp, grind =] theorem LayeredCircuit.initVals_apply {nIn nOut : ℕ}
    (C : LayeredCircuit nIn nOut) (x : Fin nIn → ℝ) (j : Fin C.width) :
    C.initVals x j = Sum.elim id x (C.init j) := by rfl

/-- Activation vector at layer `t` of `C` on input `x` (stabilizing for `t ≥ C.depth`). -/
def LayeredCircuit.layerVals {nIn nOut : ℕ} (C : LayeredCircuit nIn nOut)
    (x : Fin nIn → ℝ) : ℕ → Fin C.width → ℝ
  | 0 => C.initVals x
  | t + 1 =>
      if ht : t < C.depth then fun j ↦ (C.steps ⟨t, ht⟩ j).eval (C.layerVals x t)
      else C.layerVals x t

@[simp, grind =] theorem LayeredCircuit.layerVals_zero {nIn nOut : ℕ}
    (C : LayeredCircuit nIn nOut) (x : Fin nIn → ℝ) : C.layerVals x 0 = C.initVals x := by rfl

/-- Step recurrence for `LayeredCircuit.layerVals` at layer `t < C.depth`. -/
theorem LayeredCircuit.layerVals_succ_of_lt {nIn nOut : ℕ} (C : LayeredCircuit nIn nOut)
    (x : Fin nIn → ℝ) {t : ℕ} (ht : t < C.depth) (j : Fin C.width) :
    C.layerVals x (t + 1) j = (C.steps ⟨t, ht⟩ j).eval (C.layerVals x t) := by
  simp [LayeredCircuit.layerVals, ht]

/-- Evaluates a layered arithmetic circuit `C` on input `x : Fin nIn → ℝ`. -/
def LayeredCircuit.eval {nIn nOut : ℕ} (C : LayeredCircuit nIn nOut)
    (x : Fin nIn → ℝ) : Fin nOut → ℝ := fun i ↦ C.layerVals x C.depth (C.outputs i)

theorem LayeredCircuit.eval_def {nIn nOut : ℕ} (C : LayeredCircuit nIn nOut)
    (x : Fin nIn → ℝ) : C.eval x = fun i ↦ C.layerVals x C.depth (C.outputs i) := by rfl

@[simp, grind =] theorem LayeredCircuit.eval_apply {nIn nOut : ℕ} (C : LayeredCircuit nIn nOut)
    (x : Fin nIn → ℝ) (i : Fin nOut) : C.eval x i = C.layerVals x C.depth (C.outputs i) := by rfl

/-- Total wire count (incoming edges across all layers) of `C`. -/
def LayeredCircuit.wireCount {nIn nOut : ℕ} (C : LayeredCircuit nIn nOut) : ℕ :=
  ∑ t : Fin C.depth, ∑ j : Fin C.width, (C.steps t j).wireCount

theorem LayeredCircuit.wireCount_def {nIn nOut : ℕ} (C : LayeredCircuit nIn nOut) :
    C.wireCount = ∑ t : Fin C.depth, ∑ j : Fin C.width, (C.steps t j).wireCount := by rfl

/-- Total count of active `add` and `mul` gates in `C`. -/
def LayeredCircuit.activeGateCount {nIn nOut : ℕ} (C : LayeredCircuit nIn nOut) : ℕ :=
  ∑ t : Fin C.depth, ∑ j : Fin C.width, (C.steps t j).gateCount

theorem LayeredCircuit.activeGateCount_def {nIn nOut : ℕ} (C : LayeredCircuit nIn nOut) :
    C.activeGateCount = ∑ t : Fin C.depth, ∑ j : Fin C.width, (C.steps t j).gateCount := by rfl

/-- Predicate stating that `C` is an `(n, s, Δ, w)`-arithmetic circuit. -/
def IsCircuitOfType (n s Δ w : ℕ) {nOut : ℕ} (C : LayeredCircuit n nOut) : Prop :=
  C.wireCount ≤ s ∧ C.depth ≤ Δ ∧ C.width ≤ w

theorem isCircuitOfType_def (n s Δ w : ℕ) {nOut : ℕ} (C : LayeredCircuit n nOut) :
    IsCircuitOfType n s Δ w C = (C.wireCount ≤ s ∧ C.depth ≤ Δ ∧ C.width ≤ w) := by rfl

@[simp, grind =] theorem isCircuitOfType_iff {n s Δ w nOut : ℕ} {C : LayeredCircuit n nOut} :
    IsCircuitOfType n s Δ w C ↔ C.wireCount ≤ s ∧ C.depth ≤ Δ ∧ C.width ≤ w := by rfl

/-! ### 4. Butterfly Matrices and the Kaleidoscope Hierarchy -/

private def blockEntry (m : ℕ) (d₁ d₂ d₃ d₄ : Fin m → ℝ) (i j : ℕ) (hi_bd : i < 2 * m) : ℝ :=
  if hi : i < m then
    if j < m then (if i = j then d₁ ⟨i, hi⟩ else 0)
    else (if i + m = j then d₂ ⟨i, hi⟩ else 0)
  else
    if hj : j < m then (if i = j + m then d₃ ⟨j, hj⟩ else 0)
    else (if i = j then d₄ ⟨i - m, by omega⟩ else 0)

/-- The `2m × 2m` butterfly factor matrix `[diag d₁, diag d₂; diag d₃, diag d₄]`. -/
def butterflyFactor {m : ℕ} (d₁ d₂ d₃ d₄ : Fin m → ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j ↦ blockEntry m d₁ d₂ d₃ d₄ i.1 j.1 i.isLt

/-- Predicate for a butterfly factor of even size `2m ≥ 2` formed from four `m × m` diagonals. -/
def IsButterflyFactor (m : ℕ) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : Prop :=
  1 ≤ m ∧ ∃ d₁ d₂ d₃ d₄ : Fin m → ℝ, B = butterflyFactor d₁ d₂ d₃ d₄

theorem isButterflyFactor_def (m : ℕ) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    IsButterflyFactor m B =
      (1 ≤ m ∧ ∃ d₁ d₂ d₃ d₄ : Fin m → ℝ, B = butterflyFactor d₁ d₂ d₃ d₄) := by rfl

@[simp, grind =] theorem isButterflyFactor_iff {m : ℕ} {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} :
    IsButterflyFactor m B ↔ 1 ≤ m ∧ ∃ d₁ d₂ d₃ d₄ : Fin m → ℝ, B = butterflyFactor d₁ d₂ d₃ d₄ :=
  by rfl

/-- Dyadic butterfly factor of size `2^{r+1}` formed from four `2^r × 2^r` diagonal blocks. -/
def dyadicButterflyFactor {r : ℕ} (d₁ d₂ d₃ d₄ : Fin (2 ^ r) → ℝ) :
    Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) ℝ :=
  Matrix.of fun i j ↦
    blockEntry (2 ^ r) d₁ d₂ d₃ d₄ i.1 j.1 (by have := i.isLt; have := Nat.pow_succ 2 r; omega)

@[simp, grind =] theorem dyadicButterflyFactor_apply {r : ℕ} (d₁ d₂ d₃ d₄ : Fin (2 ^ r) → ℝ)
    (i j : Fin (2 ^ (r + 1))) :
    dyadicButterflyFactor d₁ d₂ d₃ d₄ i j =
      if hi : i.1 < 2 ^ r then
        if j.1 < 2 ^ r then (if i.1 = j.1 then d₁ ⟨i.1, hi⟩ else 0)
        else (if i.1 + 2 ^ r = j.1 then d₂ ⟨i.1, hi⟩ else 0)
      else
        if hj : j.1 < 2 ^ r then (if i.1 = j.1 + 2 ^ r then d₃ ⟨j.1, hj⟩ else 0)
        else (if i.1 = j.1 then
          d₄ ⟨i.1 - 2 ^ r, by have := i.isLt; have := Nat.pow_succ 2 r; omega⟩
        else 0) := by rfl

/-- Block-diagonal `2^{r+1} × 2^{r+1}` matrix `diag(A₁, A₂)` of two `2^r × 2^r` blocks. -/
def dyadicBlockDiag {r : ℕ} (A₁ A₂ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) :
    Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 2 ^ r then
      if hj : j.1 < 2 ^ r then A₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if j.1 < 2 ^ r then 0
      else A₂ ⟨i.1 - 2 ^ r, by have := i.isLt; have := Nat.pow_succ 2 r; omega⟩
        ⟨j.1 - 2 ^ r, by have := j.isLt; have := Nat.pow_succ 2 r; omega⟩

@[simp, grind =] theorem dyadicBlockDiag_apply {r : ℕ}
    (A₁ A₂ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) (i j : Fin (2 ^ (r + 1))) :
    dyadicBlockDiag A₁ A₂ i j =
      if hi : i.1 < 2 ^ r then
        if hj : j.1 < 2 ^ r then A₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if j.1 < 2 ^ r then 0
        else A₂ ⟨i.1 - 2 ^ r, by have := i.isLt; have := Nat.pow_succ 2 r; omega⟩
          ⟨j.1 - 2 ^ r, by have := j.isLt; have := Nat.pow_succ 2 r; omega⟩ := by rfl

@[simp, grind =] theorem dyadicBlockDiag_one {r : ℕ} :
    dyadicBlockDiag (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) 1 = 1 := by
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  ext i j
  have hi := i.isLt; have hj := j.isLt
  simp only [dyadicBlockDiag_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Multiplication of dyadic block-diagonal matrices multiplies the top and bottom blocks. -/
theorem dyadicBlockDiag_mul {r : ℕ} (A₁ A₂ B₁ B₂ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) :
    dyadicBlockDiag A₁ A₂ * dyadicBlockDiag B₁ B₂ = dyadicBlockDiag (A₁ * B₁) (A₂ * B₂) := by
  have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
  have splitSum (f : Fin (2 ^ (r + 1)) → ℝ) :
      (∑ k : Fin (2 ^ (r + 1)), f k) =
        (∑ k : Fin (2 ^ r), f ⟨k.1, by have := k.isLt; omega⟩) +
          (∑ k : Fin (2 ^ r), f ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩) := by
    let e : Fin (2 ^ r + 2 ^ r) ≃ Fin (2 ^ (r + 1)) := (Fin.castOrderIso hpow.symm).toEquiv
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ext; simp [e]
  ext i j
  rw [Matrix.mul_apply, splitSum]
  by_cases hi : i.1 < 2 ^ r <;> by_cases hj : j.1 < 2 ^ r
  · rw [dyadicBlockDiag_apply, dite_eq_left hi, dite_eq_left hj, Matrix.mul_apply]
    have h2 : (∑ k : Fin (2 ^ r), dyadicBlockDiag A₁ A₂ i ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩ *
        dyadicBlockDiag B₁ B₂ ⟨k.1 + 2 ^ r, by have := k.isLt; omega⟩ j) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : ¬ k.1 + 2 ^ r < 2 ^ r := by omega
      simp [dyadicBlockDiag_apply, hi, hk]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [dyadicBlockDiag_apply, hi, hj, k.isLt]
  · simp [dyadicBlockDiag_apply, hi, hj]
  · simp [dyadicBlockDiag_apply, hi, hj]
  · rw [dyadicBlockDiag_apply, dite_eq_right hi, ite_eq_right hj, Matrix.mul_apply]
    have h1 : (∑ k : Fin (2 ^ r), dyadicBlockDiag A₁ A₂ i ⟨k.1, by have := k.isLt; omega⟩ *
        dyadicBlockDiag B₁ B₂ ⟨k.1, by have := k.isLt; omega⟩ j) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [dyadicBlockDiag_apply, hi, k.isLt]
    rw [h1, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ¬ k.1 + 2 ^ r < 2 ^ r := by omega
    simp only [dyadicBlockDiag_apply, dite_eq_right hi, dite_eq_right hk, ite_eq_right hk,
      ite_eq_right hj]
    congr 2 <;> ext <;> simp

/-- Butterfly factor matrix of size `2^r` and block size `2^{j+1}` (`j < r`): a block-diagonal
matrix of `2^{r - 1 - j}` butterfly factors of size `2^{j+1}`. -/
def IsButterflyFactorMat : (r j : ℕ) → Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ → Prop
  | 0, _, _ => False
  | r + 1, j, B =>
      if j = r then ∃ d₁ d₂ d₃ d₄ : Fin (2 ^ r) → ℝ, B = dyadicButterflyFactor d₁ d₂ d₃ d₄
      else ∃ B₁ B₂, IsButterflyFactorMat r j B₁ ∧ IsButterflyFactorMat r j B₂ ∧
        B = dyadicBlockDiag B₁ B₂

@[simp] theorem isButterflyFactorMat_zero (j : ℕ) (B : Matrix (Fin 1) (Fin 1) ℝ) :
    ¬ IsButterflyFactorMat 0 j B := by simp [IsButterflyFactorMat]

@[simp, grind =] theorem isButterflyFactorMat_succ_self (r : ℕ)
    (B : Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) ℝ) :
    IsButterflyFactorMat (r + 1) r B ↔
      ∃ d₁ d₂ d₃ d₄ : Fin (2 ^ r) → ℝ, B = dyadicButterflyFactor d₁ d₂ d₃ d₄ := by
  simp [IsButterflyFactorMat]

/-- Block-diagonal recurrence for `IsButterflyFactorMat (r + 1) j` when `j ≠ r`. -/
theorem isButterflyFactorMat_succ_of_ne {r j : ℕ} (hj : j ≠ r)
    (B : Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) ℝ) :
    IsButterflyFactorMat (r + 1) j B ↔ ∃ B₁ B₂,
      IsButterflyFactorMat r j B₁ ∧ IsButterflyFactorMat r j B₂ ∧ B = dyadicBlockDiag B₁ B₂ := by
  simp [IsButterflyFactorMat, hj]

/-- Recursive definition of a `2^r × 2^r` butterfly matrix. -/
def IsButterflyMat : (r : ℕ) → Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ → Prop
  | 0, _ => True
  | r + 1, B =>
      ∃ (F : Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) ℝ)
        (B₁ B₂ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ),
        IsButterflyFactorMat (r + 1) r F ∧ IsButterflyMat r B₁ ∧ IsButterflyMat r B₂ ∧
          B = F * dyadicBlockDiag B₁ B₂

@[simp] theorem isButterflyMat_zero (B : Matrix (Fin 1) (Fin 1) ℝ) : IsButterflyMat 0 B := by
  trivial

@[simp, grind =] theorem isButterflyMat_succ (r : ℕ)
    (B : Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) ℝ) :
    IsButterflyMat (r + 1) B ↔
      ∃ (F : Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) ℝ)
        (B₁ B₂ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ),
        IsButterflyFactorMat (r + 1) r F ∧ IsButterflyMat r B₁ ∧ IsButterflyMat r B₂ ∧
          B = F * dyadicBlockDiag B₁ B₂ := by rfl

private theorem every_fin2_eq_dyadicButterflyFactor (B : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ) :
    IsButterflyFactorMat 1 0 B := by
  rw [isButterflyFactorMat_succ_self]
  refine ⟨fun _ ↦ B 0 0, fun _ ↦ B 0 1, fun _ ↦ B 1 0, fun _ ↦ B 1 1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [dyadicButterflyFactor, blockEntry]

private theorem zipWith_ofFn_prod_dyadicBlockDiag {r n : ℕ}
    (G₁ G₂ : Fin n → Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) :
    dyadicBlockDiag (List.ofFn G₁).prod (List.ofFn G₂).prod =
      (List.ofFn fun k ↦ dyadicBlockDiag (G₁ k) (G₂ k)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
        List.prod_cons, ← dyadicBlockDiag_mul, ih]

/-- Equivalence between the recursive definition and the `r`-factor product definition of
`2^r × 2^r` butterfly matrices for all `r ≥ 1`. -/
theorem isButterflyMat_iff_prod_factors {r : ℕ} (hr : 1 ≤ r)
    (B : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) :
    IsButterflyMat r B ↔
      ∃ G : Fin r → Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ,
        (∀ k : Fin r, IsButterflyFactorMat r (r - 1 - k.1) (G k)) ∧ B = (List.ofFn G).prod := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m with
  | zero =>
      refine ⟨fun _ ↦ ⟨fun _ ↦ B, fun k ↦ ?_, by simp⟩, fun _ ↦
        ⟨B, 1, 1, every_fin2_eq_dyadicButterflyFactor B, trivial, trivial, by simp⟩⟩
      have hk : k.1 = 0 := by omega
      simpa [hk] using every_fin2_eq_dyadicButterflyFactor B
  | succ m ih =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      constructor
      · rintro ⟨F, B₁, B₂, hF, hB₁, hB₂, rfl⟩
        obtain ⟨G₁, hG₁, rfl⟩ := (ih hm1 B₁).mp hB₁
        obtain ⟨G₂, hG₂, rfl⟩ := (ih hm1 B₂).mp hB₂
        refine ⟨Fin.cons F (fun k ↦ dyadicBlockDiag (G₁ k) (G₂ k)), fun k ↦ ?_, ?_⟩
        · refine Fin.cases (by simpa using hF) (fun k' ↦ ?_) k
          have hne : m + 1 + 1 - 1 - k'.succ.1 ≠ m + 1 := by simp only [Fin.val_succ]; omega
          have heq : m + 1 + 1 - 1 - k'.succ.1 = m + 1 - 1 - k'.1 := by
            simp only [Fin.val_succ]; omega
          rw [isButterflyFactorMat_succ_of_ne hne, heq]
          exact ⟨G₁ k', G₂ k', hG₁ k', hG₂ k', rfl⟩
        · rw [zipWith_ofFn_prod_dyadicBlockDiag]
          simp [List.ofFn_succ]
      · rintro ⟨G, hG, rfl⟩
        have h0 : IsButterflyFactorMat (m + 1 + 1) (m + 1) (G 0) := by simpa using hG 0
        have htail : ∀ k : Fin (m + 1), ∃ A₁ A₂,
            IsButterflyFactorMat (m + 1) (m + 1 - 1 - k.1) A₁ ∧
              IsButterflyFactorMat (m + 1) (m + 1 - 1 - k.1) A₂ ∧
                G k.succ = dyadicBlockDiag A₁ A₂ := by
          intro k
          have hk := hG k.succ
          have hne : m + 1 + 1 - 1 - k.succ.1 ≠ m + 1 := by simp only [Fin.val_succ]; omega
          have heq : m + 1 + 1 - 1 - k.succ.1 = m + 1 - 1 - k.1 := by
            simp only [Fin.val_succ]; omega
          rwa [isButterflyFactorMat_succ_of_ne hne, heq] at hk
        choose G₁ G₂ hG₁ hG₂ hGeq using htail
        refine ⟨G 0, (List.ofFn G₁).prod, (List.ofFn G₂).prod, h0,
          (ih hm1 _).mpr ⟨G₁, hG₁, rfl⟩, (ih hm1 _).mpr ⟨G₂, hG₂, rfl⟩, ?_⟩
        rw [List.ofFn_succ, List.prod_cons, zipWith_ofFn_prod_dyadicBlockDiag]
        congr 3; funext k; exact hGeq k

/-- Membership in `BB^*`: matrices of the form `B₁ B₂ᵀ` with `B₁, B₂` butterfly of size `2^r`. -/
def InKaleidoscopeBBStar {r : ℕ} (M : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) : Prop :=
  ∃ B₁ B₂ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ,
    IsButterflyMat r B₁ ∧ IsButterflyMat r B₂ ∧ M = B₁ * B₂ᵀ

@[simp, grind =] theorem inKaleidoscopeBBStar_iff {r : ℕ}
    {M : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ} :
    InKaleidoscopeBBStar M ↔ ∃ B₁ B₂, IsButterflyMat r B₁ ∧ IsButterflyMat r B₂ ∧ M = B₁ * B₂ᵀ :=
  by rfl

/-- Membership in `(BB^*)^w`: product of `w` matrices in `BB^*` of size `2^r × 2^r`. -/
def InKaleidoscopePow {r : ℕ} : ℕ → Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ → Prop
  | 0, M => M = 1
  | w + 1, M =>
      ∃ A B : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ,
        InKaleidoscopePow w A ∧ InKaleidoscopeBBStar B ∧ M = B * A

@[simp, grind =] theorem inKaleidoscopePow_zero {r : ℕ}
    (M : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) : InKaleidoscopePow 0 M ↔ M = 1 := by rfl

@[simp, grind =] theorem inKaleidoscopePow_succ {r : ℕ} (w : ℕ)
    (M : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) :
    InKaleidoscopePow (w + 1) M ↔
      ∃ A B, InKaleidoscopePow w A ∧ InKaleidoscopeBBStar B ∧ M = B * A := by rfl

/-- Membership in `(BB^*)^w_e`: `n × n` upper-left block of a `2^r × 2^r` matrix in `(BB^*)^w`
with `n ≤ 2^r ≤ max 1 (e * n)`. -/
def InKaleidoscope (w e : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (r : ℕ) (hn : n ≤ 2 ^ r), 2 ^ r ≤ max 1 (e * n) ∧
    ∃ E : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ, InKaleidoscopePow w E ∧
      ∀ i j : Fin n, M i j = E ⟨i.1, Nat.lt_of_lt_of_le i.isLt hn⟩
        ⟨j.1, Nat.lt_of_lt_of_le j.isLt hn⟩

theorem inKaleidoscope_def (w e : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    InKaleidoscope w e M = (∃ (r : ℕ) (hn : n ≤ 2 ^ r), 2 ^ r ≤ max 1 (e * n) ∧
      ∃ E : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ, InKaleidoscopePow w E ∧
        ∀ i j : Fin n, M i j = E ⟨i.1, Nat.lt_of_lt_of_le i.isLt hn⟩
          ⟨j.1, Nat.lt_of_lt_of_le j.isLt hn⟩) := by rfl

/-! ### 5. BaseConv Architecture, Shift, and Remember Primitives -/

/-- Canonical single-layer `BaseConv` operator `(u W + B₁) ⊙ (H * u + B₂)` on `N × D` matrices. -/
@[ext]
structure BaseConvLayer (N D : ℕ) where
  /-- Linear projection matrix `W ∈ ℝ^{D × D}` on the gating branch. -/
  W : Matrix (Fin D) (Fin D) ℝ
  /-- Additive bias `B₁ ∈ ℝ^{N × D}` on the gating branch. -/
  B₁ : Matrix (Fin N) (Fin D) ℝ
  /-- Columnwise causal convolution filter matrix `H ∈ ℝ^{N × D}`. -/
  H : Matrix (Fin N) (Fin D) ℝ
  /-- Additive bias `B₂ ∈ ℝ^{N × D}` on the convolution branch. -/
  B₂ : Matrix (Fin N) (Fin D) ℝ

/-- Evaluates a `BaseConvLayer` on an input sequence `u ∈ ℝ^{N × D}`. -/
def BaseConvLayer.eval {N D : ℕ} (L : BaseConvLayer N D) (u : Matrix (Fin N) (Fin D) ℝ) :
    Matrix (Fin N) (Fin D) ℝ := Matrix.hadamard (u * L.W + L.B₁) (acyclicConv L.H u + L.B₂)

theorem BaseConvLayer.eval_def {N D : ℕ} (L : BaseConvLayer N D) (u : Matrix (Fin N) (Fin D) ℝ) :
    L.eval u = Matrix.hadamard (u * L.W + L.B₁) (acyclicConv L.H u + L.B₂) := by rfl

@[simp, grind =] theorem BaseConvLayer.eval_apply {N D : ℕ} (L : BaseConvLayer N D)
    (u : Matrix (Fin N) (Fin D) ℝ) (i : Fin N) (j : Fin D) :
    L.eval u i j = ((u * L.W) i j + L.B₁ i j) * (acyclicConv L.H u i j + L.B₂ i j) := by rfl

/-- Full `BaseConv` layer with input, gate, and output linear projections and biases. -/
@[ext]
structure FullBaseConvLayer (N dIn dMid dOut : ℕ) where
  /-- Gate projection `W_{gate} ∈ ℝ^{dIn × dMid}`. -/
  wGate : Matrix (Fin dIn) (Fin dMid) ℝ
  /-- Gate bias `b_{gate} ∈ ℝ^{N × dMid}`. -/
  bGate : Matrix (Fin N) (Fin dMid) ℝ
  /-- Pre-convolution input projection `W_{in} ∈ ℝ^{dIn × dMid}`. -/
  wIn : Matrix (Fin dIn) (Fin dMid) ℝ
  /-- Pre-convolution bias `b_{in} ∈ ℝ^{N × dMid}`. -/
  bIn : Matrix (Fin N) (Fin dMid) ℝ
  /-- Convolution filter matrix `h ∈ ℝ^{N × dMid}`. -/
  h : Matrix (Fin N) (Fin dMid) ℝ
  /-- Post-convolution bias `b_{conv} ∈ ℝ^{N × dMid}`. -/
  bConv : Matrix (Fin N) (Fin dMid) ℝ
  /-- Output projection `W_{out} ∈ ℝ^{dMid × dOut}`. -/
  wOut : Matrix (Fin dMid) (Fin dOut) ℝ
  /-- Output bias `b_{out} ∈ ℝ^{N × dOut}`. -/
  bOut : Matrix (Fin N) (Fin dOut) ℝ

/-- Causal evaluation of `FullBaseConvLayer` using acyclic columnwise convolution. -/
def FullBaseConvLayer.evalCausal {N dIn dMid dOut : ℕ}
    (L : FullBaseConvLayer N dIn dMid dOut) (u : Matrix (Fin N) (Fin dIn) ℝ) :
    Matrix (Fin N) (Fin dOut) ℝ :=
  Matrix.hadamard (u * L.wGate + L.bGate) (acyclicConv L.h (u * L.wIn + L.bIn) + L.bConv) *
    L.wOut + L.bOut

theorem FullBaseConvLayer.evalCausal_def {N dIn dMid dOut : ℕ}
    (L : FullBaseConvLayer N dIn dMid dOut) (u : Matrix (Fin N) (Fin dIn) ℝ) :
    L.evalCausal u =
      Matrix.hadamard (u * L.wGate + L.bGate) (acyclicConv L.h (u * L.wIn + L.bIn) + L.bConv) *
        L.wOut + L.bOut := by rfl

@[simp, grind =] theorem FullBaseConvLayer.evalCausal_apply {N dIn dMid dOut : ℕ}
    (L : FullBaseConvLayer N dIn dMid dOut) (u : Matrix (Fin N) (Fin dIn) ℝ)
    (i : Fin N) (j : Fin dOut) :
    L.evalCausal u i j =
      (Matrix.hadamard (u * L.wGate + L.bGate) (acyclicConv L.h (u * L.wIn + L.bIn) + L.bConv) *
        L.wOut) i j + L.bOut i j := by rfl

/-- Non-causal evaluation of `FullBaseConvLayer` using cyclic columnwise convolution. -/
def FullBaseConvLayer.evalCyclic {N dIn dMid dOut : ℕ}
    (L : FullBaseConvLayer N dIn dMid dOut) (u : Matrix (Fin N) (Fin dIn) ℝ) :
    Matrix (Fin N) (Fin dOut) ℝ :=
  Matrix.hadamard (u * L.wGate + L.bGate) (cyclicConv L.h (u * L.wIn + L.bIn) + L.bConv) *
    L.wOut + L.bOut

theorem FullBaseConvLayer.evalCyclic_def {N dIn dMid dOut : ℕ}
    (L : FullBaseConvLayer N dIn dMid dOut) (u : Matrix (Fin N) (Fin dIn) ℝ) :
    L.evalCyclic u =
      Matrix.hadamard (u * L.wGate + L.bGate) (cyclicConv L.h (u * L.wIn + L.bIn) + L.bConv) *
        L.wOut + L.bOut := by rfl

@[simp, grind =] theorem FullBaseConvLayer.evalCyclic_apply {N dIn dMid dOut : ℕ}
    (L : FullBaseConvLayer N dIn dMid dOut) (u : Matrix (Fin N) (Fin dIn) ℝ)
    (i : Fin N) (j : Fin dOut) :
    L.evalCyclic u i j =
      (Matrix.hadamard (u * L.wGate + L.bGate) (cyclicConv L.h (u * L.wIn + L.bIn) + L.bConv) *
        L.wOut) i j + L.bOut i j := by rfl

/-- Non-causal evaluation of `FullBaseConvLayer` with pre-output residual connection `+ u`. -/
def FullBaseConvLayer.evalResidualCyclic {N D dOut : ℕ}
    (L : FullBaseConvLayer N D D dOut) (u : Matrix (Fin N) (Fin D) ℝ) :
    Matrix (Fin N) (Fin dOut) ℝ :=
  (Matrix.hadamard (u * L.wGate + L.bGate) (cyclicConv L.h (u * L.wIn + L.bIn) + L.bConv) + u) *
    L.wOut + L.bOut

theorem FullBaseConvLayer.evalResidualCyclic_def {N D dOut : ℕ}
    (L : FullBaseConvLayer N D D dOut) (u : Matrix (Fin N) (Fin D) ℝ) :
    L.evalResidualCyclic u = (Matrix.hadamard (u * L.wGate + L.bGate)
      (cyclicConv L.h (u * L.wIn + L.bIn) + L.bConv) + u) * L.wOut + L.bOut := by rfl

@[simp, grind =] theorem FullBaseConvLayer.evalResidualCyclic_apply {N D dOut : ℕ}
    (L : FullBaseConvLayer N D D dOut) (u : Matrix (Fin N) (Fin D) ℝ) (i : Fin N) (j : Fin dOut) :
    L.evalResidualCyclic u i j = ((Matrix.hadamard (u * L.wGate + L.bGate)
      (cyclicConv L.h (u * L.wIn + L.bIn) + L.bConv) + u) * L.wOut) i j + L.bOut i j := by rfl

/-- Zero-pads (or truncates) an `N × D` matrix into the top-left corner of an `N' × D'` matrix. -/
def zeroPadMat {N D N' D' : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N') (Fin D') ℝ :=
  Matrix.of fun i j ↦ if hi : i.1 < N then if hj : j.1 < D then u ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0

theorem zeroPadMat_def {N D N' D' : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    zeroPadMat (N' := N') (D' := D') u = Matrix.of fun i j ↦
      if hi : i.1 < N then if hj : j.1 < D then u ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0 := by rfl

@[simp, grind =] theorem zeroPadMat_apply {N D N' D' : ℕ} (u : Matrix (Fin N) (Fin D) ℝ)
    (i : Fin N') (j : Fin D') : zeroPadMat u i j =
      if hi : i.1 < N then if hj : j.1 < D then u ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0 := by rfl

/-- Extracts an `N × D` submatrix starting at `(rOff, cOff)` from an `N' × D'` matrix. -/
def sliceMat {N' D' : ℕ} (rOff cOff N D : ℕ) (hr : rOff + N ≤ N') (hc : cOff + D ≤ D')
    (v : Matrix (Fin N') (Fin D') ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun i j ↦ v ⟨rOff + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt rOff) hr⟩
    ⟨cOff + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt cOff) hc⟩

theorem sliceMat_def {N' D' : ℕ} (rOff cOff N D : ℕ) (hr : rOff + N ≤ N') (hc : cOff + D ≤ D')
    (v : Matrix (Fin N') (Fin D') ℝ) :
    sliceMat rOff cOff N D hr hc v = Matrix.of fun i j ↦
      v ⟨rOff + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt rOff) hr⟩
        ⟨cOff + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt cOff) hc⟩ := by rfl

@[simp, grind =] theorem sliceMat_apply {N' D' : ℕ} (rOff cOff N D : ℕ) (hr : rOff + N ≤ N')
    (hc : cOff + D ≤ D') (v : Matrix (Fin N') (Fin D') ℝ) (i : Fin N) (j : Fin D) :
    sliceMat rOff cOff N D hr hc v i j =
      v ⟨rOff + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt rOff) hr⟩
        ⟨cOff + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt cOff) hc⟩ := by rfl

/-- Sequentially evaluates `ℓ` `BaseConvLayer`s from index `0` to `ℓ - 1`. -/
def evalLayerSeq {N D ℓ : ℕ} (ls : Fin ℓ → BaseConvLayer N D)
    (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Fin.foldl ℓ (fun acc i ↦ (ls i).eval acc) u

@[simp, grind =] theorem evalLayerSeq_zero {N D : ℕ} (ls : Fin 0 → BaseConvLayer N D)
    (u : Matrix (Fin N) (Fin D) ℝ) : evalLayerSeq ls u = u := by rfl

@[simp, grind =] theorem evalLayerSeq_succ {N D ℓ : ℕ} (ls : Fin (ℓ + 1) → BaseConvLayer N D)
    (u : Matrix (Fin N) (Fin D) ℝ) :
    evalLayerSeq ls u = evalLayerSeq (fun i ↦ ls i.succ) ((ls 0).eval u) :=
  Fin.foldl_succ _ _

/-- Peels off the final layer of `evalLayerSeq` on `ℓ + 1` layers. -/
theorem evalLayerSeq_succ_last {N D ℓ : ℕ} (ls : Fin (ℓ + 1) → BaseConvLayer N D)
    (u : Matrix (Fin N) (Fin D) ℝ) :
    evalLayerSeq ls u = (ls (Fin.last ℓ)).eval (evalLayerSeq (fun i ↦ ls i.castSucc) u) :=
  Fin.foldl_succ_last _ _

/-- Sequential evaluation of concatenated layer stacks composes their evaluations. -/
theorem evalLayerSeq_append {N D ℓ₁ ℓ₂ : ℕ}
    (ls₁ : Fin ℓ₁ → BaseConvLayer N D) (ls₂ : Fin ℓ₂ → BaseConvLayer N D)
    (u : Matrix (Fin N) (Fin D) ℝ) :
    evalLayerSeq (Fin.append ls₁ ls₂) u = evalLayerSeq ls₂ (evalLayerSeq ls₁ u) := by
  induction ℓ₂ with
  | zero =>
      rw [evalLayerSeq_zero]
      congr 1; funext i
      simpa using Fin.append_left ls₁ ls₂ i
  | succ ℓ₂ ih =>
      rw [evalLayerSeq_succ_last, evalLayerSeq_succ_last, ← ih]
      dsimp only [Nat.add_eq]
      have hlast : Fin.append ls₁ ls₂ (Fin.last (ℓ₁ + ℓ₂)) = ls₂ (Fin.last ℓ₂) := by
        have : Fin.last (ℓ₁ + ℓ₂) = Fin.natAdd ℓ₁ (Fin.last ℓ₂) := by ext; simp
        rw [this, Fin.append_right]
      have hinit : (fun i : Fin (ℓ₁ + ℓ₂) ↦ Fin.append ls₁ ls₂ i.castSucc) =
          Fin.append ls₁ (fun i ↦ ls₂ i.castSucc) := by
        funext i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · have : (Fin.castAdd ℓ₂ j).castSucc = Fin.castAdd (ℓ₂ + 1) j := by ext; rfl
          rw [this, Fin.append_left, Fin.append_left]
        · have : (Fin.natAdd ℓ₁ j).castSucc = Fin.natAdd ℓ₁ j.castSucc := by ext; rfl
          rw [this, Fin.append_right, Fin.append_right]
      rw [hlast, hinit]

/-- Multi-layer `(N, ℓ, D, N', D')-BaseConv` network operating on inner dimension `N' × D'`. -/
structure BaseConvNetwork (N ℓ D N' D' : ℕ) where
  /-- Sequence length embedding bound `N ≤ N'`. -/
  hN : N ≤ N'
  /-- Hidden dimension embedding bound `D ≤ D'`. -/
  hD : D ≤ D'
  /-- Output row slice offset. -/
  rowOff : ℕ
  /-- Output column slice offset. -/
  colOff : ℕ
  /-- Row slice fits inside `N'`. -/
  hRow : rowOff + N ≤ N'
  /-- Column slice fits inside `D'`. -/
  hCol : colOff + D ≤ D'
  /-- Sequence of `ℓ` inner `BaseConvLayer N' D'` layers. -/
  layers : Fin ℓ → BaseConvLayer N' D'

/-- Evaluates an `(N, ℓ, D, N', D')-BaseConv` network via zero-padding, `ℓ` layers, and slicing. -/
def BaseConvNetwork.eval {N ℓ D N' D' : ℕ} (M : BaseConvNetwork N ℓ D N' D')
    (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  sliceMat M.rowOff M.colOff N D M.hRow M.hCol (evalLayerSeq M.layers (zeroPadMat u))

theorem BaseConvNetwork.eval_def {N ℓ D N' D' : ℕ} (M : BaseConvNetwork N ℓ D N' D')
    (u : Matrix (Fin N) (Fin D) ℝ) :
    M.eval u = sliceMat M.rowOff M.colOff N D M.hRow M.hCol
      (evalLayerSeq M.layers (zeroPadMat u)) := by rfl

@[simp, grind =] theorem BaseConvNetwork.eval_apply {N ℓ D N' D' : ℕ}
    (M : BaseConvNetwork N ℓ D N' D') (u : Matrix (Fin N) (Fin D) ℝ) (i : Fin N) (j : Fin D) :
    M.eval u i j = sliceMat M.rowOff M.colOff N D M.hRow M.hCol
      (evalLayerSeq M.layers (zeroPadMat u)) i j := by rfl

/-- Shifts an `N × D` sequence down by `s` rows, filling the top `s` rows with zeros. -/
def shiftDown {N D : ℕ} (s : ℕ) (y : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun i j ↦ if s ≤ i.1 then y ⟨i.1 - s, by omega⟩ j else 0

theorem shiftDown_def {N D : ℕ} (s : ℕ) (y : Matrix (Fin N) (Fin D) ℝ) :
    shiftDown s y = Matrix.of fun i j ↦ if s ≤ i.1 then y ⟨i.1 - s, by omega⟩ j else 0 := by rfl

@[simp, grind =] theorem shiftDown_apply {N D : ℕ} (s : ℕ) (y : Matrix (Fin N) (Fin D) ℝ)
    (i : Fin N) (j : Fin D) : shiftDown s y i j = if s ≤ i.1 then y ⟨i.1 - s, by omega⟩ j else 0 :=
  by rfl

/-- Shifts an `N × D` sequence up by `s` rows, filling the bottom `s` rows with zeros. -/
def shiftUp {N D : ℕ} (s : ℕ) (y : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun i j ↦ if hi : i.1 + s < N then y ⟨i.1 + s, hi⟩ j else 0

theorem shiftUp_def {N D : ℕ} (s : ℕ) (y : Matrix (Fin N) (Fin D) ℝ) :
    shiftUp s y = Matrix.of fun i j ↦ if hi : i.1 + s < N then y ⟨i.1 + s, hi⟩ j else 0 := by rfl

@[simp, grind =] theorem shiftUp_apply {N D : ℕ} (s : ℕ) (y : Matrix (Fin N) (Fin D) ℝ)
    (i : Fin N) (j : Fin D) :
    shiftUp s y i j = if hi : i.1 + s < N then y ⟨i.1 + s, hi⟩ j else 0 := by rfl

/-- Packs `[v₁; x; 0^{s × d'}; v₂; 0]` into an `N' × d'` input matrix for `remember`. -/
def packRememberInput {r n m₂ d' : ℕ} (s N' : ℕ) (v₁ : Matrix (Fin r) (Fin d') ℝ)
    (x : Matrix (Fin n) (Fin d') ℝ) (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    Matrix (Fin N') (Fin d') ℝ :=
  Matrix.of fun i j ↦
    if h1 : i.1 < r then v₁ ⟨i.1, h1⟩ j
    else if h2 : i.1 < r + n then x ⟨i.1 - r, by omega⟩ j
    else if h3 : i.1 < r + n + s then 0
    else if h4 : i.1 < r + n + s + m₂ then v₂ ⟨i.1 - (r + n + s), by omega⟩ j
    else 0

theorem packRememberInput_def {r n m₂ d' : ℕ} (s N' : ℕ) (v₁ : Matrix (Fin r) (Fin d') ℝ)
    (x : Matrix (Fin n) (Fin d') ℝ) (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    packRememberInput s N' v₁ x v₂ = Matrix.of fun i j ↦
      if h1 : i.1 < r then v₁ ⟨i.1, h1⟩ j
      else if h2 : i.1 < r + n then x ⟨i.1 - r, by omega⟩ j
      else if h3 : i.1 < r + n + s then 0
      else if h4 : i.1 < r + n + s + m₂ then v₂ ⟨i.1 - (r + n + s), by omega⟩ j
      else 0 := by rfl

@[simp, grind =] theorem packRememberInput_apply {r n m₂ d' : ℕ} (s N' : ℕ)
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) (i : Fin N') (j : Fin d') :
    packRememberInput s N' v₁ x v₂ i j =
      if h1 : i.1 < r then v₁ ⟨i.1, h1⟩ j
      else if h2 : i.1 < r + n then x ⟨i.1 - r, by omega⟩ j
      else if h3 : i.1 < r + n + s then 0
      else if h4 : i.1 < r + n + s + m₂ then v₂ ⟨i.1 - (r + n + s), by omega⟩ j
      else 0 := by rfl

/-- Packs `[v₁; fx; v₂; 0]` into an `N' × d'` output matrix for `remember`. -/
def packRememberOutput {r ns m₂ d' : ℕ} (N' : ℕ) (v₁ : Matrix (Fin r) (Fin d') ℝ)
    (fx : Matrix (Fin ns) (Fin d') ℝ) (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    Matrix (Fin N') (Fin d') ℝ :=
  Matrix.of fun i j ↦
    if h1 : i.1 < r then v₁ ⟨i.1, h1⟩ j
    else if h2 : i.1 < r + ns then fx ⟨i.1 - r, by omega⟩ j
    else if h3 : i.1 < r + ns + m₂ then v₂ ⟨i.1 - (r + ns), by omega⟩ j
    else 0

theorem packRememberOutput_def {r ns m₂ d' : ℕ} (N' : ℕ) (v₁ : Matrix (Fin r) (Fin d') ℝ)
    (fx : Matrix (Fin ns) (Fin d') ℝ) (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    packRememberOutput N' v₁ fx v₂ = Matrix.of fun i j ↦
      if h1 : i.1 < r then v₁ ⟨i.1, h1⟩ j
      else if h2 : i.1 < r + ns then fx ⟨i.1 - r, by omega⟩ j
      else if h3 : i.1 < r + ns + m₂ then v₂ ⟨i.1 - (r + ns), by omega⟩ j
      else 0 := by rfl

@[simp, grind =] theorem packRememberOutput_apply {r ns m₂ d' : ℕ} (N' : ℕ)
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (fx : Matrix (Fin ns) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) (i : Fin N') (j : Fin d') :
    packRememberOutput N' v₁ fx v₂ i j =
      if h1 : i.1 < r then v₁ ⟨i.1, h1⟩ j
      else if h2 : i.1 < r + ns then fx ⟨i.1 - r, by omega⟩ j
      else if h3 : i.1 < r + ns + m₂ then v₂ ⟨i.1 - (r + ns), by omega⟩ j
      else 0 := by rfl

/-- The `remember` primitive mapping `(v₁, x, v₂)` to `[v₁; f(x); v₂; 0]` inside `N' × d'`. -/
def rememberMap {r n s m₂ d' : ℕ} (N' : ℕ)
    (f : Matrix (Fin n) (Fin d') ℝ → Matrix (Fin (n + s)) (Fin d') ℝ)
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) : Matrix (Fin N') (Fin d') ℝ :=
  packRememberOutput N' v₁ (f x) v₂

theorem rememberMap_def {r n s m₂ d' : ℕ} (N' : ℕ)
    (f : Matrix (Fin n) (Fin d') ℝ → Matrix (Fin (n + s)) (Fin d') ℝ)
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    rememberMap N' f v₁ x v₂ = packRememberOutput N' v₁ (f x) v₂ := by rfl

@[simp, grind =] theorem rememberMap_apply {r n s m₂ d' : ℕ} (N' : ℕ)
    (f : Matrix (Fin n) (Fin d') ℝ → Matrix (Fin (n + s)) (Fin d') ℝ)
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) (i : Fin N') (j : Fin d') :
    rememberMap N' f v₁ x v₂ i j = packRememberOutput N' v₁ (f x) v₂ i j := by rfl

/-! ### 6. Linear Algebra Primitives, Causal Softmax Attention, and Least Squares -/

/-- Sequence `Read(i, j, a, a + dOut)` primitive copying row `i` into row `j` on `[a, a + dOut)`. -/
def readPrim {N D : ℕ} (i j : Fin N) (a dOut : ℕ) (ha : a + dOut ≤ D)
    (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin dOut) ℝ :=
  Matrix.of fun k c ↦
    (if k = j then u i else u k) ⟨a + c.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt a) ha⟩

theorem readPrim_def {N D : ℕ} (i j : Fin N) (a dOut : ℕ) (ha : a + dOut ≤ D)
    (u : Matrix (Fin N) (Fin D) ℝ) :
    readPrim i j a dOut ha u = Matrix.of fun k c ↦
      (if k = j then u i else u k)
        ⟨a + c.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt a) ha⟩ := by rfl

@[simp, grind =] theorem readPrim_apply {N D : ℕ} (i j : Fin N) (a dOut : ℕ) (ha : a + dOut ≤ D)
    (u : Matrix (Fin N) (Fin D) ℝ) (k : Fin N) (c : Fin dOut) :
    readPrim i j a dOut ha u k c =
      (if k = j then u i else u k)
        ⟨a + c.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt a) ha⟩ := by rfl

/-- Feature-dimension `Linear(H)` primitive computing `u * H`. -/
def linearPrim {N dIn dOut : ℕ} (H : Matrix (Fin dIn) (Fin dOut) ℝ)
    (u : Matrix (Fin N) (Fin dIn) ℝ) : Matrix (Fin N) (Fin dOut) ℝ := u * H

theorem linearPrim_def {N dIn dOut : ℕ} (H : Matrix (Fin dIn) (Fin dOut) ℝ)
    (u : Matrix (Fin N) (Fin dIn) ℝ) : linearPrim H u = u * H := by rfl

@[simp, grind =] theorem linearPrim_apply {N dIn dOut : ℕ} (H : Matrix (Fin dIn) (Fin dOut) ℝ)
    (u : Matrix (Fin N) (Fin dIn) ℝ) (i : Fin N) (j : Fin dOut) :
    linearPrim H u i j = (u * H) i j := by rfl

/-- Entrywise `Multiply(a, b, dOut)` primitive computing `u[:, a:a+dOut] ⊙ u[:, b:b+dOut]`. -/
def multiplyPrim {N D : ℕ} (a b dOut : ℕ) (ha : a + dOut ≤ D) (hb : b + dOut ≤ D)
    (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin dOut) ℝ :=
  Matrix.of fun i c ↦ u i ⟨a + c.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt a) ha⟩ *
    u i ⟨b + c.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt b) hb⟩

theorem multiplyPrim_def {N D : ℕ} (a b dOut : ℕ) (ha : a + dOut ≤ D) (hb : b + dOut ≤ D)
    (u : Matrix (Fin N) (Fin D) ℝ) :
    multiplyPrim a b dOut ha hb u = Matrix.of fun i c ↦
      u i ⟨a + c.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt a) ha⟩ *
        u i ⟨b + c.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt b) hb⟩ := by rfl

@[simp, grind =] theorem multiplyPrim_apply {N D : ℕ} (a b dOut : ℕ) (ha : a + dOut ≤ D)
    (hb : b + dOut ≤ D) (u : Matrix (Fin N) (Fin D) ℝ) (i : Fin N) (c : Fin dOut) :
    multiplyPrim a b dOut ha hb u i c =
      u i ⟨a + c.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt a) ha⟩ *
        u i ⟨b + c.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt b) hb⟩ := by rfl

/-- Entrywise squaring primitive `Square(u) = u ⊙ u`. -/
def squarePrim {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.hadamard u u

theorem squarePrim_def {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    squarePrim u = Matrix.hadamard u u := by rfl

@[simp, grind =] theorem squarePrim_apply {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ)
    (i : Fin N) (j : Fin D) : squarePrim u i j = u i j * u i j := by rfl

/-- `Square` equals `Multiply(0, 0, D)` on any `N × D` matrix. -/
theorem squarePrim_eq_multiplyPrim {N D : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    squarePrim u = multiplyPrim 0 0 D (Nat.zero_add D).le (Nat.zero_add D).le u := by ext i j; simp

/-- Single-layer single-headed causal softmax attention with value bias `B`. -/
@[ext]
structure CausalSoftmaxAttention (N D : ℕ) where
  /-- Query projection matrix `W_Q ∈ ℝ^{D × D}`. -/
  wQ : Matrix (Fin D) (Fin D) ℝ
  /-- Key projection matrix `W_K ∈ ℝ^{D × D}`. -/
  wK : Matrix (Fin D) (Fin D) ℝ
  /-- Value projection matrix `W_V ∈ ℝ^{D × D}`. -/
  wV : Matrix (Fin D) (Fin D) ℝ
  /-- Additive value bias `B ∈ ℝ^{N × D}`. -/
  B : Matrix (Fin N) (Fin D) ℝ

/-- Evaluates causal softmax attention `softmax((u W_Q)(u W_K)ᵀ + M_causal)(u W_V + B)`. -/
noncomputable def CausalSoftmaxAttention.eval {N D : ℕ} (attn : CausalSoftmaxAttention N D)
    (u : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun i j ↦ ∑ k ∈ NeuralNetwork.causalMask N i,
    (NeuralNetwork.causalMask N i).softmax (fun r ↦ ((u * attn.wQ) * (u * attn.wK)ᵀ) i r) k *
      (u * attn.wV + attn.B) k j

theorem CausalSoftmaxAttention.eval_def {N D : ℕ} (attn : CausalSoftmaxAttention N D)
    (u : Matrix (Fin N) (Fin D) ℝ) : attn.eval u = Matrix.of fun i j ↦
      ∑ k ∈ NeuralNetwork.causalMask N i,
        (NeuralNetwork.causalMask N i).softmax (fun r ↦ ((u * attn.wQ) * (u * attn.wK)ᵀ) i r) k *
          (u * attn.wV + attn.B) k j := by rfl

@[simp, grind =] theorem CausalSoftmaxAttention.eval_apply {N D : ℕ}
    (attn : CausalSoftmaxAttention N D) (u : Matrix (Fin N) (Fin D) ℝ) (i : Fin N) (j : Fin D) :
    attn.eval u i j = ∑ k ∈ NeuralNetwork.causalMask N i,
      (NeuralNetwork.causalMask N i).softmax (fun r ↦ ((u * attn.wQ) * (u * attn.wK)ᵀ) i r) k *
        (u * attn.wV + attn.B) k j := by rfl

/-- Least-squares objective `L(x) = (1/2) ∑_{i=0}^{N-1} ((A x)_i - b_i)^2`. -/
noncomputable def lsLoss {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x : Fin D → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ i : Fin N, ((A *ᵥ x) i - b i) ^ 2

theorem lsLoss_def {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ) (x : Fin D → ℝ) :
    lsLoss A b x = (1 / 2 : ℝ) * ∑ i : Fin N, ((A *ᵥ x) i - b i) ^ 2 := by rfl

/-- The least-squares loss is nonnegative everywhere. -/
theorem lsLoss_nonneg {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ) (x : Fin D → ℝ) :
    0 ≤ lsLoss A b x := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Least-squares gradient `∇_x L(x) = Aᵀ (A x - b)`. -/
def lsGrad {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ) (x : Fin D → ℝ) :
    Fin D → ℝ := Aᵀ *ᵥ (A *ᵥ x - b)

theorem lsGrad_def {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ) (x : Fin D → ℝ) :
    lsGrad A b x = Aᵀ *ᵥ (A *ᵥ x - b) := by rfl

@[simp, grind =] theorem lsGrad_apply {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x : Fin D → ℝ) (j : Fin D) : lsGrad A b x j = (Aᵀ *ᵥ (A *ᵥ x - b)) j := by rfl

/-- Row-wise decomposition `∇_x L(x) = ∑_i (⟨x, a_i⟩ - b_i) a_i` of the least-squares gradient. -/
theorem lsGrad_eq_sum_rows {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x : Fin D → ℝ) : lsGrad A b x = ∑ i : Fin N, (dotProduct x (A i) - b i) • A i := by
  ext j
  simp only [lsGrad_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.sub_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (∑ k : Fin D, A i k * x k) = ∑ k : Fin D, x k * A i k from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, mul_comm]

/-- `k`-th gradient descent iterate `x_{t+1} = x_t - η ∇_x L(x_t)` for least squares. -/
def lsGDIterate {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ) (η : ℝ)
    (k : ℕ) (x₀ : Fin D → ℝ) : Fin D → ℝ := (fun x ↦ x - η • lsGrad A b x)^[k] x₀

theorem lsGDIterate_def {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ) (η : ℝ)
    (k : ℕ) (x₀ : Fin D → ℝ) :
    lsGDIterate A b η k x₀ = (fun x ↦ x - η • lsGrad A b x)^[k] x₀ := by rfl

@[simp, grind =] theorem lsGDIterate_zero {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ)
    (b : Fin N → ℝ) (η : ℝ) (x₀ : Fin D → ℝ) : lsGDIterate A b η 0 x₀ = x₀ := by rfl

@[simp, grind =] theorem lsGDIterate_succ {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ)
    (b : Fin N → ℝ) (η : ℝ) (k : ℕ) (x₀ : Fin D → ℝ) :
    lsGDIterate A b η (k + 1) x₀ =
      lsGDIterate A b η k x₀ - η • lsGrad A b (lsGDIterate A b η k x₀) :=
  Function.iterate_succ_apply' _ k x₀

/-- One step of the Newton-Schulz iteration `M ↦ M (2 I - (Aᵀ A) M)` approximating `(Aᵀ A)⁻¹`. -/
def newtonSchulzStep {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ)
    (M : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  M * ((2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ) - (Aᵀ * A) * M)

theorem newtonSchulzStep_def {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ)
    (M : Matrix (Fin D) (Fin D) ℝ) :
    newtonSchulzStep A M = M * ((2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ) - (Aᵀ * A) * M) := by rfl

/-- Average pairwise cosine similarity `(2 / (n (n - 1))) ∑_{i < j} ⟨g_i, g_j⟩ / (‖g_i‖ ‖g_j‖)`
over unordered distinct pairs of `n` minibatch gradients in `EuclideanSpace ℝ (Fin P)`. -/
noncomputable def minibatchCosSim {n P : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin P)) : ℝ :=
  ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      @inner ℝ (EuclideanSpace ℝ (Fin P)) _ (g p.1) (g p.2) / (‖g p.1‖ * ‖g p.2‖)

theorem minibatchCosSim_def {n P : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin P)) :
    minibatchCosSim g = ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        @inner ℝ (EuclideanSpace ℝ (Fin P)) _ (g p.1) (g p.2) / (‖g p.1‖ * ‖g p.2‖) := by rfl

/-- For `n ≥ 2` nonzero minibatch gradients, `|minibatchCosSim g| ≤ 1` by Cauchy-Schwarz. -/
theorem abs_minibatchCosSim_le_one {n P : ℕ} (hn : 2 ≤ n)
    {g : Fin n → EuclideanSpace ℝ (Fin P)} (hg : ∀ i, g i ≠ 0) :
    |minibatchCosSim g| ≤ 1 := by
  let S := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hcard : 2 * (S.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hbij : 2 * S.card = (Finset.offDiag (Finset.univ : Finset (Fin n))).card := by
      have hpart : Finset.offDiag (Finset.univ : Finset (Fin n)) =
          S ∪ S.map ⟨Prod.swap, Prod.swap_injective⟩ := by
        ext ⟨i, j⟩
        simp only [S, Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists]
        exact ⟨fun hne ↦ lt_or_gt_of_ne hne |>.imp id fun hgt ↦ ⟨j, i, hgt, rfl⟩,
          fun h ↦ h.elim ne_of_lt fun ⟨a, b, hab, heq⟩ ↦ by cases heq; exact ne_of_gt hab⟩
      have hdisj : Disjoint S (S.map ⟨Prod.swap, Prod.swap_injective⟩) := by
        rw [Finset.disjoint_left]
        rintro ⟨i, j⟩ hij hswap
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk, Prod.exists] at hij hswap
        obtain ⟨a, b, hab, heq⟩ := hswap; cases heq; exact lt_asymm hij hab
      rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, two_mul]
    have hoff : (Finset.offDiag (Finset.univ : Finset (Fin n))).card = n * n - n := by
      simp [Finset.offDiag_card]
    have hsub : n ≤ n * n := Nat.le_mul_self n
    have hcast : ((n * n - n : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_sub hsub, Nat.cast_mul]; ring
    calc 2 * (S.card : ℝ) = ((2 * S.card : ℕ) : ℝ) := by push_cast; ring
      _ = ((n * n - n : ℕ) : ℝ) := by rw [hbij, hoff]
      _ = (n : ℝ) * ((n : ℝ) - 1) := hcast
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hterm : ∀ p ∈ S, |@inner ℝ (EuclideanSpace ℝ (Fin P)) _ (g p.1) (g p.2) /
      (‖g p.1‖ * ‖g p.2‖)| ≤ 1 := fun p _ ↦ by
    rw [abs_div, abs_mul, abs_norm, abs_norm,
      div_le_one (mul_pos (norm_pos_iff.mpr (hg p.1)) (norm_pos_iff.mpr (hg p.2)))]
    exact abs_real_inner_le_norm (g p.1) (g p.2)
  have hsum : |∑ p ∈ S, @inner ℝ (EuclideanSpace ℝ (Fin P)) _ (g p.1) (g p.2) /
      (‖g p.1‖ * ‖g p.2‖)| ≤ (S.card : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (by simp))
  rw [minibatchCosSim_def, abs_mul, abs_of_pos (div_pos two_pos hden_pos)]
  calc (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) * _
      ≤ (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg two_pos.le hden_pos.le)
    _ = (2 * (S.card : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by ring
    _ = 1 := by rw [hcard, div_self hden_pos.ne']

end Papers.arxiv_2503_12295
