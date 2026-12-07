module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Eiras, Adel Bibi, Rudy Bunel,
   Krishnamurthy Dj Dvijotham, Philip Torr, M. Pawan Kumar, "Efficient Error Certification for
   Physics-Informed Neural Networks", arXiv:2305.10157 (v1), https://arxiv.org/abs/2305.10157.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10157.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Lemmas 1 and 2: Recursive Expressions for `∂_{x_i} u_θ` and `∂_{x_i^2} u_θ` (`arXiv:2305.10157v1`)

This module formalizes **Lemma 1** (`\label{lem:first_derivative}`, Section 4.1 `main.tex:387-397`,
Appendix B.1 `main.tex:821-838`) and **Lemma 2** (`\label{lem:second_derivative}`, Section 4.1
`main.tex:418-431`, Appendix B.2 `main.tex:840-887`) under standard Lean axioms:

1. **Layerwise Jacobians and mixed second-order operators**:
   - `layerJacobian Φ σ σ' k x = diag[σ'(y^{(k)})] W^{(k)}` (`∂_{z^{(k-1)}} z^{(k)}`).
   - `layerMixedDeriv Φ σ σ' σ'' i k x = diag[σ''(y^{(k)}) ⊙ (W^{(k)} ∂_{x_i} z^{(k-1)})] W^{(k)}`
     (`∂_{x_i z^{(k-1)}} z^{(k)}`).
2. **Lemma 1 (`lem:first_derivative`, Appendix B.1)**:
   Recursive first-order post-activation derivatives `firstDerivPost` (`∂_{x_i} z^{(0)} = e_i`,
   `∂_{x_i} z^{(k)} = ∂_{z^{(k-1)}} z^{(k)} ∂_{x_i} z^{(k-1)}`), output derivative
   `firstDerivOut` (`∂_{x_i} u_θ = W^{(L)} ∂_{x_i} z^{(L-1)}`), proof that `firstDerivPost` equals
   `partialDeriv i (Φ.postAct σ k)` at every hidden stage `k < Φ.length`, and proof that
   `partialDeriv i (Φ.realize σ) x = firstDerivOut Φ σ (deriv σ) i x` (`partialDeriv_realize_eq`).
3. **Lemma 2 (`lem:second_derivative`, Appendix B.2)**:
   Recursive second-order post-activation derivatives `secondDerivPost` (`∂_{x_i^2} z^{(0)} = 0`,
   `∂_{x_i^2} z^{(k)} = ∂_{x_i z^{(k-1)}} z^{(k)} ∂_{x_i} z^{(k-1)} + ∂_{z^{(k-1)}} z^{(k)}
   ∂_{x_i^2} z^{(k-1)}`), output derivative `secondDerivOut`
   (`∂_{x_i^2} u_θ = W^{(L)} ∂_{x_i^2} z^{(L-1)}`), proof that `secondDerivPost` equals
   `partialDeriv2 i (Φ.postAct σ k)` at every hidden stage `k < Φ.length`, and proof that
   `partialDeriv2 i (Φ.realize σ) x = secondDerivOut Φ σ (deriv σ) (iteratedDeriv 2 σ) i x`
   (`partialDeriv2_realize_eq`).
4. **`Real.tanh` activation derivatives and non-vacuity witness**:
   `deriv_tanh_eq`, `hasDerivAt_tanh_one_sub_sq`, `hasDerivAt_deriv_tanh`,
   `iteratedDeriv_two_tanh_eq` (`main.tex:1413-1414`), and
   `exists_tanh_ann_partialDeriv_witness` on a concrete 2-layer `Real.tanh` network (`2 → 2 → 1`)
   with all nonzero weights and biases.
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis
open scoped ContDiff Matrix

noncomputable section

/-! ### Layerwise Jacobians and Recursive Derivative Operators (Lemmas 1 & 2) -/

section RecursiveOperators

/-- Layerwise directional first-derivative post-activation recursion along velocity `v₁ ∈ ℝ^m`
on `c : ANNChain m n` (`v₁` at `k = 0`, `diag[σ'(y^{(k)})] W^{(k)} v` for `k + 1 < c.length`). -/
def firstDerivPostDir {m n : ℕ} (c : ANNChain m n) (σ σ' : ℝ → ℝ) (v₁ : Fin m → ℝ) :
    (k : ℕ) → (Fin m → ℝ) → Fin (c.dimAt k) → ℝ
  | 0, _ => v₁
  | k + 1, x =>
    if k + 1 < c.length then
      fun j ↦ σ' (c.preAct σ k x j) *
        ((c.layerAt k).weight *ᵥ firstDerivPostDir c σ σ' v₁ k x) j
    else 0

/-- Layerwise first partial derivative `∂_{x_i} z^{(k)}(x)` of the post-activation state at stage
`k` of `Φ : ANN` (Lemma 1, `main.tex:390-393`). Note 0-indexed `k` corresponds to the paper's
`z^{(k)}`, while `Φ.preAct σ k` and `Φ.layerAt k` correspond to the paper's `y^{(k+1)}` and
`(W^{(k+1)}, b^{(k+1)})`. -/
def firstDerivPost (Φ : ANN) (σ σ' : ℝ → ℝ) (i : Fin Φ.inDim) (k : ℕ)
    (x : Fin Φ.inDim → ℝ) : Fin (Φ.dimAt k) → ℝ :=
  firstDerivPostDir Φ.chain σ σ' (Pi.single i 1) k x

theorem firstDerivPost_def (Φ : ANN) (σ σ' : ℝ → ℝ) (i : Fin Φ.inDim) (k : ℕ)
    (x : Fin Φ.inDim → ℝ) :
    firstDerivPost Φ σ σ' i k x =
      firstDerivPostDir Φ.chain σ σ' (Pi.single i 1) k x := by rfl

/-- Base case `∂_{x_i} z^{(0)} = e_i` (Lemma 1, `main.tex:391`). -/
@[simp, grind =]
theorem firstDerivPost_zero (Φ : ANN) (σ σ' : ℝ → ℝ) (i : Fin Φ.inDim)
    (x : Fin Φ.inDim → ℝ) : firstDerivPost Φ σ σ' i 0 x = Pi.single i 1 := by rfl

/-- Layer Jacobian `∂_{z^{(k)}} z^{(k+1)} = diag[σ'(y^{(k+1)})] W^{(k+1)}` at stage `k` of `Φ`
(Lemma 1, `main.tex:393`, Appendix B.1 `main.tex:828-832`). -/
def layerJacobian (Φ : ANN) (σ σ' : ℝ → ℝ) (k : ℕ) (x : Fin Φ.inDim → ℝ) :
    Matrix (Fin (Φ.dimAt (k + 1))) (Fin (Φ.dimAt k)) ℝ :=
  Matrix.diagonal (fun j ↦ σ' (Φ.preAct σ k x j)) * (Φ.layerAt k).weight

@[simp, grind =]
lemma layerJacobian_apply (Φ : ANN) (σ σ' : ℝ → ℝ) (k : ℕ) (x : Fin Φ.inDim → ℝ)
    (j : Fin (Φ.dimAt (k + 1))) (l : Fin (Φ.dimAt k)) :
    layerJacobian Φ σ σ' k x j l = σ' (Φ.preAct σ k x j) * (Φ.layerAt k).weight j l := by
  rw [layerJacobian, Matrix.diagonal_mul]

/-- Coordinatewise hidden-layer recursion for `firstDerivPost` (`k + 1 < Φ.length`). -/
theorem firstDerivPost_succ (Φ : ANN) (σ σ' : ℝ → ℝ) (i : Fin Φ.inDim) {k : ℕ}
    (hk : k + 1 < Φ.length) (x : Fin Φ.inDim → ℝ) :
    firstDerivPost Φ σ σ' i (k + 1) x =
      fun j ↦ σ' (Φ.preAct σ k x j) *
        ((Φ.layerAt k).weight *ᵥ firstDerivPost Φ σ σ' i k x) j := by
  change firstDerivPostDir Φ.chain σ σ' (Pi.single i 1) (k + 1) x = _
  rw [firstDerivPostDir]
  split_ifs with h
  · rw [← Φ.preAct_def]; rfl
  · exact absurd hk h

/-- Matrix-vector recursion `∂_{x_i} z^{(k+1)} = (∂_{z^{(k)}} z^{(k+1)}) ∂_{x_i} z^{(k)}` matching
Lemma 1 (`main.tex:391-393`) verbatim. -/
theorem firstDerivPost_succ_eq_layerJacobian (Φ : ANN) (σ σ' : ℝ → ℝ) (i : Fin Φ.inDim)
    {k : ℕ} (hk : k + 1 < Φ.length) (x : Fin Φ.inDim → ℝ) :
    firstDerivPost Φ σ σ' i (k + 1) x =
      layerJacobian Φ σ σ' k x *ᵥ firstDerivPost Φ σ σ' i k x := by
  rw [firstDerivPost_succ Φ σ σ' i hk x, layerJacobian, ← Matrix.mulVec_mulVec]
  ext j
  rw [Matrix.mulVec_diagonal]

/-- Out-of-range `firstDerivPost` vanishes for `k ≥ Φ.length`. -/
theorem firstDerivPost_eq_zero_of_le (Φ : ANN) (σ σ' : ℝ → ℝ) (i : Fin Φ.inDim) {k : ℕ}
    (hk : Φ.length ≤ k) (x : Fin Φ.inDim → ℝ) :
    firstDerivPost Φ σ σ' i k x = 0 := by
  cases k with
  | zero => exact absurd hk (Nat.not_le_of_gt Φ.chain.length_pos)
  | succ k' =>
    change firstDerivPostDir Φ.chain σ σ' (Pi.single i 1) (k' + 1) x = 0
    rw [firstDerivPostDir]
    split_ifs with h
    · exact absurd h (Nat.not_lt.mpr hk)
    · rfl

/-- Output first partial derivative `∂_{x_i} u_θ(x) = W^{(L)} ∂_{x_i} z^{(L-1)}(x)` of `Φ : ANN`
(Lemma 1, `main.tex:389`). -/
def firstDerivOut (Φ : ANN) (σ σ' : ℝ → ℝ) (i : Fin Φ.inDim)
    (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ :=
  castVec Φ.chain.dimAt_length_sub_one_add_one.symm
    ((Φ.layerAt (Φ.length - 1)).weight *ᵥ firstDerivPost Φ σ σ' i (Φ.length - 1) x)

theorem firstDerivOut_def (Φ : ANN) (σ σ' : ℝ → ℝ) (i : Fin Φ.inDim)
    (x : Fin Φ.inDim → ℝ) :
    firstDerivOut Φ σ σ' i x =
      castVec Φ.chain.dimAt_length_sub_one_add_one.symm
        ((Φ.layerAt (Φ.length - 1)).weight *ᵥ firstDerivPost Φ σ σ' i (Φ.length - 1) x) := by rfl

/-- Layerwise directional second-derivative post-activation recursion along velocity `v₁` and
acceleration `v₂` on `c : ANNChain m n`. -/
def secondDerivPostDir {m n : ℕ} (c : ANNChain m n) (σ σ' σ'' : ℝ → ℝ)
    (v₁ v₂ : Fin m → ℝ) : (k : ℕ) → (Fin m → ℝ) → Fin (c.dimAt k) → ℝ
  | 0, _ => v₂
  | k + 1, x =>
    if k + 1 < c.length then
      fun j ↦
        σ'' (c.preAct σ k x j) *
            ((c.layerAt k).weight *ᵥ firstDerivPostDir c σ σ' v₁ k x) j ^ 2 +
          σ' (c.preAct σ k x j) *
            ((c.layerAt k).weight *ᵥ secondDerivPostDir c σ σ' σ'' v₁ v₂ k x) j
    else 0

/-- Layerwise second partial derivative `∂_{x_i^2} z^{(k)}(x)` of the post-activation state at
stage `k` of `Φ : ANN` (Lemma 2, `main.tex:422-425`). -/
def secondDerivPost (Φ : ANN) (σ σ' σ'' : ℝ → ℝ) (i : Fin Φ.inDim) (k : ℕ)
    (x : Fin Φ.inDim → ℝ) : Fin (Φ.dimAt k) → ℝ :=
  secondDerivPostDir Φ.chain σ σ' σ'' (Pi.single i 1) 0 k x

theorem secondDerivPost_def (Φ : ANN) (σ σ' σ'' : ℝ → ℝ) (i : Fin Φ.inDim) (k : ℕ)
    (x : Fin Φ.inDim → ℝ) :
    secondDerivPost Φ σ σ' σ'' i k x =
      secondDerivPostDir Φ.chain σ σ' σ'' (Pi.single i 1) 0 k x := by rfl

/-- Base case `∂_{x_i^2} z^{(0)} = 0` (Lemma 2, `main.tex:425`). -/
@[simp, grind =]
theorem secondDerivPost_zero (Φ : ANN) (σ σ' σ'' : ℝ → ℝ) (i : Fin Φ.inDim)
    (x : Fin Φ.inDim → ℝ) : secondDerivPost Φ σ σ' σ'' i 0 x = 0 := by rfl

/-- Mixed second-order layer operator
`∂_{x_i z^{(k)}} z^{(k+1)} = diag[σ''(y^{(k+1)}) ⊙ (W^{(k+1)} ∂_{x_i} z^{(k)})] W^{(k+1)}`
(Lemma 2, `main.tex:425`, Appendix B.2 `main.tex:868-878`). -/
def layerMixedDeriv (Φ : ANN) (σ σ' σ'' : ℝ → ℝ) (i : Fin Φ.inDim) (k : ℕ)
    (x : Fin Φ.inDim → ℝ) :
    Matrix (Fin (Φ.dimAt (k + 1))) (Fin (Φ.dimAt k)) ℝ :=
  Matrix.diagonal (fun j ↦ σ'' (Φ.preAct σ k x j) *
    ((Φ.layerAt k).weight *ᵥ firstDerivPost Φ σ σ' i k x) j) * (Φ.layerAt k).weight

@[simp, grind =]
lemma layerMixedDeriv_apply (Φ : ANN) (σ σ' σ'' : ℝ → ℝ) (i : Fin Φ.inDim) (k : ℕ)
    (x : Fin Φ.inDim → ℝ) (j : Fin (Φ.dimAt (k + 1))) (l : Fin (Φ.dimAt k)) :
    layerMixedDeriv Φ σ σ' σ'' i k x j l =
      σ'' (Φ.preAct σ k x j) *
        ((Φ.layerAt k).weight *ᵥ firstDerivPost Φ σ σ' i k x) j *
        (Φ.layerAt k).weight j l := by
  rw [layerMixedDeriv, Matrix.diagonal_mul]

/-- Coordinatewise hidden-layer recursion for `secondDerivPost` (`k + 1 < Φ.length`). -/
theorem secondDerivPost_succ (Φ : ANN) (σ σ' σ'' : ℝ → ℝ) (i : Fin Φ.inDim) {k : ℕ}
    (hk : k + 1 < Φ.length) (x : Fin Φ.inDim → ℝ) :
    secondDerivPost Φ σ σ' σ'' i (k + 1) x =
      fun j ↦
        σ'' (Φ.preAct σ k x j) *
            ((Φ.layerAt k).weight *ᵥ firstDerivPost Φ σ σ' i k x) j ^ 2 +
          σ' (Φ.preAct σ k x j) *
            ((Φ.layerAt k).weight *ᵥ secondDerivPost Φ σ σ' σ'' i k x) j := by
  change secondDerivPostDir Φ.chain σ σ' σ'' (Pi.single i 1) 0 (k + 1) x = _
  rw [secondDerivPostDir]
  split_ifs with h
  · rw [← Φ.preAct_def]; rfl
  · exact absurd hk h

/-- Matrix-vector recursion
`∂_{x_i^2} z^{(k+1)} = (∂_{x_i z^{(k)}} z^{(k+1)}) ∂_{x_i} z^{(k)} +
(∂_{z^{(k)}} z^{(k+1)}) ∂_{x_i^2} z^{(k)}` matching Lemma 2 (`main.tex:422-425`) verbatim. -/
theorem secondDerivPost_succ_eq_layerMixedDeriv (Φ : ANN) (σ σ' σ'' : ℝ → ℝ) (i : Fin Φ.inDim)
    {k : ℕ} (hk : k + 1 < Φ.length) (x : Fin Φ.inDim → ℝ) :
    secondDerivPost Φ σ σ' σ'' i (k + 1) x =
      layerMixedDeriv Φ σ σ' σ'' i k x *ᵥ firstDerivPost Φ σ σ' i k x +
        layerJacobian Φ σ σ' k x *ᵥ secondDerivPost Φ σ σ' σ'' i k x := by
  rw [secondDerivPost_succ Φ σ σ' σ'' i hk x, layerMixedDeriv, layerJacobian,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  ext j
  simp only [Pi.add_apply, Matrix.mulVec_diagonal]
  ring

/-- Out-of-range `secondDerivPost` vanishes for `k ≥ Φ.length`. -/
theorem secondDerivPost_eq_zero_of_le (Φ : ANN) (σ σ' σ'' : ℝ → ℝ) (i : Fin Φ.inDim) {k : ℕ}
    (hk : Φ.length ≤ k) (x : Fin Φ.inDim → ℝ) :
    secondDerivPost Φ σ σ' σ'' i k x = 0 := by
  cases k with
  | zero => exact absurd hk (Nat.not_le_of_gt Φ.chain.length_pos)
  | succ k' =>
    change secondDerivPostDir Φ.chain σ σ' σ'' (Pi.single i 1) 0 (k' + 1) x = 0
    rw [secondDerivPostDir]
    split_ifs with h
    · exact absurd h (Nat.not_lt.mpr hk)
    · rfl

/-- Output second partial derivative `∂_{x_i^2} u_θ(x) = W^{(L)} ∂_{x_i^2} z^{(L-1)}(x)` of
`Φ : ANN` (Lemma 2, `main.tex:421`). -/
def secondDerivOut (Φ : ANN) (σ σ' σ'' : ℝ → ℝ) (i : Fin Φ.inDim)
    (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ :=
  castVec Φ.chain.dimAt_length_sub_one_add_one.symm
    ((Φ.layerAt (Φ.length - 1)).weight *ᵥ secondDerivPost Φ σ σ' σ'' i (Φ.length - 1) x)

theorem secondDerivOut_def (Φ : ANN) (σ σ' σ'' : ℝ → ℝ) (i : Fin Φ.inDim)
    (x : Fin Φ.inDim → ℝ) :
    secondDerivOut Φ σ σ' σ'' i x =
      castVec Φ.chain.dimAt_length_sub_one_add_one.symm
        ((Φ.layerAt (Φ.length - 1)).weight *ᵥ
          secondDerivPost Φ σ σ' σ'' i (Φ.length - 1) x) := by rfl

/-- For a single-layer linear network (`Φ.length = 1`), `secondDerivOut` vanishes identically. -/
@[simp]
theorem secondDerivOut_single {m n : ℕ} (L : AffineLayer m n) (σ σ' σ'' : ℝ → ℝ)
    (i : Fin m) (x : Fin m → ℝ) :
    secondDerivOut ⟨m, n, ANNChain.single L⟩ σ σ' σ'' i x = 0 :=
  Matrix.mulVec_zero L.weight

end RecursiveOperators

/-! ### Proofs of Lemma 1 (Appendix B.1) and Lemma 2 (Appendix B.2) -/

section ChainRuleProofs

private lemma hasDerivAt_affineLayer_eval {m n : ℕ} (L : AffineLayer m n)
    {γ : ℝ → Fin m → ℝ} {v : Fin m → ℝ} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ L.eval (γ s)) (L.weight *ᵥ v) t := by
  refine hasDerivAt_pi.mpr fun j ↦ ?_
  have hfun : (fun s ↦ L.eval (γ s) j) =
      fun s ↦ (∑ l : Fin m, L.weight j l * γ s l) + L.bias j := by
    funext s; rw [AffineLayer.eval_apply]; rfl
  rw [hfun]
  have hsum : HasDerivAt (fun s ↦ ∑ l : Fin m, L.weight j l * γ s l)
      (∑ l : Fin m, L.weight j l * v l) t :=
    HasDerivAt.fun_sum fun l _ ↦ ((hasDerivAt_pi.mp hγ) l).const_mul (L.weight j l)
  exact hsum.add_const (L.bias j)

private lemma hasDerivAt_mulVec_const {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    {γ' : ℝ → Fin m → ℝ} {v₂ : Fin m → ℝ} {t : ℝ} (hγ' : HasDerivAt γ' v₂ t) :
    HasDerivAt (fun s ↦ W *ᵥ γ' s) (W *ᵥ v₂) t := by
  refine hasDerivAt_pi.mpr fun j ↦ ?_
  change HasDerivAt (fun s ↦ ∑ l : Fin m, W j l * γ' s l) (∑ l : Fin m, W j l * v₂ l) t
  exact HasDerivAt.fun_sum fun l _ ↦ ((hasDerivAt_pi.mp hγ') l).const_mul (W j l)

private lemma hasDerivAt_castVec {m n : ℕ} (h : m = n) {γ : ℝ → Fin n → ℝ}
    {v : Fin n → ℝ} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ castVec h (γ s)) (castVec h v) t := by
  subst h; exact hγ

/-- Inductive curve chain rule for `c.postAct σ k` (Appendix B.1, `main.tex:824-836`): for every
stage `k < c.length`, `s ↦ c.postAct σ k (γ s)` has derivative
`firstDerivPostDir c σ σ' v₁ k (γ t)`. -/
theorem hasDerivAt_postAct_comp {m n : ℕ} (c : ANNChain m n) {σ σ' : ℝ → ℝ}
    (hσ : ∀ y : ℝ, HasDerivAt σ (σ' y) y) {γ : ℝ → Fin m → ℝ} {v₁ : Fin m → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ v₁ t) :
    ∀ {k : ℕ} (_hk : k < c.length),
      HasDerivAt (fun s ↦ c.postAct σ k (γ s)) (firstDerivPostDir c σ σ' v₁ k (γ t)) t
  | 0, _ => by
    have hfun : (fun s ↦ c.postAct σ 0 (γ s)) = γ := funext fun s ↦ c.postAct_zero σ (γ s)
    rw [hfun, firstDerivPostDir]
    exact hγ
  | k + 1, hk => by
    have hk_prev : k < c.length := Nat.lt_of_succ_lt hk
    have ih := hasDerivAt_postAct_comp c hσ hγ hk_prev
    have hpre : HasDerivAt (fun s ↦ c.preAct σ k (γ s))
        ((c.layerAt k).weight *ᵥ firstDerivPostDir c σ σ' v₁ k (γ t)) t := by
      have hfun : (fun s ↦ c.preAct σ k (γ s)) =
          fun s ↦ (c.layerAt k).eval (c.postAct σ k (γ s)) :=
        funext fun s ↦ c.preAct_eq_layerAt_eval_postAct σ hk_prev (γ s)
      rw [hfun]
      exact hasDerivAt_affineLayer_eval (c.layerAt k) ih
    have hfun_post : (fun s ↦ c.postAct σ (k + 1) (γ s)) =
        fun s ↦ multidimAct σ (c.preAct σ k (γ s)) :=
      funext fun s ↦ c.postAct_succ σ hk (γ s)
    rw [hfun_post, firstDerivPostDir]
    split_ifs
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    exact (hσ (c.preAct σ k (γ t) j)).comp t ((hasDerivAt_pi.mp hpre) j)

/-- First-order chain rule for `Φ.realize σ` along any differentiable curve `γ`. -/
theorem hasDerivAt_realize_comp (Φ : ANN) {σ σ' : ℝ → ℝ}
    (hσ : ∀ y : ℝ, HasDerivAt σ (σ' y) y) {γ : ℝ → Fin Φ.inDim → ℝ}
    {v₁ : Fin Φ.inDim → ℝ} {t : ℝ} (hγ : HasDerivAt γ v₁ t) :
    HasDerivAt (fun s ↦ Φ.realize σ (γ s))
      (castVec Φ.chain.dimAt_length_sub_one_add_one.symm
        ((Φ.layerAt (Φ.length - 1)).weight *ᵥ
          firstDerivPostDir Φ.chain σ σ' v₁ (Φ.length - 1) (γ t))) t := by
  have hlt : Φ.length - 1 < Φ.chain.length := by
    have := Φ.chain.one_le_length
    change Φ.chain.length - 1 < Φ.chain.length
    omega
  have hpost := hasDerivAt_postAct_comp Φ.chain hσ hγ hlt
  have hfun : (fun s ↦ Φ.realize σ (γ s)) = fun s ↦
      castVec Φ.chain.dimAt_length_sub_one_add_one.symm
        ((Φ.chain.layerAt (Φ.chain.length - 1)).eval
          (Φ.chain.postAct σ (Φ.chain.length - 1) (γ s))) :=
    funext fun s ↦ Φ.chain.realize_eq_layerAt_eval_postAct σ (γ s)
  rw [hfun]
  exact hasDerivAt_castVec _ (hasDerivAt_affineLayer_eval _ hpost)

/-- Exact first partial derivative of every hidden post-activation state `Φ.postAct σ k`
(`k < Φ.length`) with explicit activation derivative `σ'` (Lemma 1 / Appendix B.1). -/
theorem partialDeriv_postAct_eq' (Φ : ANN) {σ σ' : ℝ → ℝ}
    (hσ : ∀ y : ℝ, HasDerivAt σ (σ' y) y) (i : Fin Φ.inDim) {k : ℕ} (hk : k < Φ.length)
    (x : Fin Φ.inDim → ℝ) :
    partialDeriv i (Φ.postAct σ k) x = firstDerivPost Φ σ σ' i k x := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hcomp := hasDerivAt_postAct_comp Φ.chain hσ hline hk
  rw [partialDeriv_def]
  have hfun : (fun t : ℝ ↦ Φ.postAct σ k (x + t • Pi.single i (1 : ℝ))) =
      fun t : ℝ ↦ Φ.chain.postAct σ k (x + t • Pi.single i (1 : ℝ)) :=
    funext fun t ↦ Φ.postAct_def σ k _
  rw [hfun]
  have hd := hcomp.deriv
  rw [zero_smul, add_zero] at hd
  exact hd

/-- Exact first partial derivative of `Φ.postAct σ k` for differentiable `σ`. -/
theorem partialDeriv_postAct_eq (Φ : ANN) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (i : Fin Φ.inDim) {k : ℕ} (hk : k < Φ.length) (x : Fin Φ.inDim → ℝ) :
    partialDeriv i (Φ.postAct σ k) x = firstDerivPost Φ σ (deriv σ) i k x :=
  partialDeriv_postAct_eq' Φ (fun y ↦ (hσ y).hasDerivAt) i hk x

/-- **Lemma 1** (`\label{lem:first_derivative}`, `main.tex:387-397`, Appendix B.1
`main.tex:821-838`) with explicit activation derivative `σ'`:
`∂_{x_i} u_θ(x) = firstDerivOut Φ σ σ' i x`. -/
theorem partialDeriv_realize_eq' (Φ : ANN) {σ σ' : ℝ → ℝ}
    (hσ : ∀ y : ℝ, HasDerivAt σ (σ' y) y) (i : Fin Φ.inDim) (x : Fin Φ.inDim → ℝ) :
    partialDeriv i (Φ.realize σ) x = firstDerivOut Φ σ σ' i x := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hd := (hasDerivAt_realize_comp Φ hσ hline).deriv
  rw [zero_smul, add_zero] at hd
  rw [partialDeriv_def, firstDerivOut_def, firstDerivPost_def]
  exact hd

/-- **Lemma 1** (`\label{lem:first_derivative}`, `main.tex:387-397`): for any differentiable
activation `σ : ℝ → ℝ`, `∂_{x_i} (Φ.realize σ)(x) = firstDerivOut Φ σ (deriv σ) i x`. -/
theorem partialDeriv_realize_eq (Φ : ANN) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (i : Fin Φ.inDim) (x : Fin Φ.inDim → ℝ) :
    partialDeriv i (Φ.realize σ) x = firstDerivOut Φ σ (deriv σ) i x :=
  partialDeriv_realize_eq' Φ (fun y ↦ (hσ y).hasDerivAt) i x

/-- Inductive second-order curve chain rule for `firstDerivPostDir` (Appendix B.2,
`main.tex:840-885`): for every stage `k < c.length`, differentiating `firstDerivPostDir` along `γ`
at `t = 0` gives `secondDerivPostDir`. -/
theorem hasDerivAt_firstDerivPostDir_comp {m n : ℕ} (c : ANNChain m n) {σ σ' σ'' : ℝ → ℝ}
    (hσ' : ∀ y : ℝ, HasDerivAt σ (σ' y) y) (hσ'' : ∀ y : ℝ, HasDerivAt σ' (σ'' y) y)
    {γ γ' : ℝ → Fin m → ℝ} {v₂ : Fin m → ℝ}
    (hγ₁ : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt γ (γ' t) t)
    (hγ₂ : HasDerivAt γ' v₂ 0) :
    ∀ {k : ℕ} (_hk : k < c.length),
      HasDerivAt (fun t ↦ firstDerivPostDir c σ σ' (γ' t) k (γ t))
        (secondDerivPostDir c σ σ' σ'' (γ' 0) v₂ k (γ 0)) 0
  | 0, _ => by
    rw [secondDerivPostDir]
    exact hγ₂
  | k + 1, hk => by
    have hk_prev : k < c.length := Nat.lt_of_succ_lt hk
    have ih := hasDerivAt_firstDerivPostDir_comp c hσ' hσ'' hγ₁ hγ₂ hk_prev
    have hγ₀ : HasDerivAt γ (γ' 0) 0 := hγ₁.self_of_nhds
    have hpost₀ := hasDerivAt_postAct_comp c hσ' hγ₀ hk_prev
    have hpre₀ : HasDerivAt (fun s ↦ c.preAct σ k (γ s))
        ((c.layerAt k).weight *ᵥ firstDerivPostDir c σ σ' (γ' 0) k (γ 0)) 0 := by
      have hfun : (fun s ↦ c.preAct σ k (γ s)) =
          fun s ↦ (c.layerAt k).eval (c.postAct σ k (γ s)) :=
        funext fun s ↦ c.preAct_eq_layerAt_eval_postAct σ hk_prev (γ s)
      rw [hfun]
      exact hasDerivAt_affineLayer_eval (c.layerAt k) hpost₀
    have hmul : HasDerivAt
        (fun t ↦ (c.layerAt k).weight *ᵥ firstDerivPostDir c σ σ' (γ' t) k (γ t))
        ((c.layerAt k).weight *ᵥ secondDerivPostDir c σ σ' σ'' (γ' 0) v₂ k (γ 0)) 0 :=
      hasDerivAt_mulVec_const (c.layerAt k).weight ih
    have hfun : (fun t ↦ firstDerivPostDir c σ σ' (γ' t) (k + 1) (γ t)) = fun t j ↦
        σ' (c.preAct σ k (γ t) j) *
          ((c.layerAt k).weight *ᵥ firstDerivPostDir c σ σ' (γ' t) k (γ t)) j := by
      funext t; rw [firstDerivPostDir]; split_ifs; rfl
    rw [hfun, secondDerivPostDir]
    split_ifs
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    have hd1 : HasDerivAt (fun t ↦ σ' (c.preAct σ k (γ t) j))
        (σ'' (c.preAct σ k (γ 0) j) *
          ((c.layerAt k).weight *ᵥ firstDerivPostDir c σ σ' (γ' 0) k (γ 0)) j) 0 :=
      (hσ'' (c.preAct σ k (γ 0) j)).comp 0 ((hasDerivAt_pi.mp hpre₀) j)
    have hd2 : HasDerivAt
        (fun t ↦ ((c.layerAt k).weight *ᵥ firstDerivPostDir c σ σ' (γ' t) k (γ t)) j)
        (((c.layerAt k).weight *ᵥ secondDerivPostDir c σ σ' σ'' (γ' 0) v₂ k (γ 0)) j) 0 :=
      (hasDerivAt_pi.mp hmul) j
    convert hd1.mul hd2 using 1
    ring

/-- Exact second partial derivative of every hidden post-activation state `Φ.postAct σ k`
(`k < Φ.length`) with explicit activation derivatives `σ'` and `σ''` (Lemma 2 / Appendix B.2). -/
theorem partialDeriv2_postAct_eq' (Φ : ANN) {σ σ' σ'' : ℝ → ℝ}
    (hσ' : ∀ y : ℝ, HasDerivAt σ (σ' y) y) (hσ'' : ∀ y : ℝ, HasDerivAt σ' (σ'' y) y)
    (i : Fin Φ.inDim) {k : ℕ} (hk : k < Φ.length) (x : Fin Φ.inDim → ℝ) :
    partialDeriv2 i (Φ.postAct σ k) x = secondDerivPost Φ σ σ' σ'' i k x := by
  let γ : ℝ → Fin Φ.inDim → ℝ := fun s ↦ x + s • Pi.single i (1 : ℝ)
  have hγ₁ : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt γ (Pi.single i 1) t :=
    Filter.Eventually.of_forall fun t ↦ by
      simpa [γ] using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hγ₂ : HasDerivAt (fun _ : ℝ ↦ (Pi.single i 1 : Fin Φ.inDim → ℝ)) 0 (0 : ℝ) :=
    hasDerivAt_const 0 (Pi.single i 1)
  have hev : deriv (fun s ↦ Φ.postAct σ k (γ s)) =ᶠ[nhds (0 : ℝ)]
      fun t ↦ firstDerivPostDir Φ.chain σ σ' (Pi.single i 1) k (γ t) := by
    filter_upwards [hγ₁] with t ht
    have hfun : (fun s ↦ Φ.postAct σ k (γ s)) = fun s ↦ Φ.chain.postAct σ k (γ s) :=
      funext fun s ↦ Φ.postAct_def σ k _
    rw [hfun]
    exact (hasDerivAt_postAct_comp Φ.chain hσ' ht hk).deriv
  have hd2 := (hasDerivAt_firstDerivPostDir_comp Φ.chain hσ' hσ'' hγ₁ hγ₂ hk).deriv
  have hγ0 : γ 0 = x := by simp [γ]
  rw [hγ0] at hd2
  rw [partialDeriv2_def, iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (deriv fun s ↦ Φ.postAct σ k (γ s)) 0 = secondDerivPost Φ σ σ' σ'' i k x
  rw [hev.deriv_eq, secondDerivPost_def]
  exact hd2

/-- Exact second partial derivative of `Φ.postAct σ k` for `C^2` activation `σ`. -/
theorem partialDeriv2_postAct_eq (Φ : ANN) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    (i : Fin Φ.inDim) {k : ℕ} (hk : k < Φ.length) (x : Fin Φ.inDim → ℝ) :
    partialDeriv2 i (Φ.postAct σ k) x =
      secondDerivPost Φ σ (deriv σ) (iteratedDeriv 2 σ) i k x := by
  have hσ' : ∀ y : ℝ, HasDerivAt σ (deriv σ y) y := fun y ↦
    ((hσ.differentiable (by decide) : Differentiable ℝ σ) y).hasDerivAt
  have hσ'' : ∀ y : ℝ, HasDerivAt (deriv σ) (iteratedDeriv 2 σ y) y := fun y ↦ by
    have hdiff : Differentiable ℝ (deriv σ) := by
      simpa [iteratedDeriv_one] using
        hσ.differentiable_iteratedDeriv 1 (by decide : ((1 : ℕ) : WithTop ℕ∞) < 2)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdiff y).hasDerivAt
  exact partialDeriv2_postAct_eq' Φ hσ' hσ'' i hk x

/-- **Lemma 2** (`\label{lem:second_derivative}`, `main.tex:418-431`, Appendix B.2
`main.tex:840-887`) with explicit activation derivatives `σ'` and `σ''`:
`∂_{x_i^2} u_θ(x) = secondDerivOut Φ σ σ' σ'' i x`. -/
theorem partialDeriv2_realize_eq' (Φ : ANN) {σ σ' σ'' : ℝ → ℝ}
    (hσ' : ∀ y : ℝ, HasDerivAt σ (σ' y) y) (hσ'' : ∀ y : ℝ, HasDerivAt σ' (σ'' y) y)
    (i : Fin Φ.inDim) (x : Fin Φ.inDim → ℝ) :
    partialDeriv2 i (Φ.realize σ) x = secondDerivOut Φ σ σ' σ'' i x := by
  let γ : ℝ → Fin Φ.inDim → ℝ := fun s ↦ x + s • Pi.single i (1 : ℝ)
  have hγ₁ : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt γ (Pi.single i 1) t :=
    Filter.Eventually.of_forall fun t ↦ by
      simpa [γ] using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hγ₂ : HasDerivAt (fun _ : ℝ ↦ (Pi.single i 1 : Fin Φ.inDim → ℝ)) 0 (0 : ℝ) :=
    hasDerivAt_const 0 (Pi.single i 1)
  have hev : deriv (fun s ↦ Φ.realize σ (γ s)) =ᶠ[nhds (0 : ℝ)] fun t ↦
      castVec Φ.chain.dimAt_length_sub_one_add_one.symm
        ((Φ.layerAt (Φ.length - 1)).weight *ᵥ
          firstDerivPostDir Φ.chain σ σ' (Pi.single i 1) (Φ.length - 1) (γ t)) := by
    filter_upwards [hγ₁] with t ht
    exact (hasDerivAt_realize_comp Φ hσ' ht).deriv
  have hlt : Φ.length - 1 < Φ.chain.length := by
    have := Φ.chain.one_le_length
    change Φ.chain.length - 1 < Φ.chain.length
    omega
  have hd_last := hasDerivAt_firstDerivPostDir_comp Φ.chain hσ' hσ'' hγ₁ hγ₂ hlt
  have hd_out := (hasDerivAt_castVec Φ.chain.dimAt_length_sub_one_add_one.symm
    (hasDerivAt_mulVec_const (Φ.layerAt (Φ.length - 1)).weight hd_last)).deriv
  have hγ0 : γ 0 = x := by simp [γ]
  rw [hγ0] at hd_out
  rw [partialDeriv2_def, iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (deriv fun s ↦ Φ.realize σ (γ s)) 0 = secondDerivOut Φ σ σ' σ'' i x
  rw [hev.deriv_eq, secondDerivOut_def, secondDerivPost_def]
  exact hd_out

/-- **Lemma 2** (`\label{lem:second_derivative}`, `main.tex:418-431`): for any `C^2` activation
`σ : ℝ → ℝ`, `∂_{x_i^2} (Φ.realize σ)(x) = secondDerivOut Φ σ (deriv σ) (iteratedDeriv 2 σ) i x`. -/
theorem partialDeriv2_realize_eq (Φ : ANN) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    (i : Fin Φ.inDim) (x : Fin Φ.inDim → ℝ) :
    partialDeriv2 i (Φ.realize σ) x =
      secondDerivOut Φ σ (deriv σ) (iteratedDeriv 2 σ) i x := by
  have hσ' : ∀ y : ℝ, HasDerivAt σ (deriv σ y) y := fun y ↦
    ((hσ.differentiable (by decide) : Differentiable ℝ σ) y).hasDerivAt
  have hσ'' : ∀ y : ℝ, HasDerivAt (deriv σ) (iteratedDeriv 2 σ y) y := fun y ↦ by
    have hdiff : Differentiable ℝ (deriv σ) := by
      simpa [iteratedDeriv_one] using
        hσ.differentiable_iteratedDeriv 1 (by decide : ((1 : ℕ) : WithTop ℕ∞) < 2)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdiff y).hasDerivAt
  exact partialDeriv2_realize_eq' Φ hσ' hσ'' i x

/-- Exact first partial derivative formula for `Φ.realizeAt σ hin hout`. -/
theorem partialDeriv_realizeAt_eq (Φ : ANN) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n) (i : Fin m) (x : Fin m → ℝ) :
    partialDeriv i (Φ.realizeAt σ hin hout) x =
      castVec hout.symm (firstDerivOut Φ σ (deriv σ) (i.cast hin.symm) (castVec hin x)) := by
  change partialDeriv i (fun y ↦ castVec hout.symm (Φ.realize σ (castVec hin y))) x = _
  rw [partialDeriv_castVec_right, partialDeriv_castVec_left, partialDeriv_realize_eq Φ hσ]

/-- Exact second partial derivative formula for `Φ.realizeAt σ hin hout`. -/
theorem partialDeriv2_realizeAt_eq (Φ : ANN) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n) (i : Fin m) (x : Fin m → ℝ) :
    partialDeriv2 i (Φ.realizeAt σ hin hout) x =
      castVec hout.symm
        (secondDerivOut Φ σ (deriv σ) (iteratedDeriv 2 σ)
          (i.cast hin.symm) (castVec hin x)) := by
  change partialDeriv2 i (fun y ↦ castVec hout.symm (Φ.realize σ (castVec hin y))) x = _
  rw [partialDeriv2_castVec_right, partialDeriv2_castVec_left, partialDeriv2_realize_eq Φ hσ]

end ChainRuleProofs

/-! ### `Real.tanh` Derivative Formulas and Non-Vacuity Witness -/

section TanhWitness

/-- First derivative of `Real.tanh`: `σ'(y) = 1 - tanh²(y)` (`main.tex:1413`). -/
theorem deriv_tanh_eq (y : ℝ) : deriv Real.tanh y = 1 - Real.tanh y ^ 2 := by
  rw [Real.deriv_tanh, Real.one_sub_tanh_sq]

/-- `HasDerivAt` form of `deriv_tanh_eq`. -/
theorem hasDerivAt_tanh_one_sub_sq (y : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y := by
  rw [Real.one_sub_tanh_sq]
  exact Real.hasDerivAt_tanh y

/-- `HasDerivAt` for `y ↦ 1 - tanh²(y)` with derivative `-2 tanh(y) (1 - tanh²(y))`. -/
theorem hasDerivAt_deriv_tanh (y : ℝ) :
    HasDerivAt (fun s ↦ 1 - Real.tanh s ^ 2)
      (-2 * Real.tanh y * (1 - Real.tanh y ^ 2)) y := by
  convert ((hasDerivAt_tanh_one_sub_sq y).pow 2).const_sub 1 using 1
  ring

/-- Second derivative of `Real.tanh`: `σ''(y) = -2 tanh(y) (1 - tanh²(y))` (`main.tex:1414`). -/
theorem iteratedDeriv_two_tanh_eq (y : ℝ) :
    iteratedDeriv 2 Real.tanh y = -2 * Real.tanh y * (1 - Real.tanh y ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_tanh_eq]
  exact (hasDerivAt_deriv_tanh y).deriv

private def witnessLayer1 : AffineLayer 2 2 where
  weight := Matrix.of ![![1, 2], ![-1, 3]]
  bias := ![1, -1]

private def witnessLayer2 : AffineLayer 2 1 where
  weight := Matrix.of ![![2, -3]]
  bias := ![1]

/-- Non-vacuity witness for **Lemma 1** (`partialDeriv_realize_eq`) and **Lemma 2**
(`partialDeriv2_realize_eq`) on a concrete 2-layer `Real.tanh` network (`2 → 2 → 1`) with all
weights and biases nonzero, verifying exact closed-form 1st and 2nd partial derivatives and
confirming both are strictly nonzero at `0`. -/
theorem exists_tanh_ann_partialDeriv_witness :
    ∃ (L₁ : AffineLayer 2 2) (L₂ : AffineLayer 2 1),
      let Φ : ANN := ⟨2, 1, ANNChain.cons L₁ (ANNChain.single L₂)⟩
      Φ.inDim = 2 ∧ Φ.outDim = 1 ∧ Φ.length = 2 ∧ Φ.HasPosDims ∧
      (∀ r c, L₁.weight r c ≠ 0) ∧ (∀ r, L₁.bias r ≠ 0) ∧
      (∀ r c, L₂.weight r c ≠ 0) ∧ (∀ r, L₂.bias r ≠ 0) ∧
      (∀ x : Fin 2 → ℝ,
        let y₀ := L₁.eval x 0
        let y₁ := L₁.eval x 1
        partialDeriv 0 (Φ.realize Real.tanh) x 0 =
          2 * (1 - Real.tanh y₀ ^ 2) + 3 * (1 - Real.tanh y₁ ^ 2) ∧
        partialDeriv 1 (Φ.realize Real.tanh) x 0 =
          4 * (1 - Real.tanh y₀ ^ 2) - 9 * (1 - Real.tanh y₁ ^ 2) ∧
        partialDeriv2 0 (Φ.realize Real.tanh) x 0 =
          -4 * Real.tanh y₀ * (1 - Real.tanh y₀ ^ 2) +
            6 * Real.tanh y₁ * (1 - Real.tanh y₁ ^ 2) ∧
        partialDeriv2 1 (Φ.realize Real.tanh) x 0 =
          -16 * Real.tanh y₀ * (1 - Real.tanh y₀ ^ 2) +
            54 * Real.tanh y₁ * (1 - Real.tanh y₁ ^ 2)) ∧
      partialDeriv 0 (Φ.realize Real.tanh) 0 0 ≠ 0 ∧
      partialDeriv2 0 (Φ.realize Real.tanh) 0 0 ≠ 0 := by
  let Φ : ANN := ⟨2, 1, ANNChain.cons witnessLayer1 (ANNChain.single witnessLayer2)⟩
  have hw0 : witnessLayer1.weight *ᵥ Pi.single 0 1 = ![1, -1] := by
    ext j; fin_cases j <;> simp [witnessLayer1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hw1 : witnessLayer1.weight *ᵥ Pi.single 1 1 = ![2, 3] := by
    ext j; fin_cases j <;> simp [witnessLayer1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hall : ∀ x : Fin 2 → ℝ,
      let y₀ := witnessLayer1.eval x 0
      let y₁ := witnessLayer1.eval x 1
      partialDeriv 0 (Φ.realize Real.tanh) x 0 =
        2 * (1 - Real.tanh y₀ ^ 2) + 3 * (1 - Real.tanh y₁ ^ 2) ∧
      partialDeriv 1 (Φ.realize Real.tanh) x 0 =
        4 * (1 - Real.tanh y₀ ^ 2) - 9 * (1 - Real.tanh y₁ ^ 2) ∧
      partialDeriv2 0 (Φ.realize Real.tanh) x 0 =
        -4 * Real.tanh y₀ * (1 - Real.tanh y₀ ^ 2) +
          6 * Real.tanh y₁ * (1 - Real.tanh y₁ ^ 2) ∧
      partialDeriv2 1 (Φ.realize Real.tanh) x 0 =
        -16 * Real.tanh y₀ * (1 - Real.tanh y₀ ^ 2) +
          54 * Real.tanh y₁ * (1 - Real.tanh y₁ ^ 2) := by
    intro x
    dsimp only
    have hp0 := congrFun (partialDeriv_realize_eq'
      ⟨2, 1, ANNChain.cons witnessLayer1 (ANNChain.single witnessLayer2)⟩
      hasDerivAt_tanh_one_sub_sq 0 x) 0
    have hp1 := congrFun (partialDeriv_realize_eq'
      ⟨2, 1, ANNChain.cons witnessLayer1 (ANNChain.single witnessLayer2)⟩
      hasDerivAt_tanh_one_sub_sq 1 x) 0
    have hp20 := congrFun (partialDeriv2_realize_eq'
      ⟨2, 1, ANNChain.cons witnessLayer1 (ANNChain.single witnessLayer2)⟩
      hasDerivAt_tanh_one_sub_sq hasDerivAt_deriv_tanh 0 x) 0
    have hp21 := congrFun (partialDeriv2_realize_eq'
      ⟨2, 1, ANNChain.cons witnessLayer1 (ANNChain.single witnessLayer2)⟩
      hasDerivAt_tanh_one_sub_sq hasDerivAt_deriv_tanh 1 x) 0
    dsimp [firstDerivOut, firstDerivPost, firstDerivPostDir, secondDerivOut,
      secondDerivPost, secondDerivPostDir] at hp0 hp1 hp20 hp21
    simp only [ANNChain.preAct_zero, ANNChain.layerAt_cons_zero] at hp0 hp1 hp20 hp21
    erw [hw0] at hp0 hp20
    erw [hw1] at hp1 hp21
    erw [Matrix.mulVec_zero] at hp20 hp21
    simp only [Pi.zero_apply, mul_zero, add_zero, Matrix.mulVec, dotProduct, witnessLayer2,
      Matrix.of_apply, Matrix.cons_val_zero] at hp0 hp1 hp20 hp21
    erw [Fin.sum_univ_two] at hp0 hp1 hp20 hp21
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp0 hp1 hp20 hp21
    refine ⟨?_, ?_, ?_, ?_⟩
    · erw [hp0]; ring_nf; rfl
    · erw [hp1]; ring_nf; rfl
    · erw [hp20]; ring_nf; rfl
    · erw [hp21]; ring_nf; rfl
  refine ⟨witnessLayer1, witnessLayer2, rfl, rfl, rfl, by simp, ?_, ?_, ?_, ?_, hall, ?_, ?_⟩
  · intro r c; fin_cases r <;> fin_cases c <;> norm_num [witnessLayer1]
  · intro r; fin_cases r <;> norm_num [witnessLayer1]
  · intro r c; fin_cases r; fin_cases c <;> norm_num [witnessLayer2]
  · intro r; fin_cases r; norm_num [witnessLayer2]
  · obtain ⟨h0, -, -, -⟩ := hall 0
    have hy₀ : witnessLayer1.eval 0 0 = 1 := by rw [AffineLayer.eval_apply]; simp [witnessLayer1]
    have hy₁ : witnessLayer1.eval 0 1 = -1 := by rw [AffineLayer.eval_apply]; simp [witnessLayer1]
    rw [h0, hy₀, hy₁, Real.tanh_neg]
    have hpos : 0 < 1 - Real.tanh 1 ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
    linarith
  · obtain ⟨-, -, h20, -⟩ := hall 0
    have hy₀ : witnessLayer1.eval 0 0 = 1 := by rw [AffineLayer.eval_apply]; simp [witnessLayer1]
    have hy₁ : witnessLayer1.eval 0 1 = -1 := by rw [AffineLayer.eval_apply]; simp [witnessLayer1]
    rw [h20, hy₀, hy₁, Real.tanh_neg]
    have htanh_pos : 0 < Real.tanh 1 := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono zero_lt_one
    have hsech_pos : 0 < 1 - Real.tanh 1 ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
    nlinarith

end TanhWitness

end

end Papers.arxiv_2305_10157
