module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Derbeko, Shlomi Dolev, "PolyDNN:
   Polynomial Representation of NN for Communication-less SMPC Inference", arXiv:2104.00863,
   https://arxiv.org/abs/2104.00863. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.Convolution.Polynomial
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Single-Node Neural Network Operations as Polynomials

This module formalizes Section 3 (`\label{sec:polynomial neural network}`, `main.tex:100-182`) of
Philip Derbeko and Shlomi Dolev, *"PolyDNN: Polynomial Representation of NN for Communication-less
SMPC Inference"* (`arXiv:2104.00863`).

## Main definitions

* `Papers.arxiv_2104_00863.neuronWeightedSum` and
  `Papers.arxiv_2104_00863.neuronWeightedSumPoly`: the weighted sum
  `S = ∑ i, w i * x i - b` of a single neuron and its degree-`≤ 1` multivariate polynomial
  representation (`main.tex:112, 117-119`).
* `Papers.arxiv_2104_00863.relu`, `Papers.arxiv_2104_00863.leakyRelu`,
  `Papers.arxiv_2104_00863.leakyReluStd`, and `Papers.arxiv_2104_00863.softmax`: the common
  activation functions from `main.tex:121-128`, alongside Mathlib's `Real.sigmoid` and `Real.tanh`
  and TauCeti's `TauCeti.Neuromanifold.reluActivation` / `tanhActivation`.
* `Papers.arxiv_2104_00863.convPatch2D` and `Papers.arxiv_2104_00863.convPatch2DPoly`: the
  `n × n` 2D convolution patch dot product and its degree-`≤ 1` polynomial (`main.tex:136-137`).
* `Papers.arxiv_2104_00863.scaledMeanPool`, `Papers.arxiv_2104_00863.meanPool`,
  `Papers.arxiv_2104_00863.lpPool`, `Papers.arxiv_2104_00863.quadMaxApprox`,
  `Papers.arxiv_2104_00863.maxQuadraticExact`, and `Papers.arxiv_2104_00863.chainMax`:
  mean pooling, the `L^d` max-pooling limit (`eq:general approximation`, `main.tex:146-150`),
  the quadratic formula (`eq:quadratix approximation`, `main.tex:153-156`) and its exact repair,
  and chained binary `max` (`main.tex:171`).

## Main results

* `Papers.arxiv_2104_00863.eval_neuronWeightedSumPoly`,
  `Papers.arxiv_2104_00863.totalDegree_neuronWeightedSumPoly_le`, and
  `Papers.arxiv_2104_00863.totalDegree_neuronWeightedSumPoly_eq_one`: exact representation of the
  weighted sum as a degree-`1` polynomial (`main.tex:119`).
* `Papers.arxiv_2104_00863.sigmoid_eq_div` and `Papers.arxiv_2104_00863.tanh_eq_exp_ratio`:
  verification that `Real.sigmoid` and `Real.tanh` match the formulas in `main.tex:125-126`.
* `Papers.arxiv_2104_00863.exists_poly_approx_relu`, `exists_poly_approx_leakyRelu`,
  `exists_poly_approx_sigmoid`, and `exists_poly_approx_tanh`: uniform polynomial approximation of
  every common univariate activation on any compact interval (`main.tex:129, 186`).
* `Papers.arxiv_2104_00863.lpPool_one` and `Papers.arxiv_2104_00863.tendsto_lpPool_max`:
  `d = 1` reduces Equation (1) to scaled mean pooling, and for nonnegative inputs `lpPool x d`
  converges to `max_i x_i` as `d → ∞`, together with `lpPool_not_tendsto_max_of_neg` showing the
  nonnegativity requirement (`main.tex:146-150`).
* `Papers.arxiv_2104_00863.quadMaxApprox_eq`, `quadMaxApprox_counterexample`, and
  `maxQuadraticExact_eq_max`: exact analysis of Equation (2) (`m'(x, y) = max x y + |x - y| / 2`,
  which omits the factor `1/2` on `((x - y)^2)^(1/2)`) together with the repaired exact identity
  (`main.tex:153-156`).
* `Papers.arxiv_2104_00863.chainMax_eq_sup'`: right-chaining binary `max` recovers `k`-ary
  `max` (`main.tex:171`).
-/

public section

namespace Papers.arxiv_2104_00863

open MvPolynomial

/-! ### Weighted Sum of a Single Neuron (`main.tex:105-119`) -/

section WeightedSum

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The weighted sum of a single neuron with inputs `x`, weights `w`, and bias `b`:
`S = ∑ i, w i * x i - b` (`main.tex:112, 117`). -/
def neuronWeightedSum (w x : Fin n → R) (b : R) : R :=
  (∑ i : Fin n, w i * x i) - b

/-- The multivariate polynomial representing a single neuron's weighted sum
`∑ i, w i * X i - b` (`main.tex:119`). -/
noncomputable def neuronWeightedSumPoly (w : Fin n → R) (b : R) : MvPolynomial (Fin n) R :=
  (∑ i : Fin n, C (w i) * X i) - C b

/-- Evaluating `neuronWeightedSumPoly w b` at `x` recovers `neuronWeightedSum w x b`. -/
@[simp]
theorem eval_neuronWeightedSumPoly (w x : Fin n → R) (b : R) :
    eval x (neuronWeightedSumPoly w b) = neuronWeightedSum w x b := by
  simp [neuronWeightedSumPoly, neuronWeightedSum]

/-- The weighted-sum polynomial of a single neuron has total degree at most `1`
(`main.tex:119`). -/
theorem totalDegree_neuronWeightedSumPoly_le (w : Fin n → R) (b : R) :
    (neuronWeightedSumPoly w b).totalDegree ≤ 1 := by
  rw [neuronWeightedSumPoly, sub_eq_add_neg]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine totalDegree_finsetSum_le fun i _ => ?_
    have hX : (X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
      simpa [X] using totalDegree_monomial_le (R := R) (s := Finsupp.single i 1) (c := (1 : R))
    exact (totalDegree_mul _ _).trans (by simpa [totalDegree_C] using hX)
  · rw [totalDegree_neg, totalDegree_C]
    exact Nat.zero_le 1

/-- If at least one neuron weight is nonzero, the weighted-sum polynomial has exact total
degree `1` (`main.tex:119`). -/
theorem totalDegree_neuronWeightedSumPoly_eq_one {w : Fin n → R} {b : R}
    {i₀ : Fin n} (hw : w i₀ ≠ 0) :
    (neuronWeightedSumPoly w b).totalDegree = 1 := by
  apply le_antisymm (totalDegree_neuronWeightedSumPoly_le w b)
  have hcoeff : (neuronWeightedSumPoly w b).coeff (Finsupp.single i₀ 1) = w i₀ := by
    rw [neuronWeightedSumPoly, coeff_sub, coeff_sum]
    have hne0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i₀ 1 := by
      intro heq
      have h1 : (0 : Fin n →₀ ℕ) i₀ = (Finsupp.single i₀ 1) i₀ :=
        congrFun (congrArg DFunLike.coe heq) i₀
      simp at h1
    have hC : (C b : MvPolynomial (Fin n) R).coeff (Finsupp.single i₀ 1) = 0 := by
      rw [coeff_C, ite_eq_right_iff]
      intro h; exact absurd h hne0
    rw [hC, sub_zero, Finset.sum_eq_single i₀]
    · simp [coeff_C_mul, coeff_X]
    · intro j _ hj
      have hne : Finsupp.single j 1 ≠ Finsupp.single i₀ 1 := by
        intro heq
        have h1 : (Finsupp.single j 1) j = (Finsupp.single i₀ 1) j :=
          congrFun (congrArg DFunLike.coe heq) j
        simp [hj] at h1
      simp [coeff_C_mul, coeff_X, hne]
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀
  have hmem : Finsupp.single i₀ 1 ∈ (neuronWeightedSumPoly w b).support := by
    rw [mem_support_iff, hcoeff]
    exact hw
  have hdeg := le_totalDegree hmem
  simpa using hdeg

end WeightedSum

/-! ### Common Activation Functions & Uniform Polynomial Approximation (`main.tex:121-135`) -/

section Activations

/-- Rectified Linear Unit activation `ReLu(x) = max 0 x` (`main.tex:123`). -/
def relu (x : ℝ) : ℝ := max 0 x

/-- `relu` agrees coordinatewise with `TauCeti.Neuromanifold.reluActivation`. -/
theorem relu_eq_tauCeti {ι : Type*} (x : ι → ℝ) (i : ι) :
    relu (x i) = TauCeti.Neuromanifold.reluActivation PUnit.unit x i := by
  rw [relu, TauCeti.Neuromanifold.reluActivation_apply]

/-- Parametric Leaky ReLU activation with negative slope `α` (`main.tex:124`). -/
noncomputable def leakyRelu (α x : ℝ) : ℝ := if x ≤ 0 then α * x else x

/-- Standard Leaky ReLU with negative slope `0.01 = 1 / 100` (`main.tex:124`). -/
noncomputable def leakyReluStd (x : ℝ) : ℝ := leakyRelu (1 / 100) x

/-- `leakyRelu α` agrees with `α * x` for `x ≤ 0`. -/
theorem leakyRelu_of_nonpos {α x : ℝ} (hx : x ≤ 0) : leakyRelu α x = α * x := by
  simp [leakyRelu, hx]

/-- `leakyRelu α` agrees with `x` for `0 < x`. -/
theorem leakyRelu_of_pos {α x : ℝ} (hx : 0 < x) : leakyRelu α x = x := by
  simp [leakyRelu, not_le.mpr hx]

/-- `leakyRelu 0` coincides with `relu`. -/
theorem leakyRelu_zero_eq_relu (x : ℝ) : leakyRelu 0 x = relu x := by
  unfold leakyRelu relu
  by_cases hx : x ≤ 0
  · simp [hx]
  · push Not at hx
    simp [not_le.mpr hx, max_eq_right hx.le]

/-- `relu` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_relu : Continuous relu :=
  continuous_const.max continuous_id

/-- `leakyRelu α` is continuous on `ℝ` for every slope `α : ℝ`. -/
@[fun_prop]
theorem continuous_leakyRelu (α : ℝ) : Continuous (leakyRelu α) := by
  have hEq : leakyRelu α = fun x => if x ≤ 0 then α * x else x := rfl
  rw [hEq]
  refine Continuous.if_le (continuous_const.mul continuous_id) continuous_id
    continuous_id continuous_const fun x hx => ?_
  simp [hx]

/-- `leakyReluStd` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_leakyReluStd : Continuous leakyReluStd :=
  continuous_leakyRelu (1 / 100)

/-- Mathlib's `Real.sigmoid` matches the paper's formula `1 / (1 + e^(-x))` (`main.tex:125`). -/
theorem sigmoid_eq_div (x : ℝ) : Real.sigmoid x = 1 / (1 + Real.exp (-x)) := by
  rw [Real.sigmoid_def, one_div]

/-- Mathlib's `Real.tanh` matches the paper's formula `(e^(2x) - 1) / (e^(2x) + 1)`
(`main.tex:126`), and agrees coordinatewise with `TauCeti.Neuromanifold.tanhActivation`. -/
theorem tanh_eq_exp_ratio (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hmul : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [hmul, hneg]
  field_simp [hpos.ne']

/-- Coordinatewise agreement between `Real.tanh` and `TauCeti.Neuromanifold.tanhActivation`. -/
theorem tanh_eq_tauCeti {ι : Type*} (x : ι → ℝ) (i : ι) :
    Real.tanh (x i) = TauCeti.Neuromanifold.tanhActivation PUnit.unit x i := by
  rw [TauCeti.Neuromanifold.tanhActivation_apply]

/-- SoftMax activation `σ(x)_i = exp(x_i) / ∑_j exp(x_j)` (`main.tex:127`). -/
noncomputable def softmax {k : ℕ} (x : Fin k → ℝ) (i : Fin k) : ℝ :=
  Real.exp (x i) / ∑ j : Fin k, Real.exp (x j)

/-- The softmax denominator is strictly positive whenever `k > 0`. -/
private theorem softmax_denom_pos {k : ℕ} [NeZero k] (x : Fin k → ℝ) :
    0 < ∑ j : Fin k, Real.exp (x j) :=
  Finset.sum_pos (fun j _ => Real.exp_pos (x j)) Finset.univ_nonempty

/-- Every softmax output is strictly positive whenever `k > 0`. -/
theorem softmax_pos {k : ℕ} [NeZero k] (x : Fin k → ℝ) (i : Fin k) :
    0 < softmax x i :=
  div_pos (Real.exp_pos (x i)) (softmax_denom_pos x)

/-- Softmax outputs form a probability distribution (sum to `1`) whenever `k > 0`. -/
theorem sum_softmax_eq_one {k : ℕ} [NeZero k] (x : Fin k → ℝ) :
    ∑ i : Fin k, softmax x i = 1 := by
  simp only [softmax, ← Finset.sum_div]
  exact div_self (softmax_denom_pos x).ne'

/-- Softmax is invariant under adding a constant shift to all logits. -/
theorem softmax_add_const {k : ℕ} (x : Fin k → ℝ) (c : ℝ) (i : Fin k) :
    softmax (fun j => x j + c) i = softmax x i := by
  simp only [softmax, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos c).ne'

/-- Each coordinate of `softmax` is continuous on `Fin k → ℝ` whenever `k > 0`. -/
@[fun_prop]
theorem continuous_softmax {k : ℕ} [NeZero k] (i : Fin k) :
    Continuous (fun x : Fin k → ℝ => softmax x i) := by
  unfold softmax
  refine Continuous.div ?_ ?_ (fun x => (softmax_denom_pos x).ne')
  · exact Real.continuous_exp.comp (continuous_apply i)
  · exact continuous_finsetSum Finset.univ fun j _ =>
      Real.continuous_exp.comp (continuous_apply j)

/-- Any continuous univariate activation function can be uniformly approximated on any compact
interval `[a, b]` by a real polynomial (`main.tex:129, 186`). -/
theorem exists_poly_approx_of_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (a b ε : ℝ) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Set.Icc a b, |p.eval x - f x| < ε :=
  exists_polynomial_near_of_continuousOn a b f hf.continuousOn ε hε

/-- Uniform polynomial approximation of `ReLu` on any compact interval `[a, b]`
(`main.tex:123, 129`). -/
theorem exists_poly_approx_relu (a b ε : ℝ) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Set.Icc a b, |p.eval x - relu x| < ε :=
  exists_poly_approx_of_continuous relu continuous_relu a b ε hε

/-- Uniform polynomial approximation of Leaky ReLU on any compact interval `[a, b]`
(`main.tex:124, 129`). -/
theorem exists_poly_approx_leakyRelu (α a b ε : ℝ) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Set.Icc a b, |p.eval x - leakyRelu α x| < ε :=
  exists_poly_approx_of_continuous (leakyRelu α) (continuous_leakyRelu α) a b ε hε

/-- Uniform polynomial approximation of Sigmoid on any compact interval `[a, b]`
(`main.tex:125, 129`). -/
theorem exists_poly_approx_sigmoid (a b ε : ℝ) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Set.Icc a b, |p.eval x - Real.sigmoid x| < ε :=
  exists_poly_approx_of_continuous Real.sigmoid continuous_sigmoid a b ε hε

/-- Uniform polynomial approximation of `tanh` on any compact interval `[a, b]`
(`main.tex:126, 129`). -/
theorem exists_poly_approx_tanh (a b ε : ℝ) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Set.Icc a b, |p.eval x - Real.tanh x| < ε :=
  exists_poly_approx_of_continuous Real.tanh
    (by
      have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
      rw [h]
      exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne')
    a b ε hε

end Activations

/-! ### Convolution Layer (`main.tex:136-137`) -/

section Convolution

variable {R : Type*} [CommRing R]

/-- A 2D `n × n` convolution patch dot product (`main.tex:137`). -/
def convPatch2D {n : ℕ} (kernel img : Fin n → Fin n → R) : R :=
  ∑ r : Fin n, ∑ c : Fin n, kernel r c * img r c

/-- The multivariate polynomial representing a 2D `n × n` convolution patch dot product
(`main.tex:137`). -/
noncomputable def convPatch2DPoly {n : ℕ} (kernel : Fin n → Fin n → R) :
    MvPolynomial (Fin n × Fin n) R :=
  ∑ rc : Fin n × Fin n, C (kernel rc.1 rc.2) * X rc

/-- Evaluating `convPatch2DPoly kernel` on flattened pixel values recovers `convPatch2D`. -/
@[simp]
theorem eval_convPatch2DPoly {n : ℕ} (kernel img : Fin n → Fin n → R) :
    eval (Function.uncurry img) (convPatch2DPoly kernel) = convPatch2D kernel img := by
  simp only [convPatch2DPoly, convPatch2D, map_sum, map_mul, eval_C, eval_X,
    Function.uncurry_apply_pair, Fintype.sum_prod_type]

/-- A 2D convolution patch polynomial has total degree at most `1` (`main.tex:137`). -/
theorem totalDegree_convPatch2DPoly_le {n : ℕ} (kernel : Fin n → Fin n → R) :
    (convPatch2DPoly kernel).totalDegree ≤ 1 := by
  rw [convPatch2DPoly]
  refine totalDegree_finsetSum_le fun rc _ => ?_
  have hX : (X rc : MvPolynomial (Fin n × Fin n) R).totalDegree ≤ 1 := by
    simpa [X] using totalDegree_monomial_le (R := R) (s := Finsupp.single rc 1) (c := (1 : R))
  exact (totalDegree_mul _ _).trans (by simpa [totalDegree_C] using hX)

/-- Upstream recall (`ConvolutionSpec.polynomialRealization_polynomialRealize`):
any multi-layer 1D convolutional network with polynomial hidden activations is realized jointly by
a multivariate polynomial (`main.tex:136-137, 248-257`). -/
theorem convolutionSpec_polynomialRealize {K : Type*} [CommSemiring K] {L : ℕ}
    (A : TauCeti.Neuromanifold.ConvolutionSpec K L) (q : Fin (L - 1) → Polynomial K)
    (hq : ∀ j t, A.activation j t = (q j).eval t) :
    TauCeti.Neuromanifold.polynomialRealization (A.polynomialRealize q) =
      A.realize ∘ A.parameterEquiv :=
  A.polynomialRealization_polynomialRealize q hq

end Convolution

/-! ### Max and Mean Pooling (`main.tex:139-174`) -/

section Pooling

/-- Scaled mean pooling (sum without dividing by `n`, `main.tex:142, 150`). -/
def scaledMeanPool {R : Type*} [AddCommMonoid R] {n : ℕ} (x : Fin n → R) : R :=
  ∑ i : Fin n, x i

/-- Mean pooling `(∑ i, x i) / n` (`main.tex:140-142`). -/
noncomputable def meanPool {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / n

/-- The multivariate polynomial representing scaled mean pooling (`main.tex:142`). -/
noncomputable def scaledMeanPoolPoly {R : Type*} [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin n) R :=
  ∑ i : Fin n, X i

/-- Evaluating `scaledMeanPoolPoly n` recovers `scaledMeanPool`. -/
@[simp]
theorem eval_scaledMeanPoolPoly {R : Type*} [CommSemiring R] {n : ℕ} (x : Fin n → R) :
    eval x (scaledMeanPoolPoly n) = scaledMeanPool x := by
  simp [scaledMeanPoolPoly, scaledMeanPool]

/-- `scaledMeanPoolPoly n` has total degree at most `1`. -/
theorem totalDegree_scaledMeanPoolPoly_le {R : Type*} [CommSemiring R] (n : ℕ) :
    (scaledMeanPoolPoly (R := R) n).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun i _ => by
    simpa [X] using totalDegree_monomial_le (R := R) (s := Finsupp.single i 1) (c := (1 : R))

/-- The `L^d` pooling approximation `(∑ i, x_i^d)^(1/d)` from Equation (1)
(`\label{eq:general approximation}`, `main.tex:147`). -/
noncomputable def lpPool {n : ℕ} (x : Fin n → ℝ) (d : ℕ) : ℝ :=
  (∑ i : Fin n, x i ^ d) ^ ((d : ℝ)⁻¹)

/-- When `d = 1`, Equation (1) reduces to scaled mean pooling (`main.tex:150`). -/
theorem lpPool_one {n : ℕ} (x : Fin n → ℝ) : lpPool x 1 = scaledMeanPool x := by
  simp [lpPool, scaledMeanPool]

/-- **Equation (1) (`eq:general approximation`, `main.tex:146-149`)**: for nonempty nonnegative
inputs `x : Fin n → ℝ` (`∀ i, 0 ≤ x i`), the `L^d` pooling functional `(∑ i, x_i^d)^(1/d)`
converges to `max_i x_i` as `d → ∞`. -/
theorem tendsto_lpPool_max {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Filter.Tendsto (lpPool x) Filter.atTop
      (nhds (Finset.univ.sup' Finset.univ_nonempty x)) := by
  set M := Finset.univ.sup' Finset.univ_nonempty x
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin n)
    exact (hx i₀).trans (Finset.le_sup' x hi₀)
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · have hx0 : ∀ i, x i = 0 := fun i =>
      le_antisymm ((Finset.le_sup' x (Finset.mem_univ i)).trans hM0.symm.le) (hx i)
    rw [← hM0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hd0 : ((d : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    simp only [lpPool, hx0, zero_pow (by omega : d ≠ 0), Finset.sum_const_zero,
      Real.zero_rpow hd0]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    have hupper_tendsto :
        Filter.Tendsto (fun d : ℕ => (n : ℝ) ^ ((d : ℝ)⁻¹) * M) Filter.atTop (nhds M) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have hinv : Filter.Tendsto (fun d : ℕ => ((d : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hrpow : Filter.Tendsto (fun d : ℕ => (n : ℝ) ^ ((d : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
        simpa only [Function.comp_def, Real.rpow_zero] using
          (Real.continuousAt_const_rpow hn_pos.ne').tendsto.comp hinv
      simpa [one_mul] using hrpow.mul_const M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hsum_ge : M ^ d ≤ ∑ i : Fin n, x i ^ d := by
        rw [show M = x i₀ from hi₀]
        exact Finset.single_le_sum (fun i _ => pow_nonneg (hx i) d) (Finset.mem_univ i₀)
      have hpow_ge := Real.rpow_le_rpow (pow_nonneg hM_nonneg d) hsum_ge (inv_nonneg.mpr hd_pos.le)
      have hM_rpow : (M ^ d) ^ ((d : ℝ)⁻¹) = M := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nonneg, mul_inv_cancel₀ hd_pos.ne',
          Real.rpow_one]
      simpa only [lpPool, hM_rpow] using hpow_ge
    · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hsum_nonneg : 0 ≤ ∑ i : Fin n, x i ^ d :=
        Finset.sum_nonneg fun i _ => pow_nonneg (hx i) d
      have hsum_le : ∑ i : Fin n, x i ^ d ≤ (n : ℝ) * M ^ d := by
        calc ∑ i : Fin n, x i ^ d
            ≤ ∑ _i : Fin n, M ^ d :=
              Finset.sum_le_sum fun i _ =>
                pow_le_pow_left₀ (hx i) (Finset.le_sup' x (Finset.mem_univ i)) d
          _ = (n : ℝ) * M ^ d := by simp
      have hpow_le := Real.rpow_le_rpow hsum_nonneg hsum_le (inv_nonneg.mpr hd_pos.le)
      have hprod : ((n : ℝ) * M ^ d) ^ ((d : ℝ)⁻¹) = (n : ℝ) ^ ((d : ℝ)⁻¹) * M := by
        rw [Real.mul_rpow (Nat.cast_nonneg n) (pow_nonneg hM_nonneg d),
          ← Real.rpow_natCast, ← Real.rpow_mul hM_nonneg, mul_inv_cancel₀ hd_pos.ne',
          Real.rpow_one]
      simpa only [lpPool, hprod] using hpow_le

/-- **Formalization note on Equation (1) (`main.tex:147`)**: nonnegativity of the inputs is
necessary; for `x = ![0, -2]`, the maximum is `0`, whereas along even degrees `d = 2 (k + 1)`
we have `lpPool x d = 2`, so `lpPool x` does not converge to `max x`. -/
theorem lpPool_not_tendsto_max_of_neg :
    let x : Fin 2 → ℝ := ![0, -2]
    Finset.univ.sup' Finset.univ_nonempty x = 0 ∧
      ¬ Filter.Tendsto (lpPool x) Filter.atTop
          (nhds (Finset.univ.sup' Finset.univ_nonempty x)) := by
  intro x
  have hsup : Finset.univ.sup' Finset.univ_nonempty x = 0 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      fin_cases i <;> norm_num [x]
    · exact Finset.le_sup' (f := x) (Finset.mem_univ (0 : Fin 2))
  refine ⟨hsup, ?_⟩
  rw [hsup]
  intro htend
  have hsub : Filter.Tendsto (fun k : ℕ => 2 * (k + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ 2 * (k + 1)) Filter.tendsto_id
  have hcomp : Filter.Tendsto (fun k : ℕ => lpPool x (2 * (k + 1))) Filter.atTop (nhds 0) :=
    htend.comp hsub
  have hconst : ∀ k : ℕ, lpPool x (2 * (k + 1)) = 2 := by
    intro k
    have hd_pos : (0 : ℝ) < (2 * (k + 1) : ℕ) := by positivity
    have hsum : ∑ i : Fin 2, x i ^ (2 * (k + 1)) = (2 : ℝ) ^ (2 * (k + 1)) := by
      rw [Fin.sum_univ_two]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_pow (by omega : 2 * (k + 1) ≠ 0), zero_add, pow_mul]
      norm_num
    rw [lpPool, hsum, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_inv_cancel₀ hd_pos.ne', Real.rpow_one]
  have h2 : Filter.Tendsto (fun _ : ℕ => (2 : ℝ)) Filter.atTop (nhds 0) :=
    hcomp.congr hconst
  have hEq : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h2
  norm_num at hEq

/-- The literal formula printed in Equation (2) (`\label{eq:quadratix approximation}`,
`main.tex:154`): `m'(x, y) = (x + y) / 2 + ((x - y)^2)^(1/2)`. -/
noncomputable def quadMaxApprox (x y : ℝ) : ℝ :=
  (x + y) / 2 + Real.sqrt ((x - y) ^ 2)

/-- Exact closed form for Equation (2) (`main.tex:154`): because the factor `1/2` is omitted on
`((x - y)^2)^(1/2) = |x - y|`, `quadMaxApprox x y` exceeds `max x y` by `|x - y| / 2`. -/
theorem quadMaxApprox_eq (x y : ℝ) :
    quadMaxApprox x y = max x y + |x - y| / 2 := by
  rw [quadMaxApprox, Real.sqrt_sq_eq_abs, max_def]
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · push Not at h
    rw [abs_of_pos (sub_pos.mpr h)]
    ring

/-- Equation (2) (`main.tex:154`) equals `max x y` if and only if `x = y`. -/
theorem quadMaxApprox_eq_max_iff (x y : ℝ) :
    quadMaxApprox x y = max x y ↔ x = y := by
  rw [quadMaxApprox_eq]
  constructor
  · intro h
    have habs : |x - y| = 0 := by linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · intro h
    simp [h]

/-- Concrete witness showing Equation (2) (`main.tex:154`) overshoots `max`:
`m'(1, 0) = 3 / 2 ≠ 1 = max 1 0`. -/
theorem quadMaxApprox_counterexample :
    quadMaxApprox 1 0 = 3 / 2 ∧ max (1 : ℝ) 0 = 1 ∧ quadMaxApprox 1 0 ≠ max (1 : ℝ) 0 := by
  rw [quadMaxApprox_eq]
  norm_num

/-- Repaired quadratic identity for `max(x, y)` restoring the factor `1/2` on
`((x - y)^2)^(1/2)` (`main.tex:154`). -/
noncomputable def maxQuadraticExact (x y : ℝ) : ℝ :=
  (x + y) / 2 + Real.sqrt ((x - y) ^ 2) / 2

/-- The repaired quadratic identity equals `max x y` identically on `ℝ × ℝ`. -/
theorem maxQuadraticExact_eq_max (x y : ℝ) :
    maxQuadraticExact x y = max x y := by
  rw [maxQuadraticExact, Real.sqrt_sq_eq_abs, max_def]
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · push Not at h
    rw [abs_of_pos (sub_pos.mpr h)]
    ring

/-- Right-chained binary `max` over `k + 1` inputs:
`max(x_1, max(x_2, ..., max(x_k, x_{k+1})))` (`main.tex:171`). -/
def chainMax {α : Type*} [LinearOrder α] : (k : ℕ) → (Fin (k + 1) → α) → α
  | 0, x => x 0
  | k + 1, x => max (x 0) (chainMax k (Fin.tail x))

/-- Chaining binary `max` reproduces the `k + 1`-ary maximum (`main.tex:171`). -/
theorem chainMax_eq_sup' {α : Type*} [LinearOrder α] :
    ∀ (k : ℕ) (x : Fin (k + 1) → α),
      chainMax k x = Finset.univ.sup' Finset.univ_nonempty x
  | 0, x => by
    simp [chainMax]
  | k + 1, x => by
    rw [chainMax, chainMax_eq_sup' k (Fin.tail x)]
    apply le_antisymm
    · refine max_le (Finset.le_sup' x (Finset.mem_univ 0)) ?_
      refine Finset.sup'_le _ _ fun i _ => ?_
      exact Finset.le_sup' x (Finset.mem_univ i.succ)
    · refine Finset.sup'_le _ _ fun i _ => ?_
      refine Fin.cases (le_max_left _ _) (fun j => ?_) i
      exact le_max_of_le_right (Finset.le_sup' (Fin.tail x) (Finset.mem_univ j))

end Pooling

end Papers.arxiv_2104_00863
