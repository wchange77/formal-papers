module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Thompson, Miles McCrory,
   "Uncertainty propagation through trained multi-layer perceptrons: Exact analytical results",
   arXiv:2601.16830 (v1), https://arxiv.org/abs/2601.16830. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.RectifiedGaussian.Bivariate
public import PaperLib.Probability.Distributions.RectifiedGaussian.Univariate

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Single-Hidden-Layer ReLU MLP Architecture and Affine Propagation (§3–§4)

## Source correspondence
- Source file: `paper.tex` (`arXiv:2601.16830v1`)
- Section 3 (`\label{architecture}`, lines 74–130), Figure 1
- Section 4 (`\label{analytical_results}`, lines 131–141): affine layer uncertainty propagation and
  rectified hidden-layer mean vector `γ` and covariance matrix `Γ`

## Main definitions
- `Papers.arxiv_2601_16830.relu`: the univariate ReLU activation `ReLU(x) = max(x, 0)`.
- `Papers.arxiv_2601_16830.reluVec`: componentwise ReLU activation `W ↦ W_+` on
  `EuclideanSpace ℝ (Fin p)`.
- `Papers.arxiv_2601_16830.SingleHiddenLayerMLP`: a trained single-hidden-layer MLP with input
  dimension `m`, hidden layer width `p`, weight matrix `A : Matrix (Fin m) (Fin p) ℝ`, hidden bias
  `c : EuclideanSpace ℝ (Fin p)`, output weight vector `β : EuclideanSpace ℝ (Fin p)`, and output
  bias `d : ℝ`.
- `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.hiddenPreActivation`: first affine layer
  `W = A^T V + c`.
- `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.hiddenActivation`: hidden ReLU layer `X = W_+`.
- `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.outputFromHidden`: second affine layer
  `Y = β^T X + d`.
- `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.eval`: end-to-end MLP map
  `V ↦ β^T (A^T V + c)_+ + d`.
- `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.W`, `.X`, `.Y`: propagated random variables on a
  probability space `(Ω, P)` induced by an input random vector `V : Ω → EuclideanSpace ℝ (Fin m)`.
- `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.hiddenMean`, `.hiddenCov`: pre-activation mean
  `μ = A^T λ + c` and covariance `Σ = A^T Λ A`.
- `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.hiddenRectifiedMean`, `.hiddenRectifiedCov`:
  rectified hidden-layer mean vector `γ_i = 𝔼[X_i]` and covariance matrix
  `Γ_{ij} = Cov(X_i, X_j) = 𝔼[X_i X_j] - γ_i γ_j`.

## Main results
- `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.hasLaw_W`: if `V ~ N(λ, Λ)` with `Λ` positive
  semidefinite, then `W = A^T V + c ~ N(A^T λ + c, A^T Λ A)` (§4, line 136).
- `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.hiddenRectifiedCov_diag`,
  `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.hiddenRectifiedCov_apply`:
  `Γ_{ii} = 𝔼[X_i^2] - γ_i^2` and `Γ_{ij} = 𝔼[X_i X_j] - γ_i γ_j` (§4, lines 139–140).
- `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.integral_Y_of_hasLaw_W`,
  `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.integral_Y`:
  `𝔼[Y] = β^T γ + d` (§4, line 136).
- `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.variance_Y_of_hasLaw_W`,
  `Papers.arxiv_2601_16830.SingleHiddenLayerMLP.variance_Y`:
  `Var(Y) = β^T Γ β` (§4, line 136).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2601_16830

/-! ### 1. ReLU Activation Function (§3, line 76) -/

/-- The univariate ReLU activation function `ReLU(x) := max(x, 0)`. -/
noncomputable def relu (x : ℝ) : ℝ :=
  max x 0

theorem relu_def (x : ℝ) : relu x = max x 0 :=
  rfl

@[simp]
theorem relu_zero : relu 0 = 0 := by
  simp [relu]

theorem relu_nonneg (x : ℝ) : 0 ≤ relu x :=
  le_max_right x 0

theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x :=
  max_eq_left hx

theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 :=
  max_eq_right hx

@[fun_prop]
theorem continuous_relu : Continuous relu :=
  continuous_id.max continuous_const

@[fun_prop]
theorem measurable_relu : Measurable relu :=
  continuous_relu.measurable

/-- Componentwise ReLU activation `W ↦ W_+` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def reluVec {p : ℕ} (w : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i ↦ relu (w i)

@[simp]
theorem reluVec_apply {p : ℕ} (w : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    reluVec w i = max (w i) 0 :=
  rfl

@[fun_prop]
theorem continuous_reluVec {p : ℕ} :
    Continuous (reluVec : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) := by
  unfold reluVec
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ continuous_relu.comp (PiLp.continuous_apply 2 _ i))

@[fun_prop]
theorem measurable_reluVec {p : ℕ} :
    Measurable (reluVec : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :=
  continuous_reluVec.measurable

/-! ### 2. Single-Hidden-Layer ReLU MLP Architecture (§3, Figure 1 `\label{fig:perceptron}`) -/

/-- A trained single-hidden-layer multi-layer perceptron (MLP) with `m` inputs, `p` hidden units,
ReLU hidden activation, and scalar regression output:
- `A : Matrix (Fin m) (Fin p) ℝ`: first-layer weight matrix (`W = A^T V + c ∈ ℝ^p`)
- `c : EuclideanSpace ℝ (Fin p)`: hidden-layer bias vector (`c ∈ ℝ^p`)
- `β : EuclideanSpace ℝ (Fin p)`: output-layer weight vector (`Y = β^T X + d ∈ ℝ`)
- `d : ℝ`: output-layer bias scalar (`d ∈ ℝ`). -/
@[ext]
structure SingleHiddenLayerMLP (m p : ℕ) where
  /-- First-layer weight matrix `A ∈ ℝ^{m × p}`. -/
  A : Matrix (Fin m) (Fin p) ℝ
  /-- Hidden-layer bias vector `c ∈ ℝ^p`. -/
  c : EuclideanSpace ℝ (Fin p)
  /-- Output-layer weight vector `β ∈ ℝ^p`. -/
  β : EuclideanSpace ℝ (Fin p)
  /-- Output-layer scalar bias `d ∈ ℝ`. -/
  d : ℝ

namespace SingleHiddenLayerMLP

variable {m p : ℕ} (net : SingleHiddenLayerMLP m p)

/-- First affine layer `W = A^T V + c ∈ ℝ^p`. -/
noncomputable def hiddenPreActivation (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin p) :=
  net.A.transpose.toEuclideanLin v + net.c

@[simp]
theorem hiddenPreActivation_apply (v : EuclideanSpace ℝ (Fin m)) (i : Fin p) :
    net.hiddenPreActivation v i = ∑ k : Fin m, net.A k i * v k + net.c i := by
  simp [hiddenPreActivation, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Hidden ReLU activation layer `X = W_+ = (A^T V + c)_+ ∈ ℝ^p`. -/
noncomputable def hiddenActivation (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin p) :=
  reluVec (net.hiddenPreActivation v)

@[simp]
theorem hiddenActivation_apply (v : EuclideanSpace ℝ (Fin m)) (i : Fin p) :
    net.hiddenActivation v i = max (net.hiddenPreActivation v i) 0 :=
  rfl

/-- Second affine layer `Y = β^T X + d ∈ ℝ` mapping hidden activations `X ∈ ℝ^p` to the scalar
output. -/
noncomputable def outputFromHidden (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ⟪net.β, x⟫ + net.d

theorem outputFromHidden_eq_sum (x : EuclideanSpace ℝ (Fin p)) :
    net.outputFromHidden x = (∑ i : Fin p, net.β i * x i) + net.d := by
  unfold outputFromHidden
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (net.β i)

/-- End-to-end evaluation `Y = β^T (A^T V + c)_+ + d` of the single-hidden-layer ReLU MLP. -/
noncomputable def eval (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  net.outputFromHidden (net.hiddenActivation v)

theorem eval_eq_sum (v : EuclideanSpace ℝ (Fin m)) :
    net.eval v = (∑ i : Fin p, net.β i * max (net.hiddenPreActivation v i) 0) + net.d :=
  net.outputFromHidden_eq_sum (net.hiddenActivation v)

/-! ### 3. Random Variable Propagation and Hidden-Layer Moments (§4, lines 131–141) -/

variable {Ω : Type*}

/-- Hidden pre-activation random vector `W(ω) = A^T V(ω) + c`. -/
noncomputable def W (V : Ω → EuclideanSpace ℝ (Fin m)) : Ω → EuclideanSpace ℝ (Fin p) :=
  fun ω ↦ net.hiddenPreActivation (V ω)

/-- Rectified hidden activation random vector `X(ω) = W(ω)_+`. -/
noncomputable def X (V : Ω → EuclideanSpace ℝ (Fin m)) : Ω → EuclideanSpace ℝ (Fin p) :=
  fun ω ↦ net.hiddenActivation (V ω)

/-- Scalar output random variable `Y(ω) = β^T X(ω) + d`. -/
noncomputable def Y (V : Ω → EuclideanSpace ℝ (Fin m)) : Ω → ℝ :=
  fun ω ↦ net.eval (V ω)

@[simp]
theorem X_apply (V : Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) (i : Fin p) :
    net.X V ω i = max (net.W V ω i) 0 :=
  rfl

theorem Y_apply (V : Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    net.Y V ω = ⟪net.β, net.X V ω⟫ + net.d :=
  rfl

theorem Y_eq_sum (V : Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    net.Y V ω = (∑ i : Fin p, net.β i * max (net.W V ω i) 0) + net.d :=
  net.eval_eq_sum (V ω)

/-- Pre-activation mean vector `μ := A^T λ + c` for input mean `λ ∈ ℝ^m`. -/
noncomputable def hiddenMean (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin p) :=
  net.A.transpose.toEuclideanLin lam + net.c

@[simp]
theorem hiddenMean_apply (lam : EuclideanSpace ℝ (Fin m)) (i : Fin p) :
    net.hiddenMean lam i = ∑ k : Fin m, net.A k i * lam k + net.c i :=
  net.hiddenPreActivation_apply lam i

/-- Pre-activation covariance matrix `Σ := A^T Λ A` for input covariance `Λ ∈ ℝ^{m × m}`. -/
noncomputable def hiddenCov (Lam : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  net.A.transpose * Lam * net.A

theorem hiddenCov_def (Lam : Matrix (Fin m) (Fin m) ℝ) :
    net.hiddenCov Lam = net.A.transpose * Lam * net.A :=
  rfl

/-- If the input covariance matrix `Λ` is positive semidefinite, then the hidden pre-activation
covariance matrix `Σ = A^T Λ A` is positive semidefinite. -/
theorem posSemidef_hiddenCov {Lam : Matrix (Fin m) (Fin m) ℝ} (hLam : Lam.PosSemidef) :
    (net.hiddenCov Lam).PosSemidef := by
  simpa only [hiddenCov, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hLam.conjTranspose_mul_mul_same net.A

variable [MeasurableSpace Ω]

/-- First affine layer Gaussian uncertainty propagation: if `V ~ N(λ, Λ)` with `Λ` positive
semidefinite, then `W = A^T V + c` has law `N(A^T λ + c, A^T Λ A)`. -/
theorem hasLaw_W {P : Measure Ω} {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) :
    HasLaw (net.W V) (multivariateGaussian (net.hiddenMean lam) (net.hiddenCov Lam)) P := by
  have hmeas : Measurable (fun v : EuclideanSpace ℝ (Fin m) ↦ net.hiddenPreActivation v) :=
    Continuous.measurable (by unfold hiddenPreActivation; fun_prop)
  have hmap := map_affine_multivariateGaussian lam hLam net.A.transpose net.c
  rw [Matrix.transpose_transpose] at hmap
  have hlaw_aff : HasLaw (fun v : EuclideanSpace ℝ (Fin m) ↦ net.hiddenPreActivation v)
      (multivariateGaussian (net.hiddenMean lam) (net.hiddenCov Lam))
      (multivariateGaussian lam Lam) :=
    ⟨hmeas.aemeasurable, hmap⟩
  exact hlaw_aff.comp hV

/-- Rectified hidden-layer mean vector `γ ∈ ℝ^p` with coordinates `γ_i = 𝔼[X_i]`. -/
noncomputable def hiddenRectifiedMean (V : Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i ↦ ∫ ω, net.X V ω i ∂P

@[simp]
theorem hiddenRectifiedMean_apply (V : Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω)
    (i : Fin p) :
    net.hiddenRectifiedMean V P i = ∫ ω, net.X V ω i ∂P :=
  rfl

/-- Rectified hidden-layer covariance matrix `Γ ∈ ℝ^{p × p}` with entries
`Γ_{ij} = Cov(X_i, X_j)`. -/
noncomputable def hiddenRectifiedCov (V : Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ net.X V ω i, fun ω ↦ net.X V ω j; P]

@[simp]
theorem hiddenRectifiedCov_def (V : Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω)
    (i j : Fin p) :
    net.hiddenRectifiedCov V P i j = cov[fun ω ↦ net.X V ω i, fun ω ↦ net.X V ω j; P] :=
  rfl

/-- Symmetry of the rectified hidden-layer covariance matrix `Γ_{ij} = Γ_{ji}`. -/
theorem hiddenRectifiedCov_symm (V : Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω)
    (i j : Fin p) :
    net.hiddenRectifiedCov V P i j = net.hiddenRectifiedCov V P j i :=
  covariance_comm _ _

/-- Off-diagonal and general covariance decomposition `Γ_{ij} = 𝔼[X_i X_j] - γ_i γ_j`. -/
theorem hiddenRectifiedCov_apply {P : Measure Ω} {V : Ω → EuclideanSpace ℝ (Fin m)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw (net.W V) (multivariateGaussian μ S) P) (hS : S.PosSemidef) (i j : Fin p) :
    net.hiddenRectifiedCov V P i j =
      (∫ ω, net.X V ω i * net.X V ω j ∂P) -
        net.hiddenRectifiedMean V P i * net.hiddenRectifiedMean V P j :=
  covariance_max_zero_of_hasLaw_multivariateGaussian hW hS i j

/-- Diagonal variance decomposition `Γ_{ii} = 𝔼[X_i^2] - (𝔼[X_i])^2 = 𝔼[X_i^2] - γ_i^2`. -/
theorem hiddenRectifiedCov_diag {P : Measure Ω} {V : Ω → EuclideanSpace ℝ (Fin m)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw (net.W V) (multivariateGaussian μ S) P) (hS : S.PosSemidef) (i : Fin p) :
    net.hiddenRectifiedCov V P i i =
      (∫ ω, (net.X V ω i) ^ 2 ∂P) - (net.hiddenRectifiedMean V P i) ^ 2 := by
  rw [net.hiddenRectifiedCov_apply hW hS i i]
  simp_rw [sq]

private lemma integrable_finset_sum_fun {ι : Type*} (s : Finset ι) {P : Measure Ω}
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) {P : Measure Ω}
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_fun {ι : Type*} (s : Finset ι) {P : Measure Ω} {q : ℝ≥0∞}
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) q P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) q P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Second affine layer mean propagation `𝔼[Y] = β^T γ + d`. -/
theorem integral_Y_of_hasLaw_W {P : Measure Ω} {V : Ω → EuclideanSpace ℝ (Fin m)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw (net.W V) (multivariateGaussian μ S) P) (hS : S.PosSemidef) :
    ∫ ω, net.Y V ω ∂P = ⟪net.β, net.hiddenRectifiedMean V P⟫ + net.d := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hInt : ∀ i : Fin p, Integrable (fun ω ↦ net.β i * max (net.W V ω i) 0) P := fun i ↦
    (integrable_max_zero_coord_of_hasLaw_multivariateGaussian hW hS i).const_mul (net.β i)
  have hSumInt : Integrable (fun ω ↦ ∑ i : Fin p, net.β i * max (net.W V ω i) 0) P :=
    integrable_finset_sum_fun Finset.univ fun i _ ↦ hInt i
  simp_rw [net.Y_eq_sum]
  rw [integral_add hSumInt (integrable_const net.d),
    integral_finset_sum_fun Finset.univ fun i _ ↦ hInt i,
    integral_const, probReal_univ, one_smul, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, mul_comm]
  rfl

/-- Second affine layer mean propagation `𝔼[Y] = β^T γ + d` for Gaussian input `V ~ N(λ, Λ)`. -/
theorem integral_Y {P : Measure Ω} {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) :
    ∫ ω, net.Y V ω ∂P = ⟪net.β, net.hiddenRectifiedMean V P⟫ + net.d :=
  net.integral_Y_of_hasLaw_W (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam)

/-- Second affine layer variance propagation `Var(Y) = β^T Γ β`. -/
theorem variance_Y_of_hasLaw_W {P : Measure Ω} {V : Ω → EuclideanSpace ℝ (Fin m)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw (net.W V) (multivariateGaussian μ S) P) (hS : S.PosSemidef) :
    Var[net.Y V; P] = ⟪net.β, (net.hiddenRectifiedCov V P).toEuclideanLin net.β⟫ := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hMem : ∀ i : Fin p, MemLp (fun ω ↦ max (net.W V ω i) 0) 2 P :=
    memLp_two_max_zero_coord_of_hasLaw_multivariateGaussian hW hS
  have hMemβ : ∀ i : Fin p, MemLp (fun ω ↦ net.β i * max (net.W V ω i) 0) 2 P :=
    fun i ↦ (hMem i).const_mul (net.β i)
  have hSumMem : MemLp (fun ω ↦ ∑ i : Fin p, net.β i * max (net.W V ω i) 0) 2 P :=
    memLp_finset_sum_fun Finset.univ fun i _ ↦ hMemβ i
  have hY_eq : net.Y V = fun ω ↦ (∑ i : Fin p, net.β i * max (net.W V ω i) 0) + net.d := by
    ext ω
    exact net.Y_eq_sum V ω
  rw [hY_eq, variance_add_const hSumMem.aestronglyMeasurable net.d,
    variance_fun_sum hMemβ]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, hiddenRectifiedCov_def, X_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- Second affine layer variance propagation `Var(Y) = β^T Γ β` for Gaussian input `V ~ N(λ, Λ)`. -/
theorem variance_Y {P : Measure Ω} {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) :
    Var[net.Y V; P] = ⟪net.β, (net.hiddenRectifiedCov V P).toEuclideanLin net.β⟫ :=
  net.variance_Y_of_hasLaw_W (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam)

end SingleHiddenLayerMLP

end Papers.arxiv_2601_16830
