module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew J. H. Wright, "Enhancing Neural Network Differential Equation Solvers", arXiv:2301.13146
(v1), https://arxiv.org/abs/2301.13146. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Universal Approximation for Single-Layer Networks with Output Bias

Formalization under standard Lean axioms of Section 2.1 ("Universal approximation theorems") of
Matthew J. H. Wright, *Enhancing Neural Network Differential Equation Solvers*
(`arXiv:2301.13146v1`):

1. **Single-hidden-layer parameterizations with scalar output bias (`BiasParams`)**:
   matrix-vector parameters $(\mathbf{W}^{(0)}, \mathbf{b}^{(0)}, \mathbf{W}^{(1)}, b^{(1)})$
   evaluating $\mathcal{N}(\mathbf{x}) = \mathbf{W}^{(1)}(\sigma(\mathbf{W}^{(0)}\mathbf{x} +
   \mathbf{b}^{(0)})) + b^{(1)}$ on `EuclideanSpace ℝ (Fin d)`, together with the explicit
   equivalence `BiasParams.equivParamsProd` onto `ShallowNetwork.Params d n × ℝ` and $C^k$
   regularity.
2. **Hypothesis sets $\mathscr{A}^n(\sigma)$ and $\mathscr{A}(\sigma)$**:
   width-$n$ classes `singleLayerWidthSet` and their positive-width union
   `singleLayerSet` ($\bigcup_{n=1}^\infty \mathscr{A}^n(\sigma)$), monotonicity in
   $n$, containment of bias-free `ShallowNetwork.widthClass` and `ShallowNetwork.eval`, closure
   under constants, addition, negation, subtraction, and scalar multiplication, and $C^k$
   regularity.
3. **Euclidean multi-index partial derivatives (`euclidPartialDeriv`)**:
   coordinate partial derivatives $\partial_x^{(\alpha)} \varphi(x)$ on `EuclideanSpace ℝ (Fin d)`
   pulled back via `WithLp.toLp 2`, linearity, continuity for $C^m$ functions when $|\alpha| \le m$,
   the operator-norm bound $|\partial_x^{(\alpha)} \psi(x)| \le \|D^{|\alpha|} \psi(x)\|,$ and the
   finite index set `multiIndicesLe` of multi-indices with $|\alpha| \le m$.
4. **Compact $C^m$ universal approximation**:
   Hornik's (1991) compact $C^m$ density theorem for `singleLayerSet` with bounded
   nonconstant $C^m(\mathbb{R})$ activations in Fréchet-norm form, pointwise multi-index partial
   derivative form, and exact $\max_{|\alpha| \le m} \sup_{x \in \Omega}$ form on nonempty compact
   sets $\Omega \subset \mathbb{R}^d$, plus a $C^2$ bounded nonconstant derivative helper for PDE
   error-correction constructions and concrete `Real.tanh` witnesses.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2301.13146»`:

* `BiasParams`, `BiasParams.zero`, `BiasParams.eval`, `BiasParams.equivParamsProd`,
  `BiasParams.eval_eq_eval_add`, `BiasParams.contDiff_eval`.
* `singleLayerWidthSet`, `singleLayerWidthSet_mono`, `widthClass_subset_singleLayerWidthSet`,
  `singleLayerSet`, `const_mem_singleLayerSet`, `eval_mem_singleLayerSet`,
  `add_mem_singleLayerSet`, `sub_mem_singleLayerSet`, `smul_mem_singleLayerSet`,
  `contDiff_of_mem_singleLayerSet`.
* `euclidPartialDeriv`, `euclidPartialDeriv_sub`, `continuous_euclidPartialDeriv`,
  `abs_euclidPartialDeriv_le_norm_iteratedFDeriv`, `multiIndicesLe`, `mem_multiIndicesLe`,
  `multiIndicesLe_nonempty`.
* `exists_mem_singleLayerSet_iteratedFDeriv_sub_lt`,
  `exists_mem_singleLayerSet_euclidPartialDeriv_sub_lt`,
  `exists_mem_singleLayerSet_max_sup_euclidPartialDeriv_sub_lt`.
* `exists_deriv_and_deriv2_ne_zero_of_bounded_nonconstant`,
  `witness_tanh_singleLayerSet_closedBall_fin2`.

## Source correspondence

* `main.tex`, Section 2.1 (lines 49–77):
  - Unnumbered display (line 56), $\mathscr{A}^n(\sigma)$:
    `Papers.«arxiv-2301.13146».BiasParams`,
    `Papers.«arxiv-2301.13146».BiasParams.eval`,
    `Papers.«arxiv-2301.13146».singleLayerWidthSet`.
  - Equation `\label{Fspace}` (lines 61–63), $\mathscr{A}(\sigma) = \bigcup_{n=1}^\infty
    \mathscr{A}^n(\sigma)$: `Papers.«arxiv-2301.13146».singleLayerSet`.
  - Theorem `\label{Hornik}` (lines 67–74):
    `Papers.«arxiv-2301.13146».exists_mem_singleLayerSet_iteratedFDeriv_sub_lt`,
    `Papers.«arxiv-2301.13146».exists_mem_singleLayerSet_euclidPartialDeriv_sub_lt`,
    `Papers.«arxiv-2301.13146».exists_mem_singleLayerSet_max_sup_euclidPartialDeriv_sub_lt`.
-/

public section
noncomputable section

namespace Papers.arxiv_2301_13146

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace

/-! ### Section 1: Single-layer parameters with scalar output bias (`BiasParams`) -/

section BiasParams

/-- Matrix-vector parameters $(\mathbf{W}^{(0)}, \mathbf{b}^{(0)}, \mathbf{W}^{(1)}, b^{(1)})$ for a
single-hidden-layer neural network of input dimension `d` and hidden width `n` with identity output
activation and scalar output bias $b^{(1)}$. -/
@[ext]
structure BiasParams (d n : ℕ) where
  /-- Input-to-hidden weight matrix $\mathbf{W}^{(0)} \in \mathbb{R}^{n \times d}$. -/
  W0 : Matrix (Fin n) (Fin d) ℝ
  /-- Hidden-layer bias vector $\mathbf{b}^{(0)} \in \mathbb{R}^n$. -/
  b0 : Fin n → ℝ
  /-- Hidden-to-output weight vector $\mathbf{W}^{(1)} \in \mathbb{R}^{1 \times n}$ represented as
  `Fin n → ℝ`. -/
  W1 : Fin n → ℝ
  /-- Scalar output-layer bias $b^{(1)} \in \mathbb{R}$. -/
  b1 : ℝ

namespace BiasParams

/-- All-zero parameter tuple in `BiasParams d n`. -/
def zero (d n : ℕ) : BiasParams d n where
  W0 := 0
  b0 := 0
  W1 := 0
  b1 := 0

@[simp, grind =] theorem zero_W0 (d n : ℕ) : (BiasParams.zero d n).W0 = 0 := by rfl
@[simp, grind =] theorem zero_b0 (d n : ℕ) : (BiasParams.zero d n).b0 = 0 := by rfl
@[simp, grind =] theorem zero_W1 (d n : ℕ) : (BiasParams.zero d n).W1 = 0 := by rfl
@[simp, grind =] theorem zero_b1 (d n : ℕ) : (BiasParams.zero d n).b1 = 0 := by rfl

/-- Canonical `Inhabited` instance for `BiasParams d n`, witnessed by `BiasParams.zero d n`. -/
instance instInhabitedBiasParams (d n : ℕ) : Inhabited (BiasParams d n) :=
  ⟨BiasParams.zero d n⟩

variable {d n : ℕ}

/-- Evaluate a width-`n` single-hidden-layer network with activation `σ` and parameters
`P : BiasParams d n` at `x : EuclideanSpace ℝ (Fin d)`:
$\mathcal{N}(\mathbf{x}) = \sum_{i=0}^{n-1} W^{(1)}_i \sigma\bigl(\sum_{j=0}^{d-1} W^{(0)}_{ij} x_j
+ b^{(0)}_i\bigr) + b^{(1)}$. -/
def eval (σ : ℝ → ℝ) (P : BiasParams d n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin n, P.W1 i * σ ((∑ j : Fin d, P.W0 i j * x.ofLp j) + P.b0 i)) + P.b1

/-- Definitional equation for `BiasParams.eval`. -/
theorem eval_def (σ : ℝ → ℝ) (P : BiasParams d n) (x : EuclideanSpace ℝ (Fin d)) :
    BiasParams.eval σ P x =
      (∑ i : Fin n, P.W1 i * σ ((∑ j : Fin d, P.W0 i j * x.ofLp j) + P.b0 i)) + P.b1 := by
  rfl

/-- Explicit equivalence identifying `BiasParams d n` with `ShallowNetwork.Params d n × ℝ` by
viewing each row `P.W0 i` as a direction `WithLp.toLp 2 (P.W0 i)`, `P.b0` as hidden biases, `P.W1`
as output weights, and `P.b1` as the scalar output bias. -/
def equivParamsProd (d n : ℕ) : BiasParams d n ≃ ShallowNetwork.Params d n × ℝ where
  toFun P :=
    ({ weights := P.W1
       dirs := fun i ↦ WithLp.toLp 2 (P.W0 i)
       biases := P.b0 }, P.b1)
  invFun Q :=
    { W0 := Matrix.of fun i j ↦ (Q.1.dirs i).ofLp j
      b0 := Q.1.biases
      W1 := Q.1.weights
      b1 := Q.2 }
  left_inv P := by
    ext i j <;> simp
  right_inv Q := by
    rcases Q with ⟨P, b1⟩
    ext i j <;> simp

@[simp, grind =] theorem equivParamsProd_fst_weights (P : BiasParams d n) :
    (equivParamsProd d n P).1.weights = P.W1 := by rfl

@[simp, grind =] theorem equivParamsProd_fst_dirs (P : BiasParams d n) (i : Fin n) :
    (equivParamsProd d n P).1.dirs i = WithLp.toLp 2 (P.W0 i) := by rfl

@[simp, grind =] theorem equivParamsProd_fst_biases (P : BiasParams d n) :
    (equivParamsProd d n P).1.biases = P.b0 := by rfl

@[simp, grind =] theorem equivParamsProd_snd (P : BiasParams d n) :
    (equivParamsProd d n P).2 = P.b1 := by rfl

@[simp, grind =] theorem equivParamsProd_symm_W0 (Q : ShallowNetwork.Params d n × ℝ)
    (i : Fin n) (j : Fin d) :
    ((equivParamsProd d n).symm Q).W0 i j = (Q.1.dirs i).ofLp j := by rfl

@[simp, grind =] theorem equivParamsProd_symm_b0 (Q : ShallowNetwork.Params d n × ℝ) :
    ((equivParamsProd d n).symm Q).b0 = Q.1.biases := by rfl

@[simp, grind =] theorem equivParamsProd_symm_W1 (Q : ShallowNetwork.Params d n × ℝ) :
    ((equivParamsProd d n).symm Q).W1 = Q.1.weights := by rfl

@[simp, grind =] theorem equivParamsProd_symm_b1 (Q : ShallowNetwork.Params d n × ℝ) :
    ((equivParamsProd d n).symm Q).b1 = Q.2 := by rfl

/-- Evaluating `BiasParams.eval σ P x` agrees with `ShallowNetwork.eval` on the first component of
`equivParamsProd d n P` plus the scalar output bias `(equivParamsProd d n P).2`. -/
theorem eval_eq_eval_add (σ : ℝ → ℝ) (P : BiasParams d n) (x : EuclideanSpace ℝ (Fin d)) :
    BiasParams.eval σ P x =
      ShallowNetwork.eval σ (equivParamsProd d n P).1 x + (equivParamsProd d n P).2 := by
  rw [eval_def, ShallowNetwork.eval_def, equivParamsProd_snd]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [equivParamsProd_fst_weights, equivParamsProd_fst_dirs, equivParamsProd_fst_biases,
    ShallowNetwork.ridgeAtom_def]
  congr 3
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (P.W0 i j) (x.ofLp j)

/-- All-zero `BiasParams` map to `ShallowNetwork.Params.zero d n` in the first component of
`equivParamsProd d n`. -/
@[simp, grind =]
theorem equivParamsProd_fst_zero (d n : ℕ) :
    (equivParamsProd d n (BiasParams.zero d n)).1 = ShallowNetwork.Params.zero d n := by
  ext i j <;> simp

/-- All-zero `BiasParams` evaluate identically to `0` for every activation `σ`. -/
@[simp, grind =]
theorem eval_zero (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    BiasParams.eval σ (BiasParams.zero d n) x = 0 := by
  rw [eval_def]
  simp

/-- Smoothness (`C^k` for arbitrary `k : WithTop ℕ∞`) of `BiasParams.eval σ P` whenever `σ` is
`C^k`. -/
theorem contDiff_eval {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) (P : BiasParams d n) :
    ContDiff ℝ k (BiasParams.eval σ P) := by
  have heq : BiasParams.eval σ P =
      fun x ↦ ShallowNetwork.eval σ (equivParamsProd d n P).1 x + (equivParamsProd d n P).2 :=
    funext (eval_eq_eval_add σ P)
  rw [heq]
  exact (ShallowNetwork.contDiff_eval hσ (equivParamsProd d n P).1).add contDiff_const

/-- Continuity of `BiasParams.eval σ P` whenever `σ` is continuous. -/
theorem continuous_eval {σ : ℝ → ℝ} (hσ : Continuous σ) (P : BiasParams d n) :
    Continuous (BiasParams.eval σ P) :=
  (contDiff_eval (contDiff_zero.mpr hσ) P).continuous

end BiasParams

end BiasParams

/-! ### Section 2: Hypothesis spaces $\mathscr{A}^n(\sigma)$ and $\mathscr{A}(\sigma)$ -/

section HypothesisSets

/-- The set $\mathscr{A}^n(\sigma)$ of functions `EuclideanSpace ℝ (Fin d) → ℝ` representable by a
single-hidden-layer network of width `n` with activation `σ` and scalar output bias. -/
def singleLayerWidthSet (d : ℕ) (σ : ℝ → ℝ) (n : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {N | ∃ P : BiasParams d n, BiasParams.eval σ P = N}

/-- Definitional equation for `singleLayerWidthSet`. -/
theorem singleLayerWidthSet_def (d : ℕ) (σ : ℝ → ℝ) (n : ℕ) :
    singleLayerWidthSet d σ n = {N | ∃ P : BiasParams d n, BiasParams.eval σ P = N} := by
  rfl

@[simp, grind =]
theorem mem_singleLayerWidthSet {d n : ℕ} {σ : ℝ → ℝ} {N : EuclideanSpace ℝ (Fin d) → ℝ} :
    N ∈ singleLayerWidthSet d σ n ↔ ∃ P : BiasParams d n, BiasParams.eval σ P = N := by
  rfl

/-- Every `BiasParams.eval σ P` belongs to `singleLayerWidthSet d σ n`. -/
theorem BiasParams.eval_mem_singleLayerWidthSet {d n : ℕ} (σ : ℝ → ℝ) (P : BiasParams d n) :
    BiasParams.eval σ P ∈ singleLayerWidthSet d σ n :=
  ⟨P, rfl⟩

/-- Monotonicity of $\mathscr{A}^n(\sigma)$ in the hidden width: if `m ≤ n`, then
`singleLayerWidthSet d σ m ⊆ singleLayerWidthSet d σ n` by zero-padding hidden units. -/
theorem singleLayerWidthSet_mono {d : ℕ} {σ : ℝ → ℝ} {m n : ℕ} (h : m ≤ n) :
    singleLayerWidthSet d σ m ⊆ singleLayerWidthSet d σ n := by
  rintro _ ⟨P, rfl⟩
  refine ⟨(BiasParams.equivParamsProd d n).symm
    (((BiasParams.equivParamsProd d m P).1).pad n, (BiasParams.equivParamsProd d m P).2), ?_⟩
  funext x
  rw [BiasParams.eval_eq_eval_add, BiasParams.eval_eq_eval_add, Equiv.apply_symm_apply,
    ShallowNetwork.eval_pad σ _ h x]

/-- Every bias-free shallow network in `ShallowNetwork.widthClass d σ n` belongs to
`singleLayerWidthSet d σ n` (with output bias $b^{(1)} = 0$). -/
theorem widthClass_subset_singleLayerWidthSet {d n : ℕ} {σ : ℝ → ℝ} :
    ShallowNetwork.widthClass d σ n ⊆ singleLayerWidthSet d σ n := by
  intro f hf
  rcases ShallowNetwork.mem_widthClass.mp hf with ⟨Q, rfl⟩
  refine ⟨(BiasParams.equivParamsProd d n).symm (Q, 0), ?_⟩
  funext x
  rw [BiasParams.eval_eq_eval_add, Equiv.apply_symm_apply, add_zero]

/-- The set $\mathscr{A}(\sigma) = \bigcup_{n=1}^\infty \mathscr{A}^n(\sigma)$ of functions on
`EuclideanSpace ℝ (Fin d)` representable by a single-hidden-layer network of any positive hidden
width with activation `σ` and scalar output bias. -/
def singleLayerSet (d : ℕ) (σ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⋃ (n : ℕ) (_ : 1 ≤ n), singleLayerWidthSet d σ n

/-- Definitional equation for `singleLayerSet`. -/
theorem singleLayerSet_def (d : ℕ) (σ : ℝ → ℝ) :
    singleLayerSet d σ = ⋃ (n : ℕ) (_ : 1 ≤ n), singleLayerWidthSet d σ n := by
  rfl

@[simp, grind =]
theorem mem_singleLayerSet {d : ℕ} {σ : ℝ → ℝ} {N : EuclideanSpace ℝ (Fin d) → ℝ} :
    N ∈ singleLayerSet d σ ↔ ∃ n : ℕ, 1 ≤ n ∧ N ∈ singleLayerWidthSet d σ n := by
  simp [singleLayerSet_def]

/-- Every positive-width class $\mathscr{A}^n(\sigma)$ (`1 ≤ n`) is contained in
$\mathscr{A}(\sigma)$. -/
theorem singleLayerWidthSet_subset_singleLayerSet {d n : ℕ} {σ : ℝ → ℝ} (hn : 1 ≤ n) :
    singleLayerWidthSet d σ n ⊆ singleLayerSet d σ :=
  fun _ hN ↦ mem_singleLayerSet.mpr ⟨n, hn, hN⟩

/-- Every constant function `x ↦ c` belongs to `singleLayerSet d σ`, realized at width `n = 1` with
zero hidden-to-output weight `W1 = 0` and output bias `b1 = c`. -/
theorem const_mem_singleLayerSet (d : ℕ) (σ : ℝ → ℝ) (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ singleLayerSet d σ := by
  refine mem_singleLayerSet.mpr ⟨1, le_rfl, ⟨{ W0 := 0, b0 := 0, W1 := 0, b1 := c }, ?_⟩⟩
  funext x
  rw [BiasParams.eval_def]
  simp

/-- The zero function belongs to `singleLayerSet d σ`. -/
theorem zero_mem_singleLayerSet (d : ℕ) (σ : ℝ → ℝ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ singleLayerSet d σ :=
  const_mem_singleLayerSet d σ 0

/-- Every bias-free shallow network `ShallowNetwork.eval σ P` (of any width `n : ℕ`, including
`n = 0`) belongs to `singleLayerSet d σ`. -/
theorem eval_mem_singleLayerSet {d n : ℕ} (σ : ℝ → ℝ) (P : ShallowNetwork.Params d n) :
    ShallowNetwork.eval σ P ∈ singleLayerSet d σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : ShallowNetwork.eval σ P = fun _ ↦ 0 :=
      funext (ShallowNetwork.eval_zero_width σ P)
    rw [heq]
    exact const_mem_singleLayerSet d σ 0
  · exact singleLayerWidthSet_subset_singleLayerSet hn
      (widthClass_subset_singleLayerWidthSet (ShallowNetwork.eval_mem_widthClass σ P))

/-- Every `BiasParams.eval σ P` (of any width `n : ℕ`, including `n = 0`) belongs to
`singleLayerSet d σ`. -/
theorem BiasParams.eval_mem_singleLayerSet {d n : ℕ} (σ : ℝ → ℝ) (P : BiasParams d n) :
    BiasParams.eval σ P ∈ singleLayerSet d σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : BiasParams.eval σ P = fun _ ↦ P.b1 := by
      funext x
      rw [BiasParams.eval_def]
      simp
    rw [heq]
    exact const_mem_singleLayerSet d σ P.b1
  · exact singleLayerWidthSet_subset_singleLayerSet hn ⟨P, rfl⟩

/-- `singleLayerSet d σ` is closed under pointwise addition. -/
theorem add_mem_singleLayerSet {d : ℕ} {σ : ℝ → ℝ} {N₁ N₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : N₁ ∈ singleLayerSet d σ) (h₂ : N₂ ∈ singleLayerSet d σ) :
    N₁ + N₂ ∈ singleLayerSet d σ := by
  rcases mem_singleLayerSet.mp h₁ with ⟨n₁, hn₁, P₁, rfl⟩
  rcases mem_singleLayerSet.mp h₂ with ⟨n₂, _, P₂, rfl⟩
  let Q₁ := (BiasParams.equivParamsProd d n₁ P₁).1
  let b₁ := (BiasParams.equivParamsProd d n₁ P₁).2
  let Q₂ := (BiasParams.equivParamsProd d n₂ P₂).1
  let b₂ := (BiasParams.equivParamsProd d n₂ P₂).2
  refine mem_singleLayerSet.mpr
    ⟨n₁ + n₂, le_add_right hn₁,
      ⟨(BiasParams.equivParamsProd d (n₁ + n₂)).symm (Q₁.append Q₂, b₁ + b₂), ?_⟩⟩
  funext x
  simp only [Pi.add_apply, BiasParams.eval_eq_eval_add, Equiv.apply_symm_apply,
    ShallowNetwork.eval_append, Q₁, b₁, Q₂, b₂]
  ring

/-- `singleLayerSet d σ` is closed under real scalar multiplication. -/
theorem smul_mem_singleLayerSet {d : ℕ} {σ : ℝ → ℝ} (c : ℝ) {N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hN : N ∈ singleLayerSet d σ) :
    c • N ∈ singleLayerSet d σ := by
  rcases mem_singleLayerSet.mp hN with ⟨n, hn, P, rfl⟩
  let Q := (BiasParams.equivParamsProd d n P).1
  let b := (BiasParams.equivParamsProd d n P).2
  refine mem_singleLayerSet.mpr
    ⟨n, hn, ⟨(BiasParams.equivParamsProd d n).symm (Q.withWeights (c • Q.weights), c * b), ?_⟩⟩
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, BiasParams.eval_eq_eval_add, Equiv.apply_symm_apply,
    ShallowNetwork.eval_smul_weights, Q, b]
  ring

/-- `singleLayerSet d σ` is closed under negation. -/
theorem neg_mem_singleLayerSet {d : ℕ} {σ : ℝ → ℝ} {N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hN : N ∈ singleLayerSet d σ) :
    -N ∈ singleLayerSet d σ := by
  simpa using smul_mem_singleLayerSet (-1 : ℝ) hN

/-- `singleLayerSet d σ` is closed under pointwise subtraction. -/
theorem sub_mem_singleLayerSet {d : ℕ} {σ : ℝ → ℝ} {N₁ N₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : N₁ ∈ singleLayerSet d σ) (h₂ : N₂ ∈ singleLayerSet d σ) :
    N₁ - N₂ ∈ singleLayerSet d σ := by
  rw [sub_eq_add_neg]
  exact add_mem_singleLayerSet h₁ (neg_mem_singleLayerSet h₂)

/-- Every function in `singleLayerSet d σ` inherits `C^k` smoothness from `σ`. -/
theorem contDiff_of_mem_singleLayerSet {d : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    {N : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : ContDiff ℝ k σ) (hN : N ∈ singleLayerSet d σ) :
    ContDiff ℝ k N := by
  rcases mem_singleLayerSet.mp hN with ⟨n, _, P, rfl⟩
  exact BiasParams.contDiff_eval hσ P

/-- Every function in `singleLayerSet d σ` is continuous whenever `σ` is continuous. -/
theorem continuous_of_mem_singleLayerSet {d : ℕ} {σ : ℝ → ℝ}
    {N : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : Continuous σ) (hN : N ∈ singleLayerSet d σ) :
    Continuous N :=
  (contDiff_of_mem_singleLayerSet (contDiff_zero.mpr hσ) hN).continuous

end HypothesisSets

/-! ### Section 3: Euclidean multi-index partial derivatives (`euclidPartialDeriv`) -/

section EuclidPartialDeriv

variable {d : ℕ}

/-- Coordinate multi-index partial derivative $\partial_x^{(\alpha)} \varphi(x)$ of a scalar
function `φ : EuclideanSpace ℝ (Fin d) → ℝ` at `x`, defined by pulling `φ` back along
`WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)` and applying `partialDerivVec ℝ α` at
`x.ofLp`. -/
def euclidPartialDeriv (α : MultiIndex d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  partialDerivVec ℝ α (φ ∘ WithLp.toLp 2) x.ofLp

/-- Definitional equation for `euclidPartialDeriv`. -/
theorem euclidPartialDeriv_def (α : MultiIndex d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartialDeriv α φ x = partialDerivVec ℝ α (φ ∘ WithLp.toLp 2) x.ofLp := by
  rfl

@[simp, grind =]
theorem euclidPartialDeriv_zero (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartialDeriv (0 : MultiIndex d) φ x = φ x := by
  simp [euclidPartialDeriv_def]

private lemma contDiffAt_comp_toLp {n : WithTop ℕ∞} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ n φ x) :
    ContDiffAt ℝ n (φ ∘ WithLp.toLp 2) x.ofLp := by
  have heq : φ ∘ WithLp.toLp 2 = φ ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm :=
    funext fun _ ↦ rfl
  rw [heq]
  exact hφ.comp x.ofLp (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.contDiffAt

/-- Additivity of `euclidPartialDeriv α` at points where both functions are `C^{|α|}`. -/
theorem euclidPartialDeriv_add {α : MultiIndex d} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ α.degree φ x)
    (hψ : ContDiffAt ℝ α.degree ψ x) :
    euclidPartialDeriv α (fun y ↦ φ y + ψ y) x =
      euclidPartialDeriv α φ x + euclidPartialDeriv α ψ x :=
  partialDerivVec_add (contDiffAt_comp_toLp hφ) (contDiffAt_comp_toLp hψ)

/-- Negation commutes with `euclidPartialDeriv α`. -/
@[simp]
theorem euclidPartialDeriv_neg (α : MultiIndex d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartialDeriv α (fun y ↦ -φ y) x = -euclidPartialDeriv α φ x :=
  partialDerivVec_neg α (φ ∘ WithLp.toLp 2) x.ofLp

/-- Scalar multiplication commutes with `euclidPartialDeriv α` at points of `C^{|α|}` smoothness. -/
theorem euclidPartialDeriv_smul {α : MultiIndex d} (c : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ α.degree φ x) :
    euclidPartialDeriv α (fun y ↦ c * φ y) x = c * euclidPartialDeriv α φ x :=
  partialDerivVec_smul c (contDiffAt_comp_toLp hφ)

/-- Linearity of `euclidPartialDeriv α` under subtraction at points where both functions are
`C^{|α|}`. -/
theorem euclidPartialDeriv_sub {α : MultiIndex d} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ α.degree φ x)
    (hψ : ContDiffAt ℝ α.degree ψ x) :
    euclidPartialDeriv α (fun y ↦ φ y - ψ y) x =
      euclidPartialDeriv α φ x - euclidPartialDeriv α ψ x := by
  have hsub : (fun y ↦ φ y - ψ y) = fun y ↦ φ y + -ψ y := funext fun _ ↦ sub_eq_add_neg _ _
  rw [hsub, euclidPartialDeriv_add hφ hψ.neg, euclidPartialDeriv_neg, sub_eq_add_neg]

/-- Continuity of `euclidPartialDeriv α φ` whenever `φ` is `C^m` and `α.degree ≤ m`. -/
theorem continuous_euclidPartialDeriv {m : ℕ} {α : MultiIndex d}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (m : ℕ∞) φ) (hα : α.degree ≤ m) :
    Continuous (euclidPartialDeriv α φ) := by
  have hcomp : ContDiff ℝ (m : ℕ∞) (φ ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm) :=
    hφ.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff
  have hcont_iter : Continuous (iteratedFDeriv ℝ α.degree (φ ∘ WithLp.toLp 2)) :=
    hcomp.continuous_iteratedFDeriv (by exact_mod_cast hα)
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin d → ℝ) ℝ
    (fun k ↦ Pi.single (α.coordFun k) 1)
  have heq : euclidPartialDeriv α φ =
      ev ∘ iteratedFDeriv ℝ α.degree (φ ∘ WithLp.toLp 2) ∘ EuclideanSpace.equiv (Fin d) ℝ :=
    funext fun _ ↦ rfl
  rw [heq]
  exact ev.continuous.comp (hcont_iter.comp (EuclideanSpace.equiv (Fin d) ℝ).continuous)

/-- Pointwise operator-norm bound $|\partial_x^{(\alpha)} \psi(x)| \le \|D^{|\alpha|} \psi(x)\|$
valid unconditionally for every multi-index `α`, function `ψ`, and point `x`. -/
theorem abs_euclidPartialDeriv_le_norm_iteratedFDeriv (α : MultiIndex d)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |euclidPartialDeriv α ψ x| ≤ ‖iteratedFDeriv ℝ α.degree ψ x‖ := by
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have heq_fun : ψ ∘ WithLp.toLp 2 = ψ ∘ e := rfl
  rw [euclidPartialDeriv_def, partialDerivVec_def, heq_fun, e.iteratedFDeriv_comp_right]
  change |iteratedFDeriv ℝ α.degree ψ (e x.ofLp) (fun k ↦ e (Pi.single (α.coordFun k) 1))| ≤ _
  have hex : e x.ofLp = x := rfl
  rw [hex, ← Real.norm_eq_abs]
  have hop := (iteratedFDeriv ℝ α.degree ψ x).le_opNorm
    (fun k ↦ e (Pi.single (α.coordFun k) 1))
  have hunit (k : Fin α.degree) : ‖e (Pi.single (α.coordFun k) (1 : ℝ))‖ = 1 := by
    change ‖EuclideanSpace.single (α.coordFun k) (1 : ℝ)‖ = 1
    simp
  simp only [hunit, Finset.prod_const_one, mul_one] at hop
  exact hop

/-- Finite set of all `d`-dimensional multi-indices `α : MultiIndex d` of total degree
`α.degree ≤ m`. -/
def multiIndicesLe (d m : ℕ) : Finset (MultiIndex d) :=
  (MultiIndex.iicFinset (fun _ : Fin d ↦ m)).filter (fun α ↦ α.degree ≤ m)

/-- Definitional equation for `multiIndicesLe`. -/
theorem multiIndicesLe_def (d m : ℕ) :
    multiIndicesLe d m =
      (MultiIndex.iicFinset (fun _ : Fin d ↦ m)).filter (fun α ↦ α.degree ≤ m) := by
  rfl

@[simp, grind =]
theorem mem_multiIndicesLe {m : ℕ} {α : MultiIndex d} :
    α ∈ multiIndicesLe d m ↔ α.degree ≤ m := by
  rw [multiIndicesLe_def, Finset.mem_filter, MultiIndex.mem_iicFinset_iff, MultiIndex.le_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ (MultiIndex.apply_le_degree α i).trans h, h⟩⟩

/-- `multiIndicesLe d m` is always nonempty, witnessed by `0 : MultiIndex d`. -/
theorem multiIndicesLe_nonempty (d m : ℕ) : (multiIndicesLe d m).Nonempty :=
  ⟨0, by simp⟩

end EuclidPartialDeriv

/-! ### Section 4: Compact $C^m$ universal approximation for $\mathscr{A}(\sigma)$ -/

section UniversalApprox

/-- **Hornik compact $C^m$ universal approximation for $\mathscr{A}(\sigma)$ (Fréchet-norm
form).** If `σ : ℝ → ℝ` is `C^m`, bounded, and nonconstant, then for every compact set
`Ω ⊆ EuclideanSpace ℝ (Fin d)`, every `C^m` target `φ : EuclideanSpace ℝ (Fin d) → ℝ`, and every
`ε > 0`, there exists `N ∈ singleLayerSet d σ` whose `k`-th Fréchet derivative approximates that of
`φ` within `ε` uniformly on `Ω` for all `k ≤ m`. -/
theorem exists_mem_singleLayerSet_iteratedFDeriv_sub_lt {d m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (m : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (m : ℕ∞) φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ singleLayerSet d σ, ∀ k ≤ m, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ k (fun y ↦ N y - φ y) x‖ < ε := by
  obtain ⟨n, P, hP⟩ := ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt hσ hbdd hnc hΩ hφ hε
  exact ⟨ShallowNetwork.eval σ P, eval_mem_singleLayerSet σ P, hP⟩

/-- **Hornik compact $C^m$ universal approximation for $\mathscr{A}(\sigma)$ (pointwise partial
derivative form).** Under the same hypotheses on `σ`, `Ω`, `φ`, and `ε > 0`, there exists
`N ∈ singleLayerSet d σ` such that $|\partial_x^{(\alpha)} N(x) - \partial_x^{(\alpha)} \varphi(x)|
< \varepsilon$ for all multi-indices `α` with `α.degree ≤ m` and all `x ∈ Ω`. -/
theorem exists_mem_singleLayerSet_euclidPartialDeriv_sub_lt {d m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (m : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (m : ℕ∞) φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ singleLayerSet d σ, ∀ α : MultiIndex d, α.degree ≤ m → ∀ x ∈ Ω,
      |euclidPartialDeriv α N x - euclidPartialDeriv α φ x| < ε := by
  obtain ⟨N, hN, happrox⟩ :=
    exists_mem_singleLayerSet_iteratedFDeriv_sub_lt hσ hbdd hnc hΩ hφ hε
  have hN_cd : ContDiff ℝ (m : ℕ∞) N := contDiff_of_mem_singleLayerSet hσ hN
  refine ⟨N, hN, fun α hα x hx ↦ ?_⟩
  have hN_at : ContDiffAt ℝ α.degree N x :=
    (hN_cd.of_le (by exact_mod_cast hα)).contDiffAt
  have hφ_at : ContDiffAt ℝ α.degree φ x :=
    (hφ.of_le (by exact_mod_cast hα)).contDiffAt
  rw [← euclidPartialDeriv_sub hN_at hφ_at]
  exact (abs_euclidPartialDeriv_le_norm_iteratedFDeriv α (fun y ↦ N y - φ y) x).trans_lt
    (happrox α.degree hα x hx)

/-- **Hornik compact $C^m$ universal approximation for $\mathscr{A}(\sigma)$ ($\max$--$\sup$
form).** If `σ : ℝ → ℝ` is `C^m`, bounded, and nonconstant, `Ω ⊆ EuclideanSpace ℝ (Fin d)` is
compact and nonempty, `φ : EuclideanSpace ℝ (Fin d) → ℝ` is `C^m`, and `ε > 0`, then there exists
`N ∈ singleLayerSet d σ` satisfying
$\max_{|\alpha| \le m} \sup_{x \in \Omega} |\partial_x^{(\alpha)} N(x) -
\partial_x^{(\alpha)} \varphi(x)| < \varepsilon$. -/
theorem exists_mem_singleLayerSet_max_sup_euclidPartialDeriv_sub_lt {d m : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (m : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (m : ℕ∞) φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ singleLayerSet d σ,
      (multiIndicesLe d m).sup' (multiIndicesLe_nonempty d m)
        (fun α ↦ sSup ((fun x ↦ |euclidPartialDeriv α N x - euclidPartialDeriv α φ x|) '' Ω)) <
        ε := by
  obtain ⟨N, hN, happrox⟩ :=
    exists_mem_singleLayerSet_euclidPartialDeriv_sub_lt hσ hbdd hnc hΩ hφ (half_pos hε)
  refine ⟨N, hN, (Finset.sup'_lt_iff (multiIndicesLe_nonempty d m)).mpr fun α hα ↦ ?_⟩
  have hdeg : α.degree ≤ m := mem_multiIndicesLe.mp hα
  have hsup : sSup ((fun x ↦ |euclidPartialDeriv α N x - euclidPartialDeriv α φ x|) '' Ω) ≤
      ε / 2 := by
    refine csSup_le (hΩ_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (happrox α hdeg x hx).le
  exact hsup.trans_lt (half_lt_self hε)

end UniversalApprox

/-! ### Section 5: Bounded nonconstant $C^2$ derivative helper and concrete witnesses -/

section SecondDerivHelper

/-- Every bounded nonconstant `C^2` real activation `σ : ℝ → ℝ` has both a point `t₁` with
`deriv σ t₁ ≠ 0` and a point `t₂` with `deriv (deriv σ) t₂ ≠ 0`. -/
theorem exists_deriv_and_deriv2_ne_zero_of_bounded_nonconstant {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 2 σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    (∃ t₁ : ℝ, deriv σ t₁ ≠ 0) ∧ (∃ t₂ : ℝ, deriv (deriv σ) t₂ ≠ 0) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨s₁, s₂, hne⟩ := hnc
  have hσ12 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) σ := hσ
  have hdiff0 : Differentiable ℝ σ := (contDiff_succ_iff_deriv.mp hσ12).1
  have hcd1 : ContDiff ℝ 1 (deriv σ) := (contDiff_succ_iff_deriv.mp hσ12).2.2
  have hdiff1 : Differentiable ℝ (deriv σ) := hcd1.differentiable one_ne_zero
  refine ⟨?_, ?_⟩
  · by_contra! h1
    exact hne (is_const_of_deriv_eq_zero hdiff0 h1 s₁ s₂)
  · by_contra! h2
    let c : ℝ := deriv σ 0
    have hderiv_const (t : ℝ) : deriv σ t = c :=
      is_const_of_deriv_eq_zero hdiff1 h2 t 0
    let g : ℝ → ℝ := fun t ↦ σ t - c * t
    have hg_hasDeriv (t : ℝ) : HasDerivAt g 0 t := by
      have hd := (hdiff0 t).hasDerivAt.sub ((hasDerivAt_id t).const_mul c)
      rw [hderiv_const t, mul_one, sub_self] at hd
      exact hd
    have hg_diff : Differentiable ℝ g := fun t ↦ (hg_hasDeriv t).differentiableAt
    have hg_deriv (t : ℝ) : deriv g t = 0 := (hg_hasDeriv t).deriv
    have hlin (t : ℝ) : σ t = σ 0 + c * t := by
      have hgt := is_const_of_deriv_eq_zero hg_diff hg_deriv t 0
      dsimp [g] at hgt
      linarith
    rcases eq_or_ne c 0 with hc | hc
    · exact hne (by rw [hlin s₁, hlin s₂]; simp [hc])
    · let tStar : ℝ := (|M| + |σ 0| + 1) / c
      have hval : σ tStar - σ 0 = |M| + |σ 0| + 1 := by
        rw [hlin tStar, add_sub_cancel_left, mul_div_cancel₀ _ hc]
      have htri : |σ tStar - σ 0| ≤ |σ tStar| + |σ 0| := abs_sub _ _
      have hbd1 : |σ tStar| ≤ M := hM tStar
      have hbd2 : M ≤ |M| := le_abs_self M
      have hbd3 : σ tStar - σ 0 ≤ |σ tStar - σ 0| := le_abs_self _
      linarith

/-- Concrete `C^2` universal approximation witness on the closed unit disk in
`EuclideanSpace ℝ (Fin 2)` using `Real.tanh`, approximating the quadratic target
`x ↦ (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2` across all partial derivatives of order `|α| ≤ 2`. -/
theorem witness_tanh_singleLayerSet_closedBall_fin2 :
    ∃ N ∈ singleLayerSet 2 Real.tanh,
      (multiIndicesLe 2 2).sup' (multiIndicesLe_nonempty 2 2)
        (fun α ↦ sSup ((fun x ↦ |euclidPartialDeriv α N x -
          euclidPartialDeriv α (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2) x|) ''
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) < 1 / 10 := by
  have htarget : ContDiff ℝ ((2 : ℕ) : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  exact exists_mem_singleLayerSet_max_sup_euclidPartialDeriv_sub_lt
    (ShallowNetwork.contDiff_tanh.of_le (WithTop.coe_le_coe.mpr le_top))
    ⟨1, ShallowNetwork.abs_tanh_le_one⟩
    ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (nonempty_closedBall.mpr zero_le_one)
    htarget (by norm_num)

end SecondDerivHelper

end Papers.arxiv_2301_13146
