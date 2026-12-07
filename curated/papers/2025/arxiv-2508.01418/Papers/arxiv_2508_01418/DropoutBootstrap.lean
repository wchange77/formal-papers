module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Gibson, "Bayesian Conformal
   Prediction via the Bayesian Bootstrap", arXiv:2508.01418 (v1),
   https://arxiv.org/abs/2508.01418. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Covariance

/-!
# Dropout as Implicit Bootstrapping

This module formalizes Appendix B of Graham Gibson, *Bayesian Conformal Prediction via the
Bayesian Bootstrap* (`arXiv:2508.01418v1`), under standard Lean axioms:

1. **Dropout Layer and Active Parameter Subsets (Appendix B, Equations (1), (2), and (4))**:
   the Hadamard-masked weight matrix $\mathbf{W} \odot \mathbf{m}$, the active parameter index set
   $\Theta_b = \{(i, j) : m_{ij} = 1\}$, the fully connected layer $\mathbf{h} = \sigma(\mathbf{W}
   \cdot \mathbf{x})$, the dropout layer $\sigma((\mathbf{W} \odot \mathbf{m}) \cdot \mathbf{x})$,
   the unscaled dropout pre-activation $(\mathbf{W} \odot \mathbf{m}) \cdot \mathbf{x}$, and the
   inverted-dropout scaled pre-activation $(1 - p)^{-1} ((\mathbf{W} \odot \mathbf{m}) \cdot
   \mathbf{x})$.
2. **Inverted-Dropout Unbiasedness and Variance Monotonicity (Appendix B.6)**:
   exact expectation recovery under $1/(1 - p)$ scaling, exact variance formulas
   $p(1 - p) \sum_j (w_{ij} x_j)^2$ and $\frac{p}{1 - p} \sum_j (w_{ij} x_j)^2$ for pairwise
   independent Bernoulli-variance masks, and strict monotonicity of the scaled pre-activation
   variance in the dropout rate $p \in [0, 1)$.
3. **Product-Bernoulli Mask Law and Concrete Witness (Appendix B, Equation (5))**:
   the factorized product-Bernoulli distribution $\prod_{i,j} \mathrm{Bernoulli}(1 - p)$ on
   binary masks `(I × J) → Bool`, verifying probability-measure normalization, mutual independence,
   moments, unbiasedness, exact scaled variance, and a concrete nonzero `Fin 1 × Fin 2` witness
   at dropout rate $p = 1/2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_01418

open MeasureTheory ProbabilityTheory Matrix

/-! ### Dropout Layers, Hadamard Masks, and Active Parameter Sets -/

section DropoutAlgebra

variable {I J : Type*}

/-- Entrywise (Hadamard) product $\mathbf{W} \odot \mathbf{m}$ of a weight matrix $\mathbf{W}$
and a dropout mask matrix $\mathbf{m}$. -/
def hadamardMask (W m : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ W i j * m i j

theorem hadamardMask_def (W m : Matrix I J ℝ) :
    hadamardMask W m = Matrix.of fun i j ↦ W i j * m i j := by rfl

@[simp, grind =]
theorem hadamardMask_apply (W m : Matrix I J ℝ) (i : I) (j : J) :
    hadamardMask W m i j = W i j * m i j := by rfl

@[simp, grind =]
theorem hadamardMask_ones (W : Matrix I J ℝ) :
    hadamardMask W (Matrix.of fun _ _ ↦ (1 : ℝ)) = W := by
  ext i j
  simp [hadamardMask_apply]

@[simp, grind =]
theorem hadamardMask_zero (W : Matrix I J ℝ) :
    hadamardMask W 0 = 0 := by
  ext i j
  simp [hadamardMask_apply]

/-- The finite set of active parameter indices $\{(i, j) : m_{ij} = 1\}$ retained by a dropout
mask matrix $\mathbf{m}$. -/
def activeParamSet [Fintype I] [Fintype J] (m : Matrix I J ℝ) : Finset (I × J) := by
  classical
  exact Finset.univ.filter fun p : I × J ↦ m p.1 p.2 = 1

@[simp, grind =]
theorem mem_activeParamSet_iff [Fintype I] [Fintype J] (m : Matrix I J ℝ) (p : I × J) :
    p ∈ activeParamSet m ↔ m p.1 p.2 = 1 := by
  classical
  simp [activeParamSet]

@[simp, grind =]
theorem activeParamSet_ones [Fintype I] [Fintype J] :
    activeParamSet (Matrix.of fun (_ : I) (_ : J) ↦ (1 : ℝ)) = Finset.univ := by
  ext p
  simp

@[simp, grind =]
theorem activeParamSet_zero [Fintype I] [Fintype J] :
    activeParamSet (0 : Matrix I J ℝ) = ∅ := by
  ext p
  simp

/-- A fully connected neural network layer $\mathbf{h} = \sigma(\mathbf{W} \cdot \mathbf{x})$
applying an elementwise activation $\sigma : \mathbb{R} \to \mathbb{R}$ to the linear
pre-activation $\mathbf{W} \cdot \mathbf{x}$. -/
def fcLayer [Fintype J] (σ : ℝ → ℝ) (W : Matrix I J ℝ) (x : J → ℝ) : I → ℝ :=
  fun i ↦ σ (W.mulVec x i)

theorem fcLayer_def [Fintype J] (σ : ℝ → ℝ) (W : Matrix I J ℝ) (x : J → ℝ) :
    fcLayer σ W x = fun i ↦ σ (W.mulVec x i) := by rfl

@[simp, grind =]
theorem fcLayer_apply [Fintype J] (σ : ℝ → ℝ) (W : Matrix I J ℝ) (x : J → ℝ) (i : I) :
    fcLayer σ W x i = σ (W.mulVec x i) := by rfl

/-- A dropout-masked fully connected layer $\sigma((\mathbf{W} \odot \mathbf{m}) \cdot
\mathbf{x})$. -/
def dropoutLayer [Fintype J] (σ : ℝ → ℝ) (W m : Matrix I J ℝ) (x : J → ℝ) : I → ℝ :=
  fcLayer σ (hadamardMask W m) x

theorem dropoutLayer_def [Fintype J] (σ : ℝ → ℝ) (W m : Matrix I J ℝ) (x : J → ℝ) :
    dropoutLayer σ W m x = fcLayer σ (hadamardMask W m) x := by rfl

@[simp, grind =]
theorem dropoutLayer_apply [Fintype J] (σ : ℝ → ℝ) (W m : Matrix I J ℝ) (x : J → ℝ) (i : I) :
    dropoutLayer σ W m x i = σ ((hadamardMask W m).mulVec x i) := by rfl

@[simp, grind =]
theorem dropoutLayer_ones [Fintype J] (σ : ℝ → ℝ) (W : Matrix I J ℝ) (x : J → ℝ) :
    dropoutLayer σ W (Matrix.of fun _ _ ↦ (1 : ℝ)) x = fcLayer σ W x := by
  simp [dropoutLayer_def]

/-- The unscaled dropout pre-activation $(\mathbf{W} \odot \mathbf{m}) \cdot \mathbf{x}$. -/
def dropoutPreActivation [Fintype J] (W m : Matrix I J ℝ) (x : J → ℝ) : I → ℝ :=
  (hadamardMask W m).mulVec x

theorem dropoutPreActivation_def [Fintype J] (W m : Matrix I J ℝ) (x : J → ℝ) :
    dropoutPreActivation W m x = (hadamardMask W m).mulVec x := by rfl

@[simp, grind =]
theorem dropoutPreActivation_apply [Fintype J] (W m : Matrix I J ℝ) (x : J → ℝ) (i : I) :
    dropoutPreActivation W m x i = ∑ j : J, W i j * m i j * x j := by
  simp [dropoutPreActivation, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem dropoutPreActivation_ones [Fintype J] (W : Matrix I J ℝ) (x : J → ℝ) :
    dropoutPreActivation W (Matrix.of fun _ _ ↦ (1 : ℝ)) x = W.mulVec x := by
  simp [dropoutPreActivation_def]

/-- Evaluating the dropout layer at output neuron `i` applies $\sigma$ to the dropout
pre-activation at `i`. -/
theorem dropoutLayer_eq_comp_dropoutPreActivation [Fintype J] (σ : ℝ → ℝ) (W m : Matrix I J ℝ)
    (x : J → ℝ) (i : I) :
    dropoutLayer σ W m x i = σ (dropoutPreActivation W m x i) := by rfl

/-- For a binary `{0, 1}` mask matrix, the dropout pre-activation at output neuron `i` equals
the sum of $w_{ij} x_j$ restricted to the active parameter indices in `activeParamSet m`. -/
theorem dropoutPreActivation_eq_sum_activeParamSet [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (W m : Matrix I J ℝ) (x : J → ℝ) (i : I) (hbin : ∀ j : J, m i j = 0 ∨ m i j = 1) :
    dropoutPreActivation W m x i =
      ∑ j ∈ (Finset.univ.filter fun j : J ↦ (i, j) ∈ activeParamSet m), W i j * x j := by
  rw [dropoutPreActivation_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hbin j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The inverted-dropout scaled pre-activation $(1 - p)^{-1} ((\mathbf{W} \odot \mathbf{m}) \cdot
\mathbf{x})$ with dropout probability $p$. -/
def scaledDropoutPreActivation [Fintype J] (p : ℝ) (W m : Matrix I J ℝ) (x : J → ℝ) : I → ℝ :=
  fun i ↦ (1 - p)⁻¹ * dropoutPreActivation W m x i

theorem scaledDropoutPreActivation_def [Fintype J] (p : ℝ) (W m : Matrix I J ℝ) (x : J → ℝ) :
    scaledDropoutPreActivation p W m x =
      fun i ↦ (1 - p)⁻¹ * dropoutPreActivation W m x i := by rfl

@[simp, grind =]
theorem scaledDropoutPreActivation_apply [Fintype J] (p : ℝ) (W m : Matrix I J ℝ) (x : J → ℝ)
    (i : I) :
    scaledDropoutPreActivation p W m x i = (1 - p)⁻¹ * dropoutPreActivation W m x i := by rfl

end DropoutAlgebra

/-! ### Unbiasedness, Variance Formula, and Monotonicity in Dropout Rate -/

section MomentsAndMonotonicity

variable {Ω I J : Type*} [MeasurableSpace Ω]

private theorem integral_finset_sum_real {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, Integrable (f j) μ) :
    ∫ ω, ∑ j ∈ s, f j ω ∂μ = ∑ j ∈ s, ∫ ω, f j ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ s, f j ω) μ := by
      clear ih ha ha_int hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        have hb_int := hs_int b (Finset.mem_insert_self b t)
        have ht_int := iht (fun j hj ↦ hs_int j (Finset.mem_insert_of_mem hj))
        simpa [Finset.sum_insert hb, Pi.add_def] using hb_int.add ht_int
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hsum_int, ih hs_int]

/-- If every mask entry $m_{ij}$ in row $i$ is integrable with mean $1 - p$, then the expected
unscaled dropout pre-activation equals $(1 - p) (\mathbf{W} \cdot \mathbf{x})_i$. -/
theorem integral_dropoutPreActivation [Fintype J] {μ : Measure Ω} {p : ℝ}
    (W : Matrix I J ℝ) (m : Ω → Matrix I J ℝ) (x : J → ℝ) (i : I)
    (hint : ∀ j : J, Integrable (fun ω ↦ m ω i j) μ)
    (hmean : ∀ j : J, ∫ ω, m ω i j ∂μ = 1 - p) :
    ∫ ω, dropoutPreActivation W (m ω) x i ∂μ = (1 - p) * W.mulVec x i := by
  have hfun : (fun ω ↦ dropoutPreActivation W (m ω) x i) =
      fun ω ↦ ∑ j : J, (W i j * x j) * m ω i j := by
    ext ω
    rw [dropoutPreActivation_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, integral_finset_sum_real Finset.univ (fun j _ ↦ (hint j).const_mul (W i j * x j))]
  simp_rw [integral_const_mul, hmean, ← Finset.sum_mul, Matrix.mulVec, dotProduct]
  ring

/-- Inverted-dropout scaling $(1 - p)^{-1}$ makes the random pre-activation unbiased for the
unmasked linear pre-activation $(\mathbf{W} \cdot \mathbf{x})_i$ whenever $p \ne 1$ and every
mask entry in row $i$ has mean $1 - p$. -/
theorem scaledDropoutPreActivation_unbiased [Fintype J] {μ : Measure Ω} {p : ℝ}
    (hp : p ≠ 1) (W : Matrix I J ℝ) (m : Ω → Matrix I J ℝ) (x : J → ℝ) (i : I)
    (hint : ∀ j : J, Integrable (fun ω ↦ m ω i j) μ)
    (hmean : ∀ j : J, ∫ ω, m ω i j ∂μ = 1 - p) :
    ∫ ω, scaledDropoutPreActivation p W (m ω) x i ∂μ = W.mulVec x i := by
  simp_rw [scaledDropoutPreActivation_apply]
  rw [integral_const_mul, integral_dropoutPreActivation W m x i hint hmean]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  exact inv_mul_cancel_left₀ h1p (W.mulVec x i)

/-- Under pairwise independent $L^2$ mask entries in row $i$ with Bernoulli variance $p(1 - p)$,
the unscaled dropout pre-activation has variance $p(1 - p) \sum_j (w_{ij} x_j)^2$. -/
theorem variance_dropoutPreActivation [Fintype J] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ} (W : Matrix I J ℝ) (m : Ω → Matrix I J ℝ) (x : J → ℝ) (i : I)
    (hL2 : ∀ j : J, MemLp (fun ω ↦ m ω i j) 2 μ)
    (hindep : Pairwise fun j₁ j₂ : J ↦ (fun ω ↦ m ω i j₁) ⟂ᵢ[μ] (fun ω ↦ m ω i j₂))
    (hvar : ∀ j : J, Var[fun ω ↦ m ω i j; μ] = p * (1 - p)) :
    Var[fun ω ↦ dropoutPreActivation W (m ω) x i; μ] =
      p * (1 - p) * ∑ j : J, (W i j * x j) ^ 2 := by
  classical
  have hfun : (fun ω ↦ dropoutPreActivation W (m ω) x i) =
      fun ω ↦ ∑ j : J, (W i j * x j) * m ω i j := by
    ext ω
    rw [dropoutPreActivation_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, variance_fun_sum (fun j ↦ (hL2 j).const_mul (W i j * x j))]
  have hrow : ∀ j₁ : J,
      ∑ j₂ : J, cov[fun ω ↦ (W i j₁ * x j₁) * m ω i j₁,
          fun ω ↦ (W i j₂ * x j₂) * m ω i j₂; μ] =
        (W i j₁ * x j₁) ^ 2 * (p * (1 - p)) := by
    intro j₁
    rw [Finset.sum_eq_single j₁]
    · rw [covariance_self ((hL2 j₁).const_mul (W i j₁ * x j₁)).aestronglyMeasurable.aemeasurable,
        variance_const_mul, hvar j₁]
    · intro j₂ _ hne
      rw [covariance_const_mul_left, covariance_const_mul_right,
        (hindep hne.symm).covariance_eq_zero (hL2 j₁) (hL2 j₂), mul_zero, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ j₁) hmem
  simp_rw [hrow, ← Finset.sum_mul]
  ring

/-- Under pairwise independent $L^2$ mask entries in row $i$ with Bernoulli variance $p(1 - p)$
and $p \ne 1$, the inverted-dropout scaled pre-activation has variance
$\frac{p}{1 - p} \sum_j (w_{ij} x_j)^2$. -/
theorem variance_scaledDropoutPreActivation [Fintype J] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ≠ 1) (W : Matrix I J ℝ) (m : Ω → Matrix I J ℝ) (x : J → ℝ) (i : I)
    (hL2 : ∀ j : J, MemLp (fun ω ↦ m ω i j) 2 μ)
    (hindep : Pairwise fun j₁ j₂ : J ↦ (fun ω ↦ m ω i j₁) ⟂ᵢ[μ] (fun ω ↦ m ω i j₂))
    (hvar : ∀ j : J, Var[fun ω ↦ m ω i j; μ] = p * (1 - p)) :
    Var[fun ω ↦ scaledDropoutPreActivation p W (m ω) x i; μ] =
      (p / (1 - p)) * ∑ j : J, (W i j * x j) ^ 2 := by
  simp_rw [scaledDropoutPreActivation_apply]
  rw [variance_const_mul, variance_dropoutPreActivation W m x i hL2 hindep hvar]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  field_simp [h1p]

/-- Whenever at least one weighted input $w_{ij} x_j$ in row $i$ is nonzero, the scaled dropout
variance formula $\frac{p}{1 - p} \sum_j (w_{ij} x_j)^2$ strictly increases with the dropout rate
$p < 1$. -/
theorem variance_scaledDropoutPreActivation_strictMono [Fintype J]
    (W : Matrix I J ℝ) (x : J → ℝ) (i : I)
    {p₁ p₂ : ℝ} (h12 : p₁ < p₂) (hp₂ : p₂ < 1)
    (hW : ∃ j : J, W i j * x j ≠ 0) :
    (p₁ / (1 - p₁)) * ∑ j : J, (W i j * x j) ^ 2 <
      (p₂ / (1 - p₂)) * ∑ j : J, (W i j * x j) ^ 2 := by
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr (h12.trans hp₂)
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂
  have hfrac : p₁ / (1 - p₁) < p₂ / (1 - p₂) := by
    rw [div_lt_div_iff₀ h1p₁ h1p₂]
    nlinarith
  obtain ⟨j₀, hj₀⟩ := hW
  have hsum_pos : 0 < ∑ j : J, (W i j * x j) ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg (W i j * x j))
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  exact mul_lt_mul_of_pos_right hfrac hsum_pos

/-- As a function of the dropout rate $p \in [0, 1)$, the scaled dropout variance formula is
strictly increasing whenever some weighted input $w_{ij} x_j$ in row $i$ is nonzero. -/
theorem strictMonoOn_variance_scaledDropoutPreActivation [Fintype J]
    (W : Matrix I J ℝ) (x : J → ℝ) (i : I) (hW : ∃ j : J, W i j * x j ≠ 0) :
    StrictMonoOn (fun p : ℝ ↦ (p / (1 - p)) * ∑ j : J, (W i j * x j) ^ 2) (Set.Ico 0 1) := by
  intro p₁ _ p₂ hp₂ h12
  exact variance_scaledDropoutPreActivation_strictMono W x i h12 hp₂.2 hW

/-- Higher dropout rates strictly increase the variance of the inverted-dropout scaled
pre-activation whenever at least one weighted input $w_{ij} x_j$ in row $i$ is nonzero. -/
theorem variance_scaledDropoutPreActivation_lt {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype J] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {p₁ p₂ : ℝ} (h12 : p₁ < p₂) (hp₂ : p₂ < 1)
    (W : Matrix I J ℝ) (x : J → ℝ) (i : I) (hW : ∃ j : J, W i j * x j ≠ 0)
    (m₁ : Ω₁ → Matrix I J ℝ) (m₂ : Ω₂ → Matrix I J ℝ)
    (hL2₁ : ∀ j : J, MemLp (fun ω ↦ m₁ ω i j) 2 μ₁)
    (hL2₂ : ∀ j : J, MemLp (fun ω ↦ m₂ ω i j) 2 μ₂)
    (hindep₁ : Pairwise fun j₁ j₂ : J ↦ (fun ω ↦ m₁ ω i j₁) ⟂ᵢ[μ₁] (fun ω ↦ m₁ ω i j₂))
    (hindep₂ : Pairwise fun j₁ j₂ : J ↦ (fun ω ↦ m₂ ω i j₁) ⟂ᵢ[μ₂] (fun ω ↦ m₂ ω i j₂))
    (hvar₁ : ∀ j : J, Var[fun ω ↦ m₁ ω i j; μ₁] = p₁ * (1 - p₁))
    (hvar₂ : ∀ j : J, Var[fun ω ↦ m₂ ω i j; μ₂] = p₂ * (1 - p₂)) :
    Var[fun ω ↦ scaledDropoutPreActivation p₁ W (m₁ ω) x i; μ₁] <
      Var[fun ω ↦ scaledDropoutPreActivation p₂ W (m₂ ω) x i; μ₂] := by
  rw [variance_scaledDropoutPreActivation (h12.trans hp₂).ne W m₁ x i hL2₁ hindep₁ hvar₁,
    variance_scaledDropoutPreActivation hp₂.ne W m₂ x i hL2₂ hindep₂ hvar₂]
  exact variance_scaledDropoutPreActivation_strictMono W x i h12 hp₂ hW

end MomentsAndMonotonicity

/-! ### Factorized Product-Bernoulli Mask Law and Non-Vacuity Witness -/

section ProductBernoulliMask

variable {I J : Type*}

/-- Factorized product-Bernoulli distribution $\prod_{i, j} \mathrm{Bernoulli}(q)$ on binary
dropout masks `(I × J) → Bool`, where $q \in [0, 1]$ is the parameter retention probability
$q = 1 - p$. -/
def productBernoulliMaskMeasure (I J : Type*) [Fintype I] [Fintype J]
    (q : unitInterval) : Measure (I × J → Bool) :=
  Measure.pi fun _ : I × J ↦ bernoulliMeasure true false q

theorem productBernoulliMaskMeasure_def (I J : Type*) [Fintype I] [Fintype J]
    (q : unitInterval) :
    productBernoulliMaskMeasure I J q =
      Measure.pi fun _ : I × J ↦ bernoulliMeasure true false q := by rfl

/-- The factorized product-Bernoulli mask measure is a probability measure. -/
theorem isProbabilityMeasure_productBernoulliMaskMeasure (I J : Type*) [Fintype I] [Fintype J]
    (q : unitInterval) :
    IsProbabilityMeasure (productBernoulliMaskMeasure I J q) := by
  rw [productBernoulliMaskMeasure_def]
  infer_instance

/-- Real-valued `{0, 1}` mask matrix determined by a binary sample `ω : I × J → Bool`. -/
def boolMaskMatrix (ω : I × J → Bool) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ if ω (i, j) then 1 else 0

theorem boolMaskMatrix_def (ω : I × J → Bool) :
    boolMaskMatrix ω = Matrix.of fun i j ↦ if ω (i, j) then 1 else 0 := by rfl

@[simp, grind =]
theorem boolMaskMatrix_apply (ω : I × J → Bool) (i : I) (j : J) :
    boolMaskMatrix ω i j = if ω (i, j) then 1 else 0 := by rfl

/-- An index pair `(i, j)` belongs to `activeParamSet (boolMaskMatrix ω)` if and only if
`ω (i, j) = true`. -/
theorem mem_activeParamSet_boolMaskMatrix_iff [Fintype I] [Fintype J]
    (ω : I × J → Bool) (i : I) (j : J) :
    (i, j) ∈ activeParamSet (boolMaskMatrix ω) ↔ ω (i, j) = true := by
  rw [mem_activeParamSet_iff, boolMaskMatrix_apply]
  cases h : ω (i, j) <;> simp

/-- Under `productBernoulliMaskMeasure`, all mask entries `boolMaskMatrix ω i j` are mutually
independent across index pairs `(i, j) : I × J`. -/
theorem iIndepFun_boolMaskMatrix [Fintype I] [Fintype J] (q : unitInterval) :
    iIndepFun (fun p : I × J ↦ fun ω : I × J → Bool ↦ boolMaskMatrix ω p.1 p.2)
      (productBernoulliMaskMeasure I J q) := by
  rw [productBernoulliMaskMeasure_def]
  have hpi : iIndepFun (fun p : I × J ↦ fun ω : I × J → Bool ↦ if ω p then (1 : ℝ) else 0)
      (Measure.pi fun _ : I × J ↦ bernoulliMeasure true false q) :=
    iIndepFun_pi (X := fun (_ : I × J) (b : Bool) ↦ if b then (1 : ℝ) else 0)
      (fun _ ↦ (measurable_of_finite _).aemeasurable)
  exact hpi

/-- Under `productBernoulliMaskMeasure`, distinct mask entries in a fixed row `i` are pairwise
independent. -/
theorem pairwise_indepFun_boolMaskMatrix_row [Fintype I] [Fintype J]
    (q : unitInterval) (i : I) :
    Pairwise fun j₁ j₂ : J ↦
      (fun ω : I × J → Bool ↦ boolMaskMatrix ω i j₁) ⟂ᵢ[productBernoulliMaskMeasure I J q]
        (fun ω : I × J → Bool ↦ boolMaskMatrix ω i j₂) := by
  intro j₁ j₂ hne
  exact (iIndepFun_boolMaskMatrix (I := I) (J := J) q).indepFun
    (i := (i, j₁)) (j := (i, j₂)) (by simp [hne])

/-- Every binary mask entry belongs to $L^2$ under `productBernoulliMaskMeasure`. -/
theorem memLp_boolMaskMatrix [Fintype I] [Fintype J] (q : unitInterval) (i : I) (j : J) :
    MemLp (fun ω : I × J → Bool ↦ boolMaskMatrix ω i j) 2
      (productBernoulliMaskMeasure I J q) := by
  have : IsProbabilityMeasure (productBernoulliMaskMeasure I J q) :=
    isProbabilityMeasure_productBernoulliMaskMeasure I J q
  refine MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1 (Filter.Eventually.of_forall
    fun ω ↦ ?_)
  rw [boolMaskMatrix_apply]
  cases ω (i, j) <;> simp

/-- Every binary mask entry is integrable under `productBernoulliMaskMeasure`. -/
theorem integrable_boolMaskMatrix [Fintype I] [Fintype J] (q : unitInterval) (i : I) (j : J) :
    Integrable (fun ω : I × J → Bool ↦ boolMaskMatrix ω i j)
      (productBernoulliMaskMeasure I J q) := by
  have : IsProbabilityMeasure (productBernoulliMaskMeasure I J q) :=
    isProbabilityMeasure_productBernoulliMaskMeasure I J q
  exact (memLp_boolMaskMatrix q i j).integrable one_le_two

/-- Each entry of `boolMaskMatrix` has expectation equal to the retention probability $q$ under
`productBernoulliMaskMeasure`. -/
theorem integral_boolMaskMatrix [Fintype I] [Fintype J] (q : unitInterval) (i : I) (j : J) :
    ∫ ω : I × J → Bool, boolMaskMatrix ω i j ∂productBernoulliMaskMeasure I J q = (q : ℝ) := by
  rw [productBernoulliMaskMeasure_def]
  have hmp : MeasurePreserving (Function.eval (i, j))
      (Measure.pi fun _ : I × J ↦ bernoulliMeasure true false q)
      (bernoulliMeasure true false q) :=
    measurePreserving_eval (fun _ : I × J ↦ bernoulliMeasure true false q) (i, j)
  have heq : ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂bernoulliMeasure true false q =
      ∫ ω : I × J → Bool, boolMaskMatrix ω i j
        ∂(Measure.pi fun _ : I × J ↦ bernoulliMeasure true false q) := by
    calc
      ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂bernoulliMeasure true false q
        = ∫ b : Bool, (if b then (1 : ℝ) else 0)
            ∂Measure.map (Function.eval (i, j))
              (Measure.pi fun _ : I × J ↦ bernoulliMeasure true false q) := by
          rw [hmp.map_eq]
      _ = ∫ ω : I × J → Bool, (if ω (i, j) then (1 : ℝ) else 0)
            ∂(Measure.pi fun _ : I × J ↦ bernoulliMeasure true false q) :=
          integral_map (measurable_pi_apply (i, j)).aemeasurable
            (measurable_of_finite _).aestronglyMeasurable
      _ = _ := by rfl
  rw [← heq, integral_bernoulliMeasure]
  simp

/-- Each entry of `boolMaskMatrix` has Bernoulli variance $(1 - q) q$ under
`productBernoulliMaskMeasure`. -/
theorem variance_boolMaskMatrix [Fintype I] [Fintype J] (q : unitInterval) (i : I) (j : J) :
    Var[fun ω : I × J → Bool ↦ boolMaskMatrix ω i j; productBernoulliMaskMeasure I J q] =
      (1 - (q : ℝ)) * (q : ℝ) := by
  have : IsProbabilityMeasure (productBernoulliMaskMeasure I J q) :=
    isProbabilityMeasure_productBernoulliMaskMeasure I J q
  rw [variance_eq_sub (memLp_boolMaskMatrix q i j)]
  have hsq : (fun ω : I × J → Bool ↦ boolMaskMatrix ω i j) ^ (2 : ℕ) =
      fun ω : I × J → Bool ↦ boolMaskMatrix ω i j := by
    ext ω
    simp only [Pi.pow_apply, boolMaskMatrix_apply]
    cases ω (i, j) <;> simp
  rw [hsq, integral_boolMaskMatrix q i j]
  ring

/-- Under the factorized product-Bernoulli mask distribution with retention probability $1 - p$
($0 \le p < 1$), the inverted-dropout scaled pre-activation is unbiased. -/
theorem scaledDropoutPreActivation_unbiased_productBernoulli [Fintype I] [Fintype J]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (W : Matrix I J ℝ) (x : J → ℝ) (i : I) :
    ∫ ω : I × J → Bool, scaledDropoutPreActivation p W (boolMaskMatrix ω) x i
      ∂productBernoulliMaskMeasure I J ⟨1 - p, sub_nonneg.mpr hp1.le, by linarith⟩ =
        W.mulVec x i := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp1.le, by linarith⟩
  exact scaledDropoutPreActivation_unbiased hp1.ne W boolMaskMatrix x i
    (fun j ↦ integrable_boolMaskMatrix q i j)
    (fun j ↦ integral_boolMaskMatrix q i j)

/-- Under the factorized product-Bernoulli mask distribution with retention probability $1 - p$
($0 \le p < 1$), the inverted-dropout scaled pre-activation has exact variance
$\frac{p}{1 - p} \sum_j (w_{ij} x_j)^2$. -/
theorem variance_scaledDropoutPreActivation_productBernoulli [Fintype I] [Fintype J]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (W : Matrix I J ℝ) (x : J → ℝ) (i : I) :
    Var[fun ω : I × J → Bool ↦ scaledDropoutPreActivation p W (boolMaskMatrix ω) x i;
      productBernoulliMaskMeasure I J ⟨1 - p, sub_nonneg.mpr hp1.le, by linarith⟩] =
        (p / (1 - p)) * ∑ j : J, (W i j * x j) ^ 2 := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp1.le, by linarith⟩
  have : IsProbabilityMeasure (productBernoulliMaskMeasure I J q) :=
    isProbabilityMeasure_productBernoulliMaskMeasure I J q
  exact variance_scaledDropoutPreActivation hp1.ne W boolMaskMatrix x i
    (fun j ↦ memLp_boolMaskMatrix q i j)
    (pairwise_indepFun_boolMaskMatrix_row q i)
    (fun j ↦ by
      rw [variance_boolMaskMatrix q i j]
      change (1 - (1 - p)) * (1 - p) = p * (1 - p)
      ring)

/-- Concrete non-vacuity witness at dropout rate $p = 1/2$ on a $1 \times 2$ weight matrix
$\mathbf{W} = \begin{pmatrix} 1 & 2 \end{pmatrix}$ and input $\mathbf{x} = (3, 4)^\top$:
the inverted-dropout scaled pre-activation has exact expectation $11$ and exact variance $73$. -/
theorem fairDropoutWitness_unbiased_and_variance :
    let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let μ := productBernoulliMaskMeasure (Fin 1) (Fin 2) q
    let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
    let x : Fin 2 → ℝ := ![3, 4]
    (∫ ω, scaledDropoutPreActivation (1 / 2 : ℝ) W (boolMaskMatrix ω) x 0 ∂μ = 11) ∧
    (Var[fun ω ↦ scaledDropoutPreActivation (1 / 2 : ℝ) W (boolMaskMatrix ω) x 0; μ] = 73) := by
  intro q μ W x
  have hqeq : (⟨1 - (1 / 2 : ℝ), by norm_num, by norm_num⟩ : unitInterval) = q := by
    ext
    norm_num
  have hμ : productBernoulliMaskMeasure (Fin 1) (Fin 2)
      ⟨1 - (1 / 2 : ℝ), by norm_num, by norm_num⟩ = μ := by
    simp only [μ, hqeq]
  constructor
  · have hu := scaledDropoutPreActivation_unbiased_productBernoulli
      (I := Fin 1) (J := Fin 2) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) W x 0
    rw [hμ] at hu
    rw [hu]
    simp [W, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · have hv := variance_scaledDropoutPreActivation_productBernoulli
      (I := Fin 1) (J := Fin 2) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) W x 0
    rw [hμ] at hv
    rw [hv]
    simp [W, x, Fin.sum_univ_two]
    norm_num

end ProductBernoulliMask

end Papers.arxiv_2508_01418

end

end
