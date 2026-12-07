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

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2503_12295.ZeroGradientSetup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.RCLike.Basic

/-!
# Zero-Gradient Population Loss, Self-Gradient Expectations, and Symmetric Measures

Formalizes the independent zero-mean noise model, population squared-error loss, gradient-integral
interchange, self-gradient expectations (`lem: exp-val-of-zij-times-partialdiv`), and explicit
non-degenerate symmetric product measures from `arXiv:2503.12295v1`, proved under standard Lean
axioms.

## Source correspondence

* `appendix/theorems/dervis/notation.tex` (`assume-training-data`, `eq: loss-func`, `prop: T3=0`).
* `appendix/theorems/dervis/statements.tex` (`assume: unique solution`,
  `assume-linear-wandwbar-neq-0`, `cor: zero-weights`, `lem: exp-val-of-zij-times-partialdiv`).
-/

public section

namespace Papers.arxiv_2503_12295

open MeasureTheory Matrix
open scoped ENNReal

private theorem hasDerivAt_affine_centered (b a t₀ : ℝ) :
    HasDerivAt (fun t ↦ b + a * (t - t₀)) a t₀ := by
  simpa using (((hasDerivAt_id t₀).sub_const t₀).const_mul a).const_add b

private theorem integrable_add_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg

private theorem integrable_sub_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := hf.sub hg

private theorem integrable_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simpa [Finset.sum_insert ha] using integrable_add_fun (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_add_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) := integral_add hf hg

private theorem integral_sub_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x - g x ∂μ) = (∫ x, f x ∂μ) - (∫ x, g x ∂μ) := integral_sub hf hg

private theorem integral_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add_fun (hf a (Finset.mem_insert_self a s))
        (integrable_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_sum_eq_zero_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ)
    (hz : ∀ i ∈ s, (∫ x, f i x ∂μ) = 0) : (∫ x, ∑ i ∈ s, f i x ∂μ) = 0 := by
  rw [integral_sum_fun s hf]; exact Finset.sum_eq_zero hz

private theorem integral_sum_eq_single_fun {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} (i₀ : ι) {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hz : ∀ i, i ≠ i₀ → (∫ x, f i x ∂μ) = 0) :
    (∫ x, ∑ i : ι, f i x ∂μ) = ∫ x, f i₀ x ∂μ := by
  rw [integral_sum_fun Finset.univ fun i _ ↦ hf i]
  exact Finset.sum_eq_single i₀ (fun i _ hi ↦ hz i hi) (fun h ↦ False.elim (h (Finset.mem_univ _)))

/-! ### 4. Independent Zero-Mean Noise, Squared Loss, and Gradient Interchange -/

/-- Noise distribution predicate on `ℝ^{N × dOut}`: probability measure with integrable first and
second entrywise moments and zero mean on every coordinate. -/
def IsZeroMeanNoise {N dOut : ℕ} (μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)) : Prop :=
  IsProbabilityMeasure μE ∧ (∀ i j, Integrable (fun E ↦ E i j) μE) ∧
    (∀ i j, Integrable (fun E ↦ (E i j) ^ 2) μE) ∧ (∀ i j, (∫ E, E i j ∂μE) = 0)

theorem isZeroMeanNoise_def {N dOut : ℕ} (μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)) :
    IsZeroMeanNoise μE =
      (IsProbabilityMeasure μE ∧ (∀ i j, Integrable (fun E ↦ E i j) μE) ∧
        (∀ i j, Integrable (fun E ↦ (E i j) ^ 2) μE) ∧ (∀ i j, (∫ E, E i j ∂μE) = 0)) := by rfl

@[simp, grind =] theorem isZeroMeanNoise_iff {N dOut : ℕ}
    {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)} :
    IsZeroMeanNoise μE ↔
      IsProbabilityMeasure μE ∧ (∀ i j, Integrable (fun E ↦ E i j) μE) ∧
        (∀ i j, Integrable (fun E ↦ (E i j) ^ 2) μE) ∧ (∀ i j, (∫ E, E i j ∂μE) = 0) := by rfl

/-- Entrywise squared error `(Z_{i, j} - f(u)_{i, j} - E_{i, j})^2`. -/
def entrySqLoss {N d dOut : ℕ} (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (u : Matrix (Fin N) (Fin d) ℝ) (E : Matrix (Fin N) (Fin dOut) ℝ)
    (i : Fin N) (j : Fin dOut) : ℝ :=
  (bcTruncZ θ u c dOut hc i j - f u i j - E i j) ^ 2

theorem entrySqLoss_def {N d dOut : ℕ} (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (u : Matrix (Fin N) (Fin d) ℝ) (E : Matrix (Fin N) (Fin dOut) ℝ)
    (i : Fin N) (j : Fin dOut) :
    entrySqLoss θ f c hc u E i j = (bcTruncZ θ u c dOut hc i j - f u i j - E i j) ^ 2 := by rfl

/-- Sample squared loss `L(u, E) = ∑_{i, j} (Z_{i, j} - f(u)_{i, j} - E_{i, j})^2`. -/
def sampleSqLoss {N d dOut : ℕ} (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (u : Matrix (Fin N) (Fin d) ℝ) (E : Matrix (Fin N) (Fin dOut) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin dOut, entrySqLoss θ f c hc u E i j

theorem sampleSqLoss_def {N d dOut : ℕ} (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (u : Matrix (Fin N) (Fin d) ℝ) (E : Matrix (Fin N) (Fin dOut) ℝ) :
    sampleSqLoss θ f c hc u E = ∑ i : Fin N, ∑ j : Fin dOut, entrySqLoss θ f c hc u E i j := by rfl

/-- Population squared loss `E_{(u, E) ~ μU × μE}[L(u, E)]`. -/
noncomputable def expectedSqLoss {N d dOut : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ))
    (μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d) : ℝ :=
  ∫ p, sampleSqLoss θ f c hc p.1 p.2 ∂(μU.prod μE)

theorem expectedSqLoss_def {N d dOut : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ))
    (μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d) :
    expectedSqLoss μU μE θ f c hc = ∫ p, sampleSqLoss θ f c hc p.1 p.2 ∂(μU.prod μE) := by rfl

/-- Expected sample partial derivative with respect to `W_{ℓ, j'}`. -/
noncomputable def expectedGradW {N d dOut : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ))
    (μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (ℓ j' : Fin d) : ℝ :=
  ∫ p, deriv (fun t ↦ sampleSqLoss (updateW θ ℓ j' t) f c hc p.1 p.2) (θ.W ℓ j') ∂(μU.prod μE)

theorem expectedGradW_def {N d dOut : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ))
    (μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (ℓ j' : Fin d) :
    expectedGradW μU μE θ f c hc ℓ j' =
      ∫ p, deriv (fun t ↦ sampleSqLoss (updateW θ ℓ j' t) f c hc p.1 p.2)
        (θ.W ℓ j') ∂(μU.prod μE) := by rfl

/-- Expected sample partial derivative with respect to `K_{k, j'}` (`θ.H k j'`). -/
noncomputable def expectedGradK {N d dOut : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ))
    (μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (k : Fin N) (j' : Fin d) : ℝ :=
  ∫ p, deriv (fun t ↦ sampleSqLoss (updateK θ k j' t) f c hc p.1 p.2) (θ.H k j') ∂(μU.prod μE)

theorem expectedGradK_def {N d dOut : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ))
    (μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (k : Fin N) (j' : Fin d) :
    expectedGradK μU μE θ f c hc k j' =
      ∫ p, deriv (fun t ↦ sampleSqLoss (updateK θ k j' t) f c hc p.1 p.2)
        (θ.H k j') ∂(μU.prod μE) := by rfl

/-- Expected sample partial derivative with respect to `B₁_{i', j'}`. -/
noncomputable def expectedGradB₁ {N d dOut : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ))
    (μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (i' : Fin N) (j' : Fin d) : ℝ :=
  ∫ p, deriv (fun t ↦ sampleSqLoss (updateB₁ θ i' j' t) f c hc p.1 p.2) (θ.B₁ i' j') ∂(μU.prod μE)

theorem expectedGradB₁_def {N d dOut : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ))
    (μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (i' : Fin N) (j' : Fin d) :
    expectedGradB₁ μU μE θ f c hc i' j' =
      ∫ p, deriv (fun t ↦ sampleSqLoss (updateB₁ θ i' j' t) f c hc p.1 p.2)
        (θ.B₁ i' j') ∂(μU.prod μE) := by rfl

/-- Expected sample partial derivative with respect to `B₂_{i', j'}`. -/
noncomputable def expectedGradB₂ {N d dOut : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ))
    (μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (i' : Fin N) (j' : Fin d) : ℝ :=
  ∫ p, deriv (fun t ↦ sampleSqLoss (updateB₂ θ i' j' t) f c hc p.1 p.2) (θ.B₂ i' j') ∂(μU.prod μE)

theorem expectedGradB₂_def {N d dOut : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ))
    (μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (i' : Fin N) (j' : Fin d) :
    expectedGradB₂ μU μE θ f c hc i' j' =
      ∫ p, deriv (fun t ↦ sampleSqLoss (updateB₂ θ i' j' t) f c hc p.1 p.2)
        (θ.B₂ i' j') ∂(μU.prod μE) := by rfl

/-- First gradient term `T^{(1)}_{i, j} = Z_{i, j} (∂Z_{i, j} / ∂x)`. -/
noncomputable def T1 {N d : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (c dOut : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) : ℝ :=
  bcTruncZ θ u c dOut hc i j * partialZ x θ u c dOut hc i j

theorem T1_def {N d : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (c dOut : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) :
    T1 x θ u c dOut hc i j = bcTruncZ θ u c dOut hc i j * partialZ x θ u c dOut hc i j := by rfl

/-- Second gradient term `T^{(2)}_{i, j} = f(u)_{i, j} (∂Z_{i, j} / ∂x)`. -/
noncomputable def T2 {N d dOut : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (u : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) (j : Fin dOut) : ℝ :=
  f u i j * partialZ x θ u c dOut hc i j

theorem T2_def {N d dOut : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d)
    (u : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) (j : Fin dOut) :
    T2 x θ f c hc u i j = f u i j * partialZ x θ u c dOut hc i j := by rfl

/-- Third gradient term `T^{(3)}_{i, j} = E_{i, j} (∂Z_{i, j} / ∂x)`. -/
noncomputable def T3 {N d dOut : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (c : ℕ) (hc : c + dOut ≤ d) (u : Matrix (Fin N) (Fin d) ℝ)
    (E : Matrix (Fin N) (Fin dOut) ℝ) (i : Fin N) (j : Fin dOut) : ℝ :=
  E i j * partialZ x θ u c dOut hc i j

theorem T3_def {N d dOut : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (c : ℕ) (hc : c + dOut ≤ d) (u : Matrix (Fin N) (Fin d) ℝ)
    (E : Matrix (Fin N) (Fin dOut) ℝ) (i : Fin N) (j : Fin dOut) :
    T3 x θ c hc u E i j = E i j * partialZ x θ u c dOut hc i j := by rfl

private theorem deriv_quad_centered (c₀ c₁ c₂ t₀ : ℝ) :
    deriv (fun t : ℝ ↦ c₀ + c₁ * (t - t₀) + c₂ * (t - t₀) ^ 2) t₀ = c₁ := by
  have h2 : HasDerivAt (fun t : ℝ ↦ c₂ * (t - t₀) ^ 2) 0 t₀ := by
    simpa using (((hasDerivAt_id t₀).sub_const t₀).pow 2).const_mul c₂
  have h := (hasDerivAt_affine_centered c₀ c₁ t₀).add h2
  rw [add_zero] at h; exact h.deriv

private theorem entrySqLoss_update_eq_quad {N d dOut : ℕ} (x : LayerCoord N d)
    (θ : BaseConvLayer N d) (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (c : ℕ) (hc : c + dOut ≤ d) (u : Matrix (Fin N) (Fin d) ℝ)
    (E : Matrix (Fin N) (Fin dOut) ℝ) (i : Fin N) (j : Fin dOut) (t : ℝ) :
    entrySqLoss (x.update θ t) f c hc u E i j =
      entrySqLoss θ f c hc u E i j +
        (2 * (T1 x θ u c dOut hc i j - T2 x θ f c hc u i j - T3 x θ c hc u E i j)) *
          (t - x.get θ) + (partialZ x θ u c dOut hc i j) ^ 2 * (t - x.get θ) ^ 2 := by
  rw [entrySqLoss_def, entrySqLoss_def, bcTruncZ_update_eq_affine, T1_def, T2_def, T3_def]; ring

/-- Decomposition `∂ L̄_{i, j} / ∂x = 2 (T^{(1)}_{i, j} - T^{(2)}_{i, j} - T^{(3)}_{i, j})`. -/
theorem deriv_entrySqLoss_eq_two_mul_T1_sub_T2_sub_T3 {N d dOut : ℕ} (x : LayerCoord N d)
    (θ : BaseConvLayer N d) (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (c : ℕ) (hc : c + dOut ≤ d) (u : Matrix (Fin N) (Fin d) ℝ)
    (E : Matrix (Fin N) (Fin dOut) ℝ) (i : Fin N) (j : Fin dOut) :
    deriv (fun t ↦ entrySqLoss (x.update θ t) f c hc u E i j) (x.get θ) =
      2 * (T1 x θ u c dOut hc i j - T2 x θ f c hc u i j - T3 x θ c hc u E i j) := by
  simp_rw [entrySqLoss_update_eq_quad]; exact deriv_quad_centered _ _ _ _

/-- Vanishing expectation of the noise cross-term `E_{u, E}[T^{(3)}_{i, j}] = 0`. -/
theorem expected_T3_eq_zero {N d dOut : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)} (hU : IsMomentSymmetricPos μU)
    (hE : IsZeroMeanNoise μE) (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (c : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) :
    (∫ p, T3 x θ c hc p.1 p.2 i j ∂(μU.prod μE)) = 0 := by
  have := hU.isProbabilityMeasure; have := hE.1
  have h1 : (fun p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin N) (Fin dOut) ℝ ↦
      T3 x θ c hc p.1 p.2 i j) = fun p ↦ partialZ x θ p.1 c dOut hc i j * p.2 i j :=
    funext fun _ ↦ by rw [T3_def, mul_comm]
  rw [h1]
  exact (integral_prod_mul (fun u ↦ partialZ x θ u c dOut hc i j)
    (fun E : Matrix (Fin N) (Fin dOut) ℝ ↦ E i j)).trans (by rw [hE.2.2.2 i j, mul_zero])

private theorem integrable_entrySqLoss_prod {N d dOut : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)}
    (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) :
    Integrable (fun p ↦ entrySqLoss θ f c hc p.1 p.2 i j) (μU.prod μE) := by
  have := hU.isProbabilityMeasure; have := hE.1
  have hdiff := (memLp_bcTruncZ hU θ c dOut hc i j).sub (hf i j)
  have h1 := hdiff.integrable_sq.mul_prod (integrable_const (1 : ℝ) (μ := μE))
  have h2 := ((hdiff.integrable one_le_two).const_mul 2).mul_prod (hE.2.1 i j)
  have h3 := (integrable_const (1 : ℝ) (μ := μU)).mul_prod (hE.2.2.1 i j)
  exact (integrable_add_fun (integrable_sub_fun h1 h2) h3).congr
    (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [entrySqLoss, Pi.sub_apply]; ring)

private theorem integrable_T1 {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) :
    Integrable (fun u ↦ T1 x θ u c dOut hc i j) μU :=
  (memLp_bcTruncZ hU θ c dOut hc i j).integrable_mul (memLp_partialZ hU x θ c dOut hc i j)

private theorem integrable_T2 {N d dOut : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) : Integrable (fun u ↦ T2 x θ f c hc u i j) μU :=
  (hf i j).integrable_mul (memLp_partialZ hU x θ c dOut hc i j)

private theorem integrable_T3_prod {N d dOut : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)} (hU : IsMomentSymmetricPos μU)
    (hE : IsZeroMeanNoise μE) (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (c : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) :
    Integrable (fun p ↦ T3 x θ c hc p.1 p.2 i j) (μU.prod μE) := by
  have := hU.isProbabilityMeasure
  exact (((memLp_partialZ hU x θ c dOut hc i j).integrable one_le_two).mul_prod
    (hE.2.1 i j)).congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

private theorem deriv_sampleSqLoss_eq_sum {N d dOut : ℕ} (x : LayerCoord N d)
    (θ : BaseConvLayer N d) (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (c : ℕ) (hc : c + dOut ≤ d) (u : Matrix (Fin N) (Fin d) ℝ)
    (E : Matrix (Fin N) (Fin dOut) ℝ) :
    deriv (fun t ↦ sampleSqLoss (x.update θ t) f c hc u E) (x.get θ) =
      ∑ i : Fin N, ∑ j : Fin dOut,
        2 * (T1 x θ u c dOut hc i j - T2 x θ f c hc u i j - T3 x θ c hc u E i j) := by
  have hquad : (fun t ↦ sampleSqLoss (x.update θ t) f c hc u E) = fun t ↦
      sampleSqLoss θ f c hc u E +
        (∑ i : Fin N, ∑ j : Fin dOut,
          2 * (T1 x θ u c dOut hc i j - T2 x θ f c hc u i j - T3 x θ c hc u E i j)) *
          (t - x.get θ) +
        (∑ i : Fin N, ∑ j : Fin dOut, (partialZ x θ u c dOut hc i j) ^ 2) * (t - x.get θ) ^ 2 := by
    funext t
    simp only [sampleSqLoss_def, entrySqLoss_update_eq_quad, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hquad]; exact deriv_quad_centered _ _ _ _

private theorem deriv_expectedSqLoss_coord {N d dOut : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)}
    (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE) (x : LayerCoord N d)
    (θ : BaseConvLayer N d) (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d) :
    deriv (fun t ↦ expectedSqLoss μU μE (x.update θ t) f c hc) (x.get θ) =
      ∫ p, deriv (fun t ↦ sampleSqLoss (x.update θ t) f c hc p.1 p.2)
        (x.get θ) ∂(μU.prod μE) := by
  have := hU.isProbabilityMeasure; have := hE.1
  have hint0 : Integrable (fun p ↦ sampleSqLoss θ f c hc p.1 p.2) (μU.prod μE) :=
    integrable_sum_fun _ fun i _ ↦ integrable_sum_fun _ fun j _ ↦
      integrable_entrySqLoss_prod hU hE θ f hf c hc i j
  have hint1 : Integrable (fun p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin N) (Fin dOut) ℝ ↦
      ∑ i : Fin N, ∑ j : Fin dOut,
        2 * (T1 x θ p.1 c dOut hc i j - T2 x θ f c hc p.1 i j - T3 x θ c hc p.1 p.2 i j))
      (μU.prod μE) :=
    integrable_sum_fun _ fun i _ ↦ integrable_sum_fun _ fun j _ ↦ by
      have ha := (integrable_sub_fun (integrable_T1 hU x θ c dOut hc i j)
        (integrable_T2 hU x θ f hf c hc i j)).mul_prod (integrable_const (1 : ℝ) (μ := μE))
      exact (integrable_sub_fun (ha.congr (Filter.Eventually.of_forall fun _ ↦ mul_one _))
        (integrable_T3_prod hU hE x θ c hc i j)).const_mul 2
  have hint2 : Integrable (fun p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin N) (Fin dOut) ℝ ↦
      ∑ i : Fin N, ∑ j : Fin dOut, (partialZ x θ p.1 c dOut hc i j) ^ 2) (μU.prod μE) :=
    integrable_sum_fun _ fun i _ ↦ integrable_sum_fun _ fun j _ ↦ by
      simpa using ((memLp_partialZ hU x θ c dOut hc i j).integrable_sq.mul_prod
        (integrable_const (1 : ℝ) (μ := μE)))
  have hexp : (fun t ↦ expectedSqLoss μU μE (x.update θ t) f c hc) = fun t ↦
      expectedSqLoss μU μE θ f c hc +
        (∫ p, deriv (fun s ↦ sampleSqLoss (x.update θ s) f c hc p.1 p.2)
          (x.get θ) ∂(μU.prod μE)) * (t - x.get θ) +
        (∫ p, ∑ i : Fin N, ∑ j : Fin dOut,
          (partialZ x θ p.1 c dOut hc i j) ^ 2 ∂(μU.prod μE)) * (t - x.get θ) ^ 2 := by
    funext t; rw [expectedSqLoss_def]
    have hpt : (fun p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin N) (Fin dOut) ℝ ↦
        sampleSqLoss (x.update θ t) f c hc p.1 p.2) = fun p ↦
          (sampleSqLoss θ f c hc p.1 p.2 +
            deriv (fun s ↦ sampleSqLoss (x.update θ s) f c hc p.1 p.2) (x.get θ) *
              (t - x.get θ)) +
            (∑ i : Fin N, ∑ j : Fin dOut, (partialZ x θ p.1 c dOut hc i j) ^ 2) *
              (t - x.get θ) ^ 2 := by
      funext p; rw [deriv_sampleSqLoss_eq_sum]
      simp only [sampleSqLoss_def, entrySqLoss_update_eq_quad, Finset.sum_add_distrib,
        Finset.sum_mul]
    have hint1' : Integrable (fun p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin N) (Fin dOut) ℝ ↦
        deriv (fun s ↦ sampleSqLoss (x.update θ s) f c hc p.1 p.2) (x.get θ)) (μU.prod μE) := by
      simpa [deriv_sampleSqLoss_eq_sum] using hint1
    rw [hpt, integral_add_fun (integrable_add_fun hint0 (hint1'.mul_const _)) (hint2.mul_const _),
      integral_add_fun hint0 (hint1'.mul_const _), integral_mul_const, integral_mul_const,
      expectedSqLoss_def]
  rw [hexp]; exact deriv_quad_centered _ _ _ _

/-- Interchange of `deriv` and `∫` along `W_{ℓ, j'}` for square-integrable target `f`. -/
theorem deriv_expectedSqLoss_updateW {N d dOut : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)} (hU : IsMomentSymmetricPos μU)
    (hE : IsZeroMeanNoise μE) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d) (ℓ j' : Fin d) :
    deriv (fun t ↦ expectedSqLoss μU μE (updateW θ ℓ j' t) f c hc) (θ.W ℓ j') =
      expectedGradW μU μE θ f c hc ℓ j' :=
  by simpa [expectedGradW_def] using deriv_expectedSqLoss_coord hU hE (.weight ℓ j') θ f hf c hc

/-- Interchange of `deriv` and `∫` along `K_{k, j'}` for square-integrable target `f`. -/
theorem deriv_expectedSqLoss_updateK {N d dOut : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)} (hU : IsMomentSymmetricPos μU)
    (hE : IsZeroMeanNoise μE) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d)
    (k : Fin N) (j' : Fin d) :
    deriv (fun t ↦ expectedSqLoss μU μE (updateK θ k j' t) f c hc) (θ.H k j') =
      expectedGradK μU μE θ f c hc k j' :=
  by simpa [expectedGradK_def] using deriv_expectedSqLoss_coord hU hE (.kernel k j') θ f hf c hc

/-- Interchange of `deriv` and `∫` along `B₁_{i', j'}` for square-integrable target `f`. -/
theorem deriv_expectedSqLoss_updateB₁ {N d dOut : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)} (hU : IsMomentSymmetricPos μU)
    (hE : IsZeroMeanNoise μE) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d)
    (i' : Fin N) (j' : Fin d) :
    deriv (fun t ↦ expectedSqLoss μU μE (updateB₁ θ i' j' t) f c hc) (θ.B₁ i' j') =
      expectedGradB₁ μU μE θ f c hc i' j' :=
  by simpa [expectedGradB₁_def] using deriv_expectedSqLoss_coord hU hE (.bias₁ i' j') θ f hf c hc

/-- Interchange of `deriv` and `∫` along `B₂_{i', j'}` for square-integrable target `f`. -/
theorem deriv_expectedSqLoss_updateB₂ {N d dOut : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)} (hU : IsMomentSymmetricPos μU)
    (hE : IsZeroMeanNoise μE) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d)
    (i' : Fin N) (j' : Fin d) :
    deriv (fun t ↦ expectedSqLoss μU μE (updateB₂ θ i' j' t) f c hc) (θ.B₂ i' j') =
      expectedGradB₂ μU μE θ f c hc i' j' :=
  by simpa [expectedGradB₂_def] using deriv_expectedSqLoss_coord hU hE (.bias₂ i' j') θ f hf c hc

/-- Noise-free sum decomposition of expected coordinate gradients using `expected_T3_eq_zero`. -/
theorem expectedGrad_coord_eq_sum {N d dOut : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    {μE : Measure (Matrix (Fin N) (Fin dOut) ℝ)} (hU : IsMomentSymmetricPos μU)
    (hE : IsZeroMeanNoise μE) (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ)
    (hf : ∀ i j, MemLp (fun u ↦ f u i j) 2 μU) (c : ℕ) (hc : c + dOut ≤ d) :
    (∫ p, deriv (fun t ↦ sampleSqLoss (x.update θ t) f c hc p.1 p.2)
        (x.get θ) ∂(μU.prod μE)) =
      ∑ i : Fin N, ∑ j : Fin dOut,
        2 * ((∫ u, T1 x θ u c dOut hc i j ∂μU) - (∫ u, T2 x θ f c hc u i j ∂μU)) := by
  have := hU.isProbabilityMeasure; have := hE.1; simp_rw [deriv_sampleSqLoss_eq_sum]
  have h12 (i : Fin N) (j : Fin dOut) :
      Integrable (fun p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin N) (Fin dOut) ℝ ↦
        T1 x θ p.1 c dOut hc i j - T2 x θ f c hc p.1 i j) (μU.prod μE) := by
    have ha := (integrable_sub_fun (integrable_T1 hU x θ c dOut hc i j)
      (integrable_T2 hU x θ f hf c hc i j)).mul_prod (integrable_const (1 : ℝ) (μ := μE))
    exact ha.congr (Filter.Eventually.of_forall fun _ ↦ mul_one _)
  have hint (i : Fin N) (j : Fin dOut) :=
    (integrable_sub_fun (h12 i j) (integrable_T3_prod hU hE x θ c hc i j)).const_mul 2
  rw [integral_sum_fun _ fun i _ ↦ integrable_sum_fun _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_fun _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_sub_fun (h12 i j) (integrable_T3_prod hU hE x θ c hc i j),
    expected_T3_eq_zero hU hE x θ c hc i j, sub_zero]; congr 1
  have hprod := integral_prod_mul (μ := μU) (ν := μE)
    (fun u ↦ T1 x θ u c dOut hc i j - T2 x θ f c hc u i j) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul] at hprod
  rw [hprod, integral_sub_fun (integrable_T1 hU x θ c dOut hc i j)
    (integrable_T2 hU x θ f hf c hc i j)]

/-- At zero weights `θ = 0`, all expected partial derivatives of `expectedSqLoss` vanish. -/
theorem cor_zero_weights_expectedGrad {N d dOut : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ))
    (μE : Measure (Matrix (Fin N) (Fin dOut) ℝ))
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) (c : ℕ) (hc : c + dOut ≤ d) :
    (∀ ℓ j', expectedGradW μU μE (0 : BaseConvLayer N d) f c hc ℓ j' = 0) ∧
      (∀ k j', expectedGradK μU μE (0 : BaseConvLayer N d) f c hc k j' = 0) ∧
      (∀ i' j', expectedGradB₁ μU μE (0 : BaseConvLayer N d) f c hc i' j' = 0) ∧
      (∀ i' j', expectedGradB₂ μU μE (0 : BaseConvLayer N d) f c hc i' j' = 0) := by
  have hzero (x : LayerCoord N d) :
      (∫ p, deriv (fun t ↦ sampleSqLoss (x.update (0 : BaseConvLayer N d) t) f c hc p.1 p.2)
        (x.get 0) ∂(μU.prod μE)) = 0 := by
    have hfn : (fun p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin N) (Fin dOut) ℝ ↦
        deriv (fun t ↦ sampleSqLoss (x.update (0 : BaseConvLayer N d) t) f c hc p.1 p.2)
          (x.get 0)) = fun _ ↦ 0 := by
      funext p; rw [deriv_sampleSqLoss_eq_sum]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [T1_def, T2_def, T3_def, cor_zero_weights_deriv_Z]
    rw [hfn, integral_zero]
  exact ⟨fun ℓ j' ↦ by simpa [expectedGradW_def] using hzero (.weight ℓ j'),
    fun k j' ↦ by simpa [expectedGradK_def] using hzero (.kernel k j'),
    fun i' j' ↦ by simpa [expectedGradB₁_def] using hzero (.bias₁ i' j'),
    fun i' j' ↦ by simpa [expectedGradB₂_def] using hzero (.bias₂ i' j')⟩

/-! ### 5. Non-Degeneracy Conditions and Self-Gradient Expectations -/

/-- Parameter non-degeneracy on active columns `[c, c + dOut)`: `B₁ = 0`, every active column of
`(K, B₂)` is nonzero, and every active column of `W` is nonzero. -/
def IsNondegColumnWeights {N d : ℕ} (c dOut : ℕ) (hc : c + dOut ≤ d)
    (θ : BaseConvLayer N d) : Prop :=
  θ.B₁ = 0 ∧ ∀ j : Fin dOut,
    ((∃ k : Fin N, θ.H k (colShift c hc j) ≠ 0) ∨
      (∃ i : Fin N, θ.B₂ i (colShift c hc j) ≠ 0)) ∧
      (∃ ℓ : Fin d, θ.W ℓ (colShift c hc j) ≠ 0)

theorem isNondegColumnWeights_def {N d : ℕ} (c dOut : ℕ) (hc : c + dOut ≤ d)
    (θ : BaseConvLayer N d) :
    IsNondegColumnWeights c dOut hc θ =
      (θ.B₁ = 0 ∧ ∀ j : Fin dOut,
        ((∃ k : Fin N, θ.H k (colShift c hc j) ≠ 0) ∨
          (∃ i : Fin N, θ.B₂ i (colShift c hc j) ≠ 0)) ∧
          (∃ ℓ : Fin d, θ.W ℓ (colShift c hc j) ≠ 0)) := by rfl

@[simp, grind =] theorem isNondegColumnWeights_iff {N d c dOut : ℕ}
    {hc : c + dOut ≤ d} {θ : BaseConvLayer N d} :
    IsNondegColumnWeights c dOut hc θ ↔
      θ.B₁ = 0 ∧ ∀ j : Fin dOut,
        ((∃ k : Fin N, θ.H k (colShift c hc j) ≠ 0) ∨
          (∃ i : Fin N, θ.B₂ i (colShift c hc j) ≠ 0)) ∧
          (∃ ℓ : Fin d, θ.W ℓ (colShift c hc j) ≠ 0) := by rfl

/-- Target assumption: `f` is realizable by a single-layer `BaseConv` with nonzero active `W̄`
columns and depends at row `i` only on input row `u_{i, :}`. -/
def IsRowLocalOneLayerTarget {N d dOut : ℕ} (c : ℕ) (hc : c + dOut ≤ d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) : Prop :=
  (∃ θBar : BaseConvLayer N d,
    (∀ u, f u = bcTruncZ θBar u c dOut hc) ∧
      ∀ j : Fin dOut, ∃ ℓ : Fin d, θBar.W ℓ (colShift c hc j) ≠ 0) ∧
    ∀ (u v : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) (j : Fin dOut), u i = v i → f u i j = f v i j

theorem isRowLocalOneLayerTarget_def {N d dOut : ℕ} (c : ℕ) (hc : c + dOut ≤ d)
    (f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ) :
    IsRowLocalOneLayerTarget c hc f =
      ((∃ θBar : BaseConvLayer N d,
        (∀ u, f u = bcTruncZ θBar u c dOut hc) ∧
          ∀ j : Fin dOut, ∃ ℓ : Fin d, θBar.W ℓ (colShift c hc j) ≠ 0) ∧
        ∀ (u v : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) (j : Fin dOut),
          u i = v i → f u i j = f v i j) := by rfl

@[simp, grind =] theorem isRowLocalOneLayerTarget_iff {N d dOut c : ℕ} {hc : c + dOut ≤ d}
    {f : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin dOut) ℝ} :
    IsRowLocalOneLayerTarget c hc f ↔
      (∃ θBar : BaseConvLayer N d,
        (∀ u, f u = bcTruncZ θBar u c dOut hc) ∧
          ∀ j : Fin dOut, ∃ ℓ : Fin d, θBar.W ℓ (colShift c hc j) ≠ 0) ∧
        ∀ (u v : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) (j : Fin dOut),
          u i = v i → f u i j = f v i j := by rfl

/-- Columnwise non-orthogonality `⟨W_{:, j+c}, W̄_{:, j+c}⟩ ≠ 0` and nonzero `W̄_{:, j+c}`. -/
def IsLinearColAligned {d : ℕ} (c dOut : ℕ) (hc : c + dOut ≤ d)
    (W WBar : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ j : Fin dOut,
    (∑ ℓ : Fin d, W ℓ (colShift c hc j) * WBar ℓ (colShift c hc j)) ≠ 0 ∧
      ∃ ℓ : Fin d, WBar ℓ (colShift c hc j) ≠ 0

theorem isLinearColAligned_def {d : ℕ} (c dOut : ℕ) (hc : c + dOut ≤ d)
    (W WBar : Matrix (Fin d) (Fin d) ℝ) :
    IsLinearColAligned c dOut hc W WBar =
      ∀ j : Fin dOut,
        (∑ ℓ : Fin d, W ℓ (colShift c hc j) * WBar ℓ (colShift c hc j)) ≠ 0 ∧
          ∃ ℓ : Fin d, WBar ℓ (colShift c hc j) ≠ 0 := by rfl

@[simp, grind =] theorem isLinearColAligned_iff {d c dOut : ℕ} {hc : c + dOut ≤ d}
    {W WBar : Matrix (Fin d) (Fin d) ℝ} :
    IsLinearColAligned c dOut hc W WBar ↔
      ∀ j : Fin dOut,
        (∑ ℓ : Fin d, W ℓ (colShift c hc j) * WBar ℓ (colShift c hc j)) ≠ 0 ∧
          ∃ ℓ : Fin d, WBar ℓ (colShift c hc j) ≠ 0 := by rfl

/-- Row-wise isotropic second moments: within each row `i`, `E[u_{i, ℓ₁}^2] = E[u_{i, ℓ₂}^2]`. -/
def IsRowIsotropicSecondMoment {N d : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ)) : Prop :=
  ∀ (i : Fin N) (ℓ₁ ℓ₂ : Fin d), (∫ u, (u i ℓ₁) ^ 2 ∂μU) = ∫ u, (u i ℓ₂) ^ 2 ∂μU

theorem isRowIsotropicSecondMoment_def {N d : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ)) :
    IsRowIsotropicSecondMoment μU =
      ∀ (i : Fin N) (ℓ₁ ℓ₂ : Fin d), (∫ u, (u i ℓ₁) ^ 2 ∂μU) = ∫ u, (u i ℓ₂) ^ 2 ∂μU := by rfl

@[simp, grind =] theorem isRowIsotropicSecondMoment_iff {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} :
    IsRowIsotropicSecondMoment μU ↔
      ∀ (i : Fin N) (ℓ₁ ℓ₂ : Fin d), (∫ u, (u i ℓ₁) ^ 2 ∂μU) = ∫ u, (u i ℓ₂) ^ 2 ∂μU := by rfl

private theorem integral_mul₃_sum_eq_zero {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a : ι₁ → ι₂ → ℝ) (p₁ : ι₁ → Fin N × Fin d) (p₂ : ι₂ → Fin N × Fin d) (q : Fin N × Fin d) :
    (∫ u, (∑ x : ι₁, ∑ y : ι₂, a x y * (u (p₁ x).1 (p₁ x).2 * u (p₂ y).1 (p₂ y).2 * u q.1 q.2))
        ∂μU) = 0 :=
  integral_sum_eq_zero_fun _ (fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
    (hU.integrable_mul₃ _ _ _ _ _ _).const_mul _) fun x _ ↦
    integral_sum_eq_zero_fun _ (fun _ _ ↦ (hU.integrable_mul₃ _ _ _ _ _ _).const_mul _)
      fun y _ ↦ by rw [integral_const_mul, hU.integral_mul₃_eq_zero, mul_zero]

private theorem integral_ik_mul₄_eq_zero {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) {i : Fin N} {jc ℓ ℓ' : Fin d}
    {k₁ k₂ : Fin (i.1 + 1)} (hne : k₁ ≠ k₂) :
    (∫ u, u i ℓ' * u i ℓ *
        u ⟨i.1 - k₁.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ jc *
        u ⟨i.1 - k₂.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ jc ∂μU) = 0 := by
  have hk1 : k₁.1 ≤ i.1 := Nat.lt_succ_iff.mp k₁.isLt
  have hk2 : k₂.1 ≤ i.1 := Nat.lt_succ_iff.mp k₂.isLt
  have hval : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
  apply hU.integral_mul₄_eq_zero (i, ℓ') (i, ℓ)
    (⟨i.1 - k₁.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, jc)
    (⟨i.1 - k₂.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, jc)
  rintro (⟨_, h34⟩ | ⟨h13, h24⟩ | ⟨h14, h23⟩)
  · have := congrArg (fun p : Fin N × Fin d ↦ p.1.1) h34; dsimp at this; omega
  · have h1 := congrArg (fun p : Fin N × Fin d ↦ p.1.1) h13
    have h2 := congrArg (fun p : Fin N × Fin d ↦ p.1.1) h24; dsimp at h1 h2; omega
  · have h1 := congrArg (fun p : Fin N × Fin d ↦ p.1.1) h14
    have h2 := congrArg (fun p : Fin N × Fin d ↦ p.1.1) h23; dsimp at h1 h2; omega

/-- Expected value `E[Z_{i, j} (∂Z_{i, j} / ∂B₂_{i, j+c})]` when `B₁ = 0`. -/
theorem expected_Z_mul_deriv_B₂ {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) {θ : BaseConvLayer N d} (hB₁ : θ.B₁ = 0)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) :
    (∫ u, bcTruncZ θ u c dOut hc i j *
        deriv (fun t ↦ bcTruncZ (updateB₂ θ i (colShift c hc j) t) u c dOut hc i j)
          (θ.B₂ i (colShift c hc j)) ∂μU) =
      θ.B₂ i (colShift c hc j) *
        ∑ ℓ' : Fin d, (∫ u, (u i ℓ') ^ 2 ∂μU) * (θ.W ℓ' (colShift c hc j)) ^ 2 := by
  let jc := colShift c hc j
  let kf (r : Fin (i.1 + 1)) : Fin N :=
    ⟨r.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp r.isLt) i.isLt⟩
  let ik (r : Fin (i.1 + 1)) : Fin N := ⟨i.1 - r.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  have hexp : (fun u ↦ bcTruncZ θ u c dOut hc i j *
      deriv (fun t ↦ bcTruncZ (updateB₂ θ i jc t) u c dOut hc i j) (θ.B₂ i jc)) = fun u ↦
        (∑ k' : Fin (i.1 + 1), ∑ ℓ' : Fin d, ∑ ℓ'' : Fin d,
          (θ.H (kf k') jc * θ.W ℓ' jc * θ.W ℓ'' jc) * (u (ik k') jc * u i ℓ' * u i ℓ'')) +
          θ.B₂ i jc * ∑ ℓ' : Fin d, ∑ ℓ'' : Fin d,
            (θ.W ℓ' jc * θ.W ℓ'' jc) * (u i ℓ' * u i ℓ'') := by
    funext u; rw [deriv_bcTruncZ_B₂_eq, deriv_convBranch_B₂, mul_one,
      bcTruncZ_eq_gateBranch_mul_convBranch, gateBranch_def, convBranch_eq_sum, hB₁]
    simp only [Matrix.zero_apply, add_zero]
    change ((∑ ℓ' : Fin d, u i ℓ' * θ.W ℓ' jc) *
        ((∑ k' : Fin (i.1 + 1), θ.H (kf k') jc * u (ik k') jc) + θ.B₂ i jc)) *
        (∑ ℓ'' : Fin d, u i ℓ'' * θ.W ℓ'' jc) = _
    rw [mul_add, add_mul]; congr 1
    · simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint1 : Integrable (fun u : Matrix (Fin N) (Fin d) ℝ ↦
      ∑ k' : Fin (i.1 + 1), ∑ ℓ' : Fin d, ∑ ℓ'' : Fin d,
        (θ.H (kf k') jc * θ.W ℓ' jc * θ.W ℓ'' jc) * (u (ik k') jc * u i ℓ' * u i ℓ'')) μU :=
    integrable_sum_fun _ fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
      integrable_sum_fun _ fun _ _ ↦ (hU.integrable_mul₃ _ i i jc _ _).const_mul _
  have hint2 : Integrable (fun u : Matrix (Fin N) (Fin d) ℝ ↦
      θ.B₂ i jc * ∑ ℓ' : Fin d, ∑ ℓ'' : Fin d,
        (θ.W ℓ' jc * θ.W ℓ'' jc) * (u i ℓ' * u i ℓ'')) μU :=
    (integrable_sum_fun _ fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
      (hU.integrable_mul₂ i i _ _).const_mul _).const_mul _
  rw [hexp, integral_add_fun hint1 hint2]
  have hz1 : (∫ u, (∑ k' : Fin (i.1 + 1), ∑ ℓ' : Fin d, ∑ ℓ'' : Fin d,
      (θ.H (kf k') jc * θ.W ℓ' jc * θ.W ℓ'' jc) * (u (ik k') jc * u i ℓ' * u i ℓ'')) ∂μU) = 0 :=
    integral_sum_eq_zero_fun _ (fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
      integrable_sum_fun _ fun _ _ ↦ (hU.integrable_mul₃ _ i i jc _ _).const_mul _) fun _ _ ↦
      integral_sum_eq_zero_fun _ (fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
        (hU.integrable_mul₃ _ i i jc _ _).const_mul _) fun _ _ ↦
        integral_sum_eq_zero_fun _ (fun _ _ ↦ (hU.integrable_mul₃ _ i i jc _ _).const_mul _)
          fun _ _ ↦ by rw [integral_const_mul, hU.integral_mul₃_eq_zero, mul_zero]
  rw [hz1, zero_add, integral_const_mul,
    integral_sum_fun _ fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
      (hU.integrable_mul₂ i i _ _).const_mul _]
  congr 1; refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  rw [integral_sum_eq_single_fun ℓ' (fun _ ↦ (hU.integrable_mul₂ i i ℓ' _).const_mul _)
    fun ℓ'' hne ↦ by rw [integral_const_mul, hU.integral_mul₂_same_row,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hne h.symm), mul_zero]]
  rw [integral_const_mul, hU.integral_mul₂_same_row]; simp; ring

/-- Expected value `E[Z_{i, j} (∂Z_{i, j} / ∂K_{k, j+c})]` for `k ≤ i` when `B₁ = 0`. -/
theorem expected_Z_mul_deriv_K_of_le {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) {θ : BaseConvLayer N d} (hB₁ : θ.B₁ = 0)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i k : Fin N) (j : Fin dOut) (hk : k.1 ≤ i.1) :
    (∫ u, bcTruncZ θ u c dOut hc i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
          (θ.H k (colShift c hc j)) ∂μU) =
      θ.H k (colShift c hc j) *
        ∑ ℓ' : Fin d, (θ.W ℓ' (colShift c hc j)) ^ 2 *
          ∫ u, (u i ℓ') ^ 2 *
            (u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
              (colShift c hc j)) ^ 2 ∂μU := by
  let jc := colShift c hc j
  let ik : Fin N := ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  let kf (r : Fin (i.1 + 1)) : Fin N :=
    ⟨r.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp r.isLt) i.isLt⟩
  let ikf (r : Fin (i.1 + 1)) : Fin N := ⟨i.1 - r.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  let kFin : Fin (i.1 + 1) := ⟨k.1, Nat.lt_succ_of_le hk⟩
  have hexp : (fun u ↦ bcTruncZ θ u c dOut hc i j *
      deriv (fun t ↦ bcTruncZ (updateK θ k jc t) u c dOut hc i j) (θ.H k jc)) = fun u ↦
        (∑ k' : Fin (i.1 + 1), ∑ ℓ' : Fin d, ∑ ℓ'' : Fin d,
          (θ.H (kf k') jc * θ.W ℓ' jc * θ.W ℓ'' jc) *
            (u i ℓ' * u i ℓ'' * u (ikf k') jc * u ik jc)) +
          θ.B₂ i jc * ∑ ℓ' : Fin d, ∑ ℓ'' : Fin d,
            (θ.W ℓ' jc * θ.W ℓ'' jc) * (u i ℓ' * u i ℓ'' * u ik jc) := by
    funext u; rw [deriv_bcTruncZ_K_eq, deriv_convBranch_K_of_le _ _ _ _ _ hk,
      bcTruncZ_eq_gateBranch_mul_convBranch, gateBranch_def, convBranch_eq_sum, hB₁]
    simp only [Matrix.zero_apply, add_zero]
    change ((∑ ℓ' : Fin d, u i ℓ' * θ.W ℓ' jc) *
        ((∑ k' : Fin (i.1 + 1), θ.H (kf k') jc * u (ikf k') jc) + θ.B₂ i jc)) *
        ((∑ ℓ'' : Fin d, u i ℓ'' * θ.W ℓ'' jc) * u ik jc) = _
    rw [mul_add, add_mul]; congr 1
    · simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint1 : Integrable (fun u : Matrix (Fin N) (Fin d) ℝ ↦
      ∑ k' : Fin (i.1 + 1), ∑ ℓ' : Fin d, ∑ ℓ'' : Fin d,
        (θ.H (kf k') jc * θ.W ℓ' jc * θ.W ℓ'' jc) *
          (u i ℓ' * u i ℓ'' * u (ikf k') jc * u ik jc)) μU :=
    integrable_sum_fun _ fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
      integrable_sum_fun _ fun _ _ ↦ (hU.integrable_mul₄ i i _ ik _ _ jc jc).const_mul _
  have hint2 : Integrable (fun u : Matrix (Fin N) (Fin d) ℝ ↦
      θ.B₂ i jc * ∑ ℓ' : Fin d, ∑ ℓ'' : Fin d,
        (θ.W ℓ' jc * θ.W ℓ'' jc) * (u i ℓ' * u i ℓ'' * u ik jc)) μU :=
    (integrable_sum_fun _ fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
      (hU.integrable_mul₃ i i ik _ _ jc).const_mul _).const_mul _
  rw [hexp, integral_add_fun hint1 hint2]
  have hz2 : (∫ u, θ.B₂ i jc * ∑ ℓ' : Fin d, ∑ ℓ'' : Fin d,
      (θ.W ℓ' jc * θ.W ℓ'' jc) * (u i ℓ' * u i ℓ'' * u ik jc) ∂μU) = 0 := by
    rw [integral_const_mul, integral_mul₃_sum_eq_zero hU (fun ℓ' ℓ'' ↦ θ.W ℓ' jc * θ.W ℓ'' jc)
      (fun ℓ' ↦ (i, ℓ')) (fun ℓ'' ↦ (i, ℓ'')) (ik, jc), mul_zero]
  rw [hz2, add_zero, integral_sum_eq_single_fun kFin
    (fun _ ↦ integrable_sum_fun _ fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
      (hU.integrable_mul₄ i i _ ik _ _ jc jc).const_mul _)
    fun k' hk' ↦ integral_sum_eq_zero_fun _ (fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
      (hU.integrable_mul₄ i i _ ik _ _ jc jc).const_mul _) fun ℓ' _ ↦
      integral_sum_eq_zero_fun _ (fun _ _ ↦ (hU.integrable_mul₄ i i _ ik _ _ jc jc).const_mul _)
        fun ℓ'' _ ↦ by rw [integral_const_mul, integral_ik_mul₄_eq_zero hU hk', mul_zero]]
  rw [integral_sum_fun _ fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
    (hU.integrable_mul₄ i i _ ik _ _ jc jc).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  rw [integral_sum_eq_single_fun ℓ'
    (fun _ ↦ (hU.integrable_mul₄ i i _ ik _ _ jc jc).const_mul _) fun ℓ'' hne ↦ by
      have hikeq : ikf kFin = ik := Fin.ext rfl
      have hsq : (fun u : Matrix (Fin N) (Fin d) ℝ ↦ u i ℓ' * u i ℓ'' * u ik jc * u ik jc) =
          fun u ↦ u i ℓ' * u i ℓ'' * (u ik jc) ^ 2 := by funext u; ring
      rw [hikeq, integral_const_mul, hsq, hU.integral_mul₂_mul_sq_eq (i, ℓ') (i, ℓ'') (ik, jc),
        ite_eq_right_iff.mpr fun hp ↦ False.elim (hne (Prod.mk.inj hp).2.symm), mul_zero]]
  have hkeq : kf kFin = k := Fin.ext rfl
  have hikeq : ikf kFin = ik := Fin.ext rfl
  have hsq : (fun u : Matrix (Fin N) (Fin d) ℝ ↦ u i ℓ' * u i ℓ' * u ik jc * u ik jc) =
      fun u ↦ (u i ℓ') ^ 2 * (u ik jc) ^ 2 := by funext u; ring
  rw [hkeq, hikeq, integral_const_mul, hsq]; ring

/-- Expected value `E[Z_{i, j} (∂Z_{i, j} / ∂K_{k, j+c})] = 0` for `k > i`. -/
theorem expected_Z_mul_deriv_K_of_gt {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (θ : BaseConvLayer N d) (c dOut : ℕ) (hc : c + dOut ≤ d) (i k : Fin N) (j : Fin dOut)
    (hk : i.1 < k.1) :
    (∫ u, bcTruncZ θ u c dOut hc i j *
        deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
          (θ.H k (colShift c hc j)) ∂μU) = 0 := by
  have heq : (fun u ↦ bcTruncZ θ u c dOut hc i j *
      deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
        (θ.H k (colShift c hc j))) = fun _ ↦ 0 := funext fun u ↦ by
    rw [deriv_bcTruncZ_K_eq, deriv_convBranch_K_of_gt _ _ _ _ _ hk, mul_zero, mul_zero]
  rw [heq, integral_zero]

/-- Expected value `E[Z_{i, j} (∂Z_{i, j} / ∂W_{ℓ, j+c})]` when `B₁ = 0`. -/
theorem expected_Z_mul_deriv_W {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) {θ : BaseConvLayer N d} (hB₁ : θ.B₁ = 0)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) (ℓ : Fin d) :
    (∫ u, bcTruncZ θ u c dOut hc i j *
        deriv (fun t ↦ bcTruncZ (updateW θ ℓ (colShift c hc j) t) u c dOut hc i j)
          (θ.W ℓ (colShift c hc j)) ∂μU) =
      θ.W ℓ (colShift c hc j) *
        (∑ k' : Fin (i.1 + 1),
          (θ.H ⟨k'.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k'.isLt) i.isLt⟩
            (colShift c hc j)) ^ 2 *
            ∫ u, (u ⟨i.1 - k'.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
              (colShift c hc j)) ^ 2 * (u i ℓ) ^ 2 ∂μU) +
        (θ.B₂ i (colShift c hc j)) ^ 2 * θ.W ℓ (colShift c hc j) * ∫ u, (u i ℓ) ^ 2 ∂μU := by
  let jc := colShift c hc j
  let ik (r : Fin (i.1 + 1)) : Fin N := ⟨i.1 - r.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  let kf (r : Fin (i.1 + 1)) : Fin N :=
    ⟨r.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp r.isLt) i.isLt⟩
  have hexp : (fun u ↦ bcTruncZ θ u c dOut hc i j *
      deriv (fun t ↦ bcTruncZ (updateW θ ℓ jc t) u c dOut hc i j) (θ.W ℓ jc)) = fun u ↦
        ((∑ k' : Fin (i.1 + 1), ∑ k'' : Fin (i.1 + 1), ∑ ℓ' : Fin d,
          (θ.H (kf k') jc * θ.H (kf k'') jc * θ.W ℓ' jc) *
            (u i ℓ' * u i ℓ * u (ik k') jc * u (ik k'') jc)) +
          2 * θ.B₂ i jc * ∑ k' : Fin (i.1 + 1), ∑ ℓ' : Fin d,
            (θ.H (kf k') jc * θ.W ℓ' jc) * (u (ik k') jc * u i ℓ' * u i ℓ)) +
          (θ.B₂ i jc) ^ 2 * ∑ ℓ' : Fin d, θ.W ℓ' jc * (u i ℓ' * u i ℓ) := by
    funext u; rw [deriv_bcTruncZ_W_eq, deriv_gateBranch_W,
      bcTruncZ_eq_gateBranch_mul_convBranch, gateBranch_def, convBranch_eq_sum, hB₁]
    simp only [Matrix.zero_apply, add_zero]
    set G := ∑ ℓ' : Fin d, u i ℓ' * θ.W ℓ' jc
    set C := ∑ k' : Fin (i.1 + 1), θ.H (kf k') jc * u (ik k') jc
    change G * (C + θ.B₂ i jc) * ((C + θ.B₂ i jc) * u i ℓ) = _
    have halg : G * (C + θ.B₂ i jc) * ((C + θ.B₂ i jc) * u i ℓ) =
        C * C * (G * u i ℓ) + 2 * θ.B₂ i jc * (C * (G * u i ℓ)) +
          (θ.B₂ i jc) ^ 2 * (G * u i ℓ) := by ring
    rw [halg]; congr 1
    · congr 1
      · dsimp only [G, C]
        rw [mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k'' _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ℓ' _ ↦ by ring
      · congr 1; dsimp only [G, C]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ℓ' _ ↦ by ring
    · congr 1; simp only [G, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint1 : Integrable (fun u : Matrix (Fin N) (Fin d) ℝ ↦
      ∑ k' : Fin (i.1 + 1), ∑ k'' : Fin (i.1 + 1), ∑ ℓ' : Fin d,
        (θ.H (kf k') jc * θ.H (kf k'') jc * θ.W ℓ' jc) *
          (u i ℓ' * u i ℓ * u (ik k') jc * u (ik k'') jc)) μU :=
    integrable_sum_fun _ fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
      integrable_sum_fun _ fun _ _ ↦ (hU.integrable_mul₄ i i _ _ _ ℓ jc jc).const_mul _
  have hint2 : Integrable (fun u : Matrix (Fin N) (Fin d) ℝ ↦
      2 * θ.B₂ i jc * ∑ k' : Fin (i.1 + 1), ∑ ℓ' : Fin d,
        (θ.H (kf k') jc * θ.W ℓ' jc) * (u (ik k') jc * u i ℓ' * u i ℓ)) μU :=
    (integrable_sum_fun _ fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
      (hU.integrable_mul₃ _ i i jc _ ℓ).const_mul _).const_mul _
  have hint3 : Integrable (fun u : Matrix (Fin N) (Fin d) ℝ ↦
      (θ.B₂ i jc) ^ 2 * ∑ ℓ' : Fin d, θ.W ℓ' jc * (u i ℓ' * u i ℓ)) μU :=
    (integrable_sum_fun _ fun _ _ ↦ (hU.integrable_mul₂ i i _ ℓ).const_mul _).const_mul _
  rw [hexp, integral_add_fun (integrable_add_fun hint1 hint2) hint3, integral_add_fun hint1 hint2]
  have hz2 : (∫ u, 2 * θ.B₂ i jc * ∑ k' : Fin (i.1 + 1), ∑ ℓ' : Fin d,
      (θ.H (kf k') jc * θ.W ℓ' jc) * (u (ik k') jc * u i ℓ' * u i ℓ) ∂μU) = 0 := by
    rw [integral_const_mul, integral_mul₃_sum_eq_zero hU (fun k' ℓ' ↦ θ.H (kf k') jc * θ.W ℓ' jc)
      (fun k' ↦ (ik k', jc)) (fun ℓ' ↦ (i, ℓ')) (i, ℓ), mul_zero]
  rw [hz2, add_zero]; congr 1
  · rw [integral_sum_fun _ fun _ _ ↦ integrable_sum_fun _ fun _ _ ↦
        integrable_sum_fun _ fun _ _ ↦ (hU.integrable_mul₄ i i _ _ _ ℓ jc jc).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [integral_sum_eq_single_fun k'
      (fun _ ↦ integrable_sum_fun _ fun _ _ ↦ (hU.integrable_mul₄ i i _ _ _ ℓ jc jc).const_mul _)
      fun k'' hk'' ↦ integral_sum_eq_zero_fun _
        (fun _ _ ↦ (hU.integrable_mul₄ i i _ _ _ ℓ jc jc).const_mul _) fun ℓ' _ ↦ by
          rw [integral_const_mul, integral_ik_mul₄_eq_zero hU hk''.symm, mul_zero]]
    rw [integral_sum_eq_single_fun ℓ
      (fun _ ↦ (hU.integrable_mul₄ i i _ _ _ ℓ jc jc).const_mul _) fun ℓ' hℓ' ↦ by
        have hs1 : (fun u : Matrix (Fin N) (Fin d) ℝ ↦
            u i ℓ' * u i ℓ * u (ik k') jc * u (ik k') jc) =
            fun u ↦ u i ℓ' * u i ℓ * (u (ik k') jc) ^ 2 := by funext u; ring
        rw [integral_const_mul, hs1, hU.integral_mul₂_mul_sq_eq (i, ℓ') (i, ℓ) (ik k', jc),
          ite_eq_right_iff.mpr fun hp ↦ False.elim (hℓ' (Prod.mk.inj hp).2), mul_zero]]
    have hc1 : (fun u : Matrix (Fin N) (Fin d) ℝ ↦
        u i ℓ * u i ℓ * u (ik k') jc * u (ik k') jc) =
        fun u ↦ (u (ik k') jc) ^ 2 * (u i ℓ) ^ 2 := by funext u; ring
    rw [integral_const_mul, hc1]; ring
  · rw [integral_const_mul, integral_sum_eq_single_fun ℓ
      (fun _ ↦ (hU.integrable_mul₂ i i _ ℓ).const_mul _) fun ℓ' hℓ' ↦ by
        rw [integral_const_mul, hU.integral_mul₂_same_row,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hℓ' h), mul_zero]]
    have hsq : (fun u : Matrix (Fin N) (Fin d) ℝ ↦ u i ℓ * u i ℓ) = fun u ↦ (u i ℓ) ^ 2 := by
      funext u; ring
    rw [integral_const_mul, hsq]; ring

/-! ### 6. Non-Degenerate Intended-Domain Symmetric Measures -/

private theorem sum_dirac_univ {α ι : Type*} [MeasurableSpace α] (s : Finset ι) (x : ι → α) :
    (∑ i ∈ s, Measure.dirac (x i)) Set.univ = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha]; simp [ha, ih, add_comm]

private theorem integrable_and_integral_sum_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (x : ι → α) (g : α → ℝ) :
    Integrable g (∑ i ∈ s, Measure.dirac (x i)) ∧
      (∫ a, g a ∂(∑ i ∈ s, Measure.dirac (x i))) = ∑ i ∈ s, g (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have hd : Integrable g (Measure.dirac (x i)) := integrable_dirac (by simp)
      exact ⟨hd.add_measure ih.1, by rw [integral_add_measure hd ih.1, integral_dirac, ih.2]⟩

private theorem isMomentSymmetricPos_of_uniformGrid {N d : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (G : Ω → Matrix (Fin N) (Fin d) ℝ) (hnez : ∀ ω i j, G ω i j ≠ 0)
    (flip : Fin N → Fin d → (Ω ≃ Ω))
    (hflip : ∀ i₀ j₀ ω i j,
      G (flip i₀ j₀ ω) i j = if i = i₀ ∧ j = j₀ then -G ω i j else G ω i j) :
    IsMomentSymmetricPos (((Fintype.card Ω : ℝ≥0∞)⁻¹) • ∑ ω : Ω, Measure.dirac (G ω)) := by
  have hcard0 : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardT : (Fintype.card Ω : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcardR : (Fintype.card Ω : ℝ) > 0 := Nat.cast_pos.mpr Fintype.card_pos
  have hint_eq (g : Matrix (Fin N) (Fin d) ℝ → ℝ) :
      (∫ u, g u ∂(((Fintype.card Ω : ℝ≥0∞)⁻¹) • ∑ ω : Ω, Measure.dirac (G ω))) =
        (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, g (G ω) := by
    rw [integral_smul_measure, (integrable_and_integral_sum_dirac Finset.univ G g).2,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [isMomentSymmetricPos_iff]
  refine ⟨?_, fun m ↦ ?_, fun m ⟨i₀, j₀, hodd⟩ ↦ ?_, fun m heven ↦ ?_⟩
  · rw [isProbabilityMeasure_iff, smul_apply, sum_dirac_univ, Finset.card_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hcard0 hcardT
  · exact (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hcardT)
      (ENNReal.inv_ne_top.mpr hcard0)).mpr
      (integrable_and_integral_sum_dirac Finset.univ G _).1
  · rw [hint_eq]
    let F (ω : Ω) : ℝ := ∏ i : Fin N, ∏ j : Fin d, G ω i j ^ m i j
    have hneg (ω : Ω) : F (flip i₀ j₀ ω) = -F ω := by
      have hrow (i : Fin N) : (∏ j : Fin d, G (flip i₀ j₀ ω) i j ^ m i j) =
          (if i = i₀ then (-1 : ℝ) else 1) * ∏ j : Fin d, G ω i j ^ m i j := by
        by_cases hi : i = i₀
        · subst hi
          have hcol (j : Fin d) : G (flip i j₀ ω) i j ^ m i j =
              (if j = j₀ then (-1 : ℝ) else 1) * (G ω i j ^ m i j) := by
            by_cases hj : j = j₀
            · subst hj; rw [hflip]; simp [hodd.neg_pow]
            · rw [hflip]; simp [hj]
          simp_rw [hcol, Finset.prod_mul_distrib]; simp
        · have hcol (j : Fin d) : G (flip i₀ j₀ ω) i j ^ m i j = G ω i j ^ m i j := by
            rw [hflip]; simp [hi]
          simp_rw [hcol]; simp [hi]
      dsimp only [F]; simp_rw [hrow, Finset.prod_mul_distrib]; simp
    have hsum : (∑ ω, F ω) = -(∑ ω, F ω) := by
      conv_lhs => rw [← Equiv.sum_comp (flip i₀ j₀)]
      simp_rw [hneg, Finset.sum_neg_distrib]
    have hsum0 : (∑ ω, F ω) = 0 := by linarith
    rw [hsum0, mul_zero]
  · rw [hint_eq]
    refine mul_pos (inv_pos.mpr hcardR) (Finset.sum_pos (fun ω _ ↦ ?_) Finset.univ_nonempty)
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ (heven i j).pow_pos (hnez ω i j)

/-- Four-point symmetric grid values `{-2, -1, 1, 2}` indexed by `Fin 4`. -/
def symFourVal : Fin 4 → ℝ
  | 0 => -2 | 1 => -1 | 2 => 1 | 3 => 2

/-- Maps a discrete configuration `ω : Fin N → Fin d → Fin 4` into `ℝ^{N × d}`. -/
def symFourGrid {N d : ℕ} (ω : Fin N → Fin d → Fin 4) : Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun i j ↦ symFourVal (ω i j)

@[simp, grind =] theorem symFourGrid_apply {N d : ℕ} (ω : Fin N → Fin d → Fin 4)
    (i : Fin N) (j : Fin d) : symFourGrid ω i j = symFourVal (ω i j) := by rfl

/-- Uniform product probability measure over `{-2, -1, 1, 2}^{N × d}`. -/
noncomputable def symFourMeasure (N d : ℕ) : Measure (Matrix (Fin N) (Fin d) ℝ) :=
  ((4 ^ (N * d) : ℝ≥0∞)⁻¹) • ∑ ω : Fin N → Fin d → Fin 4, Measure.dirac (symFourGrid ω)

theorem symFourMeasure_def (N d : ℕ) :
    symFourMeasure N d =
      ((4 ^ (N * d) : ℝ≥0∞)⁻¹) • ∑ ω : Fin N → Fin d → Fin 4, Measure.dirac (symFourGrid ω) := by
  rfl

private theorem card_fin_pi_four (N d : ℕ) :
    Fintype.card (Fin N → Fin d → Fin 4) = 4 ^ (N * d) := by
  simp [Fintype.card_pi, Finset.prod_const, ← pow_mul, Nat.mul_comm]

private theorem integral_symFourMeasure_eq {N d : ℕ} (g : Matrix (Fin N) (Fin d) ℝ → ℝ) :
    (∫ u, g u ∂(symFourMeasure N d)) =
      ((4 : ℝ) ^ (N * d))⁻¹ * ∑ ω : Fin N → Fin d → Fin 4, g (symFourGrid ω) := by
  rw [symFourMeasure_def, integral_smul_measure,
    (integrable_and_integral_sum_dirac Finset.univ symFourGrid g).2]
  have htoReal : (((4 ^ (N * d) : ℝ≥0∞)⁻¹).toReal) = ((4 : ℝ) ^ (N * d))⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow]; norm_num
  rw [htoReal, smul_eq_mul]

private theorem symFourVal_rev (s : Fin 4) : symFourVal (Fin.rev s) = -symFourVal s := by
  fin_cases s <;> norm_num [symFourVal, Fin.rev]

private theorem symFourVal_ne_zero (s : Fin 4) : symFourVal s ≠ 0 := by
  fin_cases s <;> norm_num [symFourVal]

/-- `symFourMeasure N d` satisfies `IsMomentSymmetricPos` for every `N, d : ℕ`. -/
theorem isMomentSymmetricPos_symFourMeasure (N d : ℕ) :
    IsMomentSymmetricPos (symFourMeasure N d) := by
  let flip (i₀ : Fin N) (j₀ : Fin d) : (Fin N → Fin d → Fin 4) ≃ (Fin N → Fin d → Fin 4) :=
    { toFun := fun ω i j ↦ if i = i₀ ∧ j = j₀ then Fin.rev (ω i j) else ω i j
      invFun := fun ω i j ↦ if i = i₀ ∧ j = j₀ then Fin.rev (ω i j) else ω i j
      left_inv := fun ω ↦ by funext i j; dsimp; split_ifs <;> simp [Fin.rev_rev]
      right_inv := fun ω ↦ by funext i j; dsimp; split_ifs <;> simp [Fin.rev_rev] }
  have h := isMomentSymmetricPos_of_uniformGrid (N := N) (d := d) symFourGrid
    (fun _ _ _ ↦ symFourVal_ne_zero _) flip fun i₀ j₀ ω i j ↦ by
      dsimp [flip]; rw [symFourGrid_apply, symFourGrid_apply]; split_ifs <;> simp [symFourVal_rev]
  have hcard : (Fintype.card (Fin N → Fin d → Fin 4) : ℝ≥0∞) = 4 ^ (N * d) := by
    rw [card_fin_pi_four]; norm_cast
  rwa [hcard, ← symFourMeasure_def] at h

private theorem integral_symFourMeasure_coord {N d : ℕ} (i : Fin N) (ℓ : Fin d) (g : ℝ → ℝ) :
    (∫ u, g (u i ℓ) ∂(symFourMeasure N d)) = (1 / 4 : ℝ) * (g (-2) + g (-1) + g 1 + g 2) := by
  rw [integral_symFourMeasure_eq]
  let rot (k : Fin 4) : (Fin N → Fin d → Fin 4) ≃ (Fin N → Fin d → Fin 4) :=
    { toFun := fun ω r c ↦ if r = i ∧ c = ℓ then ω r c + k else ω r c
      invFun := fun ω r c ↦ if r = i ∧ c = ℓ then ω r c - k else ω r c
      left_inv := fun ω ↦ by funext r c; dsimp; split_ifs <;> simp
      right_inv := fun ω ↦ by funext r c; dsimp; split_ifs <;> simp }
  have hshift (k : Fin 4) :
      (∑ ω : Fin N → Fin d → Fin 4, g (symFourVal (ω i ℓ + k))) =
        ∑ ω : Fin N → Fin d → Fin 4, g (symFourVal (ω i ℓ)) := by
    simpa [rot] using Equiv.sum_comp (rot k) (fun ω ↦ g (symFourVal (ω i ℓ)))
  have hfour : 4 * (∑ ω : Fin N → Fin d → Fin 4, g (symFourVal (ω i ℓ))) =
      ((4 : ℝ) ^ (N * d)) * (g (-2) + g (-1) + g 1 + g 2) := by
    have h1 : (∑ k : Fin 4, ∑ ω : Fin N → Fin d → Fin 4, g (symFourVal (ω i ℓ + k))) =
        4 * ∑ ω : Fin N → Fin d → Fin 4, g (symFourVal (ω i ℓ)) := by simp_rw [hshift]; simp
    have h3 (s : Fin 4) : (∑ k : Fin 4, g (symFourVal (s + k))) = g (-2) + g (-1) + g 1 + g 2 := by
      fin_cases s <;> simp [Fin.sum_univ_four, symFourVal] <;> ring
    rw [← h1, Finset.sum_comm]; simp_rw [h3]
    simp only [Finset.sum_const, Finset.card_univ, card_fin_pi_four, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  have hpos : ((4 : ℝ) ^ (N * d)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsum : (∑ ω : Fin N → Fin d → Fin 4, g (symFourGrid ω i ℓ)) =
      ((4 : ℝ) ^ (N * d)) * ((1 / 4 : ℝ) * (g (-2) + g (-1) + g 1 + g 2)) := by
    simp only [symFourGrid_apply]; linarith
  rw [hsum, inv_mul_cancel_left₀ hpos]

/-- Every entry under `symFourMeasure N d` has exact second moment `5 / 2`. -/
theorem integral_symFourMeasure_sq {N d : ℕ} (i : Fin N) (ℓ : Fin d) :
    (∫ u, (u i ℓ) ^ 2 ∂(symFourMeasure N d)) = 5 / 2 := by
  rw [integral_symFourMeasure_coord i ℓ (fun x ↦ x ^ 2)]; norm_num

/-- `symFourMeasure N d` satisfies `IsRowIsotropicSecondMoment` (with second moment `5 / 2`). -/
theorem isRowIsotropicSecondMoment_symFourMeasure (N d : ℕ) :
    IsRowIsotropicSecondMoment (symFourMeasure N d) := fun i ℓ₁ ℓ₂ ↦ by
  rw [integral_symFourMeasure_sq, integral_symFourMeasure_sq]

/-- `symFourMeasure N dOut` satisfies `IsZeroMeanNoise`. -/
theorem isZeroMeanNoise_symFourMeasure (N dOut : ℕ) :
    IsZeroMeanNoise (symFourMeasure N dOut) := by
  have hS := isMomentSymmetricPos_symFourMeasure N dOut
  exact ⟨hS.isProbabilityMeasure, hS.integrable_entry, hS.integrable_sq, hS.integral_entry_eq_zero⟩

/-- Grid points on `ℝ^{2 × 2}` with diagonal entries in `{±1}` and off-diagonal entries in `{±2}`.
-/
def anisoSymGrid (ω : Fin 2 → Fin 2 → Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (if i = j then (1 : ℝ) else 2) * (if ω i j then 1 else -1)

@[simp, grind =] theorem anisoSymGrid_apply (ω : Fin 2 → Fin 2 → Bool) (i j : Fin 2) :
    anisoSymGrid ω i j = (if i = j then (1 : ℝ) else 2) * (if ω i j then 1 else -1) := by rfl

/-- Anisotropic symmetric measure on `ℝ^{2 × 2}` whose diagonal entries have variance `1` and
off-diagonal entries have variance `4`. -/
noncomputable def anisoSymMeasure : Measure (Matrix (Fin 2) (Fin 2) ℝ) :=
  ((16 : ℝ≥0∞)⁻¹) • ∑ ω : Fin 2 → Fin 2 → Bool, Measure.dirac (anisoSymGrid ω)

theorem anisoSymMeasure_def :
    anisoSymMeasure =
      ((16 : ℝ≥0∞)⁻¹) • ∑ ω : Fin 2 → Fin 2 → Bool, Measure.dirac (anisoSymGrid ω) := by rfl

/-- `anisoSymMeasure` satisfies `IsMomentSymmetricPos` despite having anisotropic variances. -/
theorem isMomentSymmetricPos_anisoSymMeasure : IsMomentSymmetricPos anisoSymMeasure := by
  let flip (i₀ j₀ : Fin 2) : (Fin 2 → Fin 2 → Bool) ≃ (Fin 2 → Fin 2 → Bool) :=
    { toFun := fun ω i j ↦ if i = i₀ ∧ j = j₀ then !(ω i j) else ω i j
      invFun := fun ω i j ↦ if i = i₀ ∧ j = j₀ then !(ω i j) else ω i j
      left_inv := fun ω ↦ by funext i j; dsimp; split_ifs <;> simp
      right_inv := fun ω ↦ by funext i j; dsimp; split_ifs <;> simp }
  have hnez (ω : Fin 2 → Fin 2 → Bool) (i j : Fin 2) : anisoSymGrid ω i j ≠ 0 := by
    simp only [anisoSymGrid_apply]; split_ifs <;> norm_num
  have h := isMomentSymmetricPos_of_uniformGrid (N := 2) (d := 2) anisoSymGrid hnez flip
    fun i₀ j₀ ω i j ↦ by
      dsimp [flip]; by_cases hij : i = i₀ ∧ j = j₀
      · rcases hij with ⟨rfl, rfl⟩; simp only [anisoSymGrid_apply]; cases ω i j <;> simp
      · simp [anisoSymGrid_apply, hij]
  have hcard : (Fintype.card (Fin 2 → Fin 2 → Bool) : ℝ≥0∞) = 16 := by
    have hc : Fintype.card (Fin 2 → Fin 2 → Bool) = 16 := by decide
    rw [hc]; norm_num
  rwa [hcard, ← anisoSymMeasure_def] at h

/-- Second moments of `anisoSymMeasure`: `1` on `(0, 0), (1, 1)` and `4` on `(0, 1), (1, 0)`. -/
theorem integral_anisoSymMeasure_sq (i j : Fin 2) :
    (∫ u, (u i j) ^ 2 ∂anisoSymMeasure) = if i = j then 1 else 4 := by
  have hcard : Fintype.card (Fin 2 → Fin 2 → Bool) = 16 := by decide
  rw [anisoSymMeasure_def, integral_smul_measure,
    (integrable_and_integral_sum_dirac Finset.univ anisoSymGrid _).2,
    ENNReal.toReal_inv, smul_eq_mul]
  have hpt (ω : Fin 2 → Fin 2 → Bool) :
      (anisoSymGrid ω i j) ^ 2 = if i = j then (1 : ℝ) else 4 := by
    simp only [anisoSymGrid_apply]; cases ω i j <;> split_ifs <;> norm_num
  simp_rw [hpt]; simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  split_ifs <;> norm_num

/-- `anisoSymMeasure` violates `IsRowIsotropicSecondMoment`. -/
theorem not_isRowIsotropicSecondMoment_anisoSymMeasure :
    ¬ IsRowIsotropicSecondMoment anisoSymMeasure := by
  intro hiso; have h := hiso 0 0 1
  rw [integral_anisoSymMeasure_sq, integral_anisoSymMeasure_sq] at h; norm_num at h

end Papers.arxiv_2503_12295
