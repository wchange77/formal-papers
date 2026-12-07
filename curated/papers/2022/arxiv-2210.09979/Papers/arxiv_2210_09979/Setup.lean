module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Elina Robeva,
   "Multivariate Super-Resolution without Separation", arXiv:2210.09979,
   https://arxiv.org/abs/2210.09979. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.GeneralizedWasserstein
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Setup, Canonical Carriers, and Distance Definitions (`arXiv:2210.09979`)

Defines the unit hypercube `[0, 1]^d` in `PiLp 1 (fun _ : Fin d => ℝ)` (whose ambient norm is the
`ℓ₁` ground distance), tensor-product measurement apparatus on `(Fin d → Fin M) → ℝ` with
Frobenius norm via `PiLp 2`, sparse atomic measures, coordinatewise separation (`def:separation`),
generalized Wasserstein distance (`def:GW`), approximation residual (`def:residual`), and
apparatus `L`-Lipschitz smoothness (`def:smoothness`).

## Main declarations

* `Papers.arxiv_2210_09979.CubePoint`, `Papers.arxiv_2210_09979.cubeSet`,
  `Papers.arxiv_2210_09979.cubeInterior`: `ℝ^d` with `ℓ₁` metric, `[0, 1]^d`, and `(0, 1)^d`.
* `Papers.arxiv_2210_09979.TensorSpace`, `Papers.arxiv_2210_09979.tensorKernel`,
  `Papers.arxiv_2210_09979.tensorPoly`, `Papers.arxiv_2210_09979.measureEval`,
  `Papers.arxiv_2210_09979.IsProgramSolution`:
  tensor-product PSF measurement map and convex feasibility program `(eq::5)`.
* `Papers.arxiv_2210_09979.sparseMeasure`, `Papers.arxiv_2210_09979.IsEpsSeparatedTuple`,
  `Papers.arxiv_2210_09979.genWassDist`, `Papers.arxiv_2210_09979.residual`,
  `Papers.arxiv_2210_09979.IsApparatusLipschitz`: sparse separated measures, generalized
  Wasserstein distance, residual, and Lipschitz smoothness.

## Source correspondence

* `main.tex` (`eq::1`, `eq::2`, `eq::3`, `eq::4`, `eq::5`,
  `def:separation`, `eq:wasserstein`, `def:GW`, `def:residual`, `def:smoothness`).

## Formalization Notes

* None in this setup module (`def:residual` is formalized with nonnegative amplitudes `a k ≥ 0` on
  `K` separated locations so that the infimum is well-defined and attained even for `μ = 0`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2210_09979

/-! ### 1. Domain Cube `[0, 1]^d` with `ℓ₁` Ground Metric and Tensor Space -/

section DomainAndTensors

/-- Ambient `d`-dimensional coordinate space equipped with the `ℓ₁` norm
`‖x‖ = ∑ i, |x i|`. -/
abbrev CubePoint (d : ℕ) : Type := PiLp 1 (fun _ : Fin d ↦ ℝ)

/-- Canonical `CubePoint d` constructor from coordinates `Fin d → ℝ`. -/
def mkCubePoint {d : ℕ} (x : Fin d → ℝ) : CubePoint d :=
  WithLp.toLp 1 x

/-- Coordinate evaluation of `mkCubePoint`. -/
@[simp]
theorem mkCubePoint_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    mkCubePoint x i = x i := by
  rfl

/-- Ground metric on `CubePoint d` equals the `ℓ₁` coordinate distance. -/
@[simp]
theorem dist_cubePoint_eq {d : ℕ} (x y : CubePoint d) :
    dist x y = ∑ i : Fin d, |x i - y i| := by
  rw [PiLp.dist_eq_of_L1]
  simp [Real.dist_eq]

/-- The closed unit hypercube `𝕀^d = [0, 1]^d` inside `CubePoint d`. -/
def cubeSet (d : ℕ) : Set (CubePoint d) :=
  {θ | ∀ i : Fin d, θ i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional formula for `cubeSet`. -/
theorem cubeSet_def (d : ℕ) :
    cubeSet d = {θ : CubePoint d | ∀ i : Fin d, θ i ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

/-- Membership criterion for `cubeSet d`. -/
@[simp]
theorem mem_cubeSet {d : ℕ} {θ : CubePoint d} :
    θ ∈ cubeSet d ↔ ∀ i : Fin d, θ i ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- The open unit hypercube `(0, 1)^d` inside `CubePoint d`. -/
def cubeInterior (d : ℕ) : Set (CubePoint d) :=
  {θ | ∀ i : Fin d, θ i ∈ Set.Ioo (0 : ℝ) 1}

/-- Definitional formula for `cubeInterior`. -/
theorem cubeInterior_def (d : ℕ) :
    cubeInterior d = {θ : CubePoint d | ∀ i : Fin d, θ i ∈ Set.Ioo (0 : ℝ) 1} := by
  rfl

/-- Membership criterion for `cubeInterior d`. -/
@[simp]
theorem mem_cubeInterior {d : ℕ} {θ : CubePoint d} :
    θ ∈ cubeInterior d ↔ ∀ i : Fin d, θ i ∈ Set.Ioo (0 : ℝ) 1 := by
  rfl

/-- The open cube `(0, 1)^d` lies inside the closed cube `[0, 1]^d`. -/
theorem cubeInterior_subset_cubeSet (d : ℕ) :
    cubeInterior d ⊆ cubeSet d := fun _ h i ↦ Set.Ioo_subset_Icc_self (h i)

/-- The closed unit hypercube `cubeSet d` is closed in `CubePoint d`. -/
theorem isClosed_cubeSet (d : ℕ) : IsClosed (cubeSet d) := by
  have heq : cubeSet d = ⋂ i : Fin d, {θ : CubePoint d | θ i ∈ Set.Icc (0 : ℝ) 1} := by
    ext θ; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 1 _ i)

/-- The closed unit hypercube `cubeSet d` is Borel measurable. -/
theorem measurableSet_cubeSet (d : ℕ) : MeasurableSet (cubeSet d) :=
  (isClosed_cubeSet d).measurableSet

/-- The open unit hypercube `cubeInterior d` is open in `CubePoint d`. -/
theorem isOpen_cubeInterior (d : ℕ) : IsOpen (cubeInterior d) := by
  have heq : cubeInterior d = ⋂ i : Fin d, {θ : CubePoint d | θ i ∈ Set.Ioo (0 : ℝ) 1} := by
    ext θ; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 1 _ i)

/-- The open unit hypercube `cubeInterior d` is Borel measurable. -/
theorem measurableSet_cubeInterior (d : ℕ) : MeasurableSet (cubeInterior d) :=
  (isOpen_cubeInterior d).measurableSet

/-- The closed unit hypercube `cubeSet d` is compact. -/
theorem isCompact_cubeSet (d : ℕ) : IsCompact (cubeSet d) := by
  have heq : cubeSet d = (PiLp.homeomorph 1 (fun _ : Fin d ↦ ℝ)) ⁻¹'
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext θ
    simp only [mem_cubeSet, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    rfl
  rw [heq, (PiLp.homeomorph 1 (fun _ : Fin d ↦ ℝ)).isCompact_preimage]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Space of `M × ⋯ × M` (`d`-fold) real observation tensors equipped with the Frobenius
(`ℓ₂`) norm. -/
abbrev TensorSpace (d M : ℕ) : Type := PiLp 2 (fun _ : (Fin d → Fin M) ↦ ℝ)

/-- Canonical `TensorSpace d M` constructor from tensor entries. -/
def mkTensor {d M : ℕ} (y : (Fin d → Fin M) → ℝ) : TensorSpace d M :=
  WithLp.toLp 2 y

/-- Entry evaluation of `mkTensor`. -/
@[simp]
theorem mkTensor_apply {d M : ℕ} (y : (Fin d → Fin M) → ℝ) (α : Fin d → Fin M) :
    mkTensor y α = y α := by
  rfl

/-- Squared Frobenius norm on `TensorSpace d M` equals the sum of squared entries. -/
theorem norm_sq_tensorSpace {d M : ℕ} (y : TensorSpace d M) :
    ‖y‖ ^ 2 = ∑ α : Fin d → Fin M, (y α) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

/-- Real Frobenius inner product on `TensorSpace d M` equals the entrywise sum of products. -/
theorem inner_tensorSpace {d M : ℕ} (b y : TensorSpace d M) :
    ⟪b, y⟫_ℝ = ∑ α : Fin d → Fin M, b α * y α := by
  rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]

end DomainAndTensors

/-! ### 2. Tensor-Product Apparatus, Measurement Operator, and Feasibility Program -/

section ApparatusAndProgram

/-- Tensor-product observation functions `ψ^{(i)}_m(t) = ψ^{(i)}(x^{(i)}_m - t)` constructed
from univariate PSF components `ψ₀ i` and sample grid coordinates `grid i m`. -/
def shiftedPsf {d M : ℕ} (ψ₀ : Fin d → ℝ → ℝ) (grid : Fin d → Fin M → ℝ) :
    Fin d → Fin M → ℝ → ℝ :=
  fun i m t ↦ ψ₀ i (grid i m - t)

/-- Evaluation formula for `shiftedPsf`. -/
@[simp]
theorem shiftedPsf_apply {d M : ℕ} (ψ₀ : Fin d → ℝ → ℝ) (grid : Fin d → Fin M → ℝ)
    (i : Fin d) (m : Fin M) (t : ℝ) :
    shiftedPsf ψ₀ grid i m t = ψ₀ i (grid i m - t) := by
  rfl

/-- Tensor-product evaluation kernel `θ ↦ ∏ i, ψ i (α i) (θ i)`. -/
def tensorKernel {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (α : Fin d → Fin M)
    (θ : CubePoint d) : ℝ :=
  ∏ i : Fin d, ψ i (α i) (θ i)

/-- Evaluation formula for `tensorKernel`. -/
@[simp]
theorem tensorKernel_apply {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (α : Fin d → Fin M)
    (θ : CubePoint d) :
    tensorKernel ψ α θ = ∏ i : Fin d, ψ i (α i) (θ i) := by
  rfl

/-- Continuity of `tensorKernel ψ α` on `cubeSet d` when each `ψ i m` is continuous on `[0, 1]`. -/
theorem continuousOn_tensorKernel {d M : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1)) (α : Fin d → Fin M) :
    ContinuousOn (tensorKernel ψ α) (cubeSet d) := by
  simp_rw [funext (tensorKernel_apply ψ α)]
  refine continuousOn_finsetProd Finset.univ fun i _ ↦ ?_
  exact (hcont i (α i)).comp (PiLp.continuous_apply 1 _ i).continuousOn fun θ hθ ↦ hθ i

/-- Integrability of `tensorKernel ψ α` against any finite measure supported on `cubeSet d`. -/
theorem integrable_tensorKernel {d M : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1))
    {μ : Measure (CubePoint d)} [IsFiniteMeasure μ] (hsupp : μ (cubeSet d)ᶜ = 0)
    (α : Fin d → Fin M) :
    Integrable (tensorKernel ψ α) μ := by
  have hmem : ∀ᵐ θ ∂μ, θ ∈ cubeSet d := ae_iff.mpr hsupp
  have hint : IntegrableOn (tensorKernel ψ α) (cubeSet d) μ :=
    (continuousOn_tensorKernel hcont α).integrableOn_compact (isCompact_cubeSet d)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at hint

/-- Multi-indexed tensor integral `∫ ∏_i ψ^{(i)}_{α_i}(θ_i) dμ(θ)` in `TensorSpace d M`. -/
noncomputable def measureEval {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ)
    (μ : Measure (CubePoint d)) : TensorSpace d M :=
  mkTensor fun α ↦ ∫ θ, tensorKernel ψ α θ ∂μ

/-- Definitional formula for `measureEval`. -/
theorem measureEval_def {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ)
    (μ : Measure (CubePoint d)) :
    measureEval ψ μ = mkTensor fun α ↦ ∫ θ, tensorKernel ψ α θ ∂μ := by
  rfl

/-- Entrywise integral formula for `measureEval`. -/
@[simp]
theorem measureEval_apply {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ)
    (μ : Measure (CubePoint d)) (α : Fin d → Fin M) :
    measureEval ψ μ α = ∫ θ, tensorKernel ψ α θ ∂μ := by
  rw [measureEval_def, mkTensor_apply]

/-- The zero measure maps to the zero measurement tensor. -/
@[simp]
theorem measureEval_zero {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) :
    measureEval ψ 0 = 0 := by
  ext α
  simp [measureEval_apply]

/-- Tensor-product polynomial `Q(θ) = ∑ α, b α * ∏ i, ψ i (α i) (θ i)`. -/
def tensorPoly {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (b : TensorSpace d M)
    (θ : CubePoint d) : ℝ :=
  ∑ α : Fin d → Fin M, b α * tensorKernel ψ α θ

/-- Pointwise evaluation formula for `tensorPoly`. -/
@[simp]
theorem tensorPoly_apply {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (b : TensorSpace d M)
    (θ : CubePoint d) :
    tensorPoly ψ b θ = ∑ α : Fin d → Fin M, b α * tensorKernel ψ α θ := by
  rfl

/-- Additivity of `tensorPoly` in the coefficient tensor. -/
theorem tensorPoly_add {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (b₁ b₂ : TensorSpace d M)
    (θ : CubePoint d) :
    tensorPoly ψ (b₁ + b₂) θ = tensorPoly ψ b₁ θ + tensorPoly ψ b₂ θ := by
  simp only [tensorPoly_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `tensorPoly` in the coefficient tensor. -/
theorem tensorPoly_smul {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (c : ℝ) (b : TensorSpace d M)
    (θ : CubePoint d) :
    tensorPoly ψ (c • b) θ = c * tensorPoly ψ b θ := by
  simp only [tensorPoly_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Finite sums of coefficient tensors evaluate to sums of tensor polynomials. -/
theorem tensorPoly_sum {d M : ℕ} {ι : Type*} (s : Finset ι) (ψ : Fin d → Fin M → ℝ → ℝ)
    (b : ι → TensorSpace d M) (θ : CubePoint d) :
    tensorPoly ψ (∑ r ∈ s, b r) θ = ∑ r ∈ s, tensorPoly ψ (b r) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorPoly_apply]
  | insert r s hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr, tensorPoly_add, ih]

/-- Rank-1 tensor of univariate coefficient vectors `α ↦ ∏ i, c i (α i)`. -/
def tensorProdCoeffs {d M : ℕ} (c : Fin d → Fin M → ℝ) : TensorSpace d M :=
  mkTensor fun α ↦ ∏ i : Fin d, c i (α i)

/-- Entry evaluation of `tensorProdCoeffs`. -/
@[simp]
theorem tensorProdCoeffs_apply {d M : ℕ} (c : Fin d → Fin M → ℝ) (α : Fin d → Fin M) :
    tensorProdCoeffs c α = ∏ i : Fin d, c i (α i) := by
  rfl

/-- Tensor polynomial of `tensorProdCoeffs c` factors as a product of univariate sums. -/
theorem tensorPoly_tensorProdCoeffs {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ)
    (c : Fin d → Fin M → ℝ) (θ : CubePoint d) :
    tensorPoly ψ (tensorProdCoeffs c) θ = ∏ i : Fin d, ∑ m : Fin M, c i m * ψ i m (θ i) := by
  rw [tensorPoly_apply]
  have hprod : (∏ i : Fin d, ∑ m : Fin M, c i m * ψ i m (θ i)) =
      ∑ α : Fin d → Fin M, ∏ i : Fin d, (c i (α i) * ψ i (α i) (θ i)) :=
    Fintype.prod_sum (fun i m ↦ c i m * ψ i m (θ i))
  rw [hprod]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [tensorProdCoeffs_apply, tensorKernel_apply, Finset.prod_mul_distrib]

/-- Continuity of `tensorPoly ψ b` on `cubeSet d` under coordinatewise continuity on `[0, 1]`. -/
theorem continuousOn_tensorPoly {d M : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1)) (b : TensorSpace d M) :
    ContinuousOn (tensorPoly ψ b) (cubeSet d) := by
  simp_rw [funext (tensorPoly_apply ψ b)]
  exact continuousOn_finsetSum Finset.univ fun α _ ↦
    continuousOn_const.mul (continuousOn_tensorKernel hcont α)

/-- Integrability of `tensorPoly ψ b` against any finite measure supported on `cubeSet d`. -/
theorem integrable_tensorPoly {d M : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1))
    {μ : Measure (CubePoint d)} [IsFiniteMeasure μ] (hsupp : μ (cubeSet d)ᶜ = 0)
    (b : TensorSpace d M) :
    Integrable (tensorPoly ψ b) μ := by
  simp_rw [funext (tensorPoly_apply ψ b)]
  exact integrable_finsetSum Finset.univ fun α _ ↦
    (integrable_tensorKernel hcont hsupp α).const_mul (b α)

/-- Single-measure pairing identity `∫ Q dμ = ⟪b, measureEval ψ μ⟫_ℝ`. -/
theorem integral_tensorPoly {d M : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1))
    {μ : Measure (CubePoint d)} [IsFiniteMeasure μ] (hsupp : μ (cubeSet d)ᶜ = 0)
    (b : TensorSpace d M) :
    ∫ θ, tensorPoly ψ b θ ∂μ = ⟪b, measureEval ψ μ⟫_ℝ := by
  have hint : ∀ α, Integrable (fun θ ↦ b α * tensorKernel ψ α θ) μ := fun α ↦
    (integrable_tensorKernel hcont hsupp α).const_mul (b α)
  rw [inner_tensorSpace]
  simp only [tensorPoly_apply, measureEval_apply]
  rw [integral_finsetSum _ (fun α _ ↦ hint α)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_const_mul]

/-- Duality pairing identity `∫ Q dμ₁ - ∫ Q dμ₂ = ⟪b, measureEval ψ μ₁ - measureEval ψ μ₂⟫_ℝ`. -/
theorem integral_tensorPoly_sub {d M : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1))
    {μ₁ μ₂ : Measure (CubePoint d)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₁ : μ₁ (cubeSet d)ᶜ = 0) (h₂ : μ₂ (cubeSet d)ᶜ = 0) (b : TensorSpace d M) :
    (∫ θ, tensorPoly ψ b θ ∂μ₁) - (∫ θ, tensorPoly ψ b θ ∂μ₂) =
      ⟪b, measureEval ψ μ₁ - measureEval ψ μ₂⟫_ℝ := by
  rw [integral_tensorPoly hcont h₁ b, integral_tensorPoly hcont h₂ b, inner_sub_right]

/-- Feasibility predicate for the convex super-resolution program `(eq::5)`: `μ` is a finite
Borel measure supported on `[0, 1]^d` whose measurements lie within `δ'` of `y` in Frobenius
norm. -/
def IsProgramSolution {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (y : TensorSpace d M)
    (δ' : ℝ) (μ : Measure (CubePoint d)) : Prop :=
  IsFiniteMeasure μ ∧ μ (cubeSet d)ᶜ = 0 ∧ ‖y - measureEval ψ μ‖ ≤ δ'

/-- Definitional characterization of `IsProgramSolution`. -/
theorem isProgramSolution_def {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (y : TensorSpace d M)
    (δ' : ℝ) (μ : Measure (CubePoint d)) :
    IsProgramSolution ψ y δ' μ ↔
      IsFiniteMeasure μ ∧ μ (cubeSet d)ᶜ = 0 ∧ ‖y - measureEval ψ μ‖ ≤ δ' := by
  rfl

/-- Simplification equivalence for `IsProgramSolution`. -/
@[simp]
theorem isProgramSolution_iff {d M : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ} {y : TensorSpace d M}
    {δ' : ℝ} {μ : Measure (CubePoint d)} :
    IsProgramSolution ψ y δ' μ ↔
      IsFiniteMeasure μ ∧ μ (cubeSet d)ᶜ = 0 ∧ ‖y - measureEval ψ μ‖ ≤ δ' := by
  rfl

/-- A feasible solution to `(eq::5)` is a finite measure. -/
theorem IsProgramSolution.isFiniteMeasure {d M : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    {y : TensorSpace d M} {δ' : ℝ} {μ : Measure (CubePoint d)}
    (h : IsProgramSolution ψ y δ' μ) : IsFiniteMeasure μ :=
  (isProgramSolution_iff.mp h).1

/-- A feasible solution to `(eq::5)` is supported on `cubeSet d`. -/
theorem IsProgramSolution.supported_on {d M : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    {y : TensorSpace d M} {δ' : ℝ} {μ : Measure (CubePoint d)}
    (h : IsProgramSolution ψ y δ' μ) : μ (cubeSet d)ᶜ = 0 :=
  (isProgramSolution_iff.mp h).2.1

/-- A feasible solution to `(eq::5)` satisfies `‖y - measureEval ψ μ‖ ≤ δ'`. -/
theorem IsProgramSolution.norm_sub_le {d M : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    {y : TensorSpace d M} {δ' : ℝ} {μ : Measure (CubePoint d)}
    (h : IsProgramSolution ψ y δ' μ) : ‖y - measureEval ψ μ‖ ≤ δ' :=
  (isProgramSolution_iff.mp h).2.2

end ApparatusAndProgram

/-! ### 3. Sparse Atomic Measures, Separation, Generalized Wasserstein, and Smoothness -/

section SparseSeparationAndGW

/-- Finite atomic measure `∑ k, a k • δ_{θ k}` for nonnegative amplitudes `a : Fin K → ℝ`. -/
noncomputable def sparseMeasure {d K : ℕ} (a : Fin K → ℝ) (θ : Fin K → CubePoint d) :
    Measure (CubePoint d) :=
  ∑ k : Fin K, ENNReal.ofReal (a k) • Measure.dirac (θ k)

/-- Definitional formula for `sparseMeasure`. -/
theorem sparseMeasure_def {d K : ℕ} (a : Fin K → ℝ) (θ : Fin K → CubePoint d) :
    sparseMeasure a θ = ∑ k : Fin K, ENNReal.ofReal (a k) • Measure.dirac (θ k) := by
  rfl

/-- Zero amplitudes yield the zero measure. -/
@[simp]
theorem sparseMeasure_zero {d K : ℕ} (θ : Fin K → CubePoint d) :
    sparseMeasure (fun _ : Fin K ↦ (0 : ℝ)) θ = 0 := by
  rw [sparseMeasure_def]
  simp

/-- Every `sparseMeasure` has finite total mass. -/
scoped instance instIsFiniteMeasure_sparseMeasure {d K : ℕ} (a : Fin K → ℝ)
    (θ : Fin K → CubePoint d) : IsFiniteMeasure (sparseMeasure a θ) := by
  rw [sparseMeasure_def]
  refine ⟨?_⟩
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- If all atom locations `θ k` lie in `s`, then `sparseMeasure a θ` is supported on `s`. -/
theorem sparseMeasure_supported_on {d K : ℕ} (a : Fin K → ℝ) {θ : Fin K → CubePoint d}
    {s : Set (CubePoint d)} (hs : ∀ k, θ k ∈ s) :
    sparseMeasure a θ sᶜ = 0 := by
  rw [sparseMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hnot : θ k ∉ sᶜ := Set.notMem_compl_iff.mpr (hs k)
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply (θ k) sᶜ,
    Set.indicator_of_notMem hnot, mul_zero]

/-- Total mass of a nonnegative `sparseMeasure` equals the sum of its amplitudes. -/
theorem sparseMeasure_univ {d K : ℕ} {a : Fin K → ℝ} (ha : ∀ k, 0 ≤ a k)
    (θ : Fin K → CubePoint d) :
    (sparseMeasure a θ).real Set.univ = ∑ k : Fin K, a k := by
  rw [sparseMeasure_def, Measure.real, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun k _ ↦ ENNReal.toReal_ofReal (ha k)

/-- Integration against `sparseMeasure a θ`. -/
theorem integral_sparseMeasure {d K : ℕ} (a : Fin K → ℝ) (θ : Fin K → CubePoint d)
    (f : CubePoint d → ℝ) :
    ∫ x, f x ∂(sparseMeasure a θ) = ∑ k : Fin K, (ENNReal.ofReal (a k)).toReal * f (θ k) := by
  rw [sparseMeasure_def, integral_finsetSum_measure
    (fun k _ ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul]

/-- Integration against `sparseMeasure a θ` for nonnegative amplitudes `a k ≥ 0`. -/
theorem integral_sparseMeasure_of_nonneg {d K : ℕ} {a : Fin K → ℝ} (ha : ∀ k, 0 ≤ a k)
    (θ : Fin K → CubePoint d) (f : CubePoint d → ℝ) :
    ∫ x, f x ∂(sparseMeasure a θ) = ∑ k : Fin K, a k * f (θ k) := by
  rw [integral_sparseMeasure]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ENNReal.toReal_ofReal (ha k)]

/-- Measurement operator evaluated on a nonnegative sparse measure. -/
theorem measureEval_sparseMeasure {d M K : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ)
    {a : Fin K → ℝ} (ha : ∀ k, 0 ≤ a k) (θ : Fin K → CubePoint d) (α : Fin d → Fin M) :
    measureEval ψ (sparseMeasure a θ) α = ∑ k : Fin K, a k * tensorKernel ψ α (θ k) := by
  rw [measureEval_apply, integral_sparseMeasure_of_nonneg ha]

/-- Coordinatewise `ε`-separation (`def:separation`): every atom coordinate lies in `[ε, 1 - ε]`
and distinct atoms differ in every coordinate by at least `ε`. -/
def IsEpsSeparatedTuple {d K : ℕ} (θ : Fin K → CubePoint d) (ε : ℝ) : Prop :=
  (∀ k : Fin K, ∀ i : Fin d, ε ≤ θ k i ∧ θ k i ≤ 1 - ε) ∧
    ∀ k l : Fin K, k ≠ l → ∀ i : Fin d, ε ≤ |θ k i - θ l i|

/-- Definitional characterization of `IsEpsSeparatedTuple`. -/
theorem isEpsSeparatedTuple_def {d K : ℕ} (θ : Fin K → CubePoint d) (ε : ℝ) :
    IsEpsSeparatedTuple θ ε ↔
      (∀ k : Fin K, ∀ i : Fin d, ε ≤ θ k i ∧ θ k i ≤ 1 - ε) ∧
        ∀ k l : Fin K, k ≠ l → ∀ i : Fin d, ε ≤ |θ k i - θ l i| := by
  rfl

/-- Simplification equivalence for `IsEpsSeparatedTuple`. -/
@[simp]
theorem isEpsSeparatedTuple_iff {d K : ℕ} {θ : Fin K → CubePoint d} {ε : ℝ} :
    IsEpsSeparatedTuple θ ε ↔
      (∀ k : Fin K, ∀ i : Fin d, ε ≤ θ k i ∧ θ k i ≤ 1 - ε) ∧
        ∀ k l : Fin K, k ≠ l → ∀ i : Fin d, ε ≤ |θ k i - θ l i| := by
  rfl

/-- Every atom in a positively `ε`-separated tuple lies in `cubeInterior d`. -/
theorem IsEpsSeparatedTuple.mem_cubeInterior {d K : ℕ} {θ : Fin K → CubePoint d} {ε : ℝ}
    (hsep : IsEpsSeparatedTuple θ ε) (hε : 0 < ε) (k : Fin K) :
    θ k ∈ cubeInterior d := fun i ↦
  ⟨by linarith [(hsep.1 k i).1], by linarith [(hsep.1 k i).2]⟩

/-- Every atom in a nonnegatively `ε`-separated tuple lies in `cubeSet d`. -/
theorem IsEpsSeparatedTuple.mem_cubeSet {d K : ℕ} {θ : Fin K → CubePoint d} {ε : ℝ}
    (hsep : IsEpsSeparatedTuple θ ε) (hε : 0 ≤ ε) (k : Fin K) :
    θ k ∈ cubeSet d := fun i ↦
  ⟨by linarith [(hsep.1 k i).1], by linarith [(hsep.1 k i).2]⟩

/-- Coordinatewise closed-interval membership `[0, 1]` for a nonnegatively `ε`-separated tuple. -/
theorem IsEpsSeparatedTuple.coord_mem_Icc {d K : ℕ} {θ : Fin K → CubePoint d} {ε : ℝ}
    (hsep : IsEpsSeparatedTuple θ ε) (hε : 0 ≤ ε) (k : Fin K) (i : Fin d) :
    θ k i ∈ Set.Icc (0 : ℝ) 1 :=
  hsep.mem_cubeSet hε k i

/-- Coordinatewise open-interval membership `(0, 1)` for a positively `ε`-separated tuple. -/
theorem IsEpsSeparatedTuple.coord_mem_Ioo {d K : ℕ} {θ : Fin K → CubePoint d} {ε : ℝ}
    (hsep : IsEpsSeparatedTuple θ ε) (hε : 0 < ε) (k : Fin K) (i : Fin d) :
    θ k i ∈ Set.Ioo (0 : ℝ) 1 :=
  hsep.mem_cubeInterior hε k i

/-- Pairwise coordinatewise separation between distinct atoms of an `ε`-separated tuple. -/
theorem IsEpsSeparatedTuple.sep_coord {d K : ℕ} {θ : Fin K → CubePoint d} {ε : ℝ}
    (hsep : IsEpsSeparatedTuple θ ε) {k l : Fin K} (hkl : k ≠ l) (i : Fin d) :
    ε ≤ |θ k i - θ l i| :=
  (isEpsSeparatedTuple_iff.mp hsep).2 k l hkl i

/-- Generalized Wasserstein distance `d_{GW}` (`def:GW`, `W_1^{1,1}`) on `CubePoint d`. -/
noncomputable def genWassDist {d : ℕ} (μ₁ μ₂ : Measure (CubePoint d)) : ℝ :=
  MeasureTheory.genWassersteinDist 1 1 1 μ₁ μ₂

/-- Definitional formula for `genWassDist`. -/
theorem genWassDist_def {d : ℕ} (μ₁ μ₂ : Measure (CubePoint d)) :
    genWassDist μ₁ μ₂ = MeasureTheory.genWassersteinDist 1 1 1 μ₁ μ₂ := by
  rfl

/-- Nonnegativity of `genWassDist`. -/
theorem genWassDist_nonneg {d : ℕ} (μ₁ μ₂ : Measure (CubePoint d)) :
    0 ≤ genWassDist μ₁ μ₂ :=
  MeasureTheory.genWassersteinDist_nonneg 1 1 1 μ₁ μ₂

/-- Self-distance vanishes for finite measures under `genWassDist`. -/
@[simp]
theorem genWassDist_self {d : ℕ} (μ : Measure (CubePoint d)) [IsFiniteMeasure μ] :
    genWassDist μ μ = 0 := by
  simp [genWassDist]

/-- Triangle inequality for `genWassDist` on finite Borel measures on `CubePoint d`. -/
theorem genWassDist_triangle {d : ℕ} (μ₁ μ₂ μ₃ : Measure (CubePoint d))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] :
    genWassDist μ₁ μ₃ ≤ genWassDist μ₁ μ₂ + genWassDist μ₂ μ₃ :=
  MeasureTheory.genWassersteinDist_triangle measurable_edist 1 1 le_rfl μ₁ μ₂ μ₃

/-- Symmetry of `genWassDist`. -/
theorem genWassDist_comm {d : ℕ} (μ₁ μ₂ : Measure (CubePoint d)) :
    genWassDist μ₁ μ₂ = genWassDist μ₂ μ₁ :=
  MeasureTheory.genWassersteinDist_comm measurable_edist 1 1 1 μ₁ μ₂

/-- Distance from the zero measure on the left equals the total mass. -/
@[simp]
theorem genWassDist_zero_left {d : ℕ} (ν : Measure (CubePoint d)) :
    genWassDist 0 ν = ν.real Set.univ := by
  simp [genWassDist]

/-- Distance to the zero measure on the right equals the total mass. -/
@[simp]
theorem genWassDist_zero_right {d : ℕ} (μ : Measure (CubePoint d)) :
    genWassDist μ 0 = μ.real Set.univ := by
  simp [genWassDist]

/-- Separation property of `genWassDist` on finite Borel measures over `CubePoint d`. -/
theorem genWassDist_eq_zero_iff {d : ℕ} (μ₁ μ₂ : Measure (CubePoint d))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    genWassDist μ₁ μ₂ = 0 ↔ μ₁ = μ₂ :=
  MeasureTheory.genWassersteinDist_eq_zero_iff one_pos one_pos one_ne_zero ENNReal.one_ne_top μ₁ μ₂

/-- Approximation residual `R(μ, K, ε)` (`def:residual`): infimum of `genWassDist μ ν` over
`K`-sparse `ε`-separated nonnegative measures `ν` supported in `(0, 1)^d`. -/
noncomputable def residual {d : ℕ} (μ : Measure (CubePoint d)) (K : ℕ) (ε : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (a : Fin K → ℝ) (θ : Fin K → CubePoint d),
    (∀ k, 0 ≤ a k) ∧ IsEpsSeparatedTuple θ ε ∧ (∀ k, θ k ∈ cubeInterior d) ∧
      r = genWassDist μ (sparseMeasure a θ)}

/-- Definitional formula for `residual`. -/
theorem residual_def {d : ℕ} (μ : Measure (CubePoint d)) (K : ℕ) (ε : ℝ) :
    residual μ K ε = sInf {r : ℝ | ∃ (a : Fin K → ℝ) (θ : Fin K → CubePoint d),
      (∀ k, 0 ≤ a k) ∧ IsEpsSeparatedTuple θ ε ∧ (∀ k, θ k ∈ cubeInterior d) ∧
        r = genWassDist μ (sparseMeasure a θ)} := by
  rfl

/-- Nonnegativity of `residual μ K ε`. -/
theorem residual_nonneg {d : ℕ} (μ : Measure (CubePoint d)) (K : ℕ) (ε : ℝ) :
    0 ≤ residual μ K ε := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨_, _, _, _, _, rfl⟩
  exact genWassDist_nonneg _ _

/-- Any admissible `K`-sparse `ε`-separated witness upper-bounds `residual μ K ε`. -/
theorem residual_le_of_witness {d K : ℕ} {μ : Measure (CubePoint d)} {ε : ℝ}
    {a : Fin K → ℝ} {θ : Fin K → CubePoint d}
    (ha : ∀ k, 0 ≤ a k) (hsep : IsEpsSeparatedTuple θ ε) (hint : ∀ k, θ k ∈ cubeInterior d) :
    residual μ K ε ≤ genWassDist μ (sparseMeasure a θ) := by
  rw [residual_def]
  refine csInf_le ⟨0, ?_⟩ ⟨a, θ, ha, hsep, hint, rfl⟩
  rintro r ⟨_, _, _, _, _, rfl⟩
  exact genWassDist_nonneg _ _

/-- `L`-Lipschitz smoothness of the imaging apparatus (`def:smoothness`, `eq:smoothness`). -/
def IsApparatusLipschitz {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ (μ₁ μ₂ : Measure (CubePoint d)), IsFiniteMeasure μ₁ → IsFiniteMeasure μ₂ →
    μ₁ (cubeSet d)ᶜ = 0 → μ₂ (cubeSet d)ᶜ = 0 →
      ‖measureEval ψ μ₁ - measureEval ψ μ₂‖ ≤ L * genWassDist μ₁ μ₂

/-- Definitional characterization of `IsApparatusLipschitz`. -/
theorem isApparatusLipschitz_def {d M : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (L : ℝ) :
    IsApparatusLipschitz ψ L ↔
      0 ≤ L ∧ ∀ (μ₁ μ₂ : Measure (CubePoint d)), IsFiniteMeasure μ₁ → IsFiniteMeasure μ₂ →
        μ₁ (cubeSet d)ᶜ = 0 → μ₂ (cubeSet d)ᶜ = 0 →
          ‖measureEval ψ μ₁ - measureEval ψ μ₂‖ ≤ L * genWassDist μ₁ μ₂ := by
  rfl

/-- Simplification equivalence for `IsApparatusLipschitz`. -/
@[simp]
theorem isApparatusLipschitz_iff {d M : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ} {L : ℝ} :
    IsApparatusLipschitz ψ L ↔
      0 ≤ L ∧ ∀ (μ₁ μ₂ : Measure (CubePoint d)), IsFiniteMeasure μ₁ → IsFiniteMeasure μ₂ →
        μ₁ (cubeSet d)ᶜ = 0 → μ₂ (cubeSet d)ᶜ = 0 →
          ‖measureEval ψ μ₁ - measureEval ψ μ₂‖ ≤ L * genWassDist μ₁ μ₂ := by
  rfl

/-- Nonnegativity of the Lipschitz constant in `IsApparatusLipschitz`. -/
theorem IsApparatusLipschitz.nonneg {d M : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ} {L : ℝ}
    (hL : IsApparatusLipschitz ψ L) : 0 ≤ L :=
  (isApparatusLipschitz_iff.mp hL).1

/-- Lipschitz bound on `measureEval` differences from `IsApparatusLipschitz`. -/
theorem IsApparatusLipschitz.dist_le {d M : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ} {L : ℝ}
    (hL : IsApparatusLipschitz ψ L) {μ₁ μ₂ : Measure (CubePoint d)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₁ : μ₁ (cubeSet d)ᶜ = 0) (h₂ : μ₂ (cubeSet d)ᶜ = 0) :
    ‖measureEval ψ μ₁ - measureEval ψ μ₂‖ ≤ L * genWassDist μ₁ μ₂ :=
  (isApparatusLipschitz_iff.mp hL).2 μ₁ μ₂ inferInstance inferInstance h₁ h₂

end SparseSeparationAndGW

end Papers.arxiv_2210_09979
