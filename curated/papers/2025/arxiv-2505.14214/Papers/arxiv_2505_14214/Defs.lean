module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Nicole Mücke, Dimitri
   Meunier, Arthur Gretton, "Regularized least squares learning with heavy-tailed noise is
   minimax optimal", arXiv:2505.14214 (v1), https://arxiv.org/abs/2505.14214. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.InnerProductSpace.Gram.Factor
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# RKHS Operators, Ridge Regression, and Distributional Assumptions

Core definitions, integral and covariance operators, regularized population and empirical ridge
estimators, distributional and smoothness assumptions, effective dimension, and eigenvalue decay
for `arXiv:2505.14214v1`.

## Source Correspondence (`arXiv:2505.14214v1`)

* Canonical RKHS feature map (`content.tex:358–374`) and domain/kernel assumption
  `\label{assump:kernel}` (`content.tex:375–389`): `featureMap`, `inner_featureMap`,
  `featureMap_inner`, `kernel_diag_nonneg`, `abs_apply_le_norm_mul_sqrt`, `KernelAssumption`.
* Embedding, integral, and covariance operators (`content.tex:398–465`) and polar decomposition
  `\label{eq:polar_decomposition}`: `inclusionOp`, `integralOp`, `covOp`, `inclusionPolarU`,
  `inclusionAdjointPolarU`, `inclusionOp_eq_polar`, `inclusionOp_adjoint_eq_polar`,
  `norm_inclusionOp_apply_eq_norm_covOp_sqrt`.
* Risk orthogonal decomposition `\label{eq:y_decomposition}` (`content.tex:474–492`), population
  ridge solution `\label{eq:solution_rkhs}` and `\label{eq:alpha_f_alpha}` (`content.tex:494–511`,
  `appendix.tex:88–90`), and empirical ridge estimator `\label{eq:f_alpha}`,
  `\label{eq:empirical_solution}`, `\label{eq:empirical_rhs}` (`content.tex:23–30`, `513–565`):
  `isStrictlyPositive_add_smul_id`, `risk_orthogonal_decomp`, `excess_risk_eq_l2_sq`,
  `popRidgeSol`, `empInclusionAdj`, `empCovOp`, `empRhs`, `empRidgeSol`, `sampleMeasure`,
  `sampleCovars`, `sampleResponses`.
* Moment condition `\label{assump:mom}` / `\label{eq:mom}` (`content.tex:577–591`), Bernstein
  condition `\label{eq:bernstein}` (`content.tex:117–124`, `1005–1023`), source condition
  `\label{assump:src}` / `\label{eq:src}` and well-specified inclusion (`content.tex:596–639`):
  `MomentCondition`, `BernsteinCondition`, `BernsteinCondition.momentCondition`, `sourceSet`,
  `SourceCondition`, `sourceSet_subset_range_inclusionOp`, `SourceCondition.memLp_top`.
* Effective dimension (`content.tex:916–922`, `appendix.tex:528`, `2026–2042`) and eigenvalue
  decay `\label{asst:evd}` / `\label{eq:evd_new}` (`content.tex:928–942`):
  `effectiveDim`, `effectiveDim_eq_integral`, `effectiveDim_le_div`, `EigenvalueDecay`.

All results in this module hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_14214

open TopologicalSpace MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology

/-! ### 1. RKHS Feature Map and Kernel Assumption -/

section FeatureMap

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- The canonical RKHS feature map sending each evaluation point `x` to `k(·, x)`. -/
noncomputable def featureMap (x : X) : H := RKHS.kerFun H x 1

theorem featureMap_def : featureMap H = fun x : X ↦ RKHS.kerFun H x 1 := by rfl

variable {H}

@[simp, grind =]
theorem inner_featureMap (f : H) (x : X) : ⟪f, featureMap H x⟫_ℝ = f x := by simp [featureMap]

@[simp, grind =]
theorem featureMap_inner (x : X) (f : H) : ⟪featureMap H x, f⟫_ℝ = f x := by
  rw [real_inner_comm, inner_featureMap]

@[simp, grind =]
theorem featureMap_apply (x y : X) : featureMap H x y = RKHS.kernel H y x 1 := by
  exact RKHS.kerFun_apply (H := H) x 1 y

theorem inner_featureMap_self (x : X) :
    ⟪featureMap H x, featureMap H x⟫_ℝ = RKHS.kernel H x x 1 := by
  rw [inner_featureMap, featureMap_apply]

theorem norm_featureMap_sq (x : X) : ‖featureMap H x‖ ^ 2 = RKHS.kernel H x x 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_featureMap_self]

theorem kernel_diag_nonneg (x : X) : 0 ≤ RKHS.kernel H x x 1 := by
  rw [← norm_featureMap_sq]; positivity

theorem norm_featureMap (x : X) : ‖featureMap H x‖ = √(RKHS.kernel H x x 1) := by
  rw [← norm_featureMap_sq, Real.sqrt_sq (norm_nonneg _)]

theorem abs_apply_le_norm_mul_sqrt (f : H) (x : X) :
    |f x| ≤ ‖f‖ * √(RKHS.kernel H x x 1) := by
  rw [← inner_featureMap f x, ← norm_featureMap]
  exact abs_real_inner_le_norm f (featureMap H x)

end FeatureMap

section KernelAssump

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]

/-- Measurability and almost-sure diagonal boundedness of the reproducing kernel under `π`. -/
def KernelAssumption (π : Measure X) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ (∀ᵐ x ∂π, Measurable fun y ↦ RKHS.kernel H y x 1) ∧
    (∀ᵐ x ∂π, RKHS.kernel H x x 1 ≤ κ ^ 2)

theorem kernelAssumption_def (π : Measure X) (κ : ℝ) :
    KernelAssumption H π κ = (0 ≤ κ ∧ (∀ᵐ x ∂π, Measurable fun y ↦ RKHS.kernel H y x 1) ∧
      (∀ᵐ x ∂π, RKHS.kernel H x x 1 ≤ κ ^ 2)) := by rfl

@[simp, grind =]
theorem kernelAssumption_iff (π : Measure X) (κ : ℝ) :
    KernelAssumption H π κ ↔
      0 ≤ κ ∧ (∀ᵐ x ∂π, Measurable fun y ↦ RKHS.kernel H y x 1) ∧
        (∀ᵐ x ∂π, RKHS.kernel H x x 1 ≤ κ ^ 2) := by rfl

end KernelAssump

namespace KernelAssumption

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X] {π : Measure X} {κ : ℝ}

theorem kappa_nonneg (hK : KernelAssumption H π κ) : 0 ≤ κ := hK.1
theorem ae_measurable_kernel (hK : KernelAssumption H π κ) :
    ∀ᵐ x ∂π, Measurable fun y ↦ RKHS.kernel H y x 1 := hK.2.1
theorem ae_kernel_diag_le (hK : KernelAssumption H π κ) :
    ∀ᵐ x ∂π, RKHS.kernel H x x 1 ≤ κ ^ 2 := hK.2.2

theorem ae_norm_featureMap_le (hK : KernelAssumption H π κ) :
    ∀ᵐ x ∂π, ‖featureMap H x‖ ≤ κ := by
  filter_upwards [hK.ae_kernel_diag_le] with x hx
  exact (norm_featureMap x).trans_le (Real.sqrt_le_iff.mpr ⟨hK.kappa_nonneg, hx⟩)

theorem ae_abs_apply_le (hK : KernelAssumption H π κ) (f : H) :
    ∀ᵐ x ∂π, |f x| ≤ κ * ‖f‖ := by
  filter_upwards [hK.ae_norm_featureMap_le] with x hx
  rw [← inner_featureMap f x, mul_comm]
  exact (abs_real_inner_le_norm f _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg f))

end KernelAssumption

/-! ### 2. Measurability, Integral, and Covariance Operators -/

section Operators

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X] {π : Measure X} {κ : ℝ}

private def measurableSubmodule : Submodule ℝ H where
  carrier := {v : H | Measurable (v : X → ℝ)}
  zero_mem' := by change Measurable (⇑(0 : H)); rw [RKHS.coe_zero]; exact measurable_const
  add_mem' {u v} hu hv := by simpa [RKHS.coe_add] using hu.add hv
  smul_mem' c {u} hu := by simpa [RKHS.coe_smul] using hu.const_smul c

omit [CompleteSpace H] in
private theorem isClosed_measurableSubmodule :
    IsClosed (measurableSubmodule (H := H) (X := X) : Set H) :=
  IsSeqClosed.isClosed fun _ v hu hv ↦ measurable_of_tendsto_metrizable hu
    (tendsto_pi_nhds.mpr fun y ↦ ((RKHS.continuous_eval_const (H := H) y).tendsto v).comp hv)

/-- Under `KernelAssumption`, every function in the RKHS is `π`-a.e. strongly measurable. -/
theorem KernelAssumption.aestronglyMeasurable_apply (hK : KernelAssumption H π κ) (f : H) :
    AEStronglyMeasurable (f : X → ℝ) π := by
  let S := measurableSubmodule (H := H) (X := X)
  have : CompleteSpace S := isClosed_measurableSubmodule.completeSpace_coe
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  let g : H := S.starProjection f
  let w : H := Sᗮ.starProjection f
  have hfg : g + w = f := Submodule.starProjection_add_starProjection_orthogonal f
  have hg_meas : Measurable (g : X → ℝ) := Submodule.starProjection_apply_mem S f
  have hw_mem : w ∈ Sᗮ := Submodule.starProjection_apply_mem Sᗮ f
  refine hg_meas.aestronglyMeasurable.congr ?_
  filter_upwards [hK.ae_measurable_kernel] with x hx
  have hphi_mem : featureMap H x ∈ S := by
    change Measurable (featureMap H x : X → ℝ)
    have hfun : (featureMap H x : X → ℝ) = fun y ↦ RKHS.kernel H y x 1 :=
      funext (featureMap_apply (H := H) x)
    rwa [hfun]
  have hwx : w x = 0 := by
    rw [← featureMap_inner, Submodule.inner_right_of_mem_orthogonal hphi_mem hw_mem]
  have hfx : f x = g x + w x := by rw [← hfg, RKHS.coe_add, Pi.add_apply]
  linarith

theorem KernelAssumption.eLpNorm_top_le (hK : KernelAssumption H π κ) (f : H) :
    eLpNorm (f : X → ℝ) ⊤ π ≤ ENNReal.ofReal (κ * ‖f‖) := by
  rw [eLpNorm_exponent_top (hK.aestronglyMeasurable_apply f)]
  exact eLpNormEssSup_le_of_ae_bound
    (by filter_upwards [hK.ae_abs_apply_le f] with x hx; simpa [Real.norm_eq_abs] using hx)

theorem KernelAssumption.memLp_top (hK : KernelAssumption H π κ) (f : H) :
    MemLp (f : X → ℝ) ⊤ π :=
  (hK.eLpNorm_top_le f).trans_lt ENNReal.ofReal_lt_top

theorem KernelAssumption.memLp_two [IsFiniteMeasure π] (hK : KernelAssumption H π κ) (f : H) :
    MemLp (f : X → ℝ) 2 π :=
  (hK.memLp_top f).mono_exponent le_top

omit [CompleteSpace H] in
private theorem countable_of_orthonormal {ι : Type*} [SeparableSpace H] {v : ι → H}
    (hv : Orthonormal ℝ v) : Countable ι := by
  classical
  obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense H
  have : Countable D := hD_cnt.to_subtype
  have hex : ∀ i : ι, ∃ d : D, dist (v i) d < 1 / 2 := fun i ↦ by
    obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.mp (hD_dense.closure_eq ▸ mem_univ (v i))
      (1 / 2) (by positivity)
    exact ⟨⟨d, hdD⟩, hd⟩
  choose g hg using hex
  refine Function.Injective.countable (f := g) fun i j hij ↦ ?_
  by_contra hne
  have hlt : dist (v i) (v j) < 1 := by
    have h1 := dist_triangle_right (v i) (v j) (g i : H)
    have h2 : dist (v j) (g i : H) < 1 / 2 := by simpa [hij] using hg j
    linarith [hg i]
  have hsq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hv.norm_eq_one i, hv.norm_eq_one j, hv.inner_eq_zero hne]
    norm_num
  linarith [pow_lt_pow_left₀ hlt dist_nonneg (by decide : 2 ≠ 0)]

/-- In a separable RKHS under `KernelAssumption`, `featureMap` is `π`-a.e. strongly measurable. -/
theorem KernelAssumption.aestronglyMeasurable_featureMap [SeparableSpace H]
    (hK : KernelAssumption H π κ) : AEStronglyMeasurable (featureMap H) π := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  have : Countable w := countable_of_orthonormal b.orthonormal
  have : (atTop : Filter (Finset w)).IsCountablyGenerated := atTop_basis.isCountablyGenerated
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (s : Finset w) (x : X) ↦ ∑ i ∈ s, ((b i : H) x) • (b i : H))
    (fun s ↦ (Finset.aestronglyMeasurable_sum s fun i _ ↦
      (hK.aestronglyMeasurable_apply (b i)).smul_const (b i)).congr
      (Filter.Eventually.of_forall fun x ↦ Finset.sum_apply x s _))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have ht : Tendsto (fun s : Finset w ↦ ∑ i ∈ s, b.repr (featureMap H x) i • b i) atTop
      (𝓝 (featureMap H x)) := b.hasSum_repr (featureMap H x)
  refine ht.congr fun s ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.repr_apply_apply, inner_featureMap]

theorem KernelAssumption.integrable_featureMap [SeparableSpace H] [IsFiniteMeasure π]
    (hK : KernelAssumption H π κ) : Integrable (featureMap H) π :=
  Integrable.of_bound hK.aestronglyMeasurable_featureMap κ hK.ae_norm_featureMap_le

theorem KernelAssumption.integrable_featureMap_norm_sq [SeparableSpace H] [IsFiniteMeasure π]
    (hK : KernelAssumption H π κ) : Integrable (fun x ↦ ‖featureMap H x‖ ^ 2) π := by
  refine Integrable.of_bound (hK.aestronglyMeasurable_featureMap.norm.pow 2) (κ ^ 2) ?_
  filter_upwards [hK.ae_kernel_diag_le] with x hx
  rwa [Real.norm_of_nonneg (sq_nonneg _), norm_featureMap_sq]

private noncomputable def inclusionLinearMap [IsFiniteMeasure π] (hK : KernelAssumption H π κ) :
    H →ₗ[ℝ] Lp ℝ 2 π where
  toFun f := (hK.memLp_two f).toLp (f : X → ℝ)
  map_add' f g := by
    ext1
    let uf := (hK.memLp_two f).toLp (f : X → ℝ)
    let ug := (hK.memLp_two g).toLp (g : X → ℝ)
    filter_upwards [(hK.memLp_two (f + g)).coeFn_toLp, (hK.memLp_two f).coeFn_toLp,
      (hK.memLp_two g).coeFn_toLp, Lp.coeFn_add uf ug] with x hfg hf hg hadd
    rw [hfg, hadd, Pi.add_apply, hf, hg, RKHS.coe_add, Pi.add_apply]
  map_smul' c f := by
    ext1
    let uf := (hK.memLp_two f).toLp (f : X → ℝ)
    filter_upwards [(hK.memLp_two (c • f)).coeFn_toLp, (hK.memLp_two f).coeFn_toLp,
      Lp.coeFn_smul c uf] with x hcf hf hsmul
    rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, RKHS.coe_smul, Pi.smul_apply]

section OperatorDefs

variable (H π) [IsFiniteMeasure π]

/-- The canonical bounded linear inclusion operator `I_π : H →L[ℝ] L²(π)`. -/
noncomputable def inclusionOp (hK : KernelAssumption H π κ) : H →L[ℝ] Lp ℝ 2 π :=
  LinearMap.mkContinuous (inclusionLinearMap hK) (κ * √(π Set.univ).toReal) fun f ↦ by
    change ‖(hK.memLp_two f).toLp (f : X → ℝ)‖ ≤ _
    rw [Lp.norm_toLp]
    have hbound : eLpNorm (f : X → ℝ) 2 π ≤
        (π Set.univ) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (κ * ‖f‖) := by
      simpa using eLpNorm_le_of_ae_bound (f := (f : X → ℝ)) (p := 2) (μ := π)
        (hK.aestronglyMeasurable_apply f)
        (by filter_upwards [hK.ae_abs_apply_le f] with x hx; simpa [Real.norm_eq_abs] using hx)
    have hprod : eLpNorm (f : X → ℝ) 2 π ≤
        ENNReal.ofReal (κ * √(π Set.univ).toReal * ‖f‖) := by
      refine hbound.trans (le_of_eq ?_)
      have hsqrt : (π Set.univ) ^ (2 : ℝ)⁻¹ = ENNReal.ofReal (√(π Set.univ).toReal) := by
        conv_lhs => lhs; rw [← ENNReal.ofReal_toReal (measure_ne_top π Set.univ)]
        rw [Real.sqrt_eq_rpow, one_div,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
      rw [hsqrt, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1; ring
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg hK.kappa_nonneg (Real.sqrt_nonneg _)) (norm_nonneg f)) hprod

/-- The self-adjoint kernel integral operator `T_π = I_π ∘L I_π*` on `L²(π)`. -/
noncomputable def integralOp (hK : KernelAssumption H π κ) : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π :=
  inclusionOp H π hK ∘L (inclusionOp H π hK)†

/-- The self-adjoint kernel covariance operator `C_π = I_π* ∘L I_π` on `H`. -/
noncomputable def covOp (hK : KernelAssumption H π κ) : H →L[ℝ] H :=
  (inclusionOp H π hK)† ∘L inclusionOp H π hK

/-- Partial isometry `U : H →L[ℝ] L²(π)` in the polar decomposition `I_π = U ∘L C_π^{1/2}`. -/
noncomputable def inclusionPolarU (hK : KernelAssumption H π κ) : H →L[ℝ] Lp ℝ 2 π :=
  (inclusionOp H π hK).factorThru (inclusionOp H π hK).modulus

/-- Partial isometry `U_tilde : L²(π) →L[ℝ] H` in `I_π* = U_tilde ∘L T_π^{1/2}`. -/
noncomputable def inclusionAdjointPolarU (hK : KernelAssumption H π κ) : Lp ℝ 2 π →L[ℝ] H :=
  ((inclusionOp H π hK)†).factorThru ((inclusionOp H π hK)†).modulus

end OperatorDefs

section FiniteMeasureOperators

variable [IsFiniteMeasure π]

theorem inclusionOp_apply (hK : KernelAssumption H π κ) (f : H) :
    inclusionOp H π hK f = (hK.memLp_two f).toLp (f : X → ℝ) := by rfl

theorem inclusionOp_ae_eq (hK : KernelAssumption H π κ) (f : H) :
    ∀ᵐ x ∂π, inclusionOp H π hK f x = f x := by
  rw [inclusionOp_apply]; exact (hK.memLp_two f).coeFn_toLp

theorem inner_inclusionOp_right (hK : KernelAssumption H π κ) (f : H) (g : Lp ℝ 2 π) :
    ⟪inclusionOp H π hK f, g⟫_ℝ = ∫ x, f x * g x ∂π := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [inclusionOp_ae_eq hK f] with x hx; simp [hx, mul_comm]

theorem inner_inclusionOp_left (hK : KernelAssumption H π κ) (g : Lp ℝ 2 π) (f : H) :
    ⟪g, inclusionOp H π hK f⟫_ℝ = ∫ x, g x * f x ∂π := by
  rw [real_inner_comm, inner_inclusionOp_right]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

theorem norm_inclusionOp_apply_sq (hK : KernelAssumption H π κ) (f : H) :
    ‖inclusionOp H π hK f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂π := by
  rw [← real_inner_self_eq_norm_sq, inner_inclusionOp_right]
  refine integral_congr_ae ?_
  filter_upwards [inclusionOp_ae_eq hK f] with x hx; rw [hx, sq]

theorem integrable_smul_featureMap [SeparableSpace H] (hK : KernelAssumption H π κ)
    (g : Lp ℝ 2 π) : Integrable (fun x ↦ (g x) • featureMap H x) π := by
  refine Integrable.mono' (((Lp.memLp g).integrable one_le_two).norm.mul_const κ)
    ((Lp.aestronglyMeasurable g).smul hK.aestronglyMeasurable_featureMap) ?_
  filter_upwards [hK.ae_norm_featureMap_le] with x hx
  rw [norm_smul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

/-- Bochner integral representation of `I_π* : L²(π) →L[ℝ] H`. -/
theorem inclusionOp_adjoint_apply [SeparableSpace H] (hK : KernelAssumption H π κ)
    (g : Lp ℝ 2 π) : ((inclusionOp H π hK)†) g = ∫ x, (g x) • featureMap H x ∂π := by
  apply ext_inner_left ℝ; intro f
  rw [ContinuousLinearMap.adjoint_inner_right, inner_inclusionOp_right,
    ← integral_inner (integrable_smul_featureMap hK g) f]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [inner_smul_right, inner_featureMap, mul_comm])

theorem integralOp_def (hK : KernelAssumption H π κ) :
    integralOp H π hK = inclusionOp H π hK ∘L (inclusionOp H π hK)† := by rfl

@[simp, grind =]
theorem integralOp_apply (hK : KernelAssumption H π κ) (g : Lp ℝ 2 π) :
    integralOp H π hK g = inclusionOp H π hK (((inclusionOp H π hK)†) g) := by rfl

/-- Pointwise `π`-a.e. integral kernel formula for `integralOp`. -/
theorem integralOp_ae_eq [SeparableSpace H] (hK : KernelAssumption H π κ) (g : Lp ℝ 2 π) :
    ∀ᵐ y ∂π, integralOp H π hK g y = ∫ x, RKHS.kernel H y x 1 * g x ∂π := by
  have hint := integrable_smul_featureMap hK g
  filter_upwards [inclusionOp_ae_eq hK (((inclusionOp H π hK)†) g)] with y hy
  rw [integralOp_apply, hy, inclusionOp_adjoint_apply hK g, ← RKHS.eval_apply (H := H) y,
    ← (RKHS.eval H y).integral_comp_comm hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp [RKHS.eval_apply, featureMap_apply, mul_comm])

theorem covOp_def (hK : KernelAssumption H π κ) :
    covOp H π hK = (inclusionOp H π hK)† ∘L inclusionOp H π hK := by rfl

theorem covOp_apply_eq_adjoint_inclusionOp (hK : KernelAssumption H π κ) (f : H) :
    covOp H π hK f = ((inclusionOp H π hK)†) (inclusionOp H π hK f) := by rfl

@[simp, grind =]
theorem covOp_apply [SeparableSpace H] (hK : KernelAssumption H π κ) (f : H) :
    covOp H π hK f = ∫ x, (f x) • featureMap H x ∂π := by
  rw [covOp_apply_eq_adjoint_inclusionOp, inclusionOp_adjoint_apply hK]
  refine integral_congr_ae ?_
  filter_upwards [inclusionOp_ae_eq hK f] with x hx; rw [hx]

theorem inner_covOp (hK : KernelAssumption H π κ) (f g : H) :
    ⟪covOp H π hK f, g⟫_ℝ = ∫ x, f x * g x ∂π := by
  rw [covOp_apply_eq_adjoint_inclusionOp, ContinuousLinearMap.adjoint_inner_left,
    inner_inclusionOp_right]
  refine integral_congr_ae ?_
  filter_upwards [inclusionOp_ae_eq hK g] with x hx; rw [hx]

theorem integrable_rankOne_featureMap [SeparableSpace H] (hK : KernelAssumption H π κ) :
    Integrable (fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H x) (featureMap H x)) π := by
  have hcont : Continuous fun u : H ↦ InnerProductSpace.rankOne ℝ u u :=
    Continuous.clm_apply (InnerProductSpace.rankOne ℝ).continuous continuous_id
  refine Integrable.of_bound (hcont.comp_aestronglyMeasurable hK.aestronglyMeasurable_featureMap)
    (κ ^ 2) ?_
  filter_upwards [hK.ae_norm_featureMap_le] with x hx
  refine (ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ ?_).trans
    (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  rw [InnerProductSpace.rankOne_apply, norm_smul, Real.norm_eq_abs]
  calc
    |⟪featureMap H x, v⟫_ℝ| * ‖featureMap H x‖ ≤
        (‖featureMap H x‖ * ‖v‖) * ‖featureMap H x‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖featureMap H x‖ ^ 2 * ‖v‖ := by ring

/-- Bochner rank-one integral representation of `covOp`. -/
theorem covOp_eq_integral_rankOne [SeparableSpace H] (hK : KernelAssumption H π κ) :
    covOp H π hK =
      ∫ x, InnerProductSpace.rankOne ℝ (featureMap H x) (featureMap H x) ∂π := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [covOp_apply hK f, ← ContinuousLinearMap.apply_apply f (∫ x, _ ∂π),
    ← (ContinuousLinearMap.apply ℝ H f).integral_comp_comm (integrable_rankOne_featureMap hK)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp [InnerProductSpace.rankOne_apply])

theorem covOp_nonneg (hK : KernelAssumption H π κ) : 0 ≤ covOp H π hK := by
  rw [covOp_def]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)

theorem isSelfAdjoint_covOp (hK : KernelAssumption H π κ) : IsSelfAdjoint (covOp H π hK) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (covOp_nonneg hK)).isSelfAdjoint

theorem integralOp_nonneg (hK : KernelAssumption H π κ) : 0 ≤ integralOp H π hK := by
  rw [integralOp_def]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_self_comp_adjoint _)

theorem isSelfAdjoint_integralOp (hK : KernelAssumption H π κ) :
    IsSelfAdjoint (integralOp H π hK) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (integralOp_nonneg hK)).isSelfAdjoint

private theorem finset_sum_integral {ι : Type*} (s : Finset ι) {g : ι → X → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) π) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) π ∧
      ∑ i ∈ s, ∫ x, g i x ∂π = ∫ x, (∑ i ∈ s, g i x) ∂π := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint_s, hsum_s⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have ha_int := hg a (Finset.mem_insert_self a s)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]; exact ha_int.add hint_s
    · simp_rw [Finset.sum_insert ha]; rw [hsum_s, ← integral_add ha_int hint_s]

private theorem sum_norm_inclusionOp_sq_le {ι : Type*} (hK : KernelAssumption H π κ)
    (b : HilbertBasis ι ℝ H) (s : Finset ι) :
    ∑ i ∈ s, ‖inclusionOp H π hK (b i)‖ ^ 2 ≤ κ ^ 2 * (π Set.univ).toReal := by
  obtain ⟨hint_s, hsum_s⟩ := finset_sum_integral (π := π) s
    (g := fun i x ↦ ((b i : H) x) ^ 2) fun i _ ↦ (hK.memLp_two (b i)).integrable_sq
  simp_rw [norm_inclusionOp_apply_sq hK]
  rw [hsum_s]
  refine (integral_mono_ae hint_s (integrable_const (κ ^ 2)) ?_).trans
    (by simp [Measure.real, mul_comm])
  filter_upwards [hK.ae_kernel_diag_le] with x hx
  calc
    ∑ i ∈ s, ((b i : H) x) ^ 2 = ∑ i ∈ s, ‖⟪b i, featureMap H x⟫_ℝ‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [inner_featureMap, Real.norm_eq_abs, sq_abs]
    _ ≤ ‖featureMap H x‖ ^ 2 := b.orthonormal.sum_inner_products_le (x := featureMap H x)
    _ = RKHS.kernel H x x 1 := norm_featureMap_sq x
    _ ≤ κ ^ 2 := hx

theorem isHilbertSchmidt_inclusionOp (hK : KernelAssumption H π κ) :
    (inclusionOp H π hK).IsHilbertSchmidt := by
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  exact summable_of_sum_le (fun _ ↦ sq_nonneg _) (sum_norm_inclusionOp_sq_le hK b)

theorem isHilbertSchmidt_inclusionOp_adjoint (hK : KernelAssumption H π κ) :
    ((inclusionOp H π hK)†).IsHilbertSchmidt :=
  (isHilbertSchmidt_inclusionOp hK).adjoint

private theorem operatorTrace_adjoint_comp_self {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {A : H →L[ℝ] F} (hA : A.IsHilbertSchmidt) :
    (A† ∘L A).operatorTrace = A.hilbertSchmidtNorm ^ 2 := by
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  rw [ContinuousLinearMap.operatorTrace_def, ← hA.tsum_norm_sq_apply b]
  refine tsum_congr fun i ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

private theorem hilbertSchmidtNorm_inclusionOp_comp_sq [SeparableSpace H]
    (hK : KernelAssumption H π κ) (T : H →L[ℝ] H) :
    (inclusionOp H π hK ∘L T).hilbertSchmidtNorm ^ 2 =
      ∫ x, ‖(T†) (featureMap H x)‖ ^ 2 ∂π := by
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  have : Countable (exists_hilbertBasis ℝ H).choose := countable_of_orthonormal b.orthonormal
  rw [← ((isHilbertSchmidt_inclusionOp hK).comp_right T).tsum_norm_sq_apply b]
  have hterm : ∀ i, ‖(inclusionOp H π hK ∘L T) (b i)‖ ^ 2 =
      (∫⁻ x, ENNReal.ofReal (((T (b i) : H) x) ^ 2) ∂π).toReal := fun i ↦ by
    rw [ContinuousLinearMap.comp_apply, norm_inclusionOp_apply_sq hK,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((hK.aestronglyMeasurable_apply (T (b i))).pow 2)]
  have hmeas : ∀ i, AEMeasurable (fun x ↦ ENNReal.ofReal (((T (b i) : H) x) ^ 2)) π :=
    fun i ↦ ((hK.aestronglyMeasurable_apply (T (b i))).pow 2).aemeasurable.ennreal_ofReal
  have hpoint : ∀ x, (∑' i, ENNReal.ofReal (((T (b i) : H) x) ^ 2)) =
      ENNReal.ofReal (‖(T†) (featureMap H x)‖ ^ 2) := fun x ↦ by
    have h1 : (fun i ↦ ((T (b i) : H) x) ^ 2) =
        fun i ↦ ⟪(T†) (featureMap H x), b i⟫_ℝ * ⟪b i, (T†) (featureMap H x)⟫_ℝ :=
      funext fun i ↦ by
        rw [← inner_featureMap (T (b i)) x, ← ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm ((T†) (featureMap H x)), sq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (h1 ▸ b.summable_inner_mul_inner _ _), h1, b.tsum_inner_mul_inner,
      real_inner_self_eq_norm_sq]
  have hne : ∀ i, ∫⁻ x, ENNReal.ofReal (((T (b i) : H) x) ^ 2) ∂π ≠ ∞ := fun i ↦
    ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mp
      ((hK.memLp_two (T (b i))).integrable_sq.hasFiniteIntegral)).ne
  simp_rw [hterm]
  rw [← ENNReal.tsum_toReal_eq hne, ← lintegral_tsum hmeas, lintegral_congr hpoint,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((T†).continuous.comp_aestronglyMeasurable hK.aestronglyMeasurable_featureMap).norm.pow 2)]

theorem hilbertSchmidtNorm_inclusionOp_sq_eq_integral [SeparableSpace H]
    (hK : KernelAssumption H π κ) :
    (inclusionOp H π hK).hilbertSchmidtNorm ^ 2 = ∫ x, ‖featureMap H x‖ ^ 2 ∂π := by
  simpa [ContinuousLinearMap.adjoint_id] using
    hilbertSchmidtNorm_inclusionOp_comp_sq hK (ContinuousLinearMap.id ℝ H)

theorem covOp_mem_traceClass (hK : KernelAssumption H π κ) :
    covOp H π hK ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  rw [covOp_def]
  exact (isHilbertSchmidt_inclusionOp_adjoint hK).comp_mem_traceClass
    (isHilbertSchmidt_inclusionOp hK)

theorem integralOp_mem_traceClass (hK : KernelAssumption H π κ) :
    integralOp H π hK ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge (Lp ℝ 2 π)
        (Lp ℝ 2 π)).finiteSubmodule := by
  rw [integralOp_def]
  exact (isHilbertSchmidt_inclusionOp hK).comp_mem_traceClass
    (isHilbertSchmidt_inclusionOp_adjoint hK)

theorem operatorTrace_covOp_eq_integral [SeparableSpace H] (hK : KernelAssumption H π κ) :
    (covOp H π hK).operatorTrace = ∫ x, ‖featureMap H x‖ ^ 2 ∂π := by
  rw [covOp_def, operatorTrace_adjoint_comp_self (isHilbertSchmidt_inclusionOp hK),
    hilbertSchmidtNorm_inclusionOp_sq_eq_integral hK]

theorem inclusionPolarU_def (hK : KernelAssumption H π κ) :
    inclusionPolarU H π hK =
      (inclusionOp H π hK).factorThru (inclusionOp H π hK).modulus := by rfl

theorem inclusionAdjointPolarU_def (hK : KernelAssumption H π κ) :
    inclusionAdjointPolarU H π hK =
      ((inclusionOp H π hK)†).factorThru ((inclusionOp H π hK)†).modulus := by rfl

theorem modulus_inclusionOp_eq_covOp_sqrt (hK : KernelAssumption H π κ) :
    (inclusionOp H π hK).modulus = covOp H π hK ^ (1 / 2 : ℝ) := by
  rw [ContinuousLinearMap.modulus_eq_sqrt, ← covOp_def, CFC.sqrt_eq_rpow]

theorem modulus_inclusionOp_adjoint_eq_integralOp_sqrt (hK : KernelAssumption H π κ) :
    ((inclusionOp H π hK)†).modulus = integralOp H π hK ^ (1 / 2 : ℝ) := by
  rw [ContinuousLinearMap.modulus_eq_sqrt, ContinuousLinearMap.adjoint_adjoint,
    ← integralOp_def, CFC.sqrt_eq_rpow]

theorem isPartialIsometry_inclusionPolarU (hK : KernelAssumption H π κ) :
    (inclusionPolarU H π hK).IsPartialIsometry := by
  rw [inclusionPolarU_def]
  exact ContinuousLinearMap.isPartialIsometry_factorThru fun x ↦
    ((inclusionOp H π hK).norm_modulus_apply x).symm

theorem norm_inclusionPolarU_le (hK : KernelAssumption H π κ) :
    ‖inclusionPolarU H π hK‖ ≤ 1 := by
  rw [inclusionPolarU_def]
  exact ContinuousLinearMap.norm_factorThru_le zero_le_one fun x ↦ by
    rw [(inclusionOp H π hK).norm_modulus_apply, one_mul]

theorem isPartialIsometry_inclusionAdjointPolarU (hK : KernelAssumption H π κ) :
    (inclusionAdjointPolarU H π hK).IsPartialIsometry := by
  rw [inclusionAdjointPolarU_def]
  exact ContinuousLinearMap.isPartialIsometry_factorThru fun x ↦
    (((inclusionOp H π hK)†).norm_modulus_apply x).symm

theorem norm_inclusionAdjointPolarU_le (hK : KernelAssumption H π κ) :
    ‖inclusionAdjointPolarU H π hK‖ ≤ 1 := by
  rw [inclusionAdjointPolarU_def]
  exact ContinuousLinearMap.norm_factorThru_le zero_le_one fun x ↦ by
    rw [((inclusionOp H π hK)†).norm_modulus_apply, one_mul]

theorem inclusionOp_eq_polar (hK : KernelAssumption H π κ) :
    inclusionOp H π hK = inclusionPolarU H π hK ∘L (covOp H π hK ^ (1 / 2 : ℝ)) := by
  rw [← modulus_inclusionOp_eq_covOp_sqrt, inclusionPolarU_def,
    ContinuousLinearMap.factorThru_comp ⟨1, fun x ↦ by
      rw [(inclusionOp H π hK).norm_modulus_apply, one_mul]⟩]

theorem inclusionOp_adjoint_eq_polar (hK : KernelAssumption H π κ) :
    (inclusionOp H π hK)† =
      inclusionAdjointPolarU H π hK ∘L (integralOp H π hK ^ (1 / 2 : ℝ)) := by
  rw [← modulus_inclusionOp_adjoint_eq_integralOp_sqrt, inclusionAdjointPolarU_def,
    ContinuousLinearMap.factorThru_comp ⟨1, fun x ↦ by
      rw [((inclusionOp H π hK)†).norm_modulus_apply, one_mul]⟩]

theorem inclusionOp_comp_inclusionAdjointPolarU (hK : KernelAssumption H π κ) :
    inclusionOp H π hK ∘L inclusionAdjointPolarU H π hK =
      integralOp H π hK ^ (1 / 2 : ℝ) := by
  have hadj : (inclusionAdjointPolarU H π hK)† ∘L (inclusionOp H π hK)† =
      ((inclusionOp H π hK)†).modulus := by
    rw [inclusionAdjointPolarU_def]
    exact ContinuousLinearMap.adjoint_factorThru_comp fun x ↦
      (((inclusionOp H π hK)†).norm_modulus_apply x).symm
  have hres := congr_arg ContinuousLinearMap.adjoint hadj
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_modulus,
    modulus_inclusionOp_adjoint_eq_integralOp_sqrt] at hres
  exact hres

theorem inclusionOp_inclusionAdjointPolarU_apply (hK : KernelAssumption H π κ) (w : Lp ℝ 2 π) :
    inclusionOp H π hK (inclusionAdjointPolarU H π hK w) =
      (integralOp H π hK ^ (1 / 2 : ℝ)) w :=
  congr_fun (congr_arg DFunLike.coe (inclusionOp_comp_inclusionAdjointPolarU hK)) w

theorem norm_inclusionOp_apply_eq_norm_covOp_sqrt (hK : KernelAssumption H π κ) (f : H) :
    ‖inclusionOp H π hK f‖ = ‖(covOp H π hK ^ (1 / 2 : ℝ)) f‖ := by
  rw [← modulus_inclusionOp_eq_covOp_sqrt, (inclusionOp H π hK).norm_modulus_apply]

end FiniteMeasureOperators

section ProbMeasureOperators

variable [IsProbabilityMeasure π]

theorem norm_inclusionOp_apply_le (hK : KernelAssumption H π κ) (f : H) :
    ‖inclusionOp H π hK f‖ ≤ κ * ‖f‖ := by
  rw [inclusionOp_apply, Lp.norm_toLp]
  have hle : eLpNorm (f : X → ℝ) 2 π ≤ ENNReal.ofReal (κ * ‖f‖) := by
    simpa [measure_univ] using eLpNorm_le_of_ae_bound (f := (f : X → ℝ)) (p := 2) (μ := π)
      (hK.aestronglyMeasurable_apply f)
      (by filter_upwards [hK.ae_abs_apply_le f] with x hx; simpa [Real.norm_eq_abs] using hx)
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK.kappa_nonneg (norm_nonneg f)) hle

theorem norm_inclusionOp_le (hK : KernelAssumption H π κ) : ‖inclusionOp H π hK‖ ≤ κ :=
  ContinuousLinearMap.opNorm_le_bound _ hK.kappa_nonneg (norm_inclusionOp_apply_le hK)

theorem norm_inclusionOp_adjoint_le (hK : KernelAssumption H π κ) :
    ‖(inclusionOp H π hK)†‖ ≤ κ := by
  rw [LinearIsometryEquiv.norm_map]; exact norm_inclusionOp_le hK

theorem norm_integralOp_le (hK : KernelAssumption H π κ) : ‖integralOp H π hK‖ ≤ κ ^ 2 := by
  rw [integralOp_def, sq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_inclusionOp_le hK)
    (norm_inclusionOp_adjoint_le hK) (norm_nonneg _) hK.kappa_nonneg)

theorem norm_covOp_le (hK : KernelAssumption H π κ) : ‖covOp H π hK‖ ≤ κ ^ 2 := by
  rw [covOp_def, sq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_inclusionOp_adjoint_le hK)
    (norm_inclusionOp_le hK) (norm_nonneg _) hK.kappa_nonneg)

theorem hilbertSchmidtNorm_inclusionOp_le (hK : KernelAssumption H π κ) :
    (inclusionOp H π hK).hilbertSchmidtNorm ≤ κ := by
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  have hHS := isHilbertSchmidt_inclusionOp hK
  refine le_of_sq_le_sq ?_ hK.kappa_nonneg
  rw [← hHS.tsum_norm_sq_apply b]
  exact (hHS.summable_norm_sq_apply b).tsum_le_of_sum_le fun s ↦ by
    simpa using sum_norm_inclusionOp_sq_le hK b s

theorem hilbertSchmidtNorm_inclusionOp_adjoint_le (hK : KernelAssumption H π κ) :
    ((inclusionOp H π hK)†).hilbertSchmidtNorm ≤ κ := by
  rw [ContinuousLinearMap.hilbertSchmidtNorm_adjoint]; exact hilbertSchmidtNorm_inclusionOp_le hK

theorem operatorTrace_covOp_le (hK : KernelAssumption H π κ) :
    (covOp H π hK).operatorTrace ≤ κ ^ 2 := by
  rw [covOp_def, operatorTrace_adjoint_comp_self (isHilbertSchmidt_inclusionOp hK)]
  exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (hilbertSchmidtNorm_inclusionOp_le hK) 2

end ProbMeasureOperators

end Operators

/-! ### 3. Regularized Population and Empirical Ridge Solutions -/

section RidgeRegression

/-- Adding `α • id` (`α > 0`) to a positive operator yields a strictly positive operator. -/
theorem isStrictlyPositive_add_smul_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : H →L[ℝ] H} (hC : 0 ≤ C) {α : ℝ}
    (hα : 0 < α) : IsStrictlyPositive (C + α • ContinuousLinearMap.id ℝ H) :=
  IsStrictlyPositive.nonneg_add_real hC (IsStrictlyPositive.smul hα isStrictlyPositive_one)

theorem isUnit_add_smul_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : H →L[ℝ] H} (hC : 0 ≤ C) {α : ℝ} (hα : 0 < α) :
    IsUnit (C + α • ContinuousLinearMap.id ℝ H) :=
  (isStrictlyPositive_add_smul_id hC hα).isUnit

theorem comp_rpow_neg_one_add_smul_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : H →L[ℝ] H} (hC : 0 ≤ C) {α : ℝ}
    (hα : 0 < α) :
    (C + α • ContinuousLinearMap.id ℝ H) ∘L
      ((C + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) = ContinuousLinearMap.id ℝ H := by
  have hsp := isStrictlyPositive_add_smul_id hC hα
  change (C + α • ContinuousLinearMap.id ℝ H) *
    ((C + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) = 1
  conv_lhs => lhs; rw [← CFC.rpow_one _ hsp.nonneg]
  exact CFC.rpow_mul_rpow_neg 1 hsp

theorem rpow_neg_one_comp_add_smul_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : H →L[ℝ] H} (hC : 0 ≤ C) {α : ℝ}
    (hα : 0 < α) :
    ((C + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
      (C + α • ContinuousLinearMap.id ℝ H) = ContinuousLinearMap.id ℝ H := by
  have hsp := isStrictlyPositive_add_smul_id hC hα
  change ((C + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) *
    (C + α • ContinuousLinearMap.id ℝ H) = 1
  conv_lhs => rhs; rw [← CFC.rpow_one _ hsp.nonneg]
  exact CFC.rpow_neg_mul_rpow 1 hsp

theorem norm_rpow_neg_add_smul_id_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : H →L[ℝ] H} (hC : 0 ≤ C) {α s : ℝ}
    (hα : 0 < α) (hs : 0 ≤ s) :
    ‖(C + α • ContinuousLinearMap.id ℝ H) ^ (-s)‖ ≤ α ^ (-s) := by
  let Q : H →L[ℝ] H := C + α • ContinuousLinearMap.id ℝ H
  have hsp : IsStrictlyPositive Q := isStrictlyPositive_add_smul_id hC hα
  have h1le : 1 ≤ α⁻¹ • Q := by
    have hle : α • (1 : H →L[ℝ] H) ≤ Q := le_add_of_nonneg_left hC
    have h2 := smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hα.le)
    rwa [smul_smul, inv_mul_cancel₀ hα.ne', one_smul] at h2
  have hsa_smul : IsSelfAdjoint (α⁻¹ • Q) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (zero_le_one.trans h1le)).isSelfAdjoint
  rw [CFC.rpow_eq_cfc_real hsp.nonneg]
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (-s)) (spectrum ℝ Q) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl (IsStrictlyPositive.spectrum_pos hsp hr).ne'
  refine norm_cfc_le (Real.rpow_nonneg hα.le (-s)) fun r hr ↦ ?_
  let u : ℝˣ := Units.mk0 α⁻¹ (inv_ne_zero hα.ne')
  have hr_smul : α⁻¹ * r ∈ spectrum ℝ (α⁻¹ • Q) :=
    spectrum.smul_mem_smul_iff (r := u).mpr hr
  have h1r : 1 ≤ α⁻¹ * r := (CFC.one_le_iff (R := ℝ) (α⁻¹ • Q) hsa_smul).mp h1le _ hr_smul
  have hαr : α ≤ r := by
    have := mul_le_mul_of_nonneg_left h1r hα.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hα.le.trans hαr) (-s))]
  exact Real.rpow_le_rpow_of_nonpos hα hαr (neg_nonpos.mpr hs)

/-- Orthogonal `L²(P)` decomposition of squared error risk under `E[ε | X] = 0`. -/
theorem risk_orthogonal_decomp {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsFiniteMeasure P] {covar : Ω → X} (hcovar : Measurable covar)
    {Y ε : Ω → ℝ} {fStar f : X → ℝ} (hY : ∀ᵐ ω ∂P, Y ω = fStar (covar ω) + ε ω)
    (hfStar : MemLp fStar 2 (P.map covar)) (hf : MemLp f 2 (P.map covar)) (hε : MemLp ε 2 P)
    (hcond : P[ε | MeasurableSpace.comap covar inferInstance] =ᵐ[P] 0) :
    ∫ ω, (Y ω - f (covar ω)) ^ 2 ∂P =
      ∫ x, (f x - fStar x) ^ 2 ∂(P.map covar) + ∫ ω, (ε ω) ^ 2 ∂P := by
  let g : X → ℝ := (hf.sub hfStar).aestronglyMeasurable.mk (f - fStar)
  have hg_meas : Measurable g := (hf.sub hfStar).aestronglyMeasurable.measurable_mk
  have hg_ae : (fun ω ↦ f (covar ω) - fStar (covar ω)) =ᵐ[P] (g ∘ covar) :=
    ae_eq_comp hcovar.aemeasurable (hf.sub hfStar).aestronglyMeasurable.ae_eq_mk
  have hdiff_lp : MemLp (fun ω ↦ f (covar ω) - fStar (covar ω)) 2 P :=
    (memLp_map_measure_iff (hf.sub hfStar).aestronglyMeasurable hcovar.aemeasurable).mp
      (hf.sub hfStar)
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap covar inferInstance] (g ∘ covar) :=
    (hg_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hcross : ∫ ω, (f (covar ω) - fStar (covar ω)) * ε ω ∂P = 0 := by
    have h1 : ∫ ω, (f (covar ω) - fStar (covar ω)) * ε ω ∂P = ∫ ω, ((g ∘ covar) * ε) ω ∂P :=
      integral_congr_ae (by filter_upwards [hg_ae] with ω hω; simp [hω])
    rw [h1, ← integral_condExp hcovar.comap_le (f := (g ∘ covar) * ε)]
    have hpull := condExp_mul_of_stronglyMeasurable_left hg_sm
      ((hdiff_lp.ae_eq hg_ae).integrable_mul hε) (hε.integrable one_le_two)
    have hzero : P[(g ∘ covar) * ε | MeasurableSpace.comap covar inferInstance] =ᵐ[P]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hpull, hcond] with ω hp0 hc0
      rw [hp0, Pi.mul_apply, hc0, Pi.zero_apply, mul_zero]
    exact (integral_congr_ae hzero).trans (integral_zero Ω ℝ)
  have hpoint : (fun ω ↦ (Y ω - f (covar ω)) ^ 2) =ᵐ[P]
      fun ω ↦ ((f (covar ω) - fStar (covar ω)) ^ 2 -
        2 * ((f (covar ω) - fStar (covar ω)) * ε ω)) + (ε ω) ^ 2 := by
    filter_upwards [hY] with ω hω; rw [hω]; ring
  have hint1 : Integrable (fun ω ↦ (f (covar ω) - fStar (covar ω)) ^ 2) P := hdiff_lp.integrable_sq
  have hint2 : Integrable (fun ω ↦ 2 * ((f (covar ω) - fStar (covar ω)) * ε ω)) P :=
    (hdiff_lp.integrable_mul hε).const_mul 2
  have hmap : ∫ ω, (f (covar ω) - fStar (covar ω)) ^ 2 ∂P =
      ∫ x, (f x - fStar x) ^ 2 ∂(P.map covar) := by
    have hsub : AEStronglyMeasurable (fun x ↦ (f x - fStar x) ^ 2) (P.map covar) :=
      (hf.sub hfStar).integrable_sq.aestronglyMeasurable
    exact (integral_map hcovar.aemeasurable hsub).symm
  rw [integral_congr_ae hpoint,
    integral_add (f := fun ω ↦ (f (covar ω) - fStar (covar ω)) ^ 2 -
      2 * ((f (covar ω) - fStar (covar ω)) * ε ω)) (hint1.sub hint2) hε.integrable_sq,
    integral_sub (f := fun ω ↦ (f (covar ω) - fStar (covar ω)) ^ 2) hint1 hint2,
    integral_const_mul, hcross, mul_zero, sub_zero, hmap]

/-- Excess squared-error risk equals the squared `L²(π)` distance to `fStar`. -/
theorem excess_risk_eq_l2_sq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsFiniteMeasure P] {covar : Ω → X} (hcovar : Measurable covar)
    {Y ε : Ω → ℝ} {fStar f : X → ℝ} (hY : ∀ᵐ ω ∂P, Y ω = fStar (covar ω) + ε ω)
    (hfStar : MemLp fStar 2 (P.map covar)) (hf : MemLp f 2 (P.map covar)) (hε : MemLp ε 2 P)
    (hcond : P[ε | MeasurableSpace.comap covar inferInstance] =ᵐ[P] 0) :
    (∫ ω, (Y ω - f (covar ω)) ^ 2 ∂P) - (∫ ω, (Y ω - fStar (covar ω)) ^ 2 ∂P) =
      ∫ x, (f x - fStar x) ^ 2 ∂(P.map covar) := by
  rw [risk_orthogonal_decomp hcovar hY hfStar hf hε hcond,
    risk_orthogonal_decomp hcovar hY hfStar hfStar hε hcond]
  simp

section PopAndEmpirical

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- The regularized population ridge solution `f_α = (C_π + α I)^{-1} I_π* f_*`. -/
noncomputable def popRidgeSol [MeasurableSpace X] (π : Measure X) [IsFiniteMeasure π] {κ : ℝ}
    (hK : KernelAssumption H π κ) (fStarLp : Lp ℝ 2 π) (α : ℝ) : H :=
  ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) (((inclusionOp H π hK)†) fStarLp)

/-- Empirical adjoint inclusion operator applied to a function on `X`. -/
noncomputable def empInclusionAdj {n : ℕ} (xs : Fin n → X) (g : X → ℝ) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, (g (xs i)) • featureMap H (xs i)

/-- Empirical covariance operator `Ĉ_π = n⁻¹ ∑_i φ(X_i) ⊗ φ(X_i)` on `H`. -/
noncomputable def empCovOp {n : ℕ} (xs : Fin n → X) : H →L[ℝ] H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    InnerProductSpace.rankOne ℝ (featureMap H (xs i)) (featureMap H (xs i))

/-- Empirical right-hand side vector `Υ̂ = n⁻¹ ∑_i Y_i φ(X_i)` in `H`. -/
noncomputable def empRhs {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, (ys i) • featureMap H (xs i)

/-- The empirical ridge regression estimator `f̂_α = (Ĉ_π + α I)^{-1} Υ̂`. -/
noncomputable def empRidgeSol {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ) (α : ℝ) : H :=
  ((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) (empRhs H xs ys)

variable {H}

theorem popRidgeSol_def [MeasurableSpace X] (π : Measure X) [IsFiniteMeasure π] {κ : ℝ}
    (hK : KernelAssumption H π κ) (fStarLp : Lp ℝ 2 π) (α : ℝ) :
    popRidgeSol H π hK fStarLp α =
      ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ))
        (((inclusionOp H π hK)†) fStarLp) := by rfl

theorem popRidgeSol_apply_eq [MeasurableSpace X] {π : Measure X} [IsFiniteMeasure π]
    {κ : ℝ} (hK : KernelAssumption H π κ) (fStarLp : Lp ℝ 2 π) {α : ℝ} (hα : 0 < α) :
    (covOp H π hK + α • ContinuousLinearMap.id ℝ H) (popRidgeSol H π hK fStarLp α) =
      ((inclusionOp H π hK)†) fStarLp := by
  simpa [popRidgeSol, ContinuousLinearMap.comp_apply] using
    congr_fun (congr_arg DFunLike.coe (comp_rpow_neg_one_add_smul_id (covOp_nonneg hK) hα))
      (((inclusionOp H π hK)†) fStarLp)

/-- Residual identity `α f_α = I_π* (f_* - I_π f_α)` for the population ridge solution. -/
theorem smul_popRidgeSol_eq [MeasurableSpace X] {π : Measure X} [IsFiniteMeasure π]
    {κ : ℝ} (hK : KernelAssumption H π κ) (fStarLp : Lp ℝ 2 π) {α : ℝ} (hα : 0 < α) :
    α • popRidgeSol H π hK fStarLp α =
      ((inclusionOp H π hK)†) (fStarLp - inclusionOp H π hK (popRidgeSol H π hK fStarLp α)) := by
  have h1 := popRidgeSol_apply_eq hK fStarLp hα
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    covOp_apply_eq_adjoint_inclusionOp] at h1
  rw [map_sub, eq_sub_iff_add_eq', h1]

/-- Exact quadratic variational identity for the population ridge objective. -/
theorem popRidgeSol_variational_eq [MeasurableSpace X] {π : Measure X} [IsFiniteMeasure π]
    {κ : ℝ} (hK : KernelAssumption H π κ) (fStarLp : Lp ℝ 2 π) {α : ℝ} (hα : 0 < α) (f : H) :
    (‖inclusionOp H π hK (popRidgeSol H π hK fStarLp α) - fStarLp‖ ^ 2 +
      α * ‖popRidgeSol H π hK fStarLp α‖ ^ 2) +
      (‖inclusionOp H π hK (f - popRidgeSol H π hK fStarLp α)‖ ^ 2 +
        α * ‖f - popRidgeSol H π hK fStarLp α‖ ^ 2) =
      ‖inclusionOp H π hK f - fStarLp‖ ^ 2 + α * ‖f‖ ^ 2 := by
  set fα := popRidgeSol H π hK fStarLp α
  set δ := f - fα
  have hf : f = fα + δ := (add_sub_cancel fα f).symm
  have hI : inclusionOp H π hK f - fStarLp =
      (inclusionOp H π hK fα - fStarLp) + inclusionOp H π hK δ := by
    rw [hf, map_add, sub_add_eq_add_sub]
  have horth : ⟪inclusionOp H π hK fα - fStarLp, inclusionOp H π hK δ⟫_ℝ + α * ⟪fα, δ⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← neg_sub fStarLp, map_neg,
      ← smul_popRidgeSol_eq hK fStarLp hα, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
    ring
  rw [hI, norm_add_sq_real, hf, norm_add_sq_real]
  linarith

theorem popRidgeSol_isMin [MeasurableSpace X] {π : Measure X} [IsFiniteMeasure π]
    {κ : ℝ} (hK : KernelAssumption H π κ) (fStarLp : Lp ℝ 2 π) {α : ℝ} (hα : 0 < α) (f : H) :
    ‖inclusionOp H π hK (popRidgeSol H π hK fStarLp α) - fStarLp‖ ^ 2 +
      α * ‖popRidgeSol H π hK fStarLp α‖ ^ 2 ≤
      ‖inclusionOp H π hK f - fStarLp‖ ^ 2 + α * ‖f‖ ^ 2 := by
  rw [← popRidgeSol_variational_eq hK fStarLp hα f]
  linarith [show 0 ≤ ‖inclusionOp H π hK (f - popRidgeSol H π hK fStarLp α)‖ ^ 2 +
    α * ‖f - popRidgeSol H π hK fStarLp α‖ ^ 2 by positivity]

theorem popRidgeSol_unique_min [MeasurableSpace X] {π : Measure X} [IsFiniteMeasure π]
    {κ : ℝ} (hK : KernelAssumption H π κ) (fStarLp : Lp ℝ 2 π) {α : ℝ} (hα : 0 < α) (f : H) :
    ‖inclusionOp H π hK f - fStarLp‖ ^ 2 + α * ‖f‖ ^ 2 ≤
      ‖inclusionOp H π hK (popRidgeSol H π hK fStarLp α) - fStarLp‖ ^ 2 +
        α * ‖popRidgeSol H π hK fStarLp α‖ ^ 2 ↔
      f = popRidgeSol H π hK fStarLp α := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have hvar := popRidgeSol_variational_eq hK fStarLp hα f
  have hle0 : α * ‖f - popRidgeSol H π hK fStarLp α‖ ^ 2 ≤ 0 := by
    linarith [sq_nonneg ‖inclusionOp H π hK (f - popRidgeSol H π hK fStarLp α)‖]
  have h0 : ‖f - popRidgeSol H π hK fStarLp α‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle0 hα) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

variable (H)

theorem empInclusionAdj_def {n : ℕ} :
    empInclusionAdj H (X := X) (n := n) =
      fun xs g ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (g (xs i)) • featureMap H (xs i) := by rfl

@[simp, grind =]
theorem empInclusionAdj_apply {n : ℕ} (xs : Fin n → X) (g : X → ℝ) :
    empInclusionAdj H xs g = (n : ℝ)⁻¹ • ∑ i : Fin n, (g (xs i)) • featureMap H (xs i) := by rfl

theorem empCovOp_def {n : ℕ} (xs : Fin n → X) :
    empCovOp H xs = (n : ℝ)⁻¹ • ∑ i : Fin n,
      InnerProductSpace.rankOne ℝ (featureMap H (xs i)) (featureMap H (xs i)) := by rfl

@[simp, grind =]
theorem empCovOp_apply {n : ℕ} (xs : Fin n → X) (f : H) :
    empCovOp H xs f = empInclusionAdj H xs f := by
  simp [empCovOp, empInclusionAdj, InnerProductSpace.rankOne_apply]

theorem inner_empCovOp {n : ℕ} (xs : Fin n → X) (f g : H) :
    ⟪empCovOp H xs f, g⟫_ℝ = (n : ℝ)⁻¹ * ∑ i : Fin n, f (xs i) * g (xs i) := by
  rw [empCovOp_apply, empInclusionAdj_apply, inner_smul_left, sum_inner]
  simp only [RCLike.conj_to_real, inner_smul_left, featureMap_inner]

theorem empCovOp_nonneg {n : ℕ} (xs : Fin n → X) : 0 ≤ empCovOp H xs := by
  rw [empCovOp_def]
  refine smul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', InnerProductSpace.adjoint_rankOne]
  · rw [InnerProductSpace.rankOne_apply, inner_smul_left, RCLike.conj_to_real]
    exact mul_self_nonneg _

theorem isSelfAdjoint_empCovOp {n : ℕ} (xs : Fin n → X) : IsSelfAdjoint (empCovOp H xs) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (empCovOp_nonneg H xs)).isSelfAdjoint

theorem empRhs_def {n : ℕ} :
    empRhs H (X := X) (n := n) =
      fun xs ys ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (ys i) • featureMap H (xs i) := by rfl

@[simp, grind =]
theorem empRhs_apply {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ) :
    empRhs H xs ys = (n : ℝ)⁻¹ • ∑ i : Fin n, (ys i) • featureMap H (xs i) := by rfl

/-- Decomposition of `empRhs` into signal and noise components when `Y_i = f_*(X_i) + ε_i`. -/
theorem empRhs_decomp {n : ℕ} (xs : Fin n → X) (ys εs : Fin n → ℝ) (fStar : X → ℝ)
    (hys : ∀ i, ys i = fStar (xs i) + εs i) :
    empRhs H xs ys =
      empInclusionAdj H xs fStar + (n : ℝ)⁻¹ • ∑ i : Fin n, (εs i) • featureMap H (xs i) := by
  simp_rw [empRhs_apply, empInclusionAdj_apply, hys, add_smul, Finset.sum_add_distrib, smul_add]

theorem empRidgeSol_def {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ) (α : ℝ) :
    empRidgeSol H xs ys α =
      ((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) (empRhs H xs ys) := by rfl

theorem empRidgeSol_apply_eq {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ) {α : ℝ} (hα : 0 < α) :
    (empCovOp H xs + α • ContinuousLinearMap.id ℝ H) (empRidgeSol H xs ys α) =
      empRhs H xs ys := by
  simpa [empRidgeSol, ContinuousLinearMap.comp_apply] using
    congr_fun (congr_arg DFunLike.coe (comp_rpow_neg_one_add_smul_id (empCovOp_nonneg H xs) hα))
      (empRhs H xs ys)

/-- Exact quadratic variational identity for the empirical regularized least-squares objective. -/
theorem empRidgeSol_variational_eq {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ) {α : ℝ}
    (hα : 0 < α) (f : H) :
    ((n : ℝ)⁻¹ * ∑ i : Fin n, (ys i - empRidgeSol H xs ys α (xs i)) ^ 2 +
      α * ‖empRidgeSol H xs ys α‖ ^ 2) +
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ((f - empRidgeSol H xs ys α) (xs i)) ^ 2 +
        α * ‖f - empRidgeSol H xs ys α‖ ^ 2) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (ys i - f (xs i)) ^ 2 + α * ‖f‖ ^ 2 := by
  set fhat := empRidgeSol H xs ys α
  set δ := f - fhat
  have hf : f = fhat + δ := (add_sub_cancel fhat f).symm
  have hopt : empCovOp H xs fhat + α • fhat = empRhs H xs ys := by
    simpa [add_apply] using empRidgeSol_apply_eq H xs ys hα
  have hcross : (n : ℝ)⁻¹ * ∑ i : Fin n, (ys i - fhat (xs i)) * δ (xs i) = α * ⟪fhat, δ⟫_ℝ := by
    have h1 : ⟪empRhs H xs ys - empCovOp H xs fhat, δ⟫_ℝ = α * ⟪fhat, δ⟫_ℝ := by
      rw [← hopt, add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real]
    rw [← h1, empRhs_apply, empCovOp_apply, empInclusionAdj_apply, ← smul_sub,
      ← Finset.sum_sub_distrib, inner_smul_left, RCLike.conj_to_real, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← sub_smul, inner_smul_left, RCLike.conj_to_real, featureMap_inner]
  have hsum : ∑ i : Fin n, (ys i - f (xs i)) ^ 2 =
      (∑ i : Fin n, (ys i - fhat (xs i)) ^ 2 -
        2 * ∑ i : Fin n, (ys i - fhat (xs i)) * δ (xs i)) +
        ∑ i : Fin n, (δ (xs i)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf, RKHS.coe_add, Pi.add_apply]; ring
  rw [hsum, mul_add, mul_sub, mul_left_comm _ 2, hcross, hf, norm_add_sq_real]
  ring

theorem empRidgeSol_isMin {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ) {α : ℝ} (hα : 0 < α)
    (f : H) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (ys i - empRidgeSol H xs ys α (xs i)) ^ 2 +
      α * ‖empRidgeSol H xs ys α‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (ys i - f (xs i)) ^ 2 + α * ‖f‖ ^ 2 := by
  rw [← empRidgeSol_variational_eq H xs ys hα f]
  have h1 : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ((f - empRidgeSol H xs ys α) (xs i)) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [show 0 ≤ α * ‖f - empRidgeSol H xs ys α‖ ^ 2 by positivity]

theorem empRidgeSol_unique_min {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ) {α : ℝ} (hα : 0 < α)
    (f : H) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (ys i - f (xs i)) ^ 2 + α * ‖f‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (ys i - empRidgeSol H xs ys α (xs i)) ^ 2 +
        α * ‖empRidgeSol H xs ys α‖ ^ 2 ↔
      f = empRidgeSol H xs ys α := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have hvar := empRidgeSol_variational_eq H xs ys hα f
  have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ((f - empRidgeSol H xs ys α) (xs i)) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h0 : ‖f - empRidgeSol H xs ys α‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hα) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

end PopAndEmpirical

/-- Canonical `n`-fold i.i.d. product sample measure `P^{⊗ n}` on `Fin n → Ω`. -/
noncomputable def sampleMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) :
    Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P

theorem sampleMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) :
    sampleMeasure P n = Measure.pi fun _ : Fin n ↦ P := by rfl

instance instIsProbabilityMeasureSampleMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (sampleMeasure P n) := by rw [sampleMeasure_def]; infer_instance

/-- Sample covariate tuple `i ↦ covar (ω i)` drawn from `Fin n → Ω`. -/
def sampleCovars {Ω X : Type*} (covar : Ω → X) {n : ℕ} (ω : Fin n → Ω) : Fin n → X :=
  fun i ↦ covar (ω i)

theorem sampleCovars_def {Ω X : Type*} (covar : Ω → X) {n : ℕ} :
    sampleCovars covar (n := n) = fun ω i ↦ covar (ω i) := by rfl

@[simp, grind =]
theorem sampleCovars_apply {Ω X : Type*} (covar : Ω → X) {n : ℕ} (ω : Fin n → Ω) (i : Fin n) :
    sampleCovars covar ω i = covar (ω i) := by rfl

/-- Sample response tuple `i ↦ fStar (covar (ω i)) + ε (ω i)` drawn from `Fin n → Ω`. -/
def sampleResponses {Ω X : Type*} (covar : Ω → X) (fStar : X → ℝ) (ε : Ω → ℝ) {n : ℕ}
    (ω : Fin n → Ω) : Fin n → ℝ := fun i ↦ fStar (covar (ω i)) + ε (ω i)

theorem sampleResponses_def {Ω X : Type*} (covar : Ω → X) (fStar : X → ℝ) (ε : Ω → ℝ) {n : ℕ} :
    sampleResponses covar fStar ε (n := n) = fun ω i ↦ fStar (covar (ω i)) + ε (ω i) := by rfl

@[simp, grind =]
theorem sampleResponses_apply {Ω X : Type*} (covar : Ω → X) (fStar : X → ℝ) (ε : Ω → ℝ) {n : ℕ}
    (ω : Fin n → Ω) (i : Fin n) :
    sampleResponses covar fStar ε ω i = fStar (covar (ω i)) + ε (ω i) := by rfl

end RidgeRegression

/-! ### 4. Distributional Assumptions, Source Condition, and Effective Dimension -/

/-- Heavy-tailed conditional moment condition on the regression noise `ε` given `covar`. -/
def MomentCondition {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω)
    (covar : Ω → X) (ε : Ω → ℝ) (σ Q : ℝ) (q : ℕ) : Prop :=
  0 < σ ∧ 0 < Q ∧ 3 ≤ q ∧ Measurable covar ∧ MemLp ε q P ∧
    (P[ε | MeasurableSpace.comap covar inferInstance] =ᵐ[P] 0) ∧
    (∀ᵐ ω ∂P, P[fun ω' ↦ (ε ω') ^ 2 | MeasurableSpace.comap covar inferInstance] ω < σ ^ 2) ∧
    (∀ᵐ ω ∂P, P[fun ω' ↦ |ε ω'| ^ q | MeasurableSpace.comap covar inferInstance] ω < Q)

theorem momentCondition_def {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (covar : Ω → X) (ε : Ω → ℝ) (σ Q : ℝ) (q : ℕ) :
    MomentCondition P covar ε σ Q q =
      (0 < σ ∧ 0 < Q ∧ 3 ≤ q ∧ Measurable covar ∧ MemLp ε q P ∧
        (P[ε | MeasurableSpace.comap covar inferInstance] =ᵐ[P] 0) ∧
        (∀ᵐ ω ∂P,
          P[fun ω' ↦ (ε ω') ^ 2 | MeasurableSpace.comap covar inferInstance] ω < σ ^ 2) ∧
        (∀ᵐ ω ∂P,
          P[fun ω' ↦ |ε ω'| ^ q | MeasurableSpace.comap covar inferInstance] ω < Q)) := by rfl

@[simp, grind =]
theorem momentCondition_iff {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (covar : Ω → X) (ε : Ω → ℝ) (σ Q : ℝ) (q : ℕ) :
    MomentCondition P covar ε σ Q q ↔
      0 < σ ∧ 0 < Q ∧ 3 ≤ q ∧ Measurable covar ∧ MemLp ε q P ∧
        (P[ε | MeasurableSpace.comap covar inferInstance] =ᵐ[P] 0) ∧
        (∀ᵐ ω ∂P,
          P[fun ω' ↦ (ε ω') ^ 2 | MeasurableSpace.comap covar inferInstance] ω < σ ^ 2) ∧
        (∀ᵐ ω ∂P,
          P[fun ω' ↦ |ε ω'| ^ q | MeasurableSpace.comap covar inferInstance] ω < Q) := by rfl

namespace MomentCondition

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {covar : Ω → X} {ε : Ω → ℝ} {σ Q : ℝ} {q : ℕ}

theorem sigma_pos (h : MomentCondition P covar ε σ Q q) : 0 < σ := h.1
theorem Q_pos (h : MomentCondition P covar ε σ Q q) : 0 < Q := h.2.1
theorem three_le_q (h : MomentCondition P covar ε σ Q q) : 3 ≤ q := h.2.2.1
theorem measurable_covar (h : MomentCondition P covar ε σ Q q) : Measurable covar := h.2.2.2.1
theorem memLp (h : MomentCondition P covar ε σ Q q) : MemLp ε q P := h.2.2.2.2.1
theorem condExp_eq_zero (h : MomentCondition P covar ε σ Q q) :
    P[ε | MeasurableSpace.comap covar inferInstance] =ᵐ[P] 0 := h.2.2.2.2.2.1
theorem condExp_sq_lt (h : MomentCondition P covar ε σ Q q) :
    ∀ᵐ ω ∂P, P[fun ω' ↦ (ε ω') ^ 2 | MeasurableSpace.comap covar inferInstance] ω < σ ^ 2 :=
  h.2.2.2.2.2.2.1
theorem condExp_abs_pow_lt (h : MomentCondition P covar ε σ Q q) :
    ∀ᵐ ω ∂P, P[fun ω' ↦ |ε ω'| ^ q | MeasurableSpace.comap covar inferInstance] ω < Q :=
  h.2.2.2.2.2.2.2

theorem memLp_two [IsFiniteMeasure P] (h : MomentCondition P covar ε σ Q q) : MemLp ε 2 P :=
  h.memLp.mono_exponent (by norm_cast; exact le_trans (by decide) h.three_le_q)

theorem integrable [IsFiniteMeasure P] (h : MomentCondition P covar ε σ Q q) : Integrable ε P :=
  h.memLp.integrable (by norm_cast; exact le_trans (by decide) h.three_le_q)

theorem integrable_sq [IsFiniteMeasure P] (h : MomentCondition P covar ε σ Q q) :
    Integrable (fun ω ↦ (ε ω) ^ 2) P := h.memLp_two.integrable_sq

theorem integrable_abs_pow (h : MomentCondition P covar ε σ Q q) :
    Integrable (fun ω ↦ |ε ω| ^ q) P := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := mod_cast Nat.ne_of_gt (lt_of_lt_of_le (by decide) h.three_le_q)
  simpa [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast] using
    h.memLp.integrable_norm_rpow hq0 (ENNReal.natCast_ne_top q)

end MomentCondition

/-- Classical subexponential conditional Bernstein moment condition on the noise `ε`. -/
def BernsteinCondition {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω)
    (covar : Ω → X) (ε : Ω → ℝ) (σ B : ℝ) : Prop :=
  0 < σ ∧ 0 < B ∧ Measurable covar ∧ (∀ k : ℕ, 2 ≤ k → MemLp ε k P) ∧
    (P[ε | MeasurableSpace.comap covar inferInstance] =ᵐ[P] 0) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ᵐ ω ∂P,
      P[fun ω' ↦ |ε ω'| ^ k | MeasurableSpace.comap covar inferInstance] ω ≤
        (1 / 2 : ℝ) * (k.factorial : ℝ) * σ ^ 2 * B ^ (k - 2))

theorem bernsteinCondition_def {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (covar : Ω → X) (ε : Ω → ℝ) (σ B : ℝ) :
    BernsteinCondition P covar ε σ B =
      (0 < σ ∧ 0 < B ∧ Measurable covar ∧ (∀ k : ℕ, 2 ≤ k → MemLp ε k P) ∧
        (P[ε | MeasurableSpace.comap covar inferInstance] =ᵐ[P] 0) ∧
        (∀ k : ℕ, 2 ≤ k → ∀ᵐ ω ∂P,
          P[fun ω' ↦ |ε ω'| ^ k | MeasurableSpace.comap covar inferInstance] ω ≤
            (1 / 2 : ℝ) * (k.factorial : ℝ) * σ ^ 2 * B ^ (k - 2))) := by rfl

@[simp, grind =]
theorem bernsteinCondition_iff {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (covar : Ω → X) (ε : Ω → ℝ) (σ B : ℝ) :
    BernsteinCondition P covar ε σ B ↔
      0 < σ ∧ 0 < B ∧ Measurable covar ∧ (∀ k : ℕ, 2 ≤ k → MemLp ε k P) ∧
        (P[ε | MeasurableSpace.comap covar inferInstance] =ᵐ[P] 0) ∧
        (∀ k : ℕ, 2 ≤ k → ∀ᵐ ω ∂P,
          P[fun ω' ↦ |ε ω'| ^ k | MeasurableSpace.comap covar inferInstance] ω ≤
            (1 / 2 : ℝ) * (k.factorial : ℝ) * σ ^ 2 * B ^ (k - 2)) := by rfl

/-- Every noise variable satisfying `BernsteinCondition` satisfies `MomentCondition` for every
`q ≥ 3`. -/
theorem BernsteinCondition.momentCondition {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {covar : Ω → X} {ε : Ω → ℝ} {σ B : ℝ}
    (hB : BernsteinCondition P covar ε σ B) {q : ℕ} (hq : 3 ≤ q) :
    MomentCondition P covar ε (√2 * σ) ((q.factorial : ℝ) * σ ^ 2 * B ^ (q - 2)) q := by
  rcases hB with ⟨hσ, hBpos, hcov, hmem, h0, hmom⟩
  have hQpos : 0 < (q.factorial : ℝ) * σ ^ 2 * B ^ (q - 2) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr q.factorial_pos) (sq_pos_of_pos hσ)) (pow_pos hBpos _)
  refine ⟨mul_pos (Real.sqrt_pos.mpr two_pos) hσ, hQpos, hq, hcov, hmem q (by omega), h0, ?_, ?_⟩
  · filter_upwards [hmom 2 le_rfl] with ω hω
    have hsq : (fun ω' ↦ |ε ω'| ^ 2) = fun ω' ↦ (ε ω') ^ 2 := funext fun _ ↦ sq_abs _
    rw [hsq] at hω
    have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    refine lt_of_le_of_lt hω ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, h2f, Nat.sub_self, pow_zero]
    nlinarith [sq_pos_of_pos hσ]
  · filter_upwards [hmom q (by omega)] with ω hω; linarith

section SourceAndCapacityDefs

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X] (π : Measure X) [IsFiniteMeasure π]
  {κ : ℝ}

/-- Hölder source set `Ω(ν, R) = {T_π^ν f | ‖f‖_{L²(π)} ≤ R}` in `L²(π)`. -/
def sourceSet (hK : KernelAssumption H π κ) (ν R : ℝ) : Set (Lp ℝ 2 π) :=
  {g | ∃ f : Lp ℝ 2 π, ‖f‖ ≤ R ∧ g = (integralOp H π hK ^ ν) f}

/-- Well-specified Hölder source condition `f_* ∈ Ω(ν, R)` with `ν ≥ 1/2` and `R > 0`. -/
def SourceCondition (hK : KernelAssumption H π κ) (fStar : X → ℝ) (ν R : ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ ν ∧ 0 < R ∧ ∃ hf : MemLp fStar 2 π, hf.toLp fStar ∈ sourceSet H π hK ν R

/-- Effective dimension `N(α) = tr(C_π (C_π + α I)^{-1})`. -/
noncomputable def effectiveDim (hK : KernelAssumption H π κ) (α : ℝ) : ℝ :=
  (covOp H π hK ∘L ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ))).operatorTrace

/-- Polynomial singular-value decay `μ_{i+1} ≤ D (i + 1)^{-1/p}` (`D > 0`, `p ∈ (0, 1)`). -/
def EigenvalueDecay (hK : KernelAssumption H π κ) (D p : ℝ) : Prop :=
  0 < D ∧ p ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ i : ℕ, ((integralOp H π hK).singularValue i : ℝ) ≤ D * ((i + 1 : ℝ) ^ (-(1 / p)))

end SourceAndCapacityDefs

section SourceAndCapacity

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X] {π : Measure X} {κ : ℝ}

theorem sourceSet_def [IsFiniteMeasure π] (hK : KernelAssumption H π κ) (ν R : ℝ) :
    sourceSet H π hK ν R =
      {g | ∃ f : Lp ℝ 2 π, ‖f‖ ≤ R ∧ g = (integralOp H π hK ^ ν) f} := by rfl

@[simp, grind =]
theorem mem_sourceSet_iff [IsFiniteMeasure π] (hK : KernelAssumption H π κ) {ν R : ℝ}
    {g : Lp ℝ 2 π} :
    g ∈ sourceSet H π hK ν R ↔ ∃ f : Lp ℝ 2 π, ‖f‖ ≤ R ∧ g = (integralOp H π hK ^ ν) f := by rfl

theorem sourceCondition_def [IsFiniteMeasure π] (hK : KernelAssumption H π κ) (fStar : X → ℝ)
    (ν R : ℝ) :
    SourceCondition H π hK fStar ν R =
      ((1 / 2 : ℝ) ≤ ν ∧ 0 < R ∧
        ∃ hf : MemLp fStar 2 π, hf.toLp fStar ∈ sourceSet H π hK ν R) := by rfl

@[simp, grind =]
theorem sourceCondition_iff [IsFiniteMeasure π] (hK : KernelAssumption H π κ) (fStar : X → ℝ)
    (ν R : ℝ) :
    SourceCondition H π hK fStar ν R ↔
      (1 / 2 : ℝ) ≤ ν ∧ 0 < R ∧
        ∃ hf : MemLp fStar 2 π, hf.toLp fStar ∈ sourceSet H π hK ν R := by rfl

private theorem cfc_rpow_add_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : 0 ≤ T) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    T ^ (x + y) = (T ^ x) ∘L (T ^ y) := by
  change T ^ (x + y) = (T ^ x) * (T ^ y)
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [zero_add, CFC.rpow_zero T hT, one_mul]
  · rcases hy.eq_or_lt with rfl | hy_pos
    · rw [add_zero, CFC.rpow_zero T hT, mul_one]
    · lift x to ℝ≥0 using hx_pos.le
      lift y to ℝ≥0 using hy_pos.le
      have hx' : 0 < x := mod_cast hx_pos
      have hy' : 0 < y := mod_cast hy_pos
      rw [← NNReal.coe_add, ← CFC.nnrpow_eq_rpow (add_pos hx' hy'),
        ← CFC.nnrpow_eq_rpow hx', ← CFC.nnrpow_eq_rpow hy']
      exact CFC.nnrpow_add hx' hy'

/-- Quantitative well-specified lift: for `ν ≥ 1/2`, every `g ∈ Ω(ν, R)` lies in `I_π(H)` with
RKHS norm at most `κ^{2ν - 1} R`. -/
theorem exists_inclusionOp_eq_of_mem_sourceSet [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) {ν R : ℝ} (hν : (1 / 2 : ℝ) ≤ ν) {g : Lp ℝ 2 π}
    (hg : g ∈ sourceSet H π hK ν R) :
    ∃ h : H, inclusionOp H π hK h = g ∧ ‖h‖ ≤ κ ^ (2 * ν - 1) * R := by
  rcases hg with ⟨f, hf_norm, rfl⟩
  let s : ℝ := ν - 1 / 2
  have hs : 0 ≤ s := sub_nonneg.mpr hν
  let h : H := inclusionAdjointPolarU H π hK ((integralOp H π hK ^ s) f)
  refine ⟨h, ?_, ?_⟩
  · have hsplit : ν = (1 / 2 : ℝ) + s := by simp [s]
    rw [hsplit, cfc_rpow_add_nonneg (integralOp_nonneg hK) (by positivity) hs,
      ContinuousLinearMap.comp_apply, ← inclusionOp_inclusionAdjointPolarU_apply hK]
  · have hnorm_polar : ‖h‖ ≤ ‖(integralOp H π hK ^ s) f‖ := by
      simpa only [one_mul] using (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_inclusionAdjointPolarU_le hK) (norm_nonneg _))
    rcases hs.eq_or_lt with hs0 | hs_pos
    · have hs_eq : ν - 1 / 2 = 0 := hs0.symm
      have h2ν : 2 * ν - 1 = 0 := by linarith
      rw [← hs0, CFC.rpow_zero _ (integralOp_nonneg hK), one_apply_eq_self] at hnorm_polar
      rw [h2ν, Real.rpow_zero, one_mul]
      exact hnorm_polar.trans hf_norm
    · have hop : ‖integralOp H π hK ^ s‖ ≤ κ ^ (2 * ν - 1) := by
        rw [CFC.norm_rpow _ hs_pos (integralOp_nonneg hK)]
        calc
          ‖integralOp H π hK‖ ^ s ≤ (κ ^ 2) ^ s :=
            Real.rpow_le_rpow (norm_nonneg _) (norm_integralOp_le hK) hs_pos.le
          _ = κ ^ (2 * s) := by
            rw [← Real.rpow_natCast κ 2, ← Real.rpow_mul hK.kappa_nonneg]; norm_num
          _ = κ ^ (2 * ν - 1) := by congr 1; simp [s]; ring
      exact hnorm_polar.trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hop hf_norm (norm_nonneg _) (Real.rpow_nonneg hK.kappa_nonneg _)))

/-- Well-specified inclusion `Ω(ν, R) ⊆ range(I_π)` whenever `ν ≥ 1/2`. -/
theorem sourceSet_subset_range_inclusionOp [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) {ν R : ℝ} (hν : (1 / 2 : ℝ) ≤ ν) :
    sourceSet H π hK ν R ⊆ Set.range (inclusionOp H π hK) :=
  fun _ hg ↦ let ⟨h, hh, _⟩ := exists_inclusionOp_eq_of_mem_sourceSet hK hν hg; ⟨h, hh⟩

end SourceAndCapacity

namespace SourceCondition

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X] {π : Measure X} {κ : ℝ}

theorem nu_ge_half [IsFiniteMeasure π] {hK : KernelAssumption H π κ} {fStar : X → ℝ}
    {ν R : ℝ} (hS : SourceCondition H π hK fStar ν R) : (1 / 2 : ℝ) ≤ ν := hS.1
theorem R_pos [IsFiniteMeasure π] {hK : KernelAssumption H π κ} {fStar : X → ℝ}
    {ν R : ℝ} (hS : SourceCondition H π hK fStar ν R) : 0 < R := hS.2.1
theorem memLp_two [IsFiniteMeasure π] {hK : KernelAssumption H π κ} {fStar : X → ℝ}
    {ν R : ℝ} (hS : SourceCondition H π hK fStar ν R) : MemLp fStar 2 π := hS.2.2.choose

theorem eLpNorm_top_le [IsProbabilityMeasure π] {hK : KernelAssumption H π κ} {fStar : X → ℝ}
    {ν R : ℝ} (hS : SourceCondition H π hK fStar ν R) :
    eLpNorm fStar ⊤ π ≤ ENNReal.ofReal (κ ^ (2 * ν) * R) := by
  obtain ⟨hf2, hf_src⟩ := hS.2.2
  obtain ⟨h, hh_eq, hh_norm⟩ := exists_inclusionOp_eq_of_mem_sourceSet hK hS.nu_ge_half hf_src
  rw [eLpNorm_congr_ae (hf2.coeFn_toLp.symm.trans (hh_eq ▸ inclusionOp_ae_eq hK h))]
  refine (hK.eLpNorm_top_le h).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    κ * ‖h‖ ≤ κ * (κ ^ (2 * ν - 1) * R) := mul_le_mul_of_nonneg_left hh_norm hK.kappa_nonneg
    _ = (κ ^ (1 : ℝ) * κ ^ (2 * ν - 1)) * R := by rw [Real.rpow_one, mul_assoc]
    _ = κ ^ (2 * ν) * R := by
      rcases hK.kappa_nonneg.eq_or_lt with rfl | hκ_pos
      · simp [Real.zero_rpow (by linarith [hS.nu_ge_half] : 2 * ν ≠ 0)]
      · rw [← Real.rpow_add hκ_pos]; ring_nf

theorem memLp_top [IsProbabilityMeasure π] {hK : KernelAssumption H π κ} {fStar : X → ℝ}
    {ν R : ℝ} (hS : SourceCondition H π hK fStar ν R) : MemLp fStar ⊤ π :=
  hS.eLpNorm_top_le.trans_lt ENNReal.ofReal_lt_top

theorem toReal_eLpNorm_top_le [IsProbabilityMeasure π] {hK : KernelAssumption H π κ}
    {fStar : X → ℝ} {ν R : ℝ} (hS : SourceCondition H π hK fStar ν R) :
    (eLpNorm fStar ⊤ π).toReal ≤ κ ^ (2 * ν) * R :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.rpow_nonneg hK.kappa_nonneg _) hS.R_pos.le)
    hS.eLpNorm_top_le

end SourceCondition

section EffectiveDimAndDecay

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X] {π : Measure X} {κ : ℝ}

section FiniteMeasureEffDim

variable [IsFiniteMeasure π]

theorem effectiveDim_def (hK : KernelAssumption H π κ) (α : ℝ) :
    effectiveDim H π hK α =
      (covOp H π hK ∘L
        ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ))).operatorTrace := by rfl

theorem covOp_comp_regInv_mem_traceClass (hK : KernelAssumption H π κ) (α : ℝ) :
    covOp H π hK ∘L ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  rw [covOp_def]
  exact ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
    ((isHilbertSchmidt_inclusionOp hK).nuclearENorm_adjoint_comp_lt_top
      (isHilbertSchmidt_inclusionOp hK)) _

private theorem effectiveDim_eq_hilbertSchmidtNorm_sq (hK : KernelAssumption H π κ) {α : ℝ}
    (hα : 0 < α) :
    effectiveDim H π hK α =
      (inclusionOp H π hK ∘L
        ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ)))).hilbertSchmidtNorm ^
        2 := by
  let C := covOp H π hK
  let S := (C + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ))
  have hS_adj : S† = S := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg).isSelfAdjoint
  have hSS : (C + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ) = S ∘L S := by
    have hneg : (-1 : ℝ) = -(1 / 2 : ℝ) + -(1 / 2 : ℝ) := by norm_num
    rw [hneg]; exact CFC.rpow_add (isUnit_add_smul_id (covOp_nonneg hK) hα)
  have hCS_tc : C ∘L S ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
    rw [show C = covOp H π hK from rfl, covOp_def]
    exact ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
      ((isHilbertSchmidt_inclusionOp hK).nuclearENorm_adjoint_comp_lt_top
        (isHilbertSchmidt_inclusionOp hK)) S
  have hA : S ∘L (C ∘L S) = (inclusionOp H π hK ∘L S)† ∘L (inclusionOp H π hK ∘L S) := by
    simp [C, covOp_def, ContinuousLinearMap.adjoint_comp, hS_adj, ContinuousLinearMap.comp_assoc]
  rw [effectiveDim_def, hSS, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hCS_tc S, hA,
    operatorTrace_adjoint_comp_self ((isHilbertSchmidt_inclusionOp hK).comp_right S)]

/-- Expectation identity `N(α) = ∫ ‖(C_π + α I)^{-1/2} φ(x)‖² dπ(x)` for `α > 0`. -/
theorem effectiveDim_eq_integral [SeparableSpace H] (hK : KernelAssumption H π κ) {α : ℝ}
    (hα : 0 < α) :
    effectiveDim H π hK α =
      ∫ x, ‖((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ)))
        (featureMap H x)‖ ^ 2 ∂π := by
  let S := (covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ))
  have hS_adj : S† = S := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg).isSelfAdjoint
  rw [effectiveDim_eq_hilbertSchmidtNorm_sq hK hα, hilbertSchmidtNorm_inclusionOp_comp_sq hK S]
  simp_rw [hS_adj]
  rfl

theorem effectiveDim_nonneg (hK : KernelAssumption H π κ) {α : ℝ} (hα : 0 < α) :
    0 ≤ effectiveDim H π hK α := by
  rw [effectiveDim_eq_hilbertSchmidtNorm_sq hK hα]; positivity

theorem effectiveDim_le_operatorTrace_div (hK : KernelAssumption H π κ) {α : ℝ} (hα : 0 < α) :
    effectiveDim H π hK α ≤ (covOp H π hK).operatorTrace / α := by
  let S := (covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ))
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  have hHS := isHilbertSchmidt_inclusionOp hK
  have hle_hs : (inclusionOp H π hK ∘L S).hilbertSchmidtNorm ≤
      (inclusionOp H π hK).hilbertSchmidtNorm * ‖S‖ := by
    have h1 := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le
      (ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) (inclusionOp H π hK) S b
      (hHS.hilbertSchmidtEnergy_ne_top b)
    rw [ContinuousLinearMap.id_comp] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg S))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
  have hS_sq : ‖S‖ ^ 2 ≤ α⁻¹ := by
    calc
      ‖S‖ ^ 2 ≤ (α ^ (-(1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_rpow_neg_add_smul_id_le (covOp_nonneg hK) hα (by positivity)) 2
      _ = α ^ (-1 : ℝ) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hα.le]; norm_num
      _ = α⁻¹ := Real.rpow_neg_one α
  rw [effectiveDim_eq_hilbertSchmidtNorm_sq hK hα, covOp_def,
    operatorTrace_adjoint_comp_self hHS, div_eq_mul_inv]
  exact (pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hle_hs 2).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hS_sq (sq_nonneg _))

theorem eigenvalueDecay_def (hK : KernelAssumption H π κ) (D p : ℝ) :
    EigenvalueDecay H π hK D p =
      (0 < D ∧ p ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ i : ℕ, ((integralOp H π hK).singularValue i : ℝ) ≤
          D * ((i + 1 : ℝ) ^ (-(1 / p)))) := by rfl

@[simp, grind =]
theorem eigenvalueDecay_iff (hK : KernelAssumption H π κ) (D p : ℝ) :
    EigenvalueDecay H π hK D p ↔
      0 < D ∧ p ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ i : ℕ, ((integralOp H π hK).singularValue i : ℝ) ≤
          D * ((i + 1 : ℝ) ^ (-(1 / p))) := by rfl

end FiniteMeasureEffDim

theorem effectiveDim_le_div [IsProbabilityMeasure π] (hK : KernelAssumption H π κ) {α : ℝ}
    (hα : 0 < α) : effectiveDim H π hK α ≤ κ ^ 2 / α :=
  (effectiveDim_le_operatorTrace_div hK hα).trans
    (div_le_div_of_nonneg_right (operatorTrace_covOp_le hK) hα.le)

end EffectiveDimAndDecay

namespace EigenvalueDecay

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X] {π : Measure X} [IsFiniteMeasure π] {κ : ℝ}
  {hK : KernelAssumption H π κ} {D p : ℝ}

theorem D_pos (h : EigenvalueDecay H π hK D p) : 0 < D := h.1
theorem p_mem_Ioo (h : EigenvalueDecay H π hK D p) : p ∈ Set.Ioo (0 : ℝ) 1 := h.2.1
theorem p_pos (h : EigenvalueDecay H π hK D p) : 0 < p := h.p_mem_Ioo.1
theorem p_lt_one (h : EigenvalueDecay H π hK D p) : p < 1 := h.p_mem_Ioo.2
theorem singularValue_le (h : EigenvalueDecay H π hK D p) (i : ℕ) :
    ((integralOp H π hK).singularValue i : ℝ) ≤ D * ((i + 1 : ℝ) ^ (-(1 / p))) := h.2.2 i

end EigenvalueDecay

end Papers.arxiv_2505_14214
end
