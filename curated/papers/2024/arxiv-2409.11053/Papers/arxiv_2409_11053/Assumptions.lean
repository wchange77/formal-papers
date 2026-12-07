module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Peng, Xiaohui Liu, Heng Lian,
   "Functional Adaptive Huber Linear Regression", arXiv:2409.11053,
   https://arxiv.org/abs/2409.11053, DOI: https://doi.org/10.1137/24m171125x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11053.Defs
public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Gaussian.MixedMoments

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import PaperLib.Probability.Concentration.HansonWright.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Functional Adaptive Huber Linear Regression: Population Covariance, Sample, and Assumptions

Formalizes the population covariance bridges, kernel identifiability decomposition, i.i.d.
regression sample predicate `IsFLRSample`, Assumptions (A)–(E)
(`IsFLRAssumpA`–`IsFLRAssumpE`), spectral and trace-class characterizations,
Gaussian verification of (A) and (E), and saturation transfer for Assumption (D)
(`arXiv:2409.11053`, Section 2).

## Main declarations

* `Papers.arxiv_2409_11053.inner_centeredCovarianceOperator_map_eq_integral`,
  `Papers.arxiv_2409_11053.integral_inner_sq_eq_norm_sq_cfcSqrt`,
  `Papers.arxiv_2409_11053.operatorTrace_centeredCovarianceOperator_map_eq_integral`,
  `Papers.arxiv_2409_11053.operatorTrace_centeredCovarianceOperator_map_eq_tsum`,
  `Papers.arxiv_2409_11053.rmk_pd_ker_decompose`: population covariance bridges and kernel
  identifiability decomposition.
* `Papers.arxiv_2409_11053.IsFLRSample`,
  `Papers.arxiv_2409_11053.IsFLRAssumpA`,
  `Papers.arxiv_2409_11053.IsFLRAssumpB`,
  `Papers.arxiv_2409_11053.IsFLRAssumpC`,
  `Papers.arxiv_2409_11053.IsFLRAssumpD`,
  `Papers.arxiv_2409_11053.IsFLRAssumpE`: regression sample predicate and Assumptions (A)–(E)
  (with Assumption (E) stated via uniform coordinate sub-Gaussianity `HasSubgaussianMGF`).
* `Papers.arxiv_2409_11053.isFLRAssumpB_iff_tsum_div_rpow`,
  `Papers.arxiv_2409_11053.isFLRAssumpC_one`,
  `Papers.arxiv_2409_11053.IsFLRAssumpD.saturate`,
  `Papers.arxiv_2409_11053.isFLRAssumpA_of_hasGaussianLaw`,
  `Papers.arxiv_2409_11053.isFLRAssumpE_of_hasGaussianLaw`: spectral characterizations,
  Gaussian verification of (A) and (E), and saturation transfer for (D).

## Source correspondence

From `manuscript.tex` (`arXiv:2409.11053`):
* Lines 128–164: `IsFLRSample`,
  `inner_centeredCovarianceOperator_map_eq_integral`, `integral_inner_sq_eq_norm_sq_cfcSqrt`,
  `operatorTrace_centeredCovarianceOperator_map_eq_integral`.
*  (lines 166–168): `rmk_pd_ker_decompose`.
* Assumptions (A)–(E) (lines 174–187): `IsFLRAssumpA`, `IsFLRAssumpB`, `IsFLRAssumpC`,
  `IsFLRAssumpD`, `IsFLRAssumpE`.
*  (lines 189–196): `operatorTrace_centeredCovarianceOperator_map_eq_tsum`,
  `isFLRAssumpB_iff_tsum_div_rpow`, `isFLRAssumpC_one`, `isFLRAssumpA_of_hasGaussianLaw`,
  `isFLRAssumpE_of_hasGaussianLaw`.

## Formalization Notes

Assumption (E) in `manuscript.tex:186` writes an uncentered quadratic MGF bound
$E[\exp(t \xi_j^2 / s_j)] \le \exp(C t^2)$ which fails for standardized coordinates (`Errata.lean`);
`IsFLRAssumpE` formalizes the intended uniform coordinate sub-Gaussianity (`HasSubgaussianMGF`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.AdaptiveHuber Set
open scoped BigOperators ENNReal InnerProductSpace lp NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2409_11053

section PopulationBridge

variable {Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- Riesz identity for the centered covariance operator of a zero-mean `L²` random element `X`:
$\langle \Gamma f, g \rangle = \mathbb{E}[\langle X, f \rangle \langle X, g \rangle]$. -/
theorem inner_centeredCovarianceOperator_map_eq_integral {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → H} (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0) (f g : H) :
    ⟪centeredCovarianceOperator (P.map X) f, g⟫_ℝ =
      ∫ ω, ⟪X ω, f⟫_ℝ * ⟪X ω, g⟫_ℝ ∂P := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hm : (P.map X)[id] = 0 := by
    rw [integral_map hXm aestronglyMeasurable_id]
    exact hmean
  have hid : MemLp (id : H → H) 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  have hcont : Continuous (fun x : H ↦ ⟪x, f⟫_ℝ * ⟪x, g⟫_ℝ) :=
    (continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)
  rw [inner_centeredCovarianceOperator_eq_integral hid, hm]
  simp only [sub_zero]
  exact integral_map hXm hcont.aestronglyMeasurable

/-- Prediction norm squared as second moment of the linear functional:
$\mathbb{E}[\langle X, f \rangle^2] = \|\Gamma^{1/2} f\|^2$. -/
theorem integral_inner_sq_eq_norm_sq_cfcSqrt {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → H} (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0) (f : H) :
    ∫ ω, ⟪X ω, f⟫_ℝ ^ 2 ∂P =
      ‖CFC.sqrt (centeredCovarianceOperator (P.map X)) f‖ ^ 2 := by
  have hnn : 0 ≤ centeredCovarianceOperator (P.map X) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_centeredCovarianceOperator (P.map X))
  rw [← real_inner_self_eq_norm_sq,
    ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner hnn,
    inner_centeredCovarianceOperator_map_eq_integral hX hmean]
  exact integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; ring)

/-- Trace formula for the population covariance operator:
$\mathrm{tr}(\Gamma) = \mathbb{E}[\|X\|^2] = \sum_j s_j$. -/
theorem operatorTrace_centeredCovarianceOperator_map_eq_integral {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → H} (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0) :
    (centeredCovarianceOperator (P.map X)).operatorTrace = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hm : (P.map X)[id] = 0 := by
    rw [integral_map hXm aestronglyMeasurable_id]
    exact hmean
  have hid : MemLp (id : H → H) 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  have hcont : Continuous (fun x : H ↦ ‖x‖ ^ 2) := continuous_norm.pow 2
  rw [operatorTrace_centeredCovarianceOperator hid, hm]
  simp only [sub_zero]
  exact integral_map hXm hcont.aestronglyMeasurable

/-- Eigenvalue series form of the population covariance trace (`rmk:ass`). -/
theorem operatorTrace_centeredCovarianceOperator_map_eq_tsum {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → H} (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0) {ι : Type*}
    (e : HilbertBasis ι ℝ H) (s : ι → ℝ)
    (heig : ∀ j, centeredCovarianceOperator (P.map X) (e j) = s j • e j) :
    (centeredCovarianceOperator (P.map X)).operatorTrace = ∑' j, s j ∧
      (centeredCovarianceOperator (P.map X)).operatorTrace = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  have hid : MemLp (id : H → H) 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      hX.aestronglyMeasurable.aemeasurable).mpr hX
  have htc := centeredCovarianceOperator_mem_traceClass hid
  have hdiag (j : ι) : ⟪e j, centeredCovarianceOperator (P.map X) (e j)⟫_ℝ = s j := by
    rw [heig j, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j,
      one_pow, mul_one]
  refine ⟨?_, operatorTrace_centeredCovarianceOperator_map_eq_integral hX hmean⟩
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc e]
  exact tsum_congr hdiag

/-- **Kernel identifiability decomposition (, lines 166–168)**:
any $f \in H$ decomposes orthogonally as $f = f_K + f_I$ with $f_K \in \ker \Gamma$ and
$f_I \in (\ker \Gamma)^\perp$; we have $\langle X, f_K \rangle = 0$ $P$-a.s.,
$X \in (\ker \Gamma)^\perp$ $P$-a.s., and
$\mathbb{E}[\langle X, f \rangle^2] = \langle \Gamma f, f \rangle
= \langle \Gamma f_I, f_I \rangle$. -/
theorem rmk_pd_ker_decompose {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → H} (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0) (f : H) :
    let Γ := centeredCovarianceOperator (P.map X)
    let K := LinearMap.ker (Γ : H →ₗ[ℝ] H)
    have : IsClosed (K : Set H) := isClosed_singleton.preimage Γ.continuous
    have : CompleteSpace K := this.completeSpace_coe
    let fK : H := K.starProjection f
    let fI : H := Kᗮ.starProjection f
    fK ∈ K ∧ fI ∈ Kᗮ ∧ f = fK + fI ∧
      ((fun ω ↦ ⟪X ω, fK⟫_ℝ) =ᵐ[P] 0) ∧
      (∀ᵐ ω ∂P, X ω ∈ Kᗮ) ∧
      ∫ ω, ⟪X ω, f⟫_ℝ ^ 2 ∂P = ⟪Γ f, f⟫_ℝ ∧
      ⟪Γ f, f⟫_ℝ = ⟪Γ fI, fI⟫_ℝ := by
  intro Γ K hK_closed hK_comp fK fI
  have hfK_mem : fK ∈ K := Submodule.starProjection_apply_mem K f
  have hfI_mem : fI ∈ Kᗮ := Submodule.starProjection_apply_mem Kᗮ f
  have hf_sum : f = fK + fI := (K.starProjection_add_starProjection_orthogonal f).symm
  have hnull_of_mem : ∀ u ∈ K, (fun ω ↦ ⟪X ω, u⟫_ℝ) =ᵐ[P] 0 := fun u hu ↦ by
    have hu0 : Γ u = 0 := LinearMap.mem_ker.mp hu
    have hint0 : ∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂P = 0 := by
      have hid := inner_centeredCovarianceOperator_map_eq_integral hX hmean u u
      rw [hu0, inner_zero_left] at hid
      have hsq : (fun ω ↦ ⟪X ω, u⟫_ℝ ^ 2) = fun ω ↦ ⟪X ω, u⟫_ℝ * ⟪X ω, u⟫_ℝ :=
        funext fun ω ↦ sq _
      rw [hsq]
      exact hid.symm
    have hint_sq : Integrable (fun ω ↦ ⟪X ω, u⟫_ℝ ^ 2) P := by
      have h2 := (hX.inner_const (𝕜 := ℝ) u).integrable_norm_pow (by norm_num)
      refine h2.congr (ae_of_all P fun ω ↦ ?_)
      simp [Real.norm_eq_abs, sq_abs]
    have hae_sq : (fun ω ↦ ⟪X ω, u⟫_ℝ ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hint0
    filter_upwards [hae_sq] with ω hω
    simpa [Pi.zero_apply] using sq_eq_zero_iff.mp hω
  have hae_K : ∀ᵐ ω ∂P, X ω ∈ Kᗮ := by
    obtain ⟨U, hUc, hUd⟩ := TopologicalSpace.exists_countable_dense K
    have hall : ∀ᵐ ω ∂P, ∀ u : U, ⟪X ω, (u : H)⟫_ℝ = 0 := by
      have : Countable U := hUc.to_subtype
      rw [ae_all_iff]
      intro u
      exact hnull_of_mem u.1 u.1.2
    filter_upwards [hall] with ω hω
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hcont : Continuous (fun w : K ↦ ⟪X ω, (w : H)⟫_ℝ) :=
      continuous_const.inner continuous_subtype_val
    have hmem_pre : (⟨v, hv⟩ : K) ∈ closure U := by
      rw [hUd.closure_eq]
      exact Set.mem_univ _
    have hker_closed : IsClosed {w : K | ⟪X ω, (w : H)⟫_ℝ = 0} :=
      isClosed_eq hcont continuous_const
    have hsub : U ⊆ {w : K | ⟪X ω, (w : H)⟫_ℝ = 0} := fun u hu ↦ hω ⟨u, hu⟩
    have hv0 : ⟪X ω, v⟫_ℝ = 0 := (hker_closed.closure_subset_iff.mpr hsub) hmem_pre
    rw [real_inner_comm]
    exact hv0
  have hcov_f : ∫ ω, ⟪X ω, f⟫_ℝ ^ 2 ∂P = ⟪Γ f, f⟫_ℝ := by
    rw [inner_centeredCovarianceOperator_map_eq_integral hX hmean f f]
    exact integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; exact sq _)
  have hcov_I : ⟪Γ f, f⟫_ℝ = ⟪Γ fI, fI⟫_ℝ := by
    have hKf : Γ fK = 0 := LinearMap.mem_ker.mp hfK_mem
    have hsym : (Γ : H →ₗ[ℝ] H).IsSymmetric := isSymmetric_centeredCovarianceOperator (P.map X)
    have hright : ⟪Γ fI, fK⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.coe_coe, hsym fI fK, ContinuousLinearMap.coe_coe, hKf,
        inner_zero_right]
    conv_lhs => rw [hf_sum]
    rw [map_add, hKf, zero_add, inner_add_right, hright, zero_add]
  exact ⟨hfK_mem, hfI_mem, hf_sum, hnull_of_mem fK hfK_mem, hae_K, hcov_f, hcov_I⟩

end PopulationBridge

section SampleAndAssumptions

/-- i.i.d. zero-mean functional linear regression sample
$y_i = \langle f_0, X_i \rangle + \epsilon_i$. -/
def IsFLRSample {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] {n : ℕ} (P : Measure Ω) (X : Fin n → Ω → H) (ε y : Fin n → Ω → ℝ)
    (f₀ : H) : Prop :=
  (∀ i, y i = fun ω ↦ ⟪f₀, X i ω⟫_ℝ + ε i ω) ∧
    iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P ∧
    (∀ i, Measurable (X i)) ∧
    (∀ i, Measurable (ε i)) ∧
    (∀ i j, P.map (fun ω ↦ (X i ω, ε i ω)) = P.map (fun ω ↦ (X j ω, ε j ω)))

/-- Definitional characterization of `IsFLRSample`. -/
theorem isFLRSample_def {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {n : ℕ} (P : Measure Ω) (X : Fin n → Ω → H)
    (ε y : Fin n → Ω → ℝ) (f₀ : H) :
    IsFLRSample P X ε y f₀ ↔
      (∀ i, y i = fun ω ↦ ⟪f₀, X i ω⟫_ℝ + ε i ω) ∧
        iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P ∧
        (∀ i, Measurable (X i)) ∧
        (∀ i, Measurable (ε i)) ∧
        (∀ i j, P.map (fun ω ↦ (X i ω, ε i ω)) = P.map (fun ω ↦ (X j ω, ε j ω))) := Iff.rfl

@[simp, grind =]
theorem isFLRSample_iff {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {n : ℕ} (P : Measure Ω) (X : Fin n → Ω → H)
    (ε y : Fin n → Ω → ℝ) (f₀ : H) :
    IsFLRSample P X ε y f₀ ↔
      (∀ i, y i = fun ω ↦ ⟪f₀, X i ω⟫_ℝ + ε i ω) ∧
        iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P ∧
        (∀ i, Measurable (X i)) ∧
        (∀ i, Measurable (ε i)) ∧
        (∀ i j, P.map (fun ω ↦ (X i ω, ε i ω)) = P.map (fun ω ↦ (X j ω, ε j ω))) := Iff.rfl

/-- **Assumption (A)**: $X$ has zero mean, finite 4th moment, positive-definite trace-class
covariance operator $\Gamma = \mathbb{E}[X \otimes X]$, and 4th-to-2nd moment hypercontractivity
$(\mathbb{E}[\langle X, f \rangle^4])^{1/4} \le C_A (\mathbb{E}[\langle X, f \rangle^2])^{1/2}$
for all $f \in H$. -/
def IsFLRAssumpA {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (P : Measure Ω) (X : Ω → H) (C_A : ℝ) : Prop :=
  0 < C_A ∧
    MemLp X 4 P ∧
    ∫ ω, X ω ∂P = 0 ∧
    LinearMap.ker (centeredCovarianceOperator (P.map X) : H →ₗ[ℝ] H) = ⊥ ∧
    ∀ f : H,
      (∫ ω, ⟪X ω, f⟫_ℝ ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤
        C_A * (∫ ω, ⟪X ω, f⟫_ℝ ^ 2 ∂P) ^ ((1 : ℝ) / 2)

/-- Definitional characterization of `IsFLRAssumpA`. -/
theorem isFLRAssumpA_def {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (P : Measure Ω) (X : Ω → H) (C_A : ℝ) :
    IsFLRAssumpA P X C_A ↔
      0 < C_A ∧
        MemLp X 4 P ∧
        ∫ ω, X ω ∂P = 0 ∧
        LinearMap.ker (centeredCovarianceOperator (P.map X) : H →ₗ[ℝ] H) = ⊥ ∧
        ∀ f : H,
          (∫ ω, ⟪X ω, f⟫_ℝ ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤
            C_A * (∫ ω, ⟪X ω, f⟫_ℝ ^ 2 ∂P) ^ ((1 : ℝ) / 2) := Iff.rfl

@[simp, grind =]
theorem isFLRAssumpA_iff {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (P : Measure Ω) (X : Ω → H) (C_A : ℝ) :
    IsFLRAssumpA P X C_A ↔
      0 < C_A ∧
        MemLp X 4 P ∧
        ∫ ω, X ω ∂P = 0 ∧
        LinearMap.ker (centeredCovarianceOperator (P.map X) : H →ₗ[ℝ] H) = ⊥ ∧
        ∀ f : H,
          (∫ ω, ⟪X ω, f⟫_ℝ ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤
            C_A * (∫ ω, ⟪X ω, f⟫_ℝ ^ 2 ∂P) ^ ((1 : ℝ) / 2) := Iff.rfl

section AssumpAProps

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]

/-- Every centered covariance operator is nonnegative. -/
theorem centeredCovarianceOperator_nonneg (P : Measure Ω) (X : Ω → H) :
    0 ≤ centeredCovarianceOperator (P.map X) :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_centeredCovarianceOperator (P.map X))

/-- Finite 4th moment implies `MemLp X 2 P`. -/
theorem IsFLRAssumpA.memLp_two {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → H} {C_A : ℝ}
    (hA : IsFLRAssumpA P X C_A) : MemLp X 2 P :=
  hA.2.1.mono_exponent (by norm_num)

/-- Under Assumption (A), the covariance operator is trace-class. -/
theorem IsFLRAssumpA.traceClass_cov [SecondCountableTopology H] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X C_A) :
    centeredCovarianceOperator (P.map X) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
  centeredCovarianceOperator_mem_traceClass <|
    (memLp_map_measure_iff aestronglyMeasurable_id
      hA.memLp_two.aestronglyMeasurable.aemeasurable).mpr hA.memLp_two

/-- Fourth-power form of Assumption (A) hypercontractivity. -/
theorem IsFLRAssumpA.integral_inner_pow_four_le {P : Measure Ω} {X : Ω → H} {C_A : ℝ}
    (hA : IsFLRAssumpA P X C_A) (f : H) :
    ∫ ω, ⟪X ω, f⟫_ℝ ^ 4 ∂P ≤ C_A ^ 4 * (∫ ω, ⟪X ω, f⟫_ℝ ^ 2 ∂P) ^ 2 := by
  have h1 := hA.2.2.2.2 f
  have h4nn : 0 ≤ ∫ ω, ⟪X ω, f⟫_ℝ ^ 4 ∂P := integral_nonneg fun ω ↦ by
    dsimp only; positivity
  have h2nn : 0 ≤ ∫ ω, ⟪X ω, f⟫_ℝ ^ 2 ∂P := integral_nonneg fun ω ↦ by
    dsimp only; exact sq_nonneg _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg h4nn _) h1 (by norm_num : (0 : ℝ) ≤ 4)
  rw [← Real.rpow_mul h4nn, show ((1 : ℝ) / 4) * 4 = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow hA.1.le (Real.rpow_nonneg h2nn _), ← Real.rpow_mul h2nn,
    show ((1 : ℝ) / 2) * 4 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
  exact hpow

end AssumpAProps

section AssumpBC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Assumption (B)**: source condition $f_0 = \Gamma^r g_0$ with $r \ge 0$ and $\|g_0\| \le C_B$.
-/
def IsFLRAssumpB (Γ : H →L[ℝ] H) (f₀ : H) (r C_B : ℝ) : Prop :=
  0 ≤ r ∧ 0 < C_B ∧ ∃ g₀ : H, ‖g₀‖ ≤ C_B ∧ f₀ = Γ.posRpow r g₀

/-- Definitional characterization of `IsFLRAssumpB`. -/
theorem isFLRAssumpB_def (Γ : H →L[ℝ] H) (f₀ : H) (r C_B : ℝ) :
    IsFLRAssumpB Γ f₀ r C_B ↔ 0 ≤ r ∧ 0 < C_B ∧ ∃ g₀ : H, ‖g₀‖ ≤ C_B ∧ f₀ = Γ.posRpow r g₀ :=
  Iff.rfl

@[simp, grind =]
theorem isFLRAssumpB_iff (Γ : H →L[ℝ] H) (f₀ : H) (r C_B : ℝ) :
    IsFLRAssumpB Γ f₀ r C_B ↔ 0 ≤ r ∧ 0 < C_B ∧ ∃ g₀ : H, ‖g₀‖ ≤ C_B ∧ f₀ = Γ.posRpow r g₀ :=
  Iff.rfl

/-- Spectral series equivalence for Assumption (B) (`rmk:ass`, line 192):
$f_0 \in \mathrm{Im}(\Gamma^r)$ iff $\sum_j \langle f_0, e_j \rangle^2 / s_j^{2r} < \infty$. -/
theorem isFLRAssumpB_iff_tsum_div_rpow {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ) {r : ℝ} (hr : 0 ≤ r)
    (e : HilbertBasis ℕ ℝ H) (s : ℕ → ℝ) (hs : ∀ j, 0 < s j)
    (heig : ∀ j, Γ (e j) = s j • e j) (f₀ : H) :
    (∃ C_B > 0, IsFLRAssumpB Γ f₀ r C_B) ↔
      Summable (fun j : ℕ ↦ ⟪f₀, e j⟫_ℝ ^ 2 / s j ^ (2 * r)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C_B, _, _, _, g₀, _, rfl⟩
    have hcoeff (j : ℕ) : ⟪Γ.posRpow r g₀, e j⟫_ℝ = s j ^ r * ⟪g₀, e j⟫_ℝ := by
      have hsa := (ContinuousLinearMap.isSelfAdjoint_posRpow Γ r).isSymmetric
      have hsj : Γ.posRpow r (e j) = s j ^ r • e j := by
        simpa using ContinuousLinearMap.posRpow_apply_of_apply_eq_smul hΓ hr (heig j)
      rw [← ContinuousLinearMap.coe_coe, hsa g₀ (e j), ContinuousLinearMap.coe_coe, hsj,
        real_inner_smul_right, mul_comm]
    have hterm (j : ℕ) : ⟪Γ.posRpow r g₀, e j⟫_ℝ ^ 2 / s j ^ (2 * r) = ⟪g₀, e j⟫_ℝ ^ 2 := by
      rw [hcoeff j, mul_pow]
      have hpow2 : (s j ^ r) ^ 2 = s j ^ (2 * r) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hs j).le]
        congr 1; ring
      have hpos : 0 < s j ^ (2 * r) := Real.rpow_pos_of_pos (hs j) _
      rw [hpow2, mul_div_cancel_left₀ _ hpos.ne']
    simp_rw [hterm]
    have hmem : Memℓp (e.repr g₀) 2 := (e.repr g₀).2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hmem
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs] at hmem
    exact hmem.congr fun j ↦ by
      rw [Real.rpow_two, sq_abs, e.repr_apply_apply, real_inner_comm]
  · intro hsum
    have hmem : Memℓp (fun j : ℕ ↦ ⟪f₀, e j⟫_ℝ / s j ^ r) 2 := by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
      refine hsum.congr fun j ↦ ?_
      have hexp : s j ^ (2 * r) = (s j ^ r) ^ 2 := by
        rw [← Real.rpow_natCast (s j ^ r) 2, ← Real.rpow_mul (hs j).le]
        congr 1; ring
      rw [Real.rpow_two, sq_abs, div_pow, hexp]
    let c : ℓ^2(ℕ, ℝ) := ⟨fun j ↦ ⟪f₀, e j⟫_ℝ / s j ^ r, hmem⟩
    let g₀ : H := e.repr.symm c
    refine ⟨‖g₀‖ + 1, by positivity, hr, by positivity, g₀, by linarith, ?_⟩
    apply e.repr.injective
    ext j
    have hsa := (ContinuousLinearMap.isSelfAdjoint_posRpow Γ r).isSymmetric
    have hsj : Γ.posRpow r (e j) = s j ^ r • e j := by
      simpa using ContinuousLinearMap.posRpow_apply_of_apply_eq_smul hΓ hr (heig j)
    have hgj : ⟪g₀, e j⟫_ℝ = ⟪f₀, e j⟫_ℝ / s j ^ r := by
      rw [real_inner_comm, ← e.repr_apply_apply]
      simp [g₀, c]
    rw [e.repr_apply_apply, e.repr_apply_apply, real_inner_comm (Γ.posRpow r g₀) (e j),
      ← ContinuousLinearMap.coe_coe, hsa g₀ (e j), ContinuousLinearMap.coe_coe, hsj,
      real_inner_smul_right, hgj, mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hs j) _).ne',
      real_inner_comm]

/-- **Assumption (C)**: effective-dimension polynomial decay
$\mathcal{N}(\lambda) \le C_C \lambda^{-\beta}$ for some $\beta \in (0, 1]$. -/
def IsFLRAssumpC (Γ : H →L[ℝ] H) (β C_C : ℝ) : Prop :=
  0 < β ∧ β ≤ 1 ∧ 0 < C_C ∧ ∀ lam : ℝ, 0 < lam → Γ.effectiveDimension lam ≤ C_C * lam ^ (-β)

/-- Definitional characterization of `IsFLRAssumpC`. -/
theorem isFLRAssumpC_def (Γ : H →L[ℝ] H) (β C_C : ℝ) :
    IsFLRAssumpC Γ β C_C ↔
      0 < β ∧ β ≤ 1 ∧ 0 < C_C ∧ ∀ lam : ℝ, 0 < lam → Γ.effectiveDimension lam ≤ C_C * lam ^ (-β) :=
  Iff.rfl

@[simp, grind =]
theorem isFLRAssumpC_iff (Γ : H →L[ℝ] H) (β C_C : ℝ) :
    IsFLRAssumpC Γ β C_C ↔
      0 < β ∧ β ≤ 1 ∧ 0 < C_C ∧ ∀ lam : ℝ, 0 < lam → Γ.effectiveDimension lam ≤ C_C * lam ^ (-β) :=
  Iff.rfl

/-- Every nonzero positive trace-class covariance operator satisfies Assumption (C) at $\beta = 1$
(`rmk:ass`, line 193). -/
theorem isFLRAssumpC_one {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (htr : 0 < Γ.operatorTrace) :
    IsFLRAssumpC Γ 1 Γ.operatorTrace := by
  refine ⟨zero_lt_one, le_rfl, htr, fun lam hlam ↦ ?_⟩
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  exact ContinuousLinearMap.effectiveDimension_le_operatorTrace_div hΓ hΓ_tc hlam

end AssumpBC

section AssumpDE

/-- **Assumption (D)**: conditional zero mean $\mathbb{E}[\epsilon \mid X] = 0$ and conditional
$(1 + \kappa)$-th moment bound $\mathbb{E}[|\epsilon|^{1 + \kappa} \mid X] \le v_\kappa$ a.s. -/
def IsFLRAssumpD {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    (P : Measure Ω) (X : Ω → H) (ε : Ω → ℝ) (κ v_κ : ℝ) : Prop :=
  0 < κ ∧
    0 < v_κ ∧
    Measurable X ∧
    Integrable ε P ∧
    Integrable (fun ω ↦ |ε ω| ^ (1 + κ)) P ∧
    P[ε | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0 ∧
    P[fun ω ↦ |ε ω| ^ (1 + κ) | MeasurableSpace.comap X inferInstance] ≤ᵐ[P] fun _ ↦ v_κ

/-- Definitional characterization of `IsFLRAssumpD`. -/
theorem isFLRAssumpD_def {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    (P : Measure Ω) (X : Ω → H) (ε : Ω → ℝ) (κ v_κ : ℝ) :
    IsFLRAssumpD P X ε κ v_κ ↔
      0 < κ ∧
        0 < v_κ ∧
        Measurable X ∧
        Integrable ε P ∧
        Integrable (fun ω ↦ |ε ω| ^ (1 + κ)) P ∧
        P[ε | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0 ∧
        P[fun ω ↦ |ε ω| ^ (1 + κ) | MeasurableSpace.comap X inferInstance] ≤ᵐ[P] fun _ ↦ v_κ :=
  Iff.rfl

@[simp, grind =]
theorem isFLRAssumpD_iff {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    (P : Measure Ω) (X : Ω → H) (ε : Ω → ℝ) (κ v_κ : ℝ) :
    IsFLRAssumpD P X ε κ v_κ ↔
      0 < κ ∧
        0 < v_κ ∧
        Measurable X ∧
        Integrable ε P ∧
        Integrable (fun ω ↦ |ε ω| ^ (1 + κ)) P ∧
        P[ε | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0 ∧
        P[fun ω ↦ |ε ω| ^ (1 + κ) | MeasurableSpace.comap X inferInstance] ≤ᵐ[P] fun _ ↦ v_κ :=
  Iff.rfl

/-- Saturation transfer for Assumption (D):
`(κ, v_κ)` implies `(flrCheckKappa κ, flrMomentBound κ v_κ)`. -/
theorem IsFLRAssumpD.saturate {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → H} {ε : Ω → ℝ} {κ v_κ : ℝ}
    (hD : IsFLRAssumpD P X ε κ v_κ) :
    IsFLRAssumpD P X ε (flrCheckKappa κ) (flrMomentBound κ v_κ) := by
  rcases hD with ⟨hκ, hv, hX, hintε, hint_rpow, hce0, hce_rpow⟩
  by_cases hκ1 : κ ≤ 1
  · rw [flrCheckKappa_of_le_one hκ1, flrMomentBound_of_le_one v_κ hκ.le hκ1]
    exact ⟨hκ, hv, hX, hintε, hint_rpow, hce0, hce_rpow⟩
  · have h1le : 1 ≤ κ := le_of_not_ge hκ1
    rw [flrCheckKappa_of_one_le h1le, flrMomentBound_of_one_le h1le]
    refine ⟨zero_lt_one, Real.rpow_pos_of_pos hv _, hX, hintε, ?_, hce0, ?_⟩
    · have hdom : Integrable (fun ω ↦ 1 + |ε ω| ^ (1 + κ)) P :=
        (integrable_const 1).add hint_rpow
      have hmeas : AEStronglyMeasurable (fun ω ↦ |ε ω| ^ ((1 : ℝ) + 1)) P :=
        ((continuous_abs.comp_aestronglyMeasurable hintε.aestronglyMeasurable).pow 2).congr
          (ae_of_all P fun ω ↦ by
            simp only [Pi.pow_apply, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two])
      refine hdom.mono' hmeas (ae_of_all P fun ω ↦ ?_)
      have hnn : 0 ≤ |ε ω| ^ ((1 : ℝ) + 1) := Real.rpow_nonneg (abs_nonneg _) _
      rw [Real.norm_of_nonneg hnn]
      rcases le_or_gt |ε ω| 1 with hle1 | hgt1
      · have hle_one : |ε ω| ^ ((1 : ℝ) + 1) ≤ 1 :=
          Real.rpow_le_one (abs_nonneg _) hle1 (by norm_num)
        linarith [Real.rpow_nonneg (abs_nonneg (ε ω)) (1 + κ)]
      · have hpow : |ε ω| ^ ((1 : ℝ) + 1) ≤ |ε ω| ^ (1 + κ) :=
          Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith)
        linarith
    · have hcond := condExp_sq_ae_le_rpow_of_one_le hX.comap_le h1le hv.le
        hintε.aestronglyMeasurable hint_rpow hce_rpow
      have heq :
          P[fun ω ↦ |ε ω| ^ ((1 : ℝ) + 1) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
            P[fun ω ↦ ε ω ^ 2 | MeasurableSpace.comap X inferInstance] :=
        condExp_congr_ae (ae_of_all P fun ω ↦ by
          simp only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, sq_abs])
      exact heq.trans_le hcond

/-- **Assumption (E) (repaired)**: along an eigenbasis
$(e_j, s_j)_{j \in \mathbb{N}}$ of $\Gamma$, the standardized Karhunen–Loève coordinates
$\xi_j / \sqrt{s_j}$ are mutually independent and uniformly `K`-sub-Gaussian (`HasSubgaussianMGF`).
-/
def IsFLRAssumpE {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (P : Measure Ω) (X : Ω → H) (e : HilbertBasis ℕ ℝ H) (s : ℕ → ℝ) (K : ℝ≥0) : Prop :=
  0 < K ∧
    (∀ j, 0 < s j) ∧
    Summable s ∧
    (∀ j, centeredCovarianceOperator (P.map X) (e j) = s j • e j) ∧
    iIndepFun (fun j ω ↦ ⟪X ω, e j⟫_ℝ) P ∧
    ∀ j : ℕ, HasSubgaussianMGF (fun ω ↦ ⟪X ω, e j⟫_ℝ / Real.sqrt (s j)) K P

/-- Definitional characterization of `IsFLRAssumpE`. -/
theorem isFLRAssumpE_def {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (P : Measure Ω) (X : Ω → H) (e : HilbertBasis ℕ ℝ H) (s : ℕ → ℝ) (K : ℝ≥0) :
    IsFLRAssumpE P X e s K ↔
      0 < K ∧
        (∀ j, 0 < s j) ∧
        Summable s ∧
        (∀ j, centeredCovarianceOperator (P.map X) (e j) = s j • e j) ∧
        iIndepFun (fun j ω ↦ ⟪X ω, e j⟫_ℝ) P ∧
        ∀ j : ℕ, HasSubgaussianMGF (fun ω ↦ ⟪X ω, e j⟫_ℝ / Real.sqrt (s j)) K P :=
  Iff.rfl

@[simp, grind =]
theorem isFLRAssumpE_iff {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (P : Measure Ω) (X : Ω → H) (e : HilbertBasis ℕ ℝ H) (s : ℕ → ℝ) (K : ℝ≥0) :
    IsFLRAssumpE P X e s K ↔
      0 < K ∧
        (∀ j, 0 < s j) ∧
        Summable s ∧
        (∀ j, centeredCovarianceOperator (P.map X) (e j) = s j • e j) ∧
        iIndepFun (fun j ω ↦ ⟪X ω, e j⟫_ℝ) P ∧
        ∀ j : ℕ, HasSubgaussianMGF (fun ω ↦ ⟪X ω, e j⟫_ℝ / Real.sqrt (s j)) K P :=
  Iff.rfl

/-- Centered Gaussian predictors satisfy Assumption (A) with $C_A = 3^{1/4}$
(`rmk:ass`, line 190). -/
theorem isFLRAssumpA_of_hasGaussianLaw {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → H} (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    (hker : LinearMap.ker (centeredCovarianceOperator (P.map X) : H →ₗ[ℝ] H) = ⊥) :
    IsFLRAssumpA P X ((3 : ℝ) ^ ((1 : ℝ) / 4)) := by
  let μ : Measure H := P.map X
  have hμ_gauss : IsGaussian μ := hX.isGaussian_map
  have hμ_id4 : MemLp (id : H → H) 4 μ := IsGaussian.memLp_id μ 4 (by simp)
  have hX4 : MemLp X 4 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp hμ_id4
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hμ_mean : μ[id] = 0 := by
    rw [integral_map hX.aemeasurable aestronglyMeasurable_id]
    exact hmean
  refine ⟨by positivity, hX4, hmean, hker, fun f ↦ ?_⟩
  let L : StrongDual ℝ H := innerSL ℝ f
  have hL_eval (x : H) : L x = ⟪x, f⟫_ℝ := by
    change innerSL ℝ f x = ⟪x, f⟫_ℝ
    rw [innerSL_apply_apply, real_inner_comm]
  have hL_cont : Continuous (fun x : H ↦ L (x - μ[id]) ^ 4) :=
    ((L.continuous.comp (continuous_id.sub continuous_const)).pow 4)
  have hL4 : ∫ ω, ⟪X ω, f⟫_ℝ ^ 4 ∂P = ∫ x, L (x - μ[id]) ^ 4 ∂μ := by
    have hmap : ∫ ω, L (X ω - μ[id]) ^ 4 ∂P = ∫ x, L (x - μ[id]) ^ 4 ∂μ :=
      (integral_map hX.aemeasurable hL_cont.aestronglyMeasurable).symm
    refine (integral_congr_ae (ae_of_all P fun ω ↦ ?_)).trans hmap
    change ⟪X ω, f⟫_ℝ ^ 4 = L (X ω - μ[id]) ^ 4
    rw [hμ_mean, sub_zero, hL_eval]
  have h4 := IsGaussian.integral_pow_two_mul_sub_dual μ L 2
  norm_num only [Nat.doubleFactorial] at h4
  have hcov : covarianceBilinDual μ L L = ∫ ω, ⟪X ω, f⟫_ℝ ^ 2 ∂P := by
    rw [covarianceBilinDual_apply (IsGaussian.memLp_id μ 2 (by simp))]
    have hL_int : ∫ x, L x ∂μ = 0 := by
      have h0 : ∫ ω, L (X ω) ∂P = 0 := by
        have hlin := L.integral_comp_comm (hX2.integrable (by norm_num))
        simpa only [hmean, map_zero] using hlin
      rw [← h0]
      exact integral_map hX.aemeasurable L.continuous.aestronglyMeasurable
    simp_rw [hL_int, sub_zero]
    have hcont2 : Continuous (fun x : H ↦ L x * L x) := L.continuous.mul L.continuous
    rw [integral_map hX.aemeasurable hcont2.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [hL_eval, ← sq])
  have h4_eq : ∫ ω, ⟪X ω, f⟫_ℝ ^ 4 ∂P = 3 * (∫ ω, ⟪X ω, f⟫_ℝ ^ 2 ∂P) ^ 2 := by
    rw [hL4, h4, hcov]; ring
  have h2nn : 0 ≤ ∫ ω, ⟪X ω, f⟫_ℝ ^ 2 ∂P := integral_nonneg fun ω ↦ by
    dsimp only; exact sq_nonneg _
  rw [h4_eq, Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul h2nn]
  norm_num

/-- Centered Gaussian predictors with an eigenbasis $(e_j, s_j)_{j \in \mathbb{N}}$ of $\Gamma$
satisfy Assumption (E) with sub-Gaussian parameter $K = 1$ (`rmk:ass`, line 194). -/
theorem isFLRAssumpE_of_hasGaussianLaw {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → H} (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    (e : HilbertBasis ℕ ℝ H) (s : ℕ → ℝ) (hs : ∀ j, 0 < s j) (hsum : Summable s)
    (heig : ∀ j, centeredCovarianceOperator (P.map X) (e j) = s j • e j) :
    IsFLRAssumpE P X e s 1 := by
  let μ : Measure H := P.map X
  have hμ_gauss : IsGaussian μ := hX.isGaussian_map
  have hX2 : MemLp X 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp
      (IsGaussian.memLp_id μ 2 (by simp))
  have hμ_mean : μ[id] = 0 := by
    rw [integral_map hX.aemeasurable aestronglyMeasurable_id]
    exact hmean
  have hind : iIndepFun (fun j ω ↦ ⟪X ω, e j⟫_ℝ) P := by
    rw [iIndepFun_iff_finset]
    intro S
    let L : H →L[ℝ] (S → ℝ) := ContinuousLinearMap.pi fun i : S ↦ innerSL ℝ (e i.1)
    have hL_eq : (L ∘ X) = fun ω (i : S) ↦ ⟪X ω, e i.1⟫_ℝ := by
      ext ω i
      change (ContinuousLinearMap.pi (fun k : S ↦ innerSL ℝ (e k.1))) (X ω) i = ⟪X ω, e i.1⟫_ℝ
      rw [ContinuousLinearMap.pi_apply, innerSL_apply_apply, real_inner_comm]
    have hL : HasGaussianLaw (fun ω (i : S) ↦ ⟪X ω, e i.1⟫_ℝ) P := hL_eq ▸ hX.map L
    refine hL.iIndepFun_of_covariance_eq_zero fun i j hij ↦ ?_
    have hXi : MemLp (fun ω ↦ ⟪X ω, e i.1⟫_ℝ) 2 P := hX2.inner_const _
    have hXj : MemLp (fun ω ↦ ⟪X ω, e j.1⟫_ℝ) 2 P := hX2.inner_const _
    have hmi : ∫ ω, ⟪X ω, e i.1⟫_ℝ ∂P = 0 := by
      have hlin := (innerSL ℝ (e i.1)).integral_comp_comm (hX2.integrable (by norm_num))
      simpa only [innerSL_apply_apply, hmean, map_zero, real_inner_comm] using hlin
    have hmj : ∫ ω, ⟪X ω, e j.1⟫_ℝ ∂P = 0 := by
      have hlin := (innerSL ℝ (e j.1)).integral_comp_comm (hX2.integrable (by norm_num))
      simpa only [innerSL_apply_apply, hmean, map_zero, real_inner_comm] using hlin
    rw [covariance_eq_sub hXi hXj, hmi, hmj, mul_zero, sub_zero]
    simp only [Pi.mul_apply]
    rw [← inner_centeredCovarianceOperator_map_eq_integral hX2 hmean, heig i.1,
      real_inner_smul_left, e.orthonormal.2 (Subtype.coe_ne_coe.mpr hij), mul_zero]
  refine ⟨zero_lt_one, hs, hsum, heig, hind, fun j ↦ ?_⟩
  have hlaw_μ : HasLaw (fun z : H ↦ (Real.sqrt (s j))⁻¹ * ⟪z - μ[id], e j⟫_ℝ)
      (gaussianReal 0 1) μ :=
    IsGaussian.hasLaw_inv_sqrt_mul_inner_sub_mean_of_eigenvector
      (e.orthonormal.1 j) (hs j) (heig j)
  have hlaw_X : HasLaw X μ P := ⟨hX.aemeasurable, rfl⟩
  have hlaw_P : HasLaw (fun ω ↦ ⟪X ω, e j⟫_ℝ / Real.sqrt (s j)) (gaussianReal 0 1) P := by
    have hc := hlaw_μ.comp hlaw_X
    refine hc.congr (ae_of_all P fun ω ↦ ?_)
    simp only [Function.comp_apply, hμ_mean, sub_zero, div_eq_mul_inv, mul_comm]
  exact hasSubgaussianMGF_of_hasLaw_gaussianReal hlaw_P

end AssumpDE

end SampleAndAssumptions

end Papers.arxiv_2409_11053
