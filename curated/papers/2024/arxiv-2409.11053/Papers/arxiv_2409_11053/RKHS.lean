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

public import Papers.arxiv_2409_11053.MainTheoremPart1
public import Papers.arxiv_2409_11053.MainTheoremPart2
public import PaperLib.Analysis.ReproducingKernel.IntegralOperator

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Functional Adaptive Huber Linear Regression: RKHS Equivalence, Rates, and Witness

Formalizes Section 3 of `arXiv:2409.11053`
(`manuscript.tex:570-588`) on canonical reproducing kernel
Hilbert spaces `RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ` via
`PaperLib.Analysis.ReproducingKernel.IntegralOperator`:

1. The penalized RKHS adaptive Huber objective and estimator (`IsFLRRKHSSample`,
   `flrRKHSHuberObjective`, `flrRKHSHuberEstimator`, `_spec`, `_unique`) and Wahba square-root
   variational equivalence (`flrRKHSHuberEstimator_eq_equiv_flrHuberEstimator`).
2. Covariance operator transformation `Γ_K = L_K^{1/2} Γ L_K^{1/2}`
   (`centeredCovarianceOperator_rkhsTransformed_eq`), unified error norm identity
   `‖(Γ_K + λ I)^{1/2}(g - g₀)‖² = ‖Γ^{1/2}(J f - J f₀)‖² + λ ‖f - f₀‖_H²`
   (`rkhs_error_norm_sq_eq`), and transfers of the regression sample, Assumption (A),
   Assumption (D), and Gaussianity under `L_K^{1/2}`.
3. Finite-sample and asymptotic convergence rates in the prediction norm `‖Γ^{1/2}(J f̂ - J f₀)‖`
   and RKHS norm `‖f̂ - f₀‖_H` (`thm_rkhs_part1_finite`, `thm_rkhs_part1`,
   `thm_rkhs_part2_finite`, `thm_rkhs_part2`, `thm_rkhs_part2_gaussian_finite`,
   `thm_rkhs_part2_gaussian`), obtaining factor `1` inside `√(a² + λ b²) ≤ R`.
4. Concrete infinite-dimensional RKHS witness on `TaylorSobolev.TaylorSobolevSpace 1 0 1`
   (`W_2^1[0, 1]`, `thm_rkhs_taylorSobolev1_witness`) jointly satisfying `hkerL`, `(A)`,
   `(B)` at `r = 1/2` with `f₀ ≠ 0`, `(C)` at `β = 1`, `(D)` at `(κ, v_κ) = (2, 1)`, and `(E)`.

## Source correspondence

From `manuscript.tex` (`arXiv:2409.11053`):
* Lines 570–579: `IsFLRRKHSSample`, `flrRKHSHuberObjective`,
  `flrRKHSHuberEstimator`, `flrRKHSHuberEstimator_eq_equiv_flrHuberEstimator`.
* Lines 581–587: `centeredCovarianceOperator_rkhsTransformed_eq`, `rkhs_error_norm_sq_eq`
  (correcting the line 585 typographical `‖f - f_0‖_ℋ²` to `‖f̂ - f₀‖_H²`),
  `thm_rkhs_part1_finite`, `thm_rkhs_part1`, `thm_rkhs_part2_finite`, `thm_rkhs_part2_gaussian`.
-/

public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.AdaptiveHuber Set
open RKHS.ContinuousKernel
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2409_11053

/-! ### 1. Private topological, measurability, and spectral helpers -/

section PrivateHelpers

private lemma secondCountable_l2UnitIcc :
    SecondCountableTopology (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

private lemma polishSpace_l2UnitIcc :
    PolishSpace (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have : SecondCountableTopology (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    secondCountable_l2UnitIcc
  infer_instance

private lemma not_finiteDimensional_l2UnitIcc :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
  intro hfinDim
  let I : ℕ → Set ℝ := fun n ↦ Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
  have hI_meas : ∀ n, MeasurableSet (I n) := fun _ ↦ measurableSet_Ioo
  have hI_sub : ∀ n, I n ⊆ Set.Icc (0 : ℝ) 1 := fun n x hx ↦
    ⟨(by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2)).trans hx.1.le,
      hx.2.le.trans (div_le_one_of_le₀ (by linarith) (by positivity))⟩
  have hI_ne : ∀ n, μ (I n) ≠ 0 := fun n ↦ by
    rw [Measure.restrict_apply (hI_meas n), Set.inter_eq_left.mpr (hI_sub n), Real.volume_Ioo]
    have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hlt)
  have hI_disj : Pairwise fun m n ↦ Disjoint (I m) (I n) := fun m n hmn ↦ by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hlt)
      linarith [hxm.1, hxn.2]
    · refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hgt)
      linarith [hxn.1, hxm.2]
  let f : ℕ → Lp ℝ 2 μ := fun n ↦
    MeasureTheory.indicatorConstLp 2 (hI_meas n) (measure_ne_top μ _) (1 : ℝ)
  have hf_ne : ∀ n, f n ≠ 0 := fun n h0 ↦ by
    have hn0 : ‖f n‖ = 0 := by rw [h0, norm_zero]
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, norm_one, one_mul,
      Measure.real_def] at hn0
    have hpow : (μ (I n)).toReal ^ (1 / (2 : ℝ≥0∞).toReal) ≠ 0 := by
      refine (Real.rpow_pos_of_pos ?_ _).ne'
      exact ENNReal.toReal_pos (hI_ne n) (measure_ne_top μ _)
    exact hpow (by simpa using hn0)
  have hf_orth : ∀ m n, m ≠ n → ⟪f m, f n⟫_ℝ = 0 := fun m n hmn ↦ by
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hI_meas m) (hI_meas n)
      (measure_ne_top μ _) (measure_ne_top μ _), (hI_disj hmn).inter_eq]
    simp
  have hli : LinearIndependent ℝ f := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h0 : ⟪f i, ∑ j ∈ s, c j • f j⟫_ℝ = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum] at h0
    simp_rw [inner_smul_right] at h0
    have hsum : ∑ j ∈ s, c j * ⟪f i, f j⟫_ℝ = c i * ⟪f i, f i⟫_ℝ :=
      Finset.sum_eq_single i (fun j _ hij ↦ by rw [hf_orth i j hij.symm, mul_zero])
        (fun hni ↦ absurd hi hni)
    rw [hsum, real_inner_self_eq_norm_sq, mul_eq_zero] at h0
    exact h0.resolve_right (pow_ne_zero 2 fun hn0 ↦ hf_ne i (norm_eq_zero.mp hn0))
  have _ : FiniteDimensional ℝ (Lp ℝ 2 μ) := hfinDim
  exact (hli.finite : Finite ℕ).false

private lemma injective_cfcSqrt_integralOpUnitIcc
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥) :
    Function.Injective ⇑(CFC.sqrt (integralOpUnitIcc H hcont)) := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
  have hLu : integralOpUnitIcc H hcont u = 0 := by
    rw [← ContinuousLinearMap.cfcSqrt_comp_cfcSqrt (nonneg_integralOpUnitIcc H hcont),
      ContinuousLinearMap.comp_apply, hu, map_zero]
  have hmem : u ∈ (⊥ : Submodule ℝ _) := hkerL ▸ (LinearMap.mem_ker.mpr hLu)
  rwa [Submodule.mem_bot] at hmem

private lemma memLp_clm_comp {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} {p : ℝ≥0∞} {X : Ω → E} (hX : MemLp X p P) (L : E →L[ℝ] F) :
    MemLp (fun ω ↦ L (X ω)) p P :=
  L.comp_memLp' hX

private lemma tsum_sq_eig_eq_sq_hilbertSchmidtNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Γ : E →L[ℝ] E} (hΓ_hs : Γ.IsHilbertSchmidt)
    (e : HilbertBasis ℕ ℝ E) (s : ℕ → ℝ) (heig : ∀ j, Γ (e j) = s j • e j) :
    ∑' j, s j ^ 2 = Γ.hilbertSchmidtNorm ^ 2 := by
  rw [← hΓ_hs.tsum_norm_sq_apply e]
  refine tsum_congr fun j ↦ ?_
  rw [heig j, norm_smul, Real.norm_eq_abs, e.orthonormal.1 j, mul_one, sq_abs]

private lemma map_rkhsTransformed_eq {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {P₀ : Measure Ω₀} {P : Measure Ω} {X₀ : Ω₀ → E} {ε₀ : Ω₀ → ℝ}
    {X : Ω → E} {ε : Ω → ℝ}
    (hX₀ : Measurable X₀) (hε₀ : AEStronglyMeasurable ε₀ P₀)
    (hX : Measurable X) (hε : Measurable ε)
    (hmap : P.map (fun ω ↦ (X ω, ε ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (L : E →L[ℝ] E) :
    P.map (fun ω ↦ (L (X ω), ε ω)) = P₀.map (fun ω₀ ↦ (L (X₀ ω₀), ε₀ ω₀)) := by
  have hcont : Continuous (Prod.map L (id : ℝ → ℝ)) := L.continuous.prodMap continuous_id
  have h1 : P.map (fun ω ↦ (L (X ω), ε ω)) =
      (P.map (fun ω ↦ (X ω, ε ω))).map (Prod.map L id) := by
    rw [Measure.map_map hcont.measurable (hX.prodMk hε)]; rfl
  have h2 : P₀.map (fun ω₀ ↦ (L (X₀ ω₀), ε₀ ω₀)) =
      (P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))).map (Prod.map L id) := by
    rw [AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable
      (hX₀.aemeasurable.prodMk hε₀.aemeasurable)]; rfl
  rw [h1, hmap, h2]

end PrivateHelpers

section L2UnitIccInstances

/-- Scoped Borel measurable space on `L²([0, 1])` for the RKHS regression model. -/
noncomputable scoped instance instMeasurableSpaceL2UnitIcc :
    MeasurableSpace (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  borel (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))

/-- Scoped `BorelSpace` instance matching `instMeasurableSpaceL2UnitIcc`. -/
scoped instance instBorelSpaceL2UnitIcc :
    BorelSpace (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) := ⟨rfl⟩

end L2UnitIccInstances

/-! ### 2. RKHS Regression Sample, Objective, and Variational Equivalence -/

section RKHSEstimator

/-- i.i.d. zero-mean functional linear regression sample in an RKHS `H` over `[0, 1]`:
$y_i = \langle X_i, J f_0 \rangle_{L^2([0,1])} + \epsilon_i$. -/
@[expose] def IsFLRRKHSSample {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    {n : ℕ} (P : Measure Ω)
    (X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (ε y : Fin n → Ω → ℝ) (f₀ : H) : Prop :=
  (∀ i, y i = fun ω ↦ ⟪X i ω, toL2UnitIccCLM H hcont f₀⟫_ℝ + ε i ω) ∧
    iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P ∧
    (∀ i, Measurable (X i)) ∧
    (∀ i, Measurable (ε i)) ∧
    (∀ i j, P.map (fun ω ↦ (X i ω, ε i ω)) = P.map (fun ω ↦ (X j ω, ε j ω)))

/-- Definitional characterization of `IsFLRRKHSSample`. -/
theorem isFLRRKHSSample_def {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    {n : ℕ} (P : Measure Ω)
    (X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (ε y : Fin n → Ω → ℝ) (f₀ : H) :
    IsFLRRKHSSample hcont P X ε y f₀ ↔
      (∀ i, y i = fun ω ↦ ⟪X i ω, toL2UnitIccCLM H hcont f₀⟫_ℝ + ε i ω) ∧
        iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P ∧
        (∀ i, Measurable (X i)) ∧
        (∀ i, Measurable (ε i)) ∧
        (∀ i j, P.map (fun ω ↦ (X i ω, ε i ω)) = P.map (fun ω ↦ (X j ω, ε j ω))) := Iff.rfl

@[simp, grind =]
theorem isFLRRKHSSample_iff {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    {n : ℕ} (P : Measure Ω)
    (X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (ε y : Fin n → Ω → ℝ) (f₀ : H) :
    IsFLRRKHSSample hcont P X ε y f₀ ↔
      (∀ i, y i = fun ω ↦ ⟪X i ω, toL2UnitIccCLM H hcont f₀⟫_ℝ + ε i ω) ∧
        iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P ∧
        (∀ i, Measurable (X i)) ∧
        (∀ i, Measurable (ε i)) ∧
        (∀ i j, P.map (fun ω ↦ (X i ω, ε i ω)) = P.map (fun ω ↦ (X j ω, ε j ω))) := Iff.rfl

/-- Penalized empirical adaptive Huber objective over an RKHS `H`:
$n^{-1} \sum_{i=1}^n H_\gamma(y_i - \langle X_i, J f \rangle_{L^2}) + \lambda \|f\|_H^2$. -/
@[expose] noncomputable def flrRKHSHuberObjective {Ω H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    {n : ℕ} (γ lam : ℝ)
    (X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (y : Fin n → Ω → ℝ) (ω : Ω) (f : H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, huberLoss γ (y i ω - ⟪X i ω, toL2UnitIccCLM H hcont f⟫_ℝ) +
    lam * ‖f‖ ^ 2

/-- Definitional formula for `flrRKHSHuberObjective`. -/
theorem flrRKHSHuberObjective_def {Ω H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    {n : ℕ} (γ lam : ℝ)
    (X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (y : Fin n → Ω → ℝ) (ω : Ω) (f : H) :
    flrRKHSHuberObjective hcont γ lam X y ω f =
      (n : ℝ)⁻¹ * ∑ i : Fin n, huberLoss γ (y i ω - ⟪X i ω, toL2UnitIccCLM H hcont f⟫_ℝ) +
        lam * ‖f‖ ^ 2 := rfl

private lemma flrRKHSHuberObjective_eq_huberEmpiricalObjective {Ω H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    {n : ℕ} (γ lam : ℝ)
    (X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (y : Fin n → Ω → ℝ) (ω : Ω) (f : H) :
    flrRKHSHuberObjective hcont γ lam X y ω f =
      huberEmpiricalObjective γ lam
        (fun i ↦ (toL2UnitIccCLM H hcont).adjoint (X i ω))
        (fun i ↦ y i ω) Finset.univ f := by
  rw [flrRKHSHuberObjective_def, huberEmpiricalObjective_def, Finset.card_univ, Fintype.card_fin]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]

/-- Penalized RKHS adaptive Huber estimator defined via the Hilbert
adjoint `(toL2UnitIccCLM H hcont).adjoint` on `H`. -/
@[expose] noncomputable def flrRKHSHuberEstimator {Ω H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    {n : ℕ} (γ lam : ℝ)
    (X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (y : Fin n → Ω → ℝ) (ω : Ω) : H :=
  huberEmpiricalMinimizer γ lam (fun i ↦ (toL2UnitIccCLM H hcont).adjoint (X i ω))
    (fun i ↦ y i ω) Finset.univ

/-- Definitional formula for `flrRKHSHuberEstimator`. -/
theorem flrRKHSHuberEstimator_def {Ω H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    {n : ℕ} (γ lam : ℝ)
    (X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (y : Fin n → Ω → ℝ) (ω : Ω) :
    flrRKHSHuberEstimator hcont γ lam X y ω =
      huberEmpiricalMinimizer γ lam (fun i ↦ (toL2UnitIccCLM H hcont).adjoint (X i ω))
        (fun i ↦ y i ω) Finset.univ := rfl

/-- `flrRKHSHuberEstimator` globally minimizes `flrRKHSHuberObjective` over `H` (`γ ≥ 0`, `λ > 0`).
-/
theorem flrRKHSHuberEstimator_spec {Ω H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    {n : ℕ} {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam)
    (X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (y : Fin n → Ω → ℝ) (ω : Ω) :
    IsMinOn (flrRKHSHuberObjective hcont γ lam X y ω) Set.univ
      (flrRKHSHuberEstimator hcont γ lam X y ω) := by
  intro f _
  change flrRKHSHuberObjective hcont γ lam X y ω (flrRKHSHuberEstimator hcont γ lam X y ω) ≤
    flrRKHSHuberObjective hcont γ lam X y ω f
  rw [flrRKHSHuberObjective_eq_huberEmpiricalObjective,
    flrRKHSHuberObjective_eq_huberEmpiricalObjective, flrRKHSHuberEstimator_def]
  exact huberEmpiricalMinimizer_spec hγ hlam _ _ Finset.univ (Set.mem_univ f)

/-- Uniqueness of the minimizer `flrRKHSHuberEstimator` of `flrRKHSHuberObjective` (`γ ≥ 0`,
`λ > 0`). -/
theorem flrRKHSHuberEstimator_unique {Ω H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    {n : ℕ} {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam)
    (X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (y : Fin n → Ω → ℝ) (ω : Ω) {f : H}
    (hf : IsMinOn (flrRKHSHuberObjective hcont γ lam X y ω) Set.univ f) :
    f = flrRKHSHuberEstimator hcont γ lam X y ω := by
  rw [flrRKHSHuberEstimator_def]
  refine huberEmpiricalMinimizer_unique hγ hlam _ _ Finset.univ fun g hg ↦ ?_
  simpa only [← flrRKHSHuberObjective_eq_huberEmpiricalObjective] using hf hg

/-- **Variational equivalence (, lines 575–579)**:
when `ker L_K = ⊥`, the RKHS estimator `f̂` is the image under `l2UnitIccEquivRKHS hkerL` of the
`L²([0, 1])` estimator `ĝ` computed on transformed predictors `L_K^{1/2} X_i`. -/
theorem flrRKHSHuberEstimator_eq_equiv_flrHuberEstimator {Ω H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    {hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2)}
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    {n : ℕ} {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam)
    (X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (y : Fin n → Ω → ℝ) (ω : Ω) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    flrRKHSHuberEstimator hcont γ lam X y ω =
      l2UnitIccEquivRKHS hkerL
        (flrHuberEstimator γ lam (fun i ω' ↦ LKh (X i ω')) y ω) := by
  intro LKh
  let Φ := l2UnitIccEquivRKHS hkerL
  have hobj (g : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
      flrRKHSHuberObjective hcont γ lam X y ω (Φ g) =
        huberEmpiricalObjective γ lam (fun i ↦ LKh (X i ω)) (fun i ↦ y i ω) Finset.univ g := by
    rw [flrRKHSHuberObjective_def, huberEmpiricalObjective_def, Finset.card_univ, Fintype.card_fin,
      norm_l2UnitIccEquivRKHS]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_toL2UnitIccCLM_l2UnitIccEquivRKHS hkerL (X i ω) g]
  have hmin : IsMinOn (flrRKHSHuberObjective hcont γ lam X y ω) Set.univ
      (Φ (flrHuberEstimator γ lam (fun i ω' ↦ LKh (X i ω')) y ω)) := by
    intro f _
    change flrRKHSHuberObjective hcont γ lam X y ω
        (Φ (flrHuberEstimator γ lam (fun i ω' ↦ LKh (X i ω')) y ω)) ≤
      flrRKHSHuberObjective hcont γ lam X y ω f
    rw [← Φ.apply_symm_apply f, hobj, hobj]
    exact huberEmpiricalMinimizer_spec hγ hlam (fun i ↦ LKh (X i ω)) (fun i ↦ y i ω)
      Finset.univ (Set.mem_univ _)
  exact (flrRKHSHuberEstimator_unique hcont hγ hlam X y ω hmin).symm

end RKHSEstimator

/-! ### 3. Covariance Transformation, Unified Error Identity, and Assumption Transfers -/

section CovarianceAndTransfers

/-- **Covariance operator transformation (`manuscript.tex:581`)**:
for centered `X₀ ∈ L²`, `Γ_K := E[(L_K^{1/2} X₀) ⊗ (L_K^{1/2} X₀)] = L_K^{1/2} Γ L_K^{1/2}`. -/
theorem centeredCovarianceOperator_rkhsTransformed_eq {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀]
    {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
    (hX : MemLp X₀ 2 P₀) (hmean : ∫ ω, X₀ ω ∂P₀ = 0) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    centeredCovarianceOperator (P₀.map (fun ω ↦ LKh (X₀ ω))) =
      LKh.comp ((centeredCovarianceOperator (P₀.map X₀)).comp LKh) := by
  intro LKh
  have : SecondCountableTopology (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    secondCountable_l2UnitIcc
  have hX_K : MemLp (fun ω ↦ LKh (X₀ ω)) 2 P₀ := memLp_clm_comp hX LKh
  have hmean_K : ∫ ω, LKh (X₀ ω) ∂P₀ = 0 := by
    rw [LKh.integral_comp_comm (hX.integrable (by norm_num)), hmean, map_zero]
  have hsa : LKh.adjoint = LKh := ContinuousLinearMap.adjoint_cfcSqrt _
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [inner_centeredCovarianceOperator_map_eq_integral hX_K hmean_K u v]
  have hpt (ω : Ω₀) :
      ⟪LKh (X₀ ω), u⟫_ℝ * ⟪LKh (X₀ ω), v⟫_ℝ = ⟪X₀ ω, LKh u⟫_ℝ * ⟪X₀ ω, LKh v⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right LKh,
      ← ContinuousLinearMap.adjoint_inner_right LKh, hsa]
  simp_rw [hpt]
  rw [← inner_centeredCovarianceOperator_map_eq_integral hX hmean (LKh u) (LKh v)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left LKh, hsa]

/-- **Unified RKHS error norm identity (`manuscript.tex:581–585`)**:
for `f = Φ g` and `f₀ = Φ g₀`,
`‖(Γ_K + λ I)^{1/2}(g - g₀)‖² = ‖Γ^{1/2}(J f - J f₀)‖² + λ ‖f - f₀‖_H²`. -/
theorem rkhs_error_norm_sq_eq {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    {hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2)}
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀]
    {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
    (hX : MemLp X₀ 2 P₀) (hmean : ∫ ω, X₀ ω ∂P₀ = 0) {lam : ℝ} (hlam : 0 ≤ lam)
    (g g₀ : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    let f := l2UnitIccEquivRKHS hkerL g
    let f₀ := l2UnitIccEquivRKHS hkerL g₀
    let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦ LKh (X₀ ω)))
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    ‖CFC.sqrt (Γ_K + lam • (1 : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))) (g - g₀)‖ ^ 2 =
      ‖CFC.sqrt Γ (toL2UnitIccCLM H hcont f - toL2UnitIccCLM H hcont f₀)‖ ^ 2 +
        lam * ‖f - f₀‖ ^ 2 := by
  intro LKh f f₀ Γ_K Γ
  have hΓ_nn := centeredCovarianceOperator_nonneg P₀ X₀
  have hΓK_nn := centeredCovarianceOperator_nonneg P₀ (fun ω ↦ LKh (X₀ ω))
  have hcov : Γ_K = LKh.comp (Γ.comp LKh) :=
    centeredCovarianceOperator_rkhsTransformed_eq hcont hX hmean
  dsimp only [Γ_K, Γ] at hcov
  have hsa : LKh.adjoint = LKh := ContinuousLinearMap.adjoint_cfcSqrt _
  have hnorm_f : ‖f - f₀‖ = ‖g - g₀‖ := by
    dsimp only [f, f₀]; rw [← map_sub, norm_l2UnitIccEquivRKHS]
  have hJ : toL2UnitIccCLM H hcont f - toL2UnitIccCLM H hcont f₀ = LKh (g - g₀) := by
    dsimp only [f, f₀]
    rw [toL2UnitIccCLM_l2UnitIccEquivRKHS_apply, toL2UnitIccCLM_l2UnitIccEquivRKHS_apply,
      map_sub]
  rw [ContinuousLinearMap.norm_sq_cfcSqrt_add_smul_one hΓK_nn hlam (g - g₀),
    ← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt hΓK_nn,
    hcov, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left LKh, hsa,
    ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt hΓ_nn, real_inner_self_eq_norm_sq, hJ,
    hnorm_f]

/-- Symmetric RKHS error norm identity indexed directly by `f f₀ : H` with `g := Φ.symm f` and
`g₀ := Φ.symm f₀`. -/
theorem rkhs_error_norm_sq_symm_eq {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    {hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2)}
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀]
    {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
    (hX : MemLp X₀ 2 P₀) (hmean : ∫ ω, X₀ ω ∂P₀ = 0) {lam : ℝ} (hlam : 0 ≤ lam) (f f₀ : H) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    let Φ := l2UnitIccEquivRKHS hkerL
    let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦ LKh (X₀ ω)))
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    ‖CFC.sqrt (Γ_K + lam • (1 : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))) (Φ.symm f - Φ.symm f₀)‖ ^ 2 =
      ‖CFC.sqrt Γ (toL2UnitIccCLM H hcont f - toL2UnitIccCLM H hcont f₀)‖ ^ 2 +
        lam * ‖f - f₀‖ ^ 2 := by
  intro LKh Φ Γ_K Γ
  have h := rkhs_error_norm_sq_eq hkerL hX hmean hlam (Φ.symm f) (Φ.symm f₀)
  dsimp only [Φ, Γ_K, Γ, LKh] at h ⊢
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h

/-- Transfer of `IsFLRRKHSSample` under `L_K^{1/2}` to `IsFLRSample` on `L²([0, 1])` with target
`g₀ = (l2UnitIccEquivRKHS hkerL).symm f₀`. -/
theorem isFLRSample_rkhsTransformed {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    {hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2)}
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    {n : ℕ} {P : Measure Ω}
    {X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
    {ε y : Fin n → Ω → ℝ} {f₀ : H} (hS : IsFLRRKHSSample hcont P X ε y f₀) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    IsFLRSample P (fun i ω ↦ LKh (X i ω)) ε y ((l2UnitIccEquivRKHS hkerL).symm f₀) := by
  intro LKh
  rcases hS with ⟨hy, hind, hXm, hεm, hmarg⟩
  have hcont_map : Continuous (Prod.map LKh (id : ℝ → ℝ)) := LKh.continuous.prodMap continuous_id
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ LKh.continuous.measurable.comp (hXm i), hεm, fun i j ↦ ?_⟩
  · ext ω
    rw [hy i]
    dsimp only
    conv_lhs =>
      rw [← (l2UnitIccEquivRKHS hkerL).apply_symm_apply f₀,
        inner_toL2UnitIccCLM_l2UnitIccEquivRKHS hkerL (X i ω), real_inner_comm]
  · exact hind.comp (fun _ p ↦ (LKh p.1, p.2)) fun _ ↦ hcont_map.measurable
  · have hm (k : Fin n) : P.map (fun ω ↦ (LKh (X k ω), ε k ω)) =
        (P.map (fun ω ↦ (X k ω, ε k ω))).map (Prod.map LKh id) := by
      rw [Measure.map_map hcont_map.measurable ((hXm k).prodMk (hεm k))]; rfl
    rw [hm i, hm j, hmarg i j]

/-- Transfer of Assumption (A) under `L_K^{1/2}` when `ker L_K = ⊥`. -/
theorem isFLRAssumpA_rkhsTransformed {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    {hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2)}
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀]
    {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))} {C_A : ℝ}
    (hA : IsFLRAssumpA P₀ X₀ C_A) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    IsFLRAssumpA P₀ (fun ω ↦ LKh (X₀ ω)) C_A := by
  intro LKh
  have : SecondCountableTopology (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    secondCountable_l2UnitIcc
  have hX₂ := hA.memLp_two
  have hsa : LKh.adjoint = LKh := ContinuousLinearMap.adjoint_cfcSqrt _
  have hinj : Function.Injective LKh := injective_cfcSqrt_integralOpUnitIcc hcont hkerL
  have hcov := centeredCovarianceOperator_rkhsTransformed_eq hcont hX₂ hA.2.2.1
  have hΓ_nn := centeredCovarianceOperator_nonneg P₀ X₀
  refine ⟨hA.1, memLp_clm_comp hA.2.1 LKh, ?_, ?_, fun f ↦ ?_⟩
  · rw [LKh.integral_comp_comm (hX₂.integrable (by norm_num)), hA.2.2.1, map_zero]
  · rw [hcov, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply] at hu
    have hinner : ⟪centeredCovarianceOperator (P₀.map X₀) (LKh u), LKh u⟫_ℝ = 0 := by
      have h0 : ⟪LKh (centeredCovarianceOperator (P₀.map X₀) (LKh u)), u⟫_ℝ = 0 := by
        rw [hu, inner_zero_left]
      rwa [← ContinuousLinearMap.adjoint_inner_right LKh, hsa] at h0
    rw [real_inner_comm, ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt hΓ_nn,
      real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hinner
    have hΓu : centeredCovarianceOperator (P₀.map X₀) (LKh u) = 0 := by
      rw [← ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hΓ_nn, ContinuousLinearMap.comp_apply,
        hinner, map_zero]
    have hmem : LKh u ∈ (⊥ : Submodule ℝ _) := hA.2.2.2.1 ▸ (LinearMap.mem_ker.mpr hΓu)
    rw [Submodule.mem_bot] at hmem
    exact hinj (hmem.trans (map_zero LKh).symm)
  · have hpt (ω : Ω₀) : ⟪LKh (X₀ ω), f⟫_ℝ = ⟪X₀ ω, LKh f⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right LKh, hsa]
    simp_rw [hpt]
    exact hA.2.2.2.2 (LKh f)

/-- Transfer of Assumption (D) under `L_K^{1/2}` when `ker L_K = ⊥`, via `PolishSpace` and
`Continuous.measurableEmbedding` on `L²([0, 1])`. -/
theorem isFLRAssumpD_rkhsTransformed {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    {hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2)}
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    {P₀ : Measure Ω₀} {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
    {ε₀ : Ω₀ → ℝ} {κ v_κ : ℝ} (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    IsFLRAssumpD P₀ (fun ω ↦ LKh (X₀ ω)) ε₀ κ v_κ := by
  intro LKh
  have : PolishSpace (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) := polishSpace_l2UnitIcc
  have hemb : MeasurableEmbedding LKh :=
    LKh.continuous.measurableEmbedding (injective_cfcSqrt_integralOpUnitIcc hcont hkerL)
  have hcomap : MeasurableSpace.comap (fun ω ↦ LKh (X₀ ω)) inferInstance =
      MeasurableSpace.comap X₀ inferInstance := by
    refine le_antisymm ?_ ?_
    · rw [← Function.comp_def LKh X₀, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono LKh.continuous.measurable.comap_le
    · intro s ⟨U, hU, hs⟩
      refine ⟨LKh '' U, hemb.measurableSet_image.mpr hU, ?_⟩
      ext ω
      simp only [← hs, Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ hemb.injective heq ▸ hu, fun h ↦ ⟨X₀ ω, h, rfl⟩⟩
  rcases hD with ⟨hκ, hv, hX₀, hint, hint_rpow, hce0, hce_rpow⟩
  refine ⟨hκ, hv, LKh.continuous.measurable.comp hX₀, hint, hint_rpow, ?_, ?_⟩ <;>
    simpa only [hcomap]

/-- Transfer of Gaussianity under `L_K^{1/2}`. -/
theorem hasGaussianLaw_rkhsTransformed {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    {P₀ : Measure Ω₀} {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
    (hX₀ : HasGaussianLaw X₀ P₀) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    HasGaussianLaw (fun ω ↦ LKh (X₀ ω)) P₀ :=
  hX₀.map_fun _

/-- Zero-mean preservation under `L_K^{1/2}`. -/
theorem integral_rkhsTransformed_eq_zero {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))
    {P₀ : Measure Ω₀} {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
    (hInt : Integrable X₀ P₀) (hmean : ∫ ω, X₀ ω ∂P₀ = 0) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    ∫ ω, LKh (X₀ ω) ∂P₀ = 0 := by
  intro LKh
  rw [LKh.integral_comp_comm hInt, hmean, map_zero]

end CovarianceAndTransfers

/-! ### 4. RKHS Convergence Theorems -/

section RKHSMainTheorems


private lemma rkhs_norm_split {a b lam R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 0 < lam)
    (hR : 0 ≤ R) (hsq : a ^ 2 + lam * b ^ 2 ≤ R ^ 2) :
    a ≤ R ∧ b ≤ R / Real.sqrt lam := by
  have ha_le : a ≤ R := (sq_le_sq₀ ha hR).mp (by nlinarith [sq_nonneg b])
  have hsqrt_lam : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hb_sq : (Real.sqrt lam * b) ^ 2 ≤ R ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam.le]
    nlinarith [sq_nonneg a]
  have hb_le : b ≤ R / Real.sqrt lam :=
    (le_div_iff₀' hsqrt_lam).mpr ((sq_le_sq₀ (mul_nonneg hsqrt_lam.le hb) hR).mp hb_sq)
  exact ⟨ha_le, hb_le⟩

private lemma rkhs_prob_transfer {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    {hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2)}
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {P : Measure Ω} [IsFiniteMeasure P]
    {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))} {C_A : ℝ}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    {n : ℕ} {γ lam R δ : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) (hR : 0 ≤ R)
    (X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (y : Fin n → Ω → ℝ) (f₀ : H)
    (hle : 1 - δ ≤ P.real {ω |
      ‖CFC.sqrt (centeredCovarianceOperator (P₀.map (fun ω₀ ↦
          CFC.sqrt (integralOpUnitIcc H hcont) (X₀ ω₀))) +
          lam • (1 : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
            Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))))
          (flrHuberEstimator γ lam (fun i ω' ↦ CFC.sqrt (integralOpUnitIcc H hcont) (X i ω'))
            y ω - (l2UnitIccEquivRKHS hkerL).symm f₀)‖ ≤ R})
    (hlt : P.real {ω |
      R < ‖CFC.sqrt (centeredCovarianceOperator (P₀.map (fun ω₀ ↦
          CFC.sqrt (integralOpUnitIcc H hcont) (X₀ ω₀))) +
          lam • (1 : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
            Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))))
          (flrHuberEstimator γ lam (fun i ω' ↦ CFC.sqrt (integralOpUnitIcc H hcont) (X i ω'))
            y ω - (l2UnitIccEquivRKHS hkerL).symm f₀)‖} < δ) :
    1 - δ ≤ P.real {ω |
        ‖CFC.sqrt (centeredCovarianceOperator (P₀.map X₀))
          (toL2UnitIccCLM H hcont (flrRKHSHuberEstimator hcont γ lam X y ω) -
            toL2UnitIccCLM H hcont f₀)‖ ^ 2 +
          lam * ‖flrRKHSHuberEstimator hcont γ lam X y ω - f₀‖ ^ 2 ≤ R ^ 2 ∧
        ‖CFC.sqrt (centeredCovarianceOperator (P₀.map X₀))
          (toL2UnitIccCLM H hcont (flrRKHSHuberEstimator hcont γ lam X y ω) -
            toL2UnitIccCLM H hcont f₀)‖ ≤ R ∧
        ‖flrRKHSHuberEstimator hcont γ lam X y ω - f₀‖ ≤ R / Real.sqrt lam} ∧
      P.real {ω |
        R ^ 2 < ‖CFC.sqrt (centeredCovarianceOperator (P₀.map X₀))
          (toL2UnitIccCLM H hcont (flrRKHSHuberEstimator hcont γ lam X y ω) -
            toL2UnitIccCLM H hcont f₀)‖ ^ 2 +
          lam * ‖flrRKHSHuberEstimator hcont γ lam X y ω - f₀‖ ^ 2 ∨
        R < ‖CFC.sqrt (centeredCovarianceOperator (P₀.map X₀))
          (toL2UnitIccCLM H hcont (flrRKHSHuberEstimator hcont γ lam X y ω) -
            toL2UnitIccCLM H hcont f₀)‖ ∨
        R / Real.sqrt lam < ‖flrRKHSHuberEstimator hcont γ lam X y ω - f₀‖} < δ := by
  let Γ := centeredCovarianceOperator (P₀.map X₀)
  let J := toL2UnitIccCLM H hcont
  let fhat := flrRKHSHuberEstimator hcont γ lam X y
  let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
  let Φ := l2UnitIccEquivRKHS hkerL
  have himp (ω : Ω)
      (hω : ‖CFC.sqrt (centeredCovarianceOperator (P₀.map (fun ω₀ ↦ LKh (X₀ ω₀))) +
          lam • (1 : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
            Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))))
          (flrHuberEstimator γ lam (fun i ω' ↦ LKh (X i ω')) y ω - Φ.symm f₀)‖ ≤ R) :
      ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ^ 2 + lam * ‖fhat ω - f₀‖ ^ 2 ≤ R ^ 2 ∧
        ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ≤ R ∧
        ‖fhat ω - f₀‖ ≤ R / Real.sqrt lam := by
    have heq : fhat ω = Φ (flrHuberEstimator γ lam (fun i ω' ↦ LKh (X i ω')) y ω) :=
      flrRKHSHuberEstimator_eq_equiv_flrHuberEstimator hkerL hγ hlam X y ω
    have hsq : ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ^ 2 + lam * ‖fhat ω - f₀‖ ^ 2 ≤ R ^ 2 := by
      have hid := rkhs_error_norm_sq_symm_eq hkerL hA.memLp_two hA.2.2.1 hlam.le (fhat ω) f₀
      dsimp only at hid
      have hsymm : Φ.symm (fhat ω) = flrHuberEstimator γ lam (fun i ω' ↦ LKh (X i ω')) y ω := by
        rw [heq, LinearIsometryEquiv.symm_apply_apply]
      rw [hsymm] at hid
      dsimp only [J, Γ, LKh, Φ] at hω ⊢
      rw [← hid]
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    exact ⟨hsq, rkhs_norm_split (norm_nonneg _) (norm_nonneg _) hlam hR hsq⟩
  refine ⟨hle.trans (measureReal_mono himp (measure_ne_top P _)),
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans_lt hlt⟩
  by_contra hnot
  rcases himp ω (le_of_not_gt hnot) with ⟨h1, h2, h3⟩
  rcases hω with hω1 | hω2 | hω3 <;> linarith

/-- **RKHS Theorem 1, Part 1 (finite-sample fixed-`δ` bound, )**:
under `(A)` for `X₀`, `(B)` for `(Γ_K, Φ.symm f₀)`, `(D)` for `(X₀, ε₀)`, and the rate/threshold
conditions on `Γ_K`, with probability at least `1 - δ` we simultaneously have the combined
identity bound `‖Γ^{1/2}(J f̂ - J f₀)‖² + λ ‖f̂ - f₀‖_H² ≤ (C(δ) ω_{n,K})²`, prediction bound
`‖Γ^{1/2}(J f̂ - J f₀)‖ ≤ C(δ) ω_{n,K}`, and RKHS-norm bound
`‖f̂ - f₀‖_H ≤ C(δ) (ω_{n,K} / √λ)`. -/
theorem thm_rkhs_part1_finite {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    {hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2)}
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))} {ε₀ : Ω₀ → ℝ}
    {C_A r C_B κ v_κ lam γ δ : ℝ} {n : ℕ}
    {X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
    {ε y : Fin n → Ω → ℝ} {f₀ : H}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB
      (centeredCovarianceOperator (P₀.map (fun ω ↦ CFC.sqrt (integralOpUnitIcc H hcont)
        (X₀ ω))))
      ((l2UnitIccEquivRKHS hkerL).symm f₀) r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ)
    (hS : IsFLRRKHSSample hcont P X ε y f₀)
    (hmap : ∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hn : 0 < n) (hlam : 0 < lam) (hδ₀ : 0 < δ)
    (hγ_mom : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hγ_rate :
      let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦
        CFC.sqrt (integralOpUnitIcc H hcont) (X₀ ω)))
      flrMainPart1Const C_A C_B r ‖Γ_K‖ δ * flrRate Γ_K n lam γ κ v_κ r ≤ γ)
    (heps :
      let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦
        CFC.sqrt (integralOpUnitIcc H hcont) (X₀ ω)))
      Γ_K.effectiveDimension lam / ((n : ℝ) * lam) ≤
        flrMainPart1Eps C_A ‖Γ_K‖ Γ_K.operatorTrace δ) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦ LKh (X₀ ω)))
    let C := flrMainPart1Const C_A C_B r ‖Γ_K‖ δ
    let ω_nK := flrRate Γ_K n lam γ κ v_κ r
    let J := toL2UnitIccCLM H hcont
    let fhat := flrRKHSHuberEstimator hcont γ lam X y
    1 - δ ≤ P.real {ω |
        ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ^ 2 + lam * ‖fhat ω - f₀‖ ^ 2 ≤ (C * ω_nK) ^ 2 ∧
        ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ≤ C * ω_nK ∧
        ‖fhat ω - f₀‖ ≤ C * (ω_nK / Real.sqrt lam)} ∧
      P.real {ω |
        (C * ω_nK) ^ 2 < ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ^ 2 + lam * ‖fhat ω - f₀‖ ^ 2 ∨
        C * ω_nK < ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ∨
        C * (ω_nK / Real.sqrt lam) < ‖fhat ω - f₀‖} < δ := by
  intro LKh Γ Γ_K C ω_nK J fhat
  have : SecondCountableTopology (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    secondCountable_l2UnitIcc
  have hA_K := isFLRAssumpA_rkhsTransformed hkerL hA
  have hD_K := isFLRAssumpD_rkhsTransformed hkerL hD
  have hS_K := isFLRSample_rkhsTransformed hkerL hS
  have hvκ_pos : 0 < v_κ := ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1
  have hv_pos := flrMomentBound_pos (κ := κ) hvκ_pos
  have hγ_pos : 0 < γ := lt_of_lt_of_le
    (mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) hv_pos) _)) hγ_mom
  have hC_pos := flrMainPart1Const_pos hA.1 C_B r ‖Γ_K‖ δ
  have hω_pos := flrRate_pos (κ := κ) Γ_K n r hlam hγ_pos.le hvκ_pos.le
  have hR_nn : 0 ≤ C * ω_nK := mul_nonneg hC_pos.le hω_pos.le
  have hmap_K : ∀ i : Fin n,
      P.map (fun ω ↦ (LKh (X i ω), ε i ω)) = P₀.map (fun ω₀ ↦ (LKh (X₀ ω₀), ε₀ ω₀)) := fun i ↦
    map_rkhsTransformed_eq hD.2.2.1 hD.2.2.2.1.aestronglyMeasurable (hS.2.2.1 i) (hS.2.2.2.1 i)
      (hmap i) LKh
  obtain ⟨hle, hlt⟩ := thm_mainflr_part1_finite hA_K hB hD_K hS_K hmap_K hn hlam hδ₀ hγ_mom
    hγ_rate heps
  simpa only [mul_div_assoc'] using
    rkhs_prob_transfer hkerL hA hγ_pos.le hlam hR_nn X y f₀ hle hlt

/-- **RKHS Theorem 1, Part 1 (asymptotic `O_p(ω_{n,K})` rate, )**:
there exists a universal constant `C₀ > 0` (independent of `δ`, sample spaces, and tuning
sequences) such that under Assumptions (A) for `X₀`, (B) for `(Γ_K, Φ.symm f₀)`, (D),
`∀ᶠ n, C₀ * ω_{n,K} ≤ γ_n`, and `N_K(λ_n)/(n λ_n) → 0`, both the prediction error
`‖Γ^{1/2}(J f̂ - J f₀)‖` and RKHS error `‖f̂ - f₀‖_H` achieve `O_p(ω_{n,K})` and
`O_p(ω_{n,K} / √λ_n)`. -/
theorem thm_rkhs_part1 {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    {hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2)}
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))} {ε₀ : Ω₀ → ℝ}
    {C_A r C_B κ v_κ : ℝ} {f₀ : H}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB
      (centeredCovarianceOperator (P₀.map (fun ω ↦ CFC.sqrt (integralOpUnitIcc H hcont)
        (X₀ ω))))
      ((l2UnitIccEquivRKHS hkerL).symm f₀) r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦ LKh (X₀ ω)))
    let J := toL2UnitIccCLM H hcont
    ∃ C₀ > 0,
      ∀ {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
        (P_n : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P_n n)]
        (X_n : ∀ n, Fin n → Ωs n → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (ε_n y_n : ∀ n, Fin n → Ωs n → ℝ) (lam γ : ℕ → ℝ),
        (∀ᶠ n in atTop, IsFLRRKHSSample hcont (P_n n) (X_n n) (ε_n n) (y_n n) f₀) →
        (∀ᶠ n in atTop, ∀ i : Fin n,
          (P_n n).map (fun ω ↦ (X_n n i ω, ε_n n i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))) →
        (∀ᶠ n in atTop, 0 < lam n) →
        (∀ᶠ n in atTop,
          2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ n) →
        (∀ᶠ n in atTop, C₀ * flrRate Γ_K n (lam n) (γ n) κ v_κ r ≤ γ n) →
        Tendsto (fun n ↦ Γ_K.effectiveDimension (lam n) / ((n : ℝ) * lam n)) atTop (𝓝 0) →
        ∀ δ : ℝ, 0 < δ → δ < 1 →
          ∃ C > 0, ∀ᶠ n in atTop,
            let ω_nK := flrRate Γ_K n (lam n) (γ n) κ v_κ r
            let fhat := flrRKHSHuberEstimator hcont (γ n) (lam n) (X_n n) (y_n n)
            1 - δ ≤ (P_n n).real {ω |
                ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ^ 2 + lam n * ‖fhat ω - f₀‖ ^ 2 ≤
                  (C * ω_nK) ^ 2 ∧
                ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ≤ C * ω_nK ∧
                ‖fhat ω - f₀‖ ≤ C * (ω_nK / Real.sqrt (lam n))} ∧
              (P_n n).real {ω |
                (C * ω_nK) ^ 2 <
                  ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ^ 2 + lam n * ‖fhat ω - f₀‖ ^ 2 ∨
                C * ω_nK < ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ∨
                C * (ω_nK / Real.sqrt (lam n)) < ‖fhat ω - f₀‖} < δ := by
  intro LKh Γ Γ_K J
  have : SecondCountableTopology (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    secondCountable_l2UnitIcc
  have hA_K := isFLRAssumpA_rkhsTransformed hkerL hA
  have hD_K := isFLRAssumpD_rkhsTransformed hkerL hD
  obtain ⟨C₀, hC₀, hpart1⟩ := thm_mainflr_part1 hA_K hB hD_K
  refine ⟨C₀, hC₀, ?_⟩
  intro Ωs _ P_n _ X_n ε_n y_n lam γ hS hmap hlam hγ_mom hγ_rate heff_tendsto δ hδ₀ hδ₁
  dsimp only [Γ_K, LKh] at hγ_rate heff_tendsto
  have hS_K : ∀ᶠ n in atTop,
      IsFLRSample (P_n n) (fun i ω ↦ LKh (X_n n i ω)) (ε_n n) (y_n n)
        ((l2UnitIccEquivRKHS hkerL).symm f₀) :=
    hS.mono fun _ hSn ↦ isFLRSample_rkhsTransformed hkerL hSn
  have hmap_K : ∀ᶠ n in atTop, ∀ i : Fin n,
      (P_n n).map (fun ω ↦ (LKh (X_n n i ω), ε_n n i ω)) =
        P₀.map (fun ω₀ ↦ (LKh (X₀ ω₀), ε₀ ω₀)) := by
    filter_upwards [hS, hmap] with n hSn hmapn i
    exact map_rkhsTransformed_eq hD.2.2.1 hD.2.2.2.1.aestronglyMeasurable
      (hSn.2.2.1 i) (hSn.2.2.2.1 i) (hmapn i) LKh
  obtain ⟨C, hC_pos, hfin⟩ := hpart1 P_n (fun n i ω ↦ LKh (X_n n i ω)) ε_n y_n lam γ
    hS_K hmap_K hlam hγ_mom hγ_rate heff_tendsto δ hδ₀ hδ₁
  refine ⟨C, hC_pos, ?_⟩
  have hvκ_pos : 0 < v_κ := ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1
  have hv_pos := flrMomentBound_pos (κ := κ) hvκ_pos
  filter_upwards [hfin, hlam, hγ_mom] with n ⟨hle, hlt⟩ hlamn hγn
  have hγ_pos : 0 < γ n := lt_of_lt_of_le
    (mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) hv_pos) _)) hγn
  let ω_nK := flrRate Γ_K n (lam n) (γ n) κ v_κ r
  have hω_pos := flrRate_pos (κ := κ) Γ_K n r hlamn hγ_pos.le hvκ_pos.le
  have hR_nn : 0 ≤ C * ω_nK := mul_nonneg hC_pos.le hω_pos.le
  simpa only [mul_div_assoc'] using
    rkhs_prob_transfer hkerL hA hγ_pos.le hlamn hR_nn (X_n n) (y_n n) f₀ hle hlt

/-- **RKHS Theorem 1, Part 2 (explicit-constant exponential tail bound, )**:
under `(A)` for `X₀`, `(B)` for `(Γ_K, Φ.symm f₀)`, `(D)` for `(X₀, ε₀)`, and `(E)` for
`(L_K^{1/2} X₀, e_K, s_K, K)`, with probability at least `1 - δ` we obtain factor-`1` bounds for
both the prediction error `‖Γ^{1/2}(J f̂ - J f₀)‖ ≤ R` and the RKHS error
`‖f̂ - f₀‖_H ≤ R / √λ`. -/
theorem thm_rkhs_part2_finite {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    {hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2)}
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))} {ε₀ : Ω₀ → ℝ}
    {X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
    {ε y : Fin n → Ω → ℝ} {f₀ : H}
    {C_A C_B κ v_κ C_hi r lam γ δ : ℝ}
    {e_K : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))}
    {s_K : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB
      (centeredCovarianceOperator (P₀.map (fun ω ↦ CFC.sqrt (integralOpUnitIcc H hcont)
        (X₀ ω))))
      ((l2UnitIccEquivRKHS hkerL).symm f₀) r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ)
    (hE : IsFLRAssumpE P₀ (fun ω ↦ CFC.sqrt (integralOpUnitIcc H hcont) (X₀ ω)) e_K s_K K)
    (hS : IsFLRRKHSSample hcont P X ε y f₀)
    (hmap : ∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hn : 2 ≤ n) (hlam : 0 < lam) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_min : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hγ_lo :
      let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦
        CFC.sqrt (integralOpUnitIcc H hcont) (X₀ ω)))
      flrMainPart2Const C_A C_B K κ v_κ C_hi r ‖Γ_K‖ Γ_K.operatorTrace (∑' j, s_K j ^ 2) *
        flrRate Γ_K n lam γ κ v_κ r * Real.log ((n : ℝ) / δ) ≤ γ)
    (hγ_hi : γ ≤ C_hi * (n : ℝ) ^ ((1 + κ)⁻¹))
    (heps :
      let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦
        CFC.sqrt (integralOpUnitIcc H hcont) (X₀ ω)))
      Γ_K.effectiveDimension lam / ((n : ℝ) * lam) * Real.log ((n : ℝ) / δ) ^ 2 ≤
        flrMainPart2Eps C_A K ‖Γ_K‖ Γ_K.operatorTrace (∑' j, s_K j ^ 2)) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦ LKh (X₀ ω)))
    let R := flrMainPart2Upper C_A C_B K κ v_κ C_hi r ‖Γ_K‖ Γ_K.operatorTrace (∑' j, s_K j ^ 2) *
      flrRate Γ_K n lam γ κ v_κ r * Real.log ((n : ℝ) / δ)
    let J := toL2UnitIccCLM H hcont
    let fhat := flrRKHSHuberEstimator hcont γ lam X y
    1 - δ ≤ P.real {ω |
        ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ^ 2 + lam * ‖fhat ω - f₀‖ ^ 2 ≤ R ^ 2 ∧
        ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ≤ R ∧
        ‖fhat ω - f₀‖ ≤ R / Real.sqrt lam} ∧
      P.real {ω |
        R ^ 2 < ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ^ 2 + lam * ‖fhat ω - f₀‖ ^ 2 ∨
        R < ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ∨
        R / Real.sqrt lam < ‖fhat ω - f₀‖} < δ := by
  intro LKh Γ Γ_K R J fhat
  have : SecondCountableTopology (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    secondCountable_l2UnitIcc
  have hA_K := isFLRAssumpA_rkhsTransformed hkerL hA
  have hD_K := isFLRAssumpD_rkhsTransformed hkerL hD
  have hS_K := isFLRSample_rkhsTransformed hkerL hS
  have hvκ_pos : 0 < v_κ := ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1
  have hv_pos := flrMomentBound_pos (κ := κ) hvκ_pos
  have hγ_pos : 0 < γ := lt_of_lt_of_le (mul_pos two_pos
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) hv_pos) _)) hγ_min
  have hR_nn : 0 ≤ R := by
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
    exact mul_nonneg (mul_nonneg (flrMainPart2Upper_pos ..).le
      (flrRate_nonneg Γ_K n lam γ κ v_κ r hlam.le hγ_pos.le hvκ_pos.le)) hlog_nn
  have hmap_K : ∀ i : Fin n,
      P.map (fun ω ↦ (LKh (X i ω), ε i ω)) = P₀.map (fun ω₀ ↦ (LKh (X₀ ω₀), ε₀ ω₀)) := fun i ↦
    map_rkhsTransformed_eq hD.2.2.1 hD.2.2.2.1.aestronglyMeasurable (hS.2.2.1 i) (hS.2.2.2.1 i)
      (hmap i) LKh
  obtain ⟨hle, hlt⟩ := thm_mainflr_part2_finite hA_K hB hD_K hE hS_K hmap_K hn hlam hδ₀ hδ₁
    hγ_min hγ_lo hγ_hi heps
  exact rkhs_prob_transfer hkerL hA hγ_pos.le hlam hR_nn X y f₀ hle hlt

/-- **RKHS Theorem 1, Part 2 (existential-constant form, )**:
for every `C_hi > 0`, there exist `C_lo > 0` and `eps > 0` such that the exponential tail bound for
both prediction error `‖Γ^{1/2}(J f̂ - J f₀)‖` and RKHS error `‖f̂ - f₀‖_H` holds with
probability at least `1 - δ`. -/
theorem thm_rkhs_part2 {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    {hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2)}
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))} {ε₀ : Ω₀ → ℝ} {f₀ : H}
    {C_A C_B κ v_κ r : ℝ}
    {e_K : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))}
    {s_K : ℕ → ℝ} {K : ℝ≥0}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB
      (centeredCovarianceOperator (P₀.map (fun ω ↦ CFC.sqrt (integralOpUnitIcc H hcont)
        (X₀ ω))))
      ((l2UnitIccEquivRKHS hkerL).symm f₀) r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ)
    (hE : IsFLRAssumpE P₀ (fun ω ↦ CFC.sqrt (integralOpUnitIcc H hcont) (X₀ ω)) e_K s_K K)
    {C_hi : ℝ} (_hChi : 0 < C_hi) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦ LKh (X₀ ω)))
    let J := toL2UnitIccCLM H hcont
    ∃ C_lo > 0, ∃ eps > 0,
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
        {n : ℕ} {X : Fin n → Ω' → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
        {ε y : Fin n → Ω' → ℝ} {lam γ δ : ℝ},
        2 ≤ n → 0 < lam → 0 < δ → δ < 1 →
        IsFLRRKHSSample hcont P X ε y f₀ →
        (∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))) →
        2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ →
        C_lo * flrRate Γ_K n lam γ κ v_κ r * Real.log ((n : ℝ) / δ) ≤ γ →
        γ ≤ C_hi * (n : ℝ) ^ ((1 + κ)⁻¹) →
        Γ_K.effectiveDimension lam / ((n : ℝ) * lam) * Real.log ((n : ℝ) / δ) ^ 2 ≤ eps →
        let R := C_lo * flrRate Γ_K n lam γ κ v_κ r * Real.log ((n : ℝ) / δ)
        1 - δ ≤ P.real {ω |
            ‖CFC.sqrt Γ (J (flrRKHSHuberEstimator hcont γ lam X y ω) - J f₀)‖ ^ 2 +
              lam * ‖flrRKHSHuberEstimator hcont γ lam X y ω - f₀‖ ^ 2 ≤ R ^ 2 ∧
            ‖CFC.sqrt Γ (J (flrRKHSHuberEstimator hcont γ lam X y ω) - J f₀)‖ ≤ R ∧
            ‖flrRKHSHuberEstimator hcont γ lam X y ω - f₀‖ ≤ R / Real.sqrt lam} ∧
          P.real {ω |
            R ^ 2 < ‖CFC.sqrt Γ (J (flrRKHSHuberEstimator hcont γ lam X y ω) - J f₀)‖ ^ 2 +
              lam * ‖flrRKHSHuberEstimator hcont γ lam X y ω - f₀‖ ^ 2 ∨
            R < ‖CFC.sqrt Γ (J (flrRKHSHuberEstimator hcont γ lam X y ω) - J f₀)‖ ∨
            R / Real.sqrt lam < ‖flrRKHSHuberEstimator hcont γ lam X y ω - f₀‖} < δ := by
  intro LKh Γ Γ_K J
  refine ⟨flrMainPart2Upper C_A C_B K κ v_κ C_hi r ‖Γ_K‖ Γ_K.operatorTrace (∑' j, s_K j ^ 2),
    flrMainPart2Upper_pos ..,
    flrMainPart2Eps C_A K ‖Γ_K‖ Γ_K.operatorTrace (∑' j, s_K j ^ 2),
    flrMainPart2Eps_pos .., fun hn hlam hδ₀ hδ₁ hS hmap hγ_min hγ_lo hγ_hi heps ↦
      thm_rkhs_part2_finite hkerL hA hB hD hE hS hmap hn hlam hδ₀ hδ₁ hγ_min
        (by simpa only [flrMainPart2Const_def] using hγ_lo) hγ_hi heps⟩

/-- **Gaussian RKHS Corollary (explicit-constant exponential tail bound)**:
assuming only `HasGaussianLaw X₀ P₀`, zero mean, `ker Γ = ⊥`, `ker L_K = ⊥`, (B), and (D),
Assumptions (A) (`C_A = 3^{1/4}`) and (E) (`K = 1` on a canonical antitone eigenbasis of `Γ_K`,
with `∑' j, s_K j ^ 2 = Γ_K.hilbertSchmidtNorm ^ 2`) are derived automatically. -/
theorem thm_rkhs_part2_gaussian_finite {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    {hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2)}
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))} {ε₀ : Ω₀ → ℝ}
    {X : Fin n → Ω → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
    {ε y : Fin n → Ω → ℝ} {f₀ : H} {C_B κ v_κ C_hi r lam γ δ : ℝ}
    (hGauss : HasGaussianLaw X₀ P₀)
    (hmean : ∫ ω, X₀ ω ∂P₀ = 0)
    (hkerΓ : LinearMap.ker (centeredCovarianceOperator (P₀.map X₀) :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    (hB : IsFLRAssumpB
      (centeredCovarianceOperator (P₀.map (fun ω ↦ CFC.sqrt (integralOpUnitIcc H hcont)
        (X₀ ω))))
      ((l2UnitIccEquivRKHS hkerL).symm f₀) r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ)
    (hS : IsFLRRKHSSample hcont P X ε y f₀)
    (hmap : ∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hn : 2 ≤ n) (hlam : 0 < lam) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_min : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hγ_lo :
      let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦
        CFC.sqrt (integralOpUnitIcc H hcont) (X₀ ω)))
      flrMainPart2Const ((3 : ℝ) ^ ((1 : ℝ) / 4)) C_B 1 κ v_κ C_hi r ‖Γ_K‖ Γ_K.operatorTrace
          (Γ_K.hilbertSchmidtNorm ^ 2) *
        flrRate Γ_K n lam γ κ v_κ r * Real.log ((n : ℝ) / δ) ≤ γ)
    (hγ_hi : γ ≤ C_hi * (n : ℝ) ^ ((1 + κ)⁻¹))
    (heps :
      let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦
        CFC.sqrt (integralOpUnitIcc H hcont) (X₀ ω)))
      Γ_K.effectiveDimension lam / ((n : ℝ) * lam) * Real.log ((n : ℝ) / δ) ^ 2 ≤
        flrMainPart2Eps ((3 : ℝ) ^ ((1 : ℝ) / 4)) 1 ‖Γ_K‖ Γ_K.operatorTrace
          (Γ_K.hilbertSchmidtNorm ^ 2)) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦ LKh (X₀ ω)))
    let R := flrMainPart2Upper ((3 : ℝ) ^ ((1 : ℝ) / 4)) C_B 1 κ v_κ C_hi r ‖Γ_K‖
      Γ_K.operatorTrace (Γ_K.hilbertSchmidtNorm ^ 2) *
      flrRate Γ_K n lam γ κ v_κ r * Real.log ((n : ℝ) / δ)
    let J := toL2UnitIccCLM H hcont
    let fhat := flrRKHSHuberEstimator hcont γ lam X y
    1 - δ ≤ P.real {ω |
        ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ^ 2 + lam * ‖fhat ω - f₀‖ ^ 2 ≤ R ^ 2 ∧
        ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ≤ R ∧
        ‖fhat ω - f₀‖ ≤ R / Real.sqrt lam} ∧
      P.real {ω |
        R ^ 2 < ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ^ 2 + lam * ‖fhat ω - f₀‖ ^ 2 ∨
        R < ‖CFC.sqrt Γ (J (fhat ω) - J f₀)‖ ∨
        R / Real.sqrt lam < ‖fhat ω - f₀‖} < δ := by
  intro LKh Γ Γ_K R J fhat
  have : SecondCountableTopology (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    secondCountable_l2UnitIcc
  have hA := isFLRAssumpA_of_hasGaussianLaw hGauss hmean hkerΓ
  have hA_K := isFLRAssumpA_rkhsTransformed hkerL hA
  have hΓK_nn := centeredCovarianceOperator_nonneg P₀ (fun ω ↦ LKh (X₀ ω))
  obtain ⟨e_K, s_K, _, hsK_pos, hsK_sum, _, heigK, _⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_nat_antitone_of_traceClass_pos
      not_finiteDimensional_l2UnitIcc hΓK_nn hA_K.traceClass_cov hA_K.2.2.2.1
  have hGauss_K := hasGaussianLaw_rkhsTransformed hcont hGauss
  have hmean_K := integral_rkhsTransformed_eq_zero hcont hGauss.integrable hmean
  have hE_K := isFLRAssumpE_of_hasGaussianLaw hGauss_K hmean_K e_K s_K hsK_pos hsK_sum heigK
  have hΓK_hs : Γ_K.IsHilbertSchmidt := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top Γ_K e_K,
      ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      (hsK_sum.mul_left (∑' k, s_K k))
    rw [heigK j, norm_smul, Real.norm_of_nonneg (hsK_pos j).le, e_K.orthonormal.1 j, mul_one,
      sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hsK_sum.le_tsum j fun k _ ↦ (hsK_pos k).le) (hsK_pos j).le
  have hsq_eq : ∑' j, s_K j ^ 2 =
      (centeredCovarianceOperator (P₀.map (fun ω ↦
        CFC.sqrt (integralOpUnitIcc H hcont) (X₀ ω)))).hilbertSchmidtNorm ^ 2 :=
    tsum_sq_eig_eq_sq_hilbertSchmidtNorm hΓK_hs e_K s_K heigK
  have hpart2 := thm_rkhs_part2_finite hkerL hA hB hD hE_K hS hmap hn hlam hδ₀ hδ₁ hγ_min
    (by dsimp only at hγ_lo ⊢; rw [hsq_eq]; exact hγ_lo) hγ_hi
    (by dsimp only at heps ⊢; rw [hsq_eq]; exact heps)
  dsimp only [LKh, Γ_K, R] at hpart2 ⊢
  rw [hsq_eq] at hpart2
  exact hpart2

/-- **Gaussian RKHS Corollary (existential-constant exponential tail bound)**:
from `HasGaussianLaw X₀ P₀`, zero mean, `ker Γ = ⊥`, `ker L_K = ⊥`, (B), and (D) alone, there
exist `C_lo > 0` and `eps > 0` giving the exponential tail bound for prediction error and RKHS norm.
-/
theorem thm_rkhs_part2_gaussian {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
    {hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2)}
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X₀ : Ω₀ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))} {ε₀ : Ω₀ → ℝ} {f₀ : H}
    {C_B κ v_κ r : ℝ}
    (hGauss : HasGaussianLaw X₀ P₀)
    (hmean : ∫ ω, X₀ ω ∂P₀ = 0)
    (hkerΓ : LinearMap.ker (centeredCovarianceOperator (P₀.map X₀) :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    (hB : IsFLRAssumpB
      (centeredCovarianceOperator (P₀.map (fun ω ↦ CFC.sqrt (integralOpUnitIcc H hcont)
        (X₀ ω))))
      ((l2UnitIccEquivRKHS hkerL).symm f₀) r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) {C_hi : ℝ} (hChi : 0 < C_hi) :
    let LKh := CFC.sqrt (integralOpUnitIcc H hcont)
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let Γ_K := centeredCovarianceOperator (P₀.map (fun ω ↦ LKh (X₀ ω)))
    let J := toL2UnitIccCLM H hcont
    ∃ C_lo > 0, ∃ eps > 0,
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
        {n : ℕ} {X : Fin n → Ω' → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
        {ε y : Fin n → Ω' → ℝ} {lam γ δ : ℝ},
        2 ≤ n → 0 < lam → 0 < δ → δ < 1 →
        IsFLRRKHSSample hcont P X ε y f₀ →
        (∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))) →
        2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ →
        C_lo * flrRate Γ_K n lam γ κ v_κ r * Real.log ((n : ℝ) / δ) ≤ γ →
        γ ≤ C_hi * (n : ℝ) ^ ((1 + κ)⁻¹) →
        Γ_K.effectiveDimension lam / ((n : ℝ) * lam) * Real.log ((n : ℝ) / δ) ^ 2 ≤ eps →
        let R := C_lo * flrRate Γ_K n lam γ κ v_κ r * Real.log ((n : ℝ) / δ)
        1 - δ ≤ P.real {ω |
            ‖CFC.sqrt Γ (J (flrRKHSHuberEstimator hcont γ lam X y ω) - J f₀)‖ ^ 2 +
              lam * ‖flrRKHSHuberEstimator hcont γ lam X y ω - f₀‖ ^ 2 ≤ R ^ 2 ∧
            ‖CFC.sqrt Γ (J (flrRKHSHuberEstimator hcont γ lam X y ω) - J f₀)‖ ≤ R ∧
            ‖flrRKHSHuberEstimator hcont γ lam X y ω - f₀‖ ≤ R / Real.sqrt lam} ∧
          P.real {ω |
            R ^ 2 < ‖CFC.sqrt Γ (J (flrRKHSHuberEstimator hcont γ lam X y ω) - J f₀)‖ ^ 2 +
              lam * ‖flrRKHSHuberEstimator hcont γ lam X y ω - f₀‖ ^ 2 ∨
            R < ‖CFC.sqrt Γ (J (flrRKHSHuberEstimator hcont γ lam X y ω) - J f₀)‖ ∨
            R / Real.sqrt lam < ‖flrRKHSHuberEstimator hcont γ lam X y ω - f₀‖} < δ := by
  intro LKh Γ Γ_K J
  have hChi_pos : 0 < C_hi := hChi
  refine ⟨flrMainPart2Upper ((3 : ℝ) ^ ((1 : ℝ) / 4)) C_B 1 κ v_κ C_hi r ‖Γ_K‖
      Γ_K.operatorTrace (Γ_K.hilbertSchmidtNorm ^ 2),
    flrMainPart2Upper_pos ..,
    flrMainPart2Eps ((3 : ℝ) ^ ((1 : ℝ) / 4)) 1 ‖Γ_K‖ Γ_K.operatorTrace
      (Γ_K.hilbertSchmidtNorm ^ 2),
    flrMainPart2Eps_pos .., fun hn hlam hδ₀ hδ₁ hS hmap hγ_min hγ_lo hγ_hi heps ↦
      thm_rkhs_part2_gaussian_finite hkerL hGauss hmean hkerΓ hB hD hS hmap hn hlam hδ₀ hδ₁
        hγ_min (by simpa only [flrMainPart2Const_def] using hγ_lo) hγ_hi heps⟩

end RKHSMainTheorems

/-! ### 5. Concrete Infinite-Dimensional Witness on `TaylorSobolevSpace 1 0 1` -/

section Witness

private lemma integrable_comp_prod_rademacher {E : Type*}
    [MeasurableSpace E] (μX : Measure E) [IsProbabilityMeasure μX] (f : ℝ → ℝ) :
    Integrable (fun ω : E × ℝ ↦ f ω.2) (μX.prod TauCeti.Probability.rademacherMeasure) := by
  have hmap : (μX.prod TauCeti.Probability.rademacherMeasure).map (Prod.snd : E × ℝ → ℝ) =
      TauCeti.Probability.rademacherMeasure := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hf : Integrable f ((μX.prod TauCeti.Probability.rademacherMeasure).map Prod.snd) := by
    rw [hmap]; exact TauCeti.Probability.integrable_rademacherMeasure f
  exact (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).mp hf

private lemma condExp_comp_prod_rademacher {E : Type*}
    [MeasurableSpace E] (μX : Measure E) [IsProbabilityMeasure μX] (f : ℝ → ℝ) :
    (μX.prod TauCeti.Probability.rademacherMeasure)[fun ω : E × ℝ ↦ f ω.2 |
        MeasurableSpace.comap (Prod.fst : E × ℝ → E) inferInstance] =ᵐ[
      μX.prod TauCeti.Probability.rademacherMeasure]
      fun _ ↦ ∫ x, f x ∂TauCeti.Probability.rademacherMeasure := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    (measurable_fst : Measurable (Prod.fst : E × ℝ → E)).comap_le
    (integrable_comp_prod_rademacher μX f) (fun _ _ _ ↦ (integrable_const _).integrableOn) ?_
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rintro s ⟨t, _, rfl⟩ _
  have hpre : (Prod.fst : E × ℝ → E) ⁻¹' t = t ×ˢ Set.univ := Set.prod_univ.symm
  have hmul : (fun ω : E × ℝ ↦ f ω.2) = fun ω ↦ (fun _ : E ↦ (1 : ℝ)) ω.1 * f ω.2 := by
    ext ω; simp
  rw [hpre, setIntegral_const, smul_eq_mul, measureReal_prod_prod, probReal_univ, mul_one, hmul,
    setIntegral_prod_mul (fun _ : E ↦ (1 : ℝ)) f t Set.univ, setIntegral_const, smul_eq_mul,
    mul_one, setIntegral_univ]

/-- **Concrete infinite-dimensional RKHS witness on `W_2^1[0, 1]`**:
equipping `H = TaylorSobolev.TaylorSobolevSpace 1 0 1` with its continuous reproducing kernel
`1 + min s t` (`continuous_kernel_taylorSobolev1`), centered Gaussian predictor
`X₀ ~ N(0, L_K)` on `L²([0, 1])`, independent Rademacher noise `ε₀` (`κ = 2`, `v_κ = 1`), and
nonzero smooth target `f₀ := l2UnitIccEquivTaylorSobolev1 (L_K (toL2UnitIccCLM H hcont constOne))`,
every standing RKHS hypothesis holds jointly: `H` is infinite-dimensional, `f₀ ≠ 0`, `ker L_K = ⊥`,
`ker Γ = ⊥`, Assumption (A) holds with `C_A = 3^{1/4}`, Assumption (B) holds for `(Γ_K, Φ.symm f₀)`
at `r = 1/2`, Assumption (C) holds for `Γ_K` at `β = 1`, Assumption (D) holds at `(2, 1)`, and
Assumption (E) holds for `L_K^{1/2} X₀` with `K = 1`. -/
theorem thm_rkhs_taylorSobolev1_witness :
    let H := TaylorSobolev.TaylorSobolevSpace 1 0 1
    let hcont := continuous_kernel_taylorSobolev1
    let L_K := integralOpUnitIcc H hcont
    let LKh := CFC.sqrt L_K
    let Φ := l2UnitIccEquivTaylorSobolev1
    ∃ (P₀ : Measure (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) × ℝ))
      (_ : IsProbabilityMeasure P₀) (f₀ : H) (C_B : ℝ)
      (e_K : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))) (s_K : ℕ → ℝ),
      ¬ FiniteDimensional ℝ H ∧
        f₀ ≠ 0 ∧
        HasGaussianLaw (Prod.fst :
          Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) × ℝ →
            Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) P₀ ∧
        ∫ ω, ω.1 ∂P₀ = 0 ∧
        centeredCovarianceOperator (P₀.map Prod.fst) = L_K ∧
        LinearMap.ker (centeredCovarianceOperator (P₀.map Prod.fst) :
          Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
            Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥ ∧
        IsFLRAssumpA P₀ Prod.fst ((3 : ℝ) ^ ((1 : ℝ) / 4)) ∧
        IsFLRAssumpB
          (centeredCovarianceOperator (P₀.map (fun ω ↦ LKh ω.1))) (Φ.symm f₀) (1 / 2) C_B ∧
        IsFLRAssumpC
          (centeredCovarianceOperator (P₀.map (fun ω ↦ LKh ω.1))) 1
          (centeredCovarianceOperator (P₀.map (fun ω ↦ LKh ω.1))).operatorTrace ∧
        IsFLRAssumpD P₀ Prod.fst Prod.snd 2 1 ∧
        IsFLRAssumpE P₀ (fun ω ↦ LKh ω.1) e_K s_K 1 := by
  have : SecondCountableTopology (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    secondCountable_l2UnitIcc
  let H := TaylorSobolev.TaylorSobolevSpace 1 0 1
  let hcont := continuous_kernel_taylorSobolev1
  let hkerL := ker_integralOpUnitIcc_taylorSobolev1_eq_bot
  let L_K := integralOpUnitIcc H hcont
  let LKh := CFC.sqrt L_K
  let Φ := l2UnitIccEquivTaylorSobolev1
  let μX : Measure (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    ProbabilityTheory.hilbertGaussian 0 L_K
  let P₀ : Measure (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) × ℝ) :=
    μX.prod TauCeti.Probability.rademacherMeasure
  have hP₀ : IsProbabilityMeasure P₀ := by dsimp only [P₀]; infer_instance
  let u : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    toL2UnitIccCLM H hcont (TaylorSobolev.constOne 1 0 1)
  have hconst_ne : TaylorSobolev.constOne 1 0 1 ≠ 0 := by
    intro hc
    have h0 := congrArg (fun v : H ↦ v.initJet 0) hc
    simp at h0
  have hu_ne : u ≠ 0 := fun h0 ↦ hconst_ne (injective_toL2UnitIccCLM_taylorSobolev1
    (h0.trans (map_zero _).symm))
  let f₀ : H := Φ (L_K u)
  have hLK_inj : Function.Injective L_K := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot]; exact hkerL
  have hLKu_ne : L_K u ≠ 0 := fun h0 ↦ hu_ne (hLK_inj (h0.trans (map_zero L_K).symm))
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ hLKu_ne (Φ.injective (h0.trans (map_zero Φ).symm))
  have hnot_fd : ¬ FiniteDimensional ℝ H := fun hfd ↦ by
    let _ : FiniteDimensional ℝ H := hfd
    exact not_finiteDimensional_l2UnitIcc Φ.symm.toLinearEquiv.finiteDimensional
  have hmap_fst : P₀.map (Prod.fst :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) × ℝ →
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = μX := by
    dsimp only [P₀]; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hgauss : HasGaussianLaw (Prod.fst :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) × ℝ →
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) P₀ := by
    have : IsGaussian (P₀.map Prod.fst) := by rw [hmap_fst]; dsimp only [μX]; infer_instance
    exact IsGaussian.hasGaussianLaw (P := P₀) measurable_fst.aemeasurable
  have hmean : ∫ ω : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) × ℝ, ω.1 ∂P₀ = 0 := by
    have hm : ∫ ω : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) × ℝ, ω.1 ∂P₀ =
        ∫ x, x ∂(P₀.map Prod.fst) :=
      (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
    rw [hm, hmap_fst]
    exact ProbabilityTheory.integral_hilbertGaussian 0 L_K
  have hcov : centeredCovarianceOperator (P₀.map (Prod.fst :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) × ℝ →
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))) = L_K := by
    rw [hmap_fst]
    exact ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0
      (isPositive_integralOpUnitIcc H hcont) (integralOpUnitIcc_mem_traceClass H hcont)
  have hkerΓ : LinearMap.ker (centeredCovarianceOperator (P₀.map (Prod.fst :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) × ℝ →
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))) :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥ := by
    rw [hcov]; exact hkerL
  have hA := isFLRAssumpA_of_hasGaussianLaw hgauss hmean hkerΓ
  have hA_K := isFLRAssumpA_rkhsTransformed hkerL hA
  let Γ_K := centeredCovarianceOperator (P₀.map (fun ω :
    Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) × ℝ ↦ LKh ω.1))
  have hΓK_nn : 0 ≤ Γ_K := centeredCovarianceOperator_nonneg P₀ (fun ω ↦ LKh ω.1)
  have hΓK_eq : Γ_K = L_K ∘L L_K := by
    dsimp only [Γ_K]
    rw [centeredCovarianceOperator_rkhsTransformed_eq hcont hA.memLp_two hmean, hcov]
    have hLK_nn := nonneg_integralOpUnitIcc H hcont
    calc LKh.comp (L_K.comp LKh)
        = LKh.comp ((LKh.comp LKh).comp LKh) := by
          rw [ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hLK_nn]
      _ = (LKh.comp LKh).comp (LKh.comp LKh) := by simp only [ContinuousLinearMap.comp_assoc]
      _ = L_K.comp L_K := by rw [ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hLK_nn]
  have hsqrt_ΓK : CFC.sqrt Γ_K = L_K := by
    rw [hΓK_eq]
    exact CFC.sqrt_unique rfl (nonneg_integralOpUnitIcc H hcont)
  have hB : IsFLRAssumpB Γ_K (Φ.symm f₀) (1 / 2) ‖u‖ := by
    refine ⟨by norm_num, norm_pos_iff.mpr hu_ne, u, le_rfl, ?_⟩
    rw [ContinuousLinearMap.posRpow_half hΓK_nn, hsqrt_ΓK]
    dsimp only [f₀]
    exact Φ.symm_apply_apply (L_K u)
  obtain ⟨e_K, s_K, _, hsK_pos, hsK_sum, _, heigK, htrK⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_nat_antitone_of_traceClass_pos
      not_finiteDimensional_l2UnitIcc hΓK_nn hA_K.traceClass_cov hA_K.2.2.2.1
  have htrK_pos : 0 < Γ_K.operatorTrace := by
    rw [htrK]
    exact (hsK_pos 0).trans_le (hsK_sum.le_tsum 0 fun k _ ↦ (hsK_pos k).le)
  have hC : IsFLRAssumpC Γ_K 1 Γ_K.operatorTrace :=
    isFLRAssumpC_one hΓK_nn hA_K.traceClass_cov htrK_pos
  have hD : IsFLRAssumpD P₀ Prod.fst Prod.snd 2 1 := by
    rw [isFLRAssumpD_iff]
    refine ⟨by norm_num, zero_lt_one, measurable_fst, integrable_comp_prod_rademacher μX id,
      integrable_comp_prod_rademacher μX (fun x ↦ |x| ^ (1 + (2 : ℝ))), ?_, ?_⟩
    · have hce := condExp_comp_prod_rademacher μX (fun x : ℝ ↦ x)
      rw [TauCeti.Probability.integral_id_rademacherMeasure] at hce
      exact hce
    · have hce := condExp_comp_prod_rademacher μX (fun x : ℝ ↦ |x| ^ (1 + (2 : ℝ)))
      have hint : ∫ x : ℝ, |x| ^ (1 + (2 : ℝ)) ∂TauCeti.Probability.rademacherMeasure = 1 := by
        rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
      rw [hint] at hce
      exact hce.le
  have hGauss_K := hasGaussianLaw_rkhsTransformed hcont hgauss
  have hmean_K := integral_rkhsTransformed_eq_zero hcont hgauss.integrable hmean
  have hE := isFLRAssumpE_of_hasGaussianLaw hGauss_K hmean_K e_K s_K hsK_pos hsK_sum heigK
  exact ⟨P₀, hP₀, f₀, ‖u‖, e_K, s_K, hnot_fd, hf₀_ne, hgauss, hmean, hcov, hkerΓ,
    hA, hB, hC, hD, hE⟩

end Witness

end Papers.arxiv_2409_11053
