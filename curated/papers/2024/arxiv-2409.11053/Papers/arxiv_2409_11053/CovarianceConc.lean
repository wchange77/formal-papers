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

public import Papers.arxiv_2409_11053.Assumptions
public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import PaperLib.Probability.Concentration.YurinskyBernstein
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Concentration.SubGamma
import PaperLib.Probability.Concentration.HansonWright.Basic
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Functional Adaptive Huber Linear Regression: Covariance Concentration

Formalizes Lemma  of `arXiv:2409.11053`
(`manuscript.tex`, lines 390–489): weighted Hilbert–Schmidt
mean-squared error bounds and exponential tail bounds
for $\Gamma - \Gamma_n$ and its Rademacher symmetrization $\Gamma_{n,\sigma}$.

## Main declarations

* `Papers.arxiv_2409_11053.flrCovTailM1`, `flrCovTailM2`, `flrCovExpConst`: tail quantities
  $M_1(\delta)$, $M_2(\delta)$, and explicit sample/dimension-free concentration constant.
* `Papers.arxiv_2409_11053.prp_ttn_mse_of_law`, `prp_ttn_mse`,
  `Papers.arxiv_2409_11053.prp_ttn_mse_rademacher_of_law`, `prp_ttn_mse_rademacher`:
  weighted Hilbert–Schmidt MSE bounds under Assumption (A).
* `Papers.arxiv_2409_11053.prp_ttn_exp_explicit`, `prp_ttn_exp`,
  `Papers.arxiv_2409_11053.prp_ttn_exp_rademacher_explicit`, `prp_ttn_exp_rademacher`:
  weighted Hilbert–Schmidt exponential tail bounds under (A) and (E).

## Formalization Notes

Assumption (E) (`manuscript.tex:186`) states an uncentered quadratic MGF bound; `IsFLRAssumpE`
formalizes uniform coordinate sub-Gaussianity (`Assumptions.lean`), and the proof accounts for
the centering means $\mathrm{tr}(\Gamma)$ and $\mathcal{N}(\lambda)$ in the sub-gamma tails.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace lp NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2409_11053

/-! ### 1. Tail parameters and explicit exponential concentration constant -/

section TailParameters

/-- First covariance tail parameter $M_1(\delta) := \sum_j s_j^2 + \log(n / \delta)$. -/
noncomputable def flrCovTailM1 (s : ℕ → ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  (∑' j, s j ^ 2) + Real.log (n / δ)

/-- Definitional formula for `flrCovTailM1`. -/
theorem flrCovTailM1_def (s : ℕ → ℝ) (n : ℕ) (δ : ℝ) :
    flrCovTailM1 s n δ = (∑' j, s j ^ 2) + Real.log (n / δ) := rfl

/-- Second covariance tail parameter
$M_2(\delta) := \mathcal{N}(\lambda) + \log(n / \delta)$. -/
noncomputable def flrCovTailM2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Γ : H →L[ℝ] H) (n : ℕ) (lam δ : ℝ) : ℝ :=
  Γ.effectiveDimension lam + Real.log (n / δ)

/-- Definitional formula for `flrCovTailM2`. -/
theorem flrCovTailM2_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Γ : H →L[ℝ] H) (n : ℕ) (lam δ : ℝ) :
    flrCovTailM2 Γ n lam δ = Γ.effectiveDimension lam + Real.log (n / δ) := rfl

/-- Explicit positive constant for the exponential covariance concentration bound, independent
of `n`, `lam`, `δ`, and the sample space. -/
noncomputable def flrCovExpConst (C_A K trΓ sumSq : ℝ) : ℝ :=
  12 * (max 0 trΓ / max 0 sumSq + 2 + 1280 * K ^ 2 +
      20 * max 0 K * (1 + Real.sqrt sumSq)) +
    4 * C_A ^ 2 * Real.sqrt trΓ + 1

/-- Definitional formula for `flrCovExpConst`. -/
theorem flrCovExpConst_def (C_A K trΓ sumSq : ℝ) :
    flrCovExpConst C_A K trΓ sumSq =
      12 * (max 0 trΓ / max 0 sumSq + 2 + 1280 * K ^ 2 +
          20 * max 0 K * (1 + Real.sqrt sumSq)) +
        4 * C_A ^ 2 * Real.sqrt trΓ + 1 := rfl

/-- Positivity of `flrCovExpConst`. -/
theorem flrCovExpConst_pos (C_A K trΓ sumSq : ℝ) :
    0 < flrCovExpConst C_A K trΓ sumSq := by
  rw [flrCovExpConst_def]; positivity

end TailParameters

/-! ### 2. Hilbert–Schmidt covariance operators and second-moment helpers -/

section HilbertSchmidtHelpers

private lemma summable_inner_sq_hilbertBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : HilbertBasis ι ℝ H) (x : H) :
    Summable fun k : ι ↦ ⟪x, e k⟫_ℝ ^ 2 := by
  have hmem : Memℓp (e.repr x) 2 := (e.repr x).2
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hmem
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs] at hmem
  exact hmem.congr fun k ↦ by rw [Real.rpow_two, sq_abs, e.repr_apply_apply, real_inner_comm]

section HSOps
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma inner_rankOne_hilbertSchmidtOp (T : TauCeti.HilbertSchmidtOp ℝ H H) (u v : H) :
    ⟪TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) u v, T⟫_ℝ = ⟪T.toContinuousLinearMap u, v⟫_ℝ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  rw [TauCeti.HilbertSchmidtOp.inner_eq_tsum _ T b]
  have hterm (k : _) :
      ⟪(TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) u v).toContinuousLinearMap (b k),
          T.toContinuousLinearMap (b k)⟫_ℝ =
        ((innerSL ℝ v).comp T.toContinuousLinearMap) (b.repr u k • b k) := by
    rw [TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, innerSL_apply_apply, b.repr_apply_apply, map_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm u (b k)]
  simp_rw [hterm]
  exact (((b.hasSum_repr u).mapL ((innerSL ℝ v).comp T.toContinuousLinearMap)).tsum_eq).trans
    (real_inner_comm _ _)

private lemma hilbertSchmidtOp_ext_rankOne {S T : TauCeti.HilbertSchmidtOp ℝ H H}
    (h : ∀ u v : H, ⟪TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) u v, S⟫_ℝ =
      ⟪TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) u v, T⟫_ℝ) : S = T := by
  let L := (innerSL ℝ (S - T) : TauCeti.HilbertSchmidtOp ℝ H H →ₗ[ℝ] ℝ)
  have hD : Submodule.span ℝ {A : TauCeti.HilbertSchmidtOp ℝ H H |
      ∃ u v, A = TauCeti.HilbertSchmidtOp.rankOne u v} ≤ LinearMap.ker L :=
    Submodule.span_le.mpr fun A ⟨u, v, hA⟩ ↦ by
      change ⟪S - T, A⟫_ℝ = 0; rw [hA, real_inner_comm, inner_sub_right, h u v, sub_self]
  have htop : Set.univ ⊆ (LinearMap.ker L : Set (TauCeti.HilbertSchmidtOp ℝ H H)) := by
    rw [← TauCeti.HilbertSchmidtOp.dense_span_rankOne.closure_eq]
    exact closure_minimal hD (isClosed_singleton.preimage (innerSL ℝ (S - T)).continuous)
  have hmem : ⟪S - T, S - T⟫_ℝ = 0 := htop (Set.mem_univ (S - T))
  rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hmem

private lemma isHilbertSchmidt_of_traceClass_pos [SecondCountableTopology H] {Γ : H →L[ℝ] H}
    (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    Γ.IsHilbertSchmidt := by
  obtain ⟨ι, e, s, _, hs_nn, hs_sum, heig, _, _⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_traceClass_pos hΓ hΓ_tc
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top Γ e,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
    (hs_sum.mul_left (∑' k, s k))
  rw [heig j, norm_smul, Real.norm_of_nonneg (hs_nn j), e.orthonormal.1 j, mul_one, sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hs_sum.le_tsum j fun k _ ↦ hs_nn k) (hs_nn j)

private lemma continuous_postComp_rankOne (A : H →L[ℝ] H) :
    Continuous (fun x : H ↦
      TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne x x)) :=
  (TauCeti.HilbertSchmidtOp.postComp A).continuous.comp
    (TauCeti.HilbertSchmidtOp.continuous_rankOne.comp (continuous_id.prodMk continuous_id))

private lemma toCLM_sum {ι : Type*} (s : Finset ι) (f : ι → TauCeti.HilbertSchmidtOp ℝ H H) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
    map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H)) f s

private lemma norm_average_rankOne_sub_eq {Ω' : Type*} {n : ℕ} (hn : 0 < n) (Γ : H →L[ℝ] H)
    (hΓ_hs : Γ.IsHilbertSchmidt) (A : H →L[ℝ] H) (X : Fin n → Ω' → H) (ω : Ω') :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
        (TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne (X i ω) (X i ω)) -
          TauCeti.HilbertSchmidtOp.postComp A
            (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt Γ hΓ_hs))‖ =
      (A.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set D : TauCeti.HilbertSchmidtOp ℝ H H :=
    (n : ℝ)⁻¹ • ∑ i : Fin n,
      (TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne (X i ω) (X i ω)) -
        TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt Γ hΓ_hs))
  have hD : D.toContinuousLinearMap = -(A.comp (Γ - flrSampleCov X ω)) := by
    simp only [D, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, toCLM_sum,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    ext v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply, neg_apply,
      flrSampleCov_apply, map_add, map_neg, map_smul, map_sum, sub_eq_add_neg, neg_add, neg_neg,
      add_comm, FunLike.coe_smul, Pi.smul_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [← norm_neg D, TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_neg, hD, neg_neg]

private lemma norm_average_rademacher_rankOne_eq {Ω' : Type*} {n : ℕ}
    (A : H →L[ℝ] H) (X : Fin n → Ω' → H) (σ : Fin n → Ω' → ℝ) (ω : Ω') :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
        σ i ω • TauCeti.HilbertSchmidtOp.postComp A
          (TauCeti.HilbertSchmidtOp.rankOne (X i ω) (X i ω))‖ =
      (A.comp (flrRademacherCov X (fun i ↦ σ i ω) ω)).hilbertSchmidtNorm := by
  rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]; congr 1
  simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, toCLM_sum,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne]
  ext v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply, sum_apply,
    flrRademacherCov_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul,
    map_sum, smul_smul]

end HSOps

private lemma summable_sq_of_nonneg {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (hsum : Summable w) :
    Summable fun k : ℕ ↦ w k ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hsum.mul_left (∑' j, w j))
  rw [sq, mul_comm]; exact mul_le_mul_of_nonneg_right (hsum.le_tsum k fun j _ ↦ hw j) (hw k)

private lemma integral_norm_sub_integral_sq_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : Ω → E} (hY : MemLp Y 2 P) :
    ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂P‖ ^ 2 ∂P ≤ ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
  let m : E := ∫ ω', Y ω' ∂P
  have hY1 := hY.integrable one_le_two
  have hYsq := (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).1 hY
  have hip : Integrable (fun ω ↦ ⟪m, Y ω⟫_ℝ) P := (innerSL ℝ m).integrable_comp hY1
  have hip_eq : ∫ ω, ⟪m, Y ω⟫_ℝ ∂P = ‖m‖ ^ 2 :=
    ((innerSL ℝ m).integral_comp_comm hY1).trans (real_inner_self_eq_norm_sq m)
  have hsub : Integrable (fun ω ↦ ‖Y ω‖ ^ 2 - 2 * ⟪m, Y ω⟫_ℝ) P := hYsq.sub (hip.const_mul 2)
  have hexp : (fun ω ↦ ‖Y ω - m‖ ^ 2) = fun ω ↦ (‖Y ω‖ ^ 2 - 2 * ⟪m, Y ω⟫_ℝ) + ‖m‖ ^ 2 := by
    ext ω; rw [norm_sub_sq_real, real_inner_comm (Y ω) m]
  rw [hexp, integral_add hsub (integrable_const _), integral_sub hYsq (hip.const_mul 2),
    integral_const_mul, hip_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg ‖m‖]

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  simpa only [Real.sqrt_eq_rpow, one_div, Real.rpow_two] using
    integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all P hf0) (ae_of_all P hg0)
      (by rwa [ENNReal.ofReal_ofNat]) (by rwa [ENNReal.ofReal_ofNat])

private lemma memLp_of_map_eq {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {p : ℝ≥0∞} {X₀ : Ω → E} {Y : Ω' → E}
    (hX₀ : MemLp X₀ p P) (hY_meas : Measurable Y) (hY_law : P'.map Y = P.map X₀) :
    MemLp Y p P' :=
  (memLp_map_measure_iff aestronglyMeasurable_id hY_meas.aemeasurable).mp <| hY_law ▸
    (memLp_map_measure_iff aestronglyMeasurable_id hX₀.aestronglyMeasurable.aemeasurable).mpr hX₀

private lemma memLp_rankOne_self {Ω' H : Type*} [MeasurableSpace Ω'] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H]
    [BorelSpace H] {P' : Measure Ω'} {Y : Ω' → H} (hY_meas : AEMeasurable Y P')
    (hY4 : MemLp Y 4 P') :
    MemLp (fun ω ↦ TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (Y ω) (Y ω)) 2 P' := by
  have hcont : Continuous (fun x : H ↦ TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) x x) :=
    TauCeti.HilbertSchmidtOp.continuous_rankOne.comp (continuous_id.prodMk continuous_id)
  have hnorm_sq : MemLp (fun ω ↦ ‖Y ω‖ ^ 2) 2 P' :=
    (memLp_two_iff_integrable_sq_norm (hY_meas.norm.pow_const 2).aestronglyMeasurable).mpr
      ((hY4.integrable_norm_pow (by norm_num)).congr (ae_of_all P' fun ω ↦ by
        simp only [Real.norm_of_nonneg (sq_nonneg ‖Y ω‖)]; ring))
  exact hnorm_sq.mono' (hcont.comp_aestronglyMeasurable hY_meas.aestronglyMeasurable)
    (ae_of_all P' fun ω ↦ by simp [TauCeti.HilbertSchmidtOp.norm_rankOne, sq])

private lemma integral_postComp_rankOne_eq {Ω Ω' H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X₀ : Ω → H}
    (hX₀_4 : MemLp X₀ 4 P) (hX₀_mean : ∫ ω, X₀ ω ∂P = 0) {Y : Ω' → H}
    (hY_meas : Measurable Y) (hY_law : P'.map Y = P.map X₀)
    (hΓ_hs : (centeredCovarianceOperator (P.map X₀)).IsHilbertSchmidt) (A : H →L[ℝ] H) :
    ∫ ω, TauCeti.HilbertSchmidtOp.postComp A
        (TauCeti.HilbertSchmidtOp.rankOne (Y ω) (Y ω)) ∂P' =
      TauCeti.HilbertSchmidtOp.postComp A
        (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt
          (centeredCovarianceOperator (P.map X₀)) hΓ_hs) := by
  have hX₀_2 : MemLp X₀ 2 P := hX₀_4.mono_exponent (by norm_num)
  have hY2 := memLp_of_map_eq hX₀_2 hY_meas hY_law
  have hrk : Integrable
      (fun ω ↦ TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (Y ω) (Y ω)) P' :=
    (memLp_rankOne_self hY_meas.aemeasurable
      (memLp_of_map_eq hX₀_4 hY_meas hY_law)).integrable one_le_two
  have h_rk_eq : ∫ ω, TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (Y ω) (Y ω) ∂P' =
      TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt
        (centeredCovarianceOperator (P.map X₀)) hΓ_hs := by
    refine hilbertSchmidtOp_ext_rankOne fun u v ↦ ?_
    have hip :
        ∫ ω, ⟪TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) u v,
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (Y ω) (Y ω)⟫_ℝ ∂P' =
        ⟪TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) u v,
          ∫ ω, TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (Y ω) (Y ω) ∂P'⟫_ℝ := by
      simpa only [innerSL_apply_apply] using
        (innerSL ℝ (TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) u v)).integral_comp_comm hrk
    rw [← hip]
    simp_rw [show ∀ ω, ⟪TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) u v,
        TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (Y ω) (Y ω)⟫_ℝ = ⟪Y ω, u⟫_ℝ * ⟪Y ω, v⟫_ℝ
      from fun ω ↦ by rw [TauCeti.HilbertSchmidtOp.inner_rankOne, real_inner_comm v]]
    have hc : Continuous (fun x : H ↦ ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ) :=
      (continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)
    rw [← integral_map hY_meas.aemeasurable hc.aestronglyMeasurable, hY_law,
      integral_map hX₀_2.aestronglyMeasurable.aemeasurable hc.aestronglyMeasurable,
      ← inner_centeredCovarianceOperator_map_eq_integral hX₀_2 hX₀_mean u v,
      inner_rankOne_hilbertSchmidtOp,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt]
  simpa only [Function.comp_def] using
    ((TauCeti.HilbertSchmidtOp.postComp A).integral_comp_comm hrk).trans (congrArg _ h_rk_eq)

private lemma memLp_finset_sum' {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E} {p : ℝ≥0∞}
    (hf : ∀ i ∈ s, MemLp (f i) p P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    convert (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
    ext ω; exact Finset.sum_insert ha

private lemma integral_rademacher_smul_eq_zero {Ω' H E : Type*} [MeasurableSpace Ω']
    [MeasurableSpace H] {P' : Measure Ω'}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Ω' → H} {σ : Ω' → ℝ} {f : H → E}
    (hX_meas : Measurable X) (hσ_meas : Measurable σ)
    (hσ_law : HasLaw σ TauCeti.Probability.rademacherMeasure P')
    (hXσ_pair : IndepFun X σ P') (hf_meas : Measurable f) :
    ∫ ω, σ ω • f (X ω) ∂P' = 0 := by
  have hσ_zero : ∫ ω, σ ω ∂P' = 0 :=
    hσ_law.integral_eq.trans TauCeti.Probability.integral_id_rademacherMeasure
  have h := (hXσ_pair.symm.comp measurable_id hf_meas).integral_fun_smul_eq_smul_integral
    hσ_meas.aestronglyMeasurable (hf_meas.comp hX_meas).aestronglyMeasurable
  simpa only [Function.comp_apply, id_eq, hσ_zero, zero_smul] using h

private lemma integral_sq_hilbertSchmidtNorm_invSqrt_rankOne_le {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A) {lam : ℝ} (hlam : 0 < lam) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    ∫ ω, ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
        (InnerProductSpace.rankOne ℝ (X₀ ω) (X₀ ω))).hilbertSchmidtNorm ^ 2 ∂P ≤
      C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam := by
  intro Γ
  have hΓ_nn := centeredCovarianceOperator_nonneg P X₀
  have hΓ_tc := hA.traceClass_cov
  obtain ⟨ι, e, s, _, hs_nn, hs_sum, heig, htr_eq, _⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_traceClass_pos hΓ_nn hΓ_tc
  have hs_lam (k : ι) : 0 < s k + lam := by linarith [hs_nn k]
  let A := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  let S : H → TauCeti.HilbertSchmidtOp ℝ H H :=
    fun x ↦ TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne x x)
  have hS_norm (x : H) :
      ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
        (InnerProductSpace.rankOne ℝ x x)).hilbertSchmidtNorm ^ 2 = ‖S x‖ ^ 2 := by
    rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne, ← InnerProductSpace.rankOne_def]
  simp_rw [hS_norm]
  have hX₀_meas : AEMeasurable X₀ P := hA.2.1.aestronglyMeasurable.aemeasurable
  have hSX_mem : MemLp (fun ω ↦ S (X₀ ω)) 2 P :=
    (TauCeti.HilbertSchmidtOp.postComp A).comp_memLp' (memLp_rankOne_self hX₀_meas hA.2.1)
  have hSX_sq_int : Integrable (fun ω ↦ ‖S (X₀ ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hSX_mem.aestronglyMeasurable).1 hSX_mem
  have h_enn : ∫⁻ ω, ENNReal.ofReal (‖S (X₀ ω)‖ ^ 2) ∂P ≤
      ENNReal.ofReal (C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam) := by
    have hpt (ω : Ω) : ENNReal.ofReal (‖S (X₀ ω)‖ ^ 2) =
        ∑' p : ι × ι,
          ENNReal.ofReal (⟪X₀ ω, e p.1⟫_ℝ ^ 2 * ⟪X₀ ω, e p.2⟫_ℝ ^ 2 / (s p.1 + lam)) := by
      rw [← hS_norm, ContinuousLinearMap.sq_hilbertSchmidtNorm_invSqrt_comp_rankOne hΓ_nn hlam e s
        heig]
      have hs2 := summable_inner_sq_hilbertBasis e (X₀ ω)
      have hs1 : Summable (fun k : ι ↦ ⟪X₀ ω, e k⟫_ℝ ^ 2 / (s k + lam)) :=
        Summable.of_nonneg_of_le (fun k ↦ div_nonneg (sq_nonneg _) (hs_lam k).le)
          (fun k ↦ div_le_div_of_nonneg_left (sq_nonneg _) hlam (by linarith [hs_nn k]))
          (hs2.div_const lam)
      rw [ENNReal.ofReal_mul (tsum_nonneg fun k ↦ div_nonneg (sq_nonneg _) (hs_lam k).le),
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg (sq_nonneg _) (hs_lam k).le) hs1,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs2,
        ← ENNReal.tsum_mul_right]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [tsum_prod']
      refine tsum_congr fun k ↦ tsum_congr fun j ↦ ?_
      rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (hs_lam k).le)]; congr 1; ring
    have hmeas (p : ι × ι) : AEMeasurable (fun ω ↦
        ENNReal.ofReal (⟪X₀ ω, e p.1⟫_ℝ ^ 2 * ⟪X₀ ω, e p.2⟫_ℝ ^ 2 / (s p.1 + lam))) P :=
      ((((continuous_id.inner continuous_const).pow 2).mul
        ((continuous_id.inner continuous_const).pow 2)).div_const _
          |>.measurable.comp_aemeasurable hX₀_meas).ennreal_ofReal
    simp_rw [hpt]; rw [lintegral_tsum hmeas]
    have hpair (p : ι × ι) :
        ∫⁻ ω, ENNReal.ofReal (⟪X₀ ω, e p.1⟫_ℝ ^ 2 * ⟪X₀ ω, e p.2⟫_ℝ ^ 2 / (s p.1 + lam)) ∂P ≤
          ENNReal.ofReal (C_A ^ 4 * s p.1 * s p.2 / (s p.1 + lam)) := by
      have hp_mem (k : ι) : MemLp (fun ω ↦ ⟪X₀ ω, e k⟫_ℝ ^ 2) 2 P := by
        have hi : MemLp (fun ω ↦ ⟪X₀ ω, e k⟫_ℝ) ((4 : ℕ) : ℝ≥0∞) P :=
          hA.2.1.inner_const (𝕜 := ℝ) (e k)
        refine (memLp_two_iff_integrable_sq_norm (hi.aestronglyMeasurable.pow 2)).mpr
          ((hi.integrable_norm_pow (by norm_num)).congr (ae_of_all P fun ω ↦ ?_))
        change ‖⟪X₀ ω, e k⟫_ℝ‖ ^ 4 = ‖⟪X₀ ω, e k⟫_ℝ ^ 2‖ ^ 2
        simp only [Real.norm_eq_abs, sq_abs]
        rw [show |⟪X₀ ω, e k⟫_ℝ| ^ 4 = (|⟪X₀ ω, e k⟫_ℝ| ^ 2) ^ 2 by ring, sq_abs]
      have hint_p : Integrable
          (fun ω ↦ ⟪X₀ ω, e p.1⟫_ℝ ^ 2 * ⟪X₀ ω, e p.2⟫_ℝ ^ 2 / (s p.1 + lam)) P :=
        ((hp_mem p.1).integrable_mul (hp_mem p.2)).div_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_p (ae_of_all P fun _ ↦
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hs_lam p.1).le)]
      refine ENNReal.ofReal_le_ofReal ?_; rw [integral_div]
      refine div_le_div_of_nonneg_right ?_ (hs_lam p.1).le
      have hbd (k : ι) : Real.sqrt (∫ ω, (⟪X₀ ω, e k⟫_ℝ ^ 2) ^ 2 ∂P) ≤ C_A ^ 2 * s k := by
        have h2eq : ∫ ω, ⟪X₀ ω, e k⟫_ℝ ^ 2 ∂P = s k := by
          have hid := inner_centeredCovarianceOperator_map_eq_integral hA.memLp_two hA.2.2.1
            (e k) (e k)
          rw [heig k, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 k,
            one_pow, mul_one] at hid
          exact (integral_congr_ae (ae_of_all P fun ω ↦ sq _)).trans hid.symm
        rw [show (fun ω ↦ (⟪X₀ ω, e k⟫_ℝ ^ 2) ^ 2) = fun ω ↦ ⟪X₀ ω, e k⟫_ℝ ^ 4 by ext; ring]
        exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (sq_nonneg _) (hs_nn k),
          (hA.integral_inner_pow_four_le (e k)).trans_eq (by rw [h2eq]; ring)⟩
      exact (integral_mul_le_sqrt_mul_sqrt (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
        (hp_mem p.1) (hp_mem p.2)).trans ((mul_le_mul (hbd p.1) (hbd p.2)
          (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg _) (hs_nn p.1))).trans_eq (by ring))
    refine (tsum_le_tsum hpair).trans_eq ?_
    have heff_sum : Summable (fun k ↦ s k / (s k + lam)) :=
      Summable.of_nonneg_of_le (fun k ↦ div_nonneg (hs_nn k) (hs_lam k).le)
        (fun k ↦ div_le_div_of_nonneg_left (hs_nn k) hlam (by linarith [hs_nn k]))
        (hs_sum.div_const lam)
    rw [show C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam =
        C_A ^ 4 * Γ.effectiveDimension lam * Γ.operatorTrace by ring,
      ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hA.1.le 4)
        (ContinuousLinearMap.effectiveDimension_nonneg Γ lam)),
      ENNReal.ofReal_mul (pow_nonneg hA.1.le 4),
      ContinuousLinearMap.effectiveDimension_eq_tsum hΓ_nn hΓ_tc hlam e s heig, htr_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg (hs_nn k) (hs_lam k).le) heff_sum,
      ENNReal.ofReal_tsum_of_nonneg hs_nn hs_sum]
    have hmul : ENNReal.ofReal (C_A ^ 4) * ∑' k, ENNReal.ofReal (s k / (s k + lam)) =
        ∑' k, ENNReal.ofReal (C_A ^ 4) * ENNReal.ofReal (s k / (s k + lam)) :=
      ENNReal.tsum_mul_left.symm
    rw [hmul, ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_prod']
    refine tsum_congr fun k ↦ tsum_congr fun j ↦ ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hA.1.le 4), ← ENNReal.ofReal_mul
      (mul_nonneg (pow_nonneg hA.1.le 4) (div_nonneg (hs_nn k) (hs_lam k).le))]
    congr 1; ring
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _)
    hSX_sq_int.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg (pow_nonneg hA.1.le 4) (htr_eq.symm ▸ tsum_nonneg hs_nn))
      (ContinuousLinearMap.effectiveDimension_nonneg Γ lam)) h_enn

private lemma memLp_and_integral_sq_postComp_invSqrt_rankOne_le {Ω Ω' H : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    {X₀ : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A) {Y : Ω' → H}
    (hY_meas : Measurable Y) (hY_law : P'.map Y = P.map X₀) {lam : ℝ} (hlam : 0 < lam) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    let A := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
    let S : H → TauCeti.HilbertSchmidtOp ℝ H H :=
      fun x ↦ TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne x x)
    MemLp (fun ω ↦ S (Y ω)) 2 P' ∧
      ∫ ω, ‖S (Y ω)‖ ^ 2 ∂P' ≤ C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam := by
  intro Γ A S
  let _ : MeasurableSpace (TauCeti.HilbertSchmidtOp ℝ H H) := borel _
  have _ : BorelSpace (TauCeti.HilbertSchmidtOp ℝ H H) := ⟨rfl⟩
  refine ⟨(TauCeti.HilbertSchmidtOp.postComp A).comp_memLp'
    (memLp_rankOne_self hY_meas.aemeasurable (memLp_of_map_eq hA.2.1 hY_meas hY_law)), ?_⟩
  have hc : Continuous (fun x : H ↦ ‖S x‖ ^ 2) := (continuous_postComp_rankOne A).norm.pow 2
  rw [← integral_map hY_meas.aemeasurable hc.aestronglyMeasurable, hY_law,
    integral_map hA.2.1.aestronglyMeasurable.aemeasurable hc.aestronglyMeasurable]
  simpa only [S, A, TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne, ← InnerProductSpace.rankOne_def] using
    integral_sq_hilbertSchmidtNorm_invSqrt_rankOne_le hA hlam

end HilbertSchmidtHelpers

/-! ### 3. Weighted Hilbert–Schmidt MSE bounds -/

section MeanSquaredError

private lemma integral_average_sq_le_of_indep {Ω' E : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 0 < n) {Y : Fin n → Ω' → E} {B : ℝ}
    (hY_mem : ∀ i, MemLp (Y i) 2 P') (hY_mean : ∀ i, ∫ ω, Y i ω ∂P' = 0)
    (hY_indep : Set.Pairwise ↑(Finset.univ : Finset (Fin n)) fun i j ↦ Y i ⟂ᵢ[P'] Y j)
    (hY_sq : ∀ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂P' ≤ B) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Y i ω‖ ^ 2 ∂P' ≤ B / n := by
  simp_rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_pow]
  rw [integral_const_mul, TauCeti.integral_norm_sum_sq_of_pairwise_indepFun
    (fun i _ ↦ hY_mem i) (fun i _ ↦ hY_mean i) hY_indep]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P'
      ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _i : Fin n, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hY_sq i) (sq_nonneg _)
    _ = B / n := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn0]

/-- Weighted Hilbert–Schmidt mean-squared error bound for an i.i.d. sample
on `(Ω', P')` matching the distribution of `X₀` under `P`. -/
theorem prp_ttn_mse_of_law {Ω Ω' H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {n : ℕ} (hn : 0 < n) {X₀ : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A)
    {X : Fin n → Ω' → H} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P')
    (hX_law : ∀ i, P'.map (X i) = P.map X₀) {lam : ℝ} (hlam : 0 < lam) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    ∫ ω, ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
        (Γ - flrSampleCov X ω)).hilbertSchmidtNorm ^ 2 ∂P' ≤
      C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam / n := by
  intro Γ
  let _ : MeasurableSpace (TauCeti.HilbertSchmidtOp ℝ H H) := borel _
  have _ : BorelSpace (TauCeti.HilbertSchmidtOp ℝ H H) := ⟨rfl⟩
  have hΓ_hs := isHilbertSchmidt_of_traceClass_pos (centeredCovarianceOperator_nonneg P X₀)
    hA.traceClass_cov
  let A := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  let S : H → TauCeti.HilbertSchmidtOp ℝ H H :=
    fun x ↦ TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne x x)
  let G : TauCeti.HilbertSchmidtOp ℝ H H :=
    TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt Γ hΓ_hs)
  have hSY (i : Fin n) :=
    memLp_and_integral_sq_postComp_invSqrt_rankOne_le hA (hX_meas i) (hX_law i) hlam
  have hSi_mean (i : Fin n) : ∫ ω, S (X i ω) ∂P' = G :=
    integral_postComp_rankOne_eq hA.2.1 hA.2.2.1 (hX_meas i) (hX_law i) hΓ_hs A
  have h_eq (ω : Ω') :
      ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
        (Γ - flrSampleCov X ω)).hilbertSchmidtNorm ^ 2 =
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (S (X i ω) - G)‖ ^ 2 := by
    rw [← norm_average_rankOne_sub_eq hn Γ hΓ_hs A X ω]
  simp_rw [h_eq]
  refine integral_average_sq_le_of_indep hn (fun i ↦ (hSY i).1.sub (memLp_const G))
    (fun i ↦ by rw [integral_sub ((hSY i).1.integrable one_le_two) (integrable_const G),
      hSi_mean i, integral_const, probReal_univ, one_smul, sub_self])
    (fun _ _ _ _ hij ↦ (hX_indep.comp (fun _ x ↦ S x - G)
      fun _ ↦ (continuous_postComp_rankOne A).measurable.sub measurable_const).indepFun hij)
    fun i ↦ (show ∫ ω, ‖S (X i ω) - G‖ ^ 2 ∂P' ≤ ∫ ω, ‖S (X i ω)‖ ^ 2 ∂P' by
      rw [← hSi_mean i]; exact integral_norm_sub_integral_sq_le (hSY i).1).trans (hSY i).2

/-- **Lemma `prp:ttn`, MSE bound for $\Gamma - \Gamma_n$**. -/
theorem prp_ttn_mse {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {X₀ : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A)
    {X : Fin n → Ω → H} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = P.map X₀) {lam : ℝ} (hlam : 0 < lam) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    ∫ ω, ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
        (Γ - flrSampleCov X ω)).hilbertSchmidtNorm ^ 2 ∂P ≤
      C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam / n :=
  prp_ttn_mse_of_law hn hA hX_meas hX_indep hX_law hlam

/-- Weighted Hilbert–Schmidt mean-squared error bound for the Rademacher
symmetrized empirical covariance $\Gamma_{n,\sigma}$ on `(Ω', P')`. -/
theorem prp_ttn_mse_rademacher_of_law {Ω Ω' H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {n : ℕ} (hn : 0 < n) {X₀ : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A)
    {X : Fin n → Ω' → H} {σ : Fin n → Ω' → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hσ_meas : ∀ i, Measurable (σ i))
    (hσ_law : ∀ i, HasLaw (σ i) TauCeti.Probability.rademacherMeasure P')
    (hXσ_indep : iIndepFun (fun i ω ↦ (X i ω, σ i ω)) P')
    (hXσ_pair : ∀ i, IndepFun (X i) (σ i) P')
    (hX_law : ∀ i, P'.map (X i) = P.map X₀) {lam : ℝ} (hlam : 0 < lam) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    ∫ ω, ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
        (flrRademacherCov X (fun i ↦ σ i ω) ω)).hilbertSchmidtNorm ^ 2 ∂P' ≤
      C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam / n := by
  intro Γ
  let _ : MeasurableSpace (TauCeti.HilbertSchmidtOp ℝ H H) := borel _
  have _ : BorelSpace (TauCeti.HilbertSchmidtOp ℝ H H) := ⟨rfl⟩
  let A := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  let S : H → TauCeti.HilbertSchmidtOp ℝ H H :=
    fun x ↦ TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne x x)
  have hS_cont := continuous_postComp_rankOne A
  have hσ_abs (i : Fin n) : ∀ᵐ ω ∂P', |σ i ω| = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hσ_law i).map_eq).mono fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  have hSY (i : Fin n) :=
    memLp_and_integral_sq_postComp_invSqrt_rankOne_le hA (hX_meas i) (hX_law i) hlam
  have h_eq (ω : Ω') :
      ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
        (flrRademacherCov X (fun i ↦ σ i ω) ω)).hilbertSchmidtNorm ^ 2 =
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, σ i ω • S (X i ω)‖ ^ 2 := by
    rw [← norm_average_rademacher_rankOne_eq A X σ ω]
  simp_rw [h_eq]
  refine integral_average_sq_le_of_indep hn
    (fun i ↦ (hSY i).1.mono
      ((hσ_meas i).smul (hS_cont.measurable.comp (hX_meas i))).aestronglyMeasurable
      ((hσ_abs i).mono fun ω hω ↦ by
        change ‖σ i ω • S (X i ω)‖ ≤ ‖S (X i ω)‖
        rw [norm_smul, Real.norm_eq_abs, hω, one_mul]))
    (fun i ↦ integral_rademacher_smul_eq_zero (hX_meas i) (hσ_meas i) (hσ_law i)
      (hXσ_pair i) hS_cont.measurable)
    (fun _ _ _ _ hij ↦ (hXσ_indep.comp (fun _ p ↦ p.2 • S p.1)
      fun _ ↦ (continuous_snd.smul (hS_cont.comp continuous_fst)).measurable).indepFun hij)
    fun i ↦ ?_
  have hnorm (ω : Ω') (hω : |σ i ω| = 1) : ‖σ i ω • S (X i ω)‖ ^ 2 = ‖S (X i ω)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, hω, one_mul]
  rw [integral_congr_ae ((hσ_abs i).mono hnorm)]
  exact (hSY i).2

/-- **Lemma `prp:ttn`, Rademacher MSE bound for $\Gamma_{n,\sigma}$**. -/
theorem prp_ttn_mse_rademacher {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {X₀ : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A)
    {X : Fin n → Ω → H} {σ : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hσ_meas : ∀ i, Measurable (σ i))
    (hσ_law : ∀ i, HasLaw (σ i) TauCeti.Probability.rademacherMeasure P)
    (hXσ_indep : iIndepFun (fun i ω ↦ (X i ω, σ i ω)) P)
    (hXσ_pair : ∀ i, IndepFun (X i) (σ i) P)
    (hX_law : ∀ i, P.map (X i) = P.map X₀) {lam : ℝ} (hlam : 0 < lam) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    ∫ ω, ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
        (flrRademacherCov X (fun i ↦ σ i ω) ω)).hilbertSchmidtNorm ^ 2 ∂P ≤
      C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam / n :=
  prp_ttn_mse_rademacher_of_law hn hA hX_meas hσ_meas hσ_law hXσ_indep hXσ_pair hX_law hlam

end MeanSquaredError

/-! ### 4. Sub-gamma coordinate tail bounds and truncation helpers -/

section SubGammaTailHelpers

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have hexp4 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    rw [← inv_le_inv₀ (by norm_num) (Real.exp_pos _), ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hexp2 : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  exact (Real.lt_log_iff_exp_lt two_pos).mpr hexp2

private lemma log_half_lt_of_lt_half {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1 / 2) :
    1 ≤ 2 * Real.log (n / δ) ∧
      Real.log (8 * ((n : ℝ) + 1) / δ) ≤ 5 * Real.log (n / δ) ∧
      Real.log (4 / δ) ≤ 3 * Real.log (n / δ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2lt : (2 : ℝ) < (n : ℝ) / δ := (lt_div_iff₀ hδ₀).mpr (by linarith)
  have h1log : 1 ≤ 2 * Real.log ((n : ℝ) / δ) := by
    linarith [half_lt_log_two, Real.log_lt_log zero_lt_two h2lt]
  have h8 : 8 * ((n : ℝ) + 1) / δ ≤ ((n : ℝ) / δ) ^ 5 := by
    have hpow : (16 : ℝ) ≤ ((n : ℝ) / δ) ^ 4 :=
      (by norm_num : (16 : ℝ) = (2 : ℝ) ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) h2lt.le 4)
    calc 8 * ((n : ℝ) + 1) / δ ≤ 8 * (2 * (n : ℝ)) / δ := by gcongr; linarith
      _ = 16 * ((n : ℝ) / δ) := by ring
      _ ≤ ((n : ℝ) / δ) ^ 4 * ((n : ℝ) / δ) := by gcongr
      _ = ((n : ℝ) / δ) ^ 5 := by ring
  have h4 : 4 / δ ≤ ((n : ℝ) / δ) ^ 3 := by
    have hpow : (4 : ℝ) ≤ ((n : ℝ) / δ) ^ 2 :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) h2lt.le 2)
    calc 4 / δ ≤ 4 * (n : ℝ) / δ := by gcongr; exact le_mul_of_one_le_right (by norm_num) hn1
      _ = 4 * ((n : ℝ) / δ) := by ring
      _ ≤ ((n : ℝ) / δ) ^ 2 * ((n : ℝ) / δ) := by gcongr
      _ = ((n : ℝ) / δ) ^ 3 := by ring
  exact ⟨h1log, (Real.log_le_log (by positivity) h8).trans_eq (by rw [Real.log_pow]; norm_num),
    (Real.log_le_log (by positivity) h4).trans_eq (by rw [Real.log_pow]; norm_num)⟩

section TailSection
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → H} {C_A : ℝ}
  {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}

private lemma twoSidedSubGamma_coord_sq_sub_one (hA : IsFLRAssumpA P X₀ C_A)
    (hE : IsFLRAssumpE P X₀ e s K) (k : ℕ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ⟪X₀ ω, e k⟫_ℝ ^ 2 / s k - 1) (256 * K ^ 2) (4 * K) P := by
  have hs_pos := hE.2.1 k
  have hcov : ∫ ω', ⟪X₀ ω', e k⟫_ℝ ^ 2 ∂P = s k := by
    have hid := inner_centeredCovarianceOperator_map_eq_integral hA.memLp_two hA.2.2.1 (e k) (e k)
    rw [hE.2.2.2.1 k, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 k,
      one_pow, mul_one] at hid
    exact (integral_congr_ae (ae_of_all P fun ω ↦ sq _)).trans hid.symm
  have hint_eq : ∫ ω', (⟪X₀ ω', e k⟫_ℝ / Real.sqrt (s k)) ^ 2 ∂P = 1 := by
    rw [show (fun ω' ↦ (⟪X₀ ω', e k⟫_ℝ / Real.sqrt (s k)) ^ 2) =
        fun ω' ↦ (s k)⁻¹ * ⟪X₀ ω', e k⟫_ℝ ^ 2 from
      funext fun ω' ↦ by rw [div_pow, Real.sq_sqrt hs_pos.le, div_eq_inv_mul],
      integral_const_mul, hcov, inv_mul_cancel₀ hs_pos.ne']
  refine (hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF (hE.2.2.2.2.2 k)).congr
    (.of_forall fun ω ↦ ?_)
  dsimp only; rw [hint_eq, div_pow, Real.sq_sqrt hs_pos.le]

private lemma tail_weighted_coord_sq_tsum_le (hA : IsFLRAssumpA P X₀ C_A)
    (hE : IsFLRAssumpE P X₀ e s K) {w : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : Summable w)
    {M₀ V₀ W₀ R u : ℝ} (hV0_nn : 0 ≤ V₀) (hW0_nn : 0 ≤ W₀) (hu : 0 ≤ u)
    (hM0 : ∑' k, w k ≤ M₀) (hV0 : ∑' k, w k ^ 2 ≤ V₀) (hW0 : ∀ k, w k ≤ W₀)
    (hR : ∀ k, w k ≤ R * s k) :
    P.real {ω | M₀ + Real.sqrt (512 * (K : ℝ) ^ 2 * V₀ * u) + 4 * (K : ℝ) * W₀ * u <
        ∑' k, w k * (⟪X₀ ω, e k⟫_ℝ ^ 2 / s k)} ≤ Real.exp (-u) := by
  have hs_pos := hE.2.1
  have hsq_sum := summable_sq_of_nonneg hw_nn hw_sum
  let q : ℝ := M₀ + Real.sqrt (512 * (K : ℝ) ^ 2 * V₀ * u) + 4 * (K : ℝ) * W₀ * u
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, w k * (⟪X₀ ω, e k⟫_ℝ ^ 2 / s k)
  have h_partial (N : ℕ) : P.real {ω | q < S N ω} ≤ Real.exp (-u) := by
    have hsum_sg := HasTwoSidedSubGammaMGF.sum_of_iIndepFun
      (hE.2.2.2.2.1.comp (fun k r ↦ w k * (r ^ 2 / s k - 1)) fun k ↦ by fun_prop)
      (s := Finset.range N) fun k _ ↦ (twoSidedSubGamma_coord_sq_sub_one hA hE k).const_mul (w k)
    let v_bd : ℝ≥0 := ⟨256 * (K : ℝ) ^ 2 * V₀, by positivity⟩
    let c_bd : ℝ≥0 := ⟨4 * (K : ℝ) * W₀, by positivity⟩
    have hv_le : (∑ k ∈ Finset.range N, ‖w k‖₊ ^ 2 * (256 * K ^ 2)) ≤ v_bd := by
      rw [← NNReal.coe_le_coe]; push_cast
      calc ∑ k ∈ Finset.range N, |w k| ^ 2 * (256 * (K : ℝ) ^ 2)
          = 256 * (K : ℝ) ^ 2 * ∑ k ∈ Finset.range N, w k ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [sq_abs, mul_comm]
        _ ≤ 256 * (K : ℝ) ^ 2 * V₀ := mul_le_mul_of_nonneg_left
            ((hsq_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans hV0) (by positivity)
    have hc_le : ((Finset.range N).sup fun k ↦ ‖w k‖₊ * (4 * K)) ≤ c_bd := by
      refine Finset.sup_le fun k _ ↦ ?_; rw [← NNReal.coe_le_coe]; push_cast
      rw [Real.norm_of_nonneg (hw_nn k)]
      change w k * (4 * (K : ℝ)) ≤ 4 * (K : ℝ) * W₀
      nlinarith [hW0 k, show 0 ≤ (K : ℝ) from K.2]
    have htail := ((hsum_sg.mono hv_le hc_le).right).measureReal_gt_quantile_le hu
    have hm_le : (∑ k ∈ Finset.range N, w k) ≤ M₀ :=
      (hw_sum.sum_le_tsum _ fun _ _ ↦ hw_nn _).trans hM0
    have heq_diff (ω : Ω) : (∑ k ∈ Finset.range N,
        ((fun r ↦ w k * (r ^ 2 / s k - 1)) ∘ fun ω ↦ ⟪X₀ ω, e k⟫_ℝ) ω) =
        S N ω - ∑ k ∈ Finset.range N, w k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [Function.comp_apply]; ring
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans htail
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [heq_diff]
    have hcoef : Real.sqrt (2 * (v_bd : ℝ) * u) + (c_bd : ℝ) * u =
        Real.sqrt (512 * (K : ℝ) ^ 2 * V₀ * u) + 4 * (K : ℝ) * W₀ * u := by
      change Real.sqrt (2 * (256 * (K : ℝ) ^ 2 * V₀) * u) + (4 * (K : ℝ) * W₀) * u = _
      congr 1; congr 1; ring
    rw [hcoef]; linarith
  have heq_set : {ω | q < ∑' k, w k * (⟪X₀ ω, e k⟫_ℝ ^ 2 / s k)} = ⋃ N : ℕ, {ω | q < S N ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    have hterm_nn (k : ℕ) : 0 ≤ w k * (⟪X₀ ω, e k⟫_ℝ ^ 2 / s k) :=
      mul_nonneg (hw_nn k) (div_nonneg (sq_nonneg _) (hs_pos k).le)
    have hsum_x : Summable (fun k : ℕ ↦ w k * (⟪X₀ ω, e k⟫_ℝ ^ 2 / s k)) := by
      refine Summable.of_nonneg_of_le hterm_nn (fun k ↦ ?_)
        ((summable_inner_sq_hilbertBasis e (X₀ ω)).mul_left R)
      calc w k * (⟪X₀ ω, e k⟫_ℝ ^ 2 / s k) ≤ (R * s k) * (⟪X₀ ω, e k⟫_ℝ ^ 2 / s k) :=
            mul_le_mul_of_nonneg_right (hR k) (div_nonneg (sq_nonneg _) (hs_pos k).le)
        _ = R * ⟪X₀ ω, e k⟫_ℝ ^ 2 := by field_simp [(hs_pos k).ne']
    exact ⟨fun hlt ↦ (hsum_x.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds hlt)).exists,
      fun ⟨N, hN⟩ ↦ hN.trans_le (hsum_x.sum_le_tsum _ fun _ _ ↦ hterm_nn _)⟩
  have hmono : Monotone (fun N : ℕ ↦ {ω | q < S N ω}) := fun _ _ hmn _ hω ↦
    lt_of_lt_of_le hω (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      fun k _ _ ↦ mul_nonneg (hw_nn k) (div_nonneg (sq_nonneg _) (hs_pos k).le))
  rw [heq_set, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _)
    (le_of_tendsto (MeasureTheory.tendsto_measure_iUnion_atTop (μ := P) hmono)
      (Filter.Eventually.of_forall fun N ↦
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal (by simpa only [measureReal_def] using h_partial N))))

private lemma tail_invSqrt_norm_sq_le (hA : IsFLRAssumpA P X₀ C_A)
    (hE : IsFLRAssumpE P X₀ e s K) {lam u : ℝ} (hlam : 0 < lam) (hu : 0 ≤ u) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    P.real {ω | Γ.effectiveDimension lam +
        Real.sqrt (512 * (K : ℝ) ^ 2 * Γ.effectiveDimension lam * u) + 4 * (K : ℝ) * u <
        ‖ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H)) (X₀ ω)‖ ^ 2} ≤
      Real.exp (-u) := by
  intro Γ
  have hΓ_nn := centeredCovarianceOperator_nonneg P X₀
  let w : ℕ → ℝ := fun k ↦ s k / (s k + lam)
  have hw_nn (k : ℕ) : 0 ≤ w k := div_nonneg (hE.2.1 k).le (by linarith [hE.2.1 k])
  have hw_le1 (k : ℕ) : w k ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith [hE.2.1 k])
  have hw_sum : Summable w := Summable.of_nonneg_of_le hw_nn
    (fun k ↦ div_le_div_of_nonneg_left (hE.2.1 k).le hlam (by linarith [hE.2.1 k]))
    (hE.2.2.1.div_const lam)
  have h_eff : ∑' k, w k = Γ.effectiveDimension lam :=
    (ContinuousLinearMap.effectiveDimension_eq_tsum hΓ_nn hA.traceClass_cov hlam e s
      hE.2.2.2.1).symm
  have hw_sq_le : ∑' k, w k ^ 2 ≤ Γ.effectiveDimension lam :=
    ((Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by nlinarith [hw_nn k, hw_le1 k])
      hw_sum).tsum_le_tsum (fun k ↦ by nlinarith [hw_nn k, hw_le1 k]) hw_sum).trans_eq h_eff
  have heq (ω : Ω) :
      ‖ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H)) (X₀ ω)‖ ^ 2 =
        ∑' k, w k * (⟪X₀ ω, e k⟫_ℝ ^ 2 / s k) := by
    rw [ContinuousLinearMap.norm_sq_invSqrt_eq_tsum hΓ_nn hlam e s hE.2.2.2.1]
    exact tsum_congr fun k ↦ by dsimp only [w]; field_simp [(hE.2.1 k).ne']
  simpa only [heq, mul_one] using tail_weighted_coord_sq_tsum_le hA hE hw_nn hw_sum
    (ContinuousLinearMap.effectiveDimension_nonneg Γ lam) zero_le_one hu h_eff.le hw_sq_le hw_le1
    (R := lam⁻¹) fun k ↦ by
      dsimp only [w]; rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hlam (by linarith [hE.2.1 k])) (hE.2.1 k).le

private lemma tail_norm_sq_le (hA : IsFLRAssumpA P X₀ C_A) (hE : IsFLRAssumpE P X₀ e s K)
    {u : ℝ} (hu : 0 ≤ u) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    P.real {ω | Γ.operatorTrace +
        Real.sqrt (512 * (K : ℝ) ^ 2 * (∑' j, s j ^ 2) * u) +
        4 * (K : ℝ) * Real.sqrt (∑' j, s j ^ 2) * u < ‖X₀ ω‖ ^ 2} ≤ Real.exp (-u) := by
  intro Γ
  have htr : ∑' j, s j = Γ.operatorTrace :=
    (operatorTrace_centeredCovarianceOperator_map_eq_tsum hA.memLp_two hA.2.2.1 e s
      hE.2.2.2.1).1.symm
  have hsq_sum := summable_sq_of_nonneg (fun j ↦ (hE.2.1 j).le) hE.2.2.1
  have heq (ω : Ω) : ‖X₀ ω‖ ^ 2 = ∑' j, s j * (⟪X₀ ω, e j⟫_ℝ ^ 2 / s j) := by
    rw [← real_inner_self_eq_norm_sq, ← e.tsum_inner_mul_inner (X₀ ω) (X₀ ω)]
    exact tsum_congr fun j ↦ by
      rw [real_inner_comm (e j) (X₀ ω), ← sq]; field_simp [(hE.2.1 j).ne']
  simpa only [heq] using tail_weighted_coord_sq_tsum_le hA hE (fun j ↦ (hE.2.1 j).le) hE.2.2.1
    (tsum_nonneg fun _ ↦ sq_nonneg _) (Real.sqrt_nonneg _) hu htr.le le_rfl
    (fun j ↦ Real.le_sqrt_of_sq_le (hsq_sum.le_tsum j fun _ _ ↦ sq_nonneg _))
    (R := 1) fun j ↦ by rw [one_mul]

end TailSection

end SubGammaTailHelpers

/-! ### 5. Exponential tail bounds -/

section ExponentialTail

private lemma measureReal_iUnion_not_mem_le {Ω Ω' H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace H] {P : Measure Ω} {P' : Measure Ω'}
    {X₀ : Ω → H} (hX₀_meas : AEMeasurable X₀ P) {n : ℕ}
    {X : Fin n → Ω' → H} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P'.map (X i) = P.map X₀) {E₀ : Set H} (hE₀_meas : MeasurableSet E₀)
    {δ : ℝ} (hδ₀ : 0 < δ) (hE₀_tail : P.real {ω | X₀ ω ∉ E₀} ≤ δ / (4 * ((n : ℝ) + 1))) :
    P'.real (⋃ i : Fin n, {ω | X i ω ∉ E₀}) ≤ δ / 2 := by
  have hi (i : Fin n) : P'.real {ω | X i ω ∉ E₀} ≤ δ / (4 * ((n : ℝ) + 1)) := by
    have heq : P' {ω | X i ω ∉ E₀} = P {ω | X₀ ω ∉ E₀} := by
      change P' (X i ⁻¹' E₀ᶜ) = P (X₀ ⁻¹' E₀ᶜ)
      rw [← Measure.map_apply (hX_meas i) hE₀_meas.compl, hX_law i,
        Measure.map_apply_of_aemeasurable hX₀_meas hE₀_meas.compl]
    rwa [measureReal_def, heq, ← measureReal_def]
  calc P'.real (⋃ i : Fin n, {ω | X i ω ∉ E₀})
      ≤ ∑ i : Fin n, P'.real {ω | X i ω ∉ E₀} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, (δ / (4 * ((n : ℝ) + 1))) := Finset.sum_le_sum fun i _ ↦ hi i
    _ = ((n : ℝ) / ((n : ℝ) + 1)) * (δ / 4) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    _ ≤ 1 * (δ / 4) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith))
        (by positivity)
    _ ≤ δ / 2 := by linarith

private lemma trunc_indicator_props {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (TauCeti.HilbertSchmidtOp ℝ H H)]
    [BorelSpace (TauCeti.HilbertSchmidtOp ℝ H H)] (A : H →L[ℝ] H) {E₀ : Set H} {B : ℝ}
    (hB_pos : 0 < B) (hE₀_meas : MeasurableSet E₀)
    (hS_bd : ∀ x ∈ E₀,
      ‖TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne x x)‖ ≤ B) :
    let S : H → TauCeti.HilbertSchmidtOp ℝ H H :=
      fun x ↦ TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne x x)
    let g := Set.indicator E₀ S
    Measurable g ∧ (∀ x, ‖g x‖ ≤ B) ∧ (∀ x, ‖g x‖ ≤ ‖S x‖) := by
  intro S g
  refine ⟨(continuous_postComp_rankOne A).measurable.indicator hE₀_meas, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [g]; by_cases hx : x ∈ E₀
    · rw [Set.indicator_of_mem hx]; exact hS_bd x hx
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact hB_pos.le
  · dsimp only [g]; by_cases hx : x ∈ E₀
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _

private lemma raw_tail_bound_le {K M D W₀ u logTerm c_fac : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hW0 : 0 ≤ W₀) (hu : 0 ≤ u)
    (hlog : u ≤ 5 * logTerm) (hlog_nn : 0 ≤ logTerm)
    (hc1 : M / D + 1 / 2 ≤ c_fac) (hc2 : 1280 * K ^ 2 + 20 * K * W₀ ≤ c_fac) :
    M + Real.sqrt (512 * K ^ 2 * D * u) + 4 * K * W₀ * u ≤ c_fac * (D + logTerm) := by
  have ham : Real.sqrt (512 * K ^ 2 * D * u) ≤ D / 2 + 256 * K ^ 2 * u :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (D - 512 * K ^ 2 * u)]⟩
  have hM_eq : M = (M / D) * D := (div_mul_cancel₀ M hD.ne').symm
  have h5 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 256 * K ^ 2 + 4 * K * W₀ by positivity)
  calc M + Real.sqrt (512 * K ^ 2 * D * u) + 4 * K * W₀ * u
      ≤ (M / D + 1 / 2) * D + (256 * K ^ 2 + 4 * K * W₀) * u := by linarith
    _ ≤ (M / D + 1 / 2) * D + (1280 * K ^ 2 + 20 * K * W₀) * logTerm := by linarith
    _ ≤ c_fac * D + c_fac * logTerm := by gcongr
    _ = c_fac * (D + logTerm) := by ring

section ExpPrivate
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → H} {C_A : ℝ}
  {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0}

private lemma flr_cov_setup (hA : IsFLRAssumpA P X₀ C_A) (hE : IsFLRAssumpE P X₀ e s K)
    {lam : ℝ} (hlam : 0 < lam) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    let C := flrCovExpConst C_A K Γ.operatorTrace (∑' j, s j ^ 2)
    let c_fac := Γ.operatorTrace / (∑' j, s j ^ 2) + 2 + 1280 * (K : ℝ) ^ 2 +
      20 * (K : ℝ) * (1 + Real.sqrt (∑' j, s j ^ 2))
    0 < Γ.operatorTrace ∧ 0 < Γ.effectiveDimension lam ∧ 0 < ∑' j, s j ^ 2 ∧
      12 * c_fac ≤ C ∧ 4 * C_A ^ 2 * Real.sqrt Γ.operatorTrace ≤ C := by
  intro Γ C c_fac
  have htr_pos : 0 < Γ.operatorTrace := by
    rw [(operatorTrace_centeredCovarianceOperator_map_eq_tsum hA.memLp_two hA.2.2.1 e s
      hE.2.2.2.1).1]
    exact hE.2.2.1.tsum_pos (fun j ↦ (hE.2.1 j).le) 0 (hE.2.1 0)
  have heff_pos : 0 < Γ.effectiveDimension lam := by
    rw [ContinuousLinearMap.effectiveDimension_eq_tsum (centeredCovarianceOperator_nonneg P X₀)
      hA.traceClass_cov hlam e s hE.2.2.2.1]
    exact (Summable.of_nonneg_of_le (fun k ↦ div_nonneg (hE.2.1 k).le (by linarith [hE.2.1 k]))
      (fun k ↦ div_le_div_of_nonneg_left (hE.2.1 k).le hlam (by linarith [hE.2.1 k]))
      (hE.2.2.1.div_const lam)).tsum_pos
      (fun k ↦ div_nonneg (hE.2.1 k).le (by linarith [hE.2.1 k])) 0
      (div_pos (hE.2.1 0) (by linarith [hE.2.1 0]))
  have hsumSq_pos : 0 < ∑' j, s j ^ 2 :=
    (summable_sq_of_nonneg (fun j ↦ (hE.2.1 j).le) hE.2.2.1).tsum_pos
      (fun _ ↦ sq_nonneg _) 0 (sq_pos_of_pos (hE.2.1 0))
  refine ⟨htr_pos, heff_pos, hsumSq_pos, ?_⟩
  simp only [C, flrCovExpConst_def, max_eq_right htr_pos.le, max_eq_right hsumSq_pos.le,
    max_eq_right (NNReal.coe_nonneg K)]
  exact ⟨by linarith [show 0 ≤ 4 * C_A ^ 2 * Real.sqrt Γ.operatorTrace by positivity],
    by linarith [show 0 ≤ 12 * c_fac by dsimp only [c_fac]; positivity]⟩

private lemma trunc_ball_exists (hA : IsFLRAssumpA P X₀ C_A) (hE : IsFLRAssumpE P X₀ e s K)
    {n : ℕ} (hn : 0 < n) {lam δ : ℝ} (hlam : 0 < lam) (hδ₀ : 0 < δ) (hδ_lt : δ < 1 / 2) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    let A := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
    let S : H → TauCeti.HilbertSchmidtOp ℝ H H :=
      fun x ↦ TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne x x)
    let c_fac := Γ.operatorTrace / (∑' j, s j ^ 2) + 2 + 1280 * (K : ℝ) ^ 2 +
      20 * (K : ℝ) * (1 + Real.sqrt (∑' j, s j ^ 2))
    ∃ (E₀ : Set H) (B : ℝ), 0 < B ∧ MeasurableSet E₀ ∧ (∀ x ∈ E₀, ‖S x‖ ≤ B) ∧
      B ≤ c_fac * Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) ∧
      P.real {ω | X₀ ω ∉ E₀} ≤ δ / (4 * ((n : ℝ) + 1)) := by
  intro Γ A S c_fac
  obtain ⟨htr_pos, heff_pos, hsumSq_pos, _, _⟩ := flr_cov_setup hA hE hlam
  obtain ⟨_, hlog8, _⟩ := log_half_lt_of_lt_half hn hδ₀ hδ_lt
  let δ' : ℝ := δ / (2 * ((n : ℝ) + 1))
  let u : ℝ := Real.log (4 / δ')
  have hu_pos : 0 < u := Real.log_pos ((one_lt_div (by positivity)).mpr
    (by dsimp only [δ']; rw [div_lt_iff₀ (by positivity)]; linarith))
  have hu_le : u ≤ 5 * Real.log ((n : ℝ) / δ) :=
    (show u = Real.log (8 * ((n : ℝ) + 1) / δ) by
      dsimp only [u, δ']; congr 1; field_simp; ring) ▸ hlog8
  let S_sq : ℝ := ∑' j, s j ^ 2
  let M₁_raw : ℝ := Γ.operatorTrace + Real.sqrt (512 * (K : ℝ) ^ 2 * S_sq * u) +
    4 * (K : ℝ) * Real.sqrt S_sq * u
  let M₂_raw : ℝ := Γ.effectiveDimension lam +
    Real.sqrt (512 * (K : ℝ) ^ 2 * Γ.effectiveDimension lam * u) + 4 * (K : ℝ) * u
  have hM1_pos : 0 < M₁_raw := by dsimp only [M₁_raw]; positivity
  have hM2_pos : 0 < M₂_raw := by dsimp only [M₂_raw]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
  have hc_pos : 0 < c_fac := by dsimp only [c_fac]; positivity
  have hM1_le : M₁_raw ≤ c_fac * flrCovTailM1 s n δ := by
    rw [flrCovTailM1_def]
    exact raw_tail_bound_le K.2 hsumSq_pos (Real.sqrt_nonneg _) hu_pos.le hu_le hlog_nn
      (by dsimp only [c_fac, S_sq]; linarith [show 0 ≤ 1280 * (K : ℝ) ^ 2 +
        20 * (K : ℝ) * (1 + Real.sqrt (∑' j, s j ^ 2)) by positivity])
      (by dsimp only [c_fac, S_sq]; linarith [show 0 ≤ Γ.operatorTrace / (∑' j, s j ^ 2) +
        20 * (K : ℝ) by positivity])
  have hM2_le : M₂_raw ≤ c_fac * flrCovTailM2 Γ n lam δ := by
    have heff' : 0 < Γ.effectiveDimension lam := heff_pos
    rw [flrCovTailM2_def]
    have h_raw := raw_tail_bound_le (K := (K : ℝ)) (M := Γ.effectiveDimension lam)
      (c_fac := c_fac) K.2 heff' zero_le_one hu_pos.le hu_le hlog_nn
      (by
        rw [div_self heff'.ne']
        dsimp only [c_fac]
        linarith [show 0 ≤ Γ.operatorTrace / (∑' j, s j ^ 2) + 1280 * (K : ℝ) ^ 2 +
          20 * (K : ℝ) * (1 + Real.sqrt (∑' j, s j ^ 2)) by positivity])
      (by
        rw [mul_one]
        dsimp only [c_fac]
        calc 1280 * (K : ℝ) ^ 2 + 20 * (K : ℝ)
            ≤ 1280 * (K : ℝ) ^ 2 + 20 * (K : ℝ) * (1 + Real.sqrt (∑' j, s j ^ 2)) :=
              add_le_add le_rfl (le_mul_of_one_le_right
                (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) K.2)
                (le_add_of_nonneg_right (Real.sqrt_nonneg (∑' j, s j ^ 2))))
          _ ≤ Γ.operatorTrace / (∑' j, s j ^ 2) + 2 + 1280 * (K : ℝ) ^ 2 +
                20 * (K : ℝ) * (1 + Real.sqrt (∑' j, s j ^ 2)) :=
              add_le_add (le_add_of_nonneg_left
                (add_nonneg (div_nonneg htr_pos.le hsumSq_pos.le) zero_le_two)) le_rfl)
    simpa only [mul_one] using h_raw
  let E₀ : Set H := {x : H | ‖x‖ ^ 2 ≤ M₁_raw ∧ ‖A x‖ ^ 2 ≤ M₂_raw}
  refine ⟨E₀, Real.sqrt (M₁_raw * M₂_raw), by positivity,
    ((continuous_norm.pow 2).measurable measurableSet_Iic).inter
      ((A.continuous.norm.pow 2).measurable measurableSet_Iic), fun x hx ↦ ?_, ?_, ?_⟩
  · have hnorm : ‖S x‖ = ‖x‖ * ‖A x‖ := by
      rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
        TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
        TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne, ← InnerProductSpace.rankOne_def,
        InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_def,
        ContinuousLinearMap.hilbertSchmidtNorm_rankOne]
    rw [hnorm, Real.sqrt_mul hM1_pos.le]
    exact mul_le_mul (Real.le_sqrt_of_sq_le hx.1) (Real.le_sqrt_of_sq_le hx.2)
      (norm_nonneg _) (Real.sqrt_nonneg _)
  · calc Real.sqrt (M₁_raw * M₂_raw)
        ≤ Real.sqrt ((c_fac * flrCovTailM1 s n δ) * (c_fac * flrCovTailM2 Γ n lam δ)) :=
          Real.sqrt_le_sqrt (mul_le_mul hM1_le hM2_le hM2_pos.le
            (mul_nonneg hc_pos.le (flrCovTailM1_def s n δ ▸ add_nonneg hsumSq_pos.le hlog_nn)))
      _ = c_fac * Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) := by
          rw [show (c_fac * flrCovTailM1 s n δ) * (c_fac * flrCovTailM2 Γ n lam δ) =
              c_fac ^ 2 * (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le]
  · have hsub : {ω | X₀ ω ∉ E₀} ⊆
        {ω | M₁_raw < ‖X₀ ω‖ ^ 2} ∪ {ω | M₂_raw < ‖A (X₀ ω)‖ ^ 2} := fun ω hω ↦ by
      simpa only [Set.mem_ofPred_eq, Set.mem_union, E₀, not_and_or, not_le] using hω
    have hexp_u : Real.exp (-u) = δ' / 4 := by
      dsimp only [u]; rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) (by positivity))]
      field_simp
    calc P.real {ω | X₀ ω ∉ E₀}
        ≤ P.real ({ω | M₁_raw < ‖X₀ ω‖ ^ 2} ∪ {ω | M₂_raw < ‖A (X₀ ω)‖ ^ 2}) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ P.real {ω | M₁_raw < ‖X₀ ω‖ ^ 2} + P.real {ω | M₂_raw < ‖A (X₀ ω)‖ ^ 2} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-u) + Real.exp (-u) :=
          add_le_add (tail_norm_sq_le hA hE hu_pos.le)
            (tail_invSqrt_norm_sq_le hA hE hlam hu_pos.le)
      _ = δ / (4 * ((n : ℝ) + 1)) := by rw [hexp_u]; dsimp only [δ']; field_simp; ring

private lemma prp_ttn_exp_core {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace (TauCeti.HilbertSchmidtOp ℝ H H)]
    [BorelSpace (TauCeti.HilbertSchmidtOp ℝ H H)] {n : ℕ} (hn : 0 < n)
    (hA : IsFLRAssumpA P X₀ C_A) (hE : IsFLRAssumpE P X₀ e s K) {lam δ : ℝ} (hlam : 0 < lam)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {Z : Ω' → ℝ} (hZ_meas : Measurable Z)
    (hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) P')
    (hZ_mse : ∫ ω, Z ω ^ 2 ∂P' ≤
      C_A ^ 4 * (centeredCovarianceOperator (P.map X₀)).operatorTrace *
        (centeredCovarianceOperator (P.map X₀)).effectiveDimension lam / n)
    (h_lt_half : δ < 1 / 2 → ∀ (E₀ : Set H) (B : ℝ), 0 < B → MeasurableSet E₀ →
      (∀ x ∈ E₀, ‖TauCeti.HilbertSchmidtOp.postComp
        (ContinuousLinearMap.invSqrt
          (centeredCovarianceOperator (P.map X₀) + lam • (1 : H →L[ℝ] H)))
        (TauCeti.HilbertSchmidtOp.rankOne x x)‖ ≤ B) →
      P.real {ω | X₀ ω ∉ E₀} ≤ δ / (4 * ((n : ℝ) + 1)) →
      ∃ (T : Fin n → Ω' → TauCeti.HilbertSchmidtOp ℝ H H) (bias : ℝ) (E_bad : Set Ω'),
        (∀ i, Measurable (T i)) ∧ iIndepFun T P' ∧ (∀ i, ∫ ω, T i ω ∂P' = 0) ∧
        (∀ i, ∀ᵐ ω ∂P', ‖T i ω‖ ≤ 2 * B) ∧
        (∀ i, ∫ ω, ‖T i ω‖ ^ 2 ∂P' ≤
          C_A ^ 4 * (centeredCovarianceOperator (P.map X₀)).operatorTrace *
            (centeredCovarianceOperator (P.map X₀)).effectiveDimension lam) ∧
        0 ≤ bias ∧ bias ≤ (1 / 2) * C_A ^ 2 *
          Real.sqrt (centeredCovarianceOperator (P.map X₀)).operatorTrace *
          Real.sqrt ((centeredCovarianceOperator (P.map X₀)).effectiveDimension lam * δ / n) ∧
        P'.real E_bad ≤ δ / 2 ∧
        ∀ ω ∉ E_bad, Z ω ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, T i ω‖ + bias) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    let C := flrCovExpConst C_A K Γ.operatorTrace (∑' j, s j ^ 2)
    1 - δ ≤ P'.real {ω | Z ω ≤ C * (Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) / n +
      Real.sqrt (Γ.effectiveDimension lam / n)) * Real.log (n / δ) +
      C * Real.sqrt (Γ.effectiveDimension lam * δ / n)} := by
  intro Γ C
  let RHS := C * (Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) / n +
      Real.sqrt (Γ.effectiveDimension lam / n)) * Real.log (n / δ) +
    C * Real.sqrt (Γ.effectiveDimension lam * δ / n)
  obtain ⟨htr_pos, heff_pos, _, hC_fac, hC_CA⟩ := flr_cov_setup hA hE hlam
  have hCA_pos := hA.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
  have hC_pos : 0 < C := flrCovExpConst_pos _ _ _ _
  have htail_le : P'.real {ω | RHS < Z ω} ≤ δ := by
    rcases lt_or_ge δ (1 / 2) with hδ_lt | hδ_ge
    · obtain ⟨E₀, B, hB_pos, hE₀_meas, hS_bd, hB_le, hE₀_tail⟩ :=
        trunc_ball_exists hA hE hn hlam hδ₀ hδ_lt
      obtain ⟨T, bias, E_bad, hT_meas, hT_indep, hT_mean, hT_ae, hT_sq, hbias_nn, hbias_le,
        hbad_tail, hZ_good⟩ := h_lt_half hδ_lt E₀ B hB_pos hE₀_meas hS_bd hE₀_tail
      let σ_Y : ℝ := C_A ^ 2 * Real.sqrt (Γ.operatorTrace * Γ.effectiveDimension lam)
      let L_Y : ℝ := 2 * B
      have hσ_sq : σ_Y ^ 2 = C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam := by
        dsimp only [σ_Y]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hT_mom (i : Fin n) : HasYurinskyMoments (T i) P' σ_Y L_Y :=
        hasYurinskyMoments_of_ae_norm_le (hT_meas i).aestronglyMeasurable (by positivity)
          (by dsimp only [L_Y]; positivity) (hT_ae i) ((hT_sq i).trans_eq hσ_sq.symm)
      have hT_int (i : Fin n) : Integrable (T i) P' :=
        (integrable_const (2 * B)).mono' (hT_meas i).aestronglyMeasurable (hT_ae i)
      have hyur := hT_indep.one_sub_le_measureReal_norm_average_lt_quantile_yurinsky hn
        hT_int hT_mean hT_mom (div_pos hδ₀ zero_lt_two) (by linarith)
      let q_yur : ℝ := (2 * L_Y * Real.log (2 / (δ / 2)) +
        Real.sqrt (2 * (∑ _i : Fin n, σ_Y ^ 2) * Real.log (2 / (δ / 2)))) / (n : ℝ)
      let E_yur : Set Ω' := {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, T i ω‖ < q_yur}
      have hEy_null : NullMeasurableSet E_yur P' :=
        ((continuous_norm.measurable.comp ((Finset.measurable_sum Finset.univ fun i _ ↦
          hT_meas i).const_smul ((n : ℝ)⁻¹))) measurableSet_Iio).nullMeasurableSet
      have hEy_compl : P'.real E_yurᶜ ≤ δ / 2 := by
        change 1 - δ / 2 ≤ P'.real E_yur at hyur
        have hc := measureReal_compl₀ hEy_null; rw [probReal_univ] at hc; linarith
      obtain ⟨h1log, _, h4log⟩ := log_half_lt_of_lt_half hn hδ₀ hδ_lt
      have h2div : 2 / (δ / 2) = 4 / δ := by ring
      have h4_nn : 0 ≤ Real.log (4 / δ) := Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
      have hq1 : 2 * L_Y * Real.log (4 / δ) / n ≤
          C * (Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) / n) *
            Real.log (n / δ) := by
        have hM_nn : 0 ≤ Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) :=
          Real.sqrt_nonneg _
        rw [show 2 * L_Y = 4 * B by dsimp only [L_Y]; ring]
        calc 4 * B * Real.log (4 / δ) / n
            ≤ 4 * ((Γ.operatorTrace / (∑' j, s j ^ 2) + 2 + 1280 * (K : ℝ) ^ 2 +
                  20 * (K : ℝ) * (1 + Real.sqrt (∑' j, s j ^ 2))) *
                Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ)) *
                (3 * Real.log (n / δ)) / n := by gcongr
          _ = (12 * (Γ.operatorTrace / (∑' j, s j ^ 2) + 2 + 1280 * (K : ℝ) ^ 2 +
                  20 * (K : ℝ) * (1 + Real.sqrt (∑' j, s j ^ 2)))) *
                (Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) / n) *
                Real.log (n / δ) := by ring
          _ ≤ C * (Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) / n) *
                Real.log (n / δ) := by gcongr
      have hq2 : Real.sqrt (2 * (∑ _i : Fin n, σ_Y ^ 2) * Real.log (4 / δ)) / n ≤
          C * Real.sqrt (Γ.effectiveDimension lam / n) * Real.log (n / δ) := by
        have hlog_sq : Real.log (n / δ) ≤ 2 * (Real.log (n / δ)) ^ 2 := by
          nlinarith [h1log, hlog_nn]
        have hsum_σ : ∑ _i : Fin n, σ_Y ^ 2 =
            n * C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam := by
          simp [Finset.sum_const, nsmul_eq_mul, hσ_sq]; ring
        have hrad : 2 * (∑ _i : Fin n, σ_Y ^ 2) * Real.log (4 / δ) ≤
            (4 * C_A ^ 2 * Real.sqrt Γ.operatorTrace * Real.log (n / δ)) ^ 2 *
              (n * Γ.effectiveDimension lam) := by
          have hnon : 0 ≤ n * C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam := by
            positivity
          calc 2 * (∑ _i : Fin n, σ_Y ^ 2) * Real.log (4 / δ)
              ≤ 2 * (n * C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam) *
                  (3 * Real.log (n / δ)) := by rw [hsum_σ]; gcongr
            _ ≤ 16 * (n * C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam) *
                  (Real.log (n / δ)) ^ 2 := by nlinarith [hlog_sq]
            _ = (4 * C_A ^ 2 * Real.sqrt Γ.operatorTrace * Real.log (n / δ)) ^ 2 *
                  (n * Γ.effectiveDimension lam) := by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt htr_pos.le]; ring
        calc Real.sqrt (2 * (∑ _i : Fin n, σ_Y ^ 2) * Real.log (4 / δ)) / n
            ≤ (4 * C_A ^ 2 * Real.sqrt Γ.operatorTrace) *
                (Real.sqrt (n * Γ.effectiveDimension lam) / Real.sqrt (n ^ 2)) *
                Real.log (n / δ) := by
              rw [Real.sqrt_sq hn_pos.le]
              calc Real.sqrt (2 * (∑ _i : Fin n, σ_Y ^ 2) * Real.log (4 / δ)) / n
                  ≤ Real.sqrt ((4 * C_A ^ 2 * Real.sqrt Γ.operatorTrace * Real.log (n / δ)) ^ 2 *
                        (n * Γ.effectiveDimension lam)) / n :=
                    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hrad) hn_pos.le
                _ = (4 * C_A ^ 2 * Real.sqrt Γ.operatorTrace) *
                      (Real.sqrt (n * Γ.effectiveDimension lam) / n) * Real.log (n / δ) := by
                    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
          _ = (4 * C_A ^ 2 * Real.sqrt Γ.operatorTrace) *
                Real.sqrt (Γ.effectiveDimension lam / n) * Real.log (n / δ) := by
              rw [← Real.sqrt_div (by positivity),
                show n * Γ.effectiveDimension lam / n ^ 2 = Γ.effectiveDimension lam / n by
                  field_simp [hn_pos.ne']]
          _ ≤ C * Real.sqrt (Γ.effectiveDimension lam / n) * Real.log (n / δ) := by gcongr
      have hq3 : bias ≤ C * Real.sqrt (Γ.effectiveDimension lam * δ / n) :=
        hbias_le.trans (mul_le_mul_of_nonneg_right
          (by linarith [show 0 ≤ C_A ^ 2 * Real.sqrt Γ.operatorTrace by positivity])
          (Real.sqrt_nonneg _))
      have hq_le : q_yur + bias ≤ RHS := by
        dsimp only [q_yur, RHS]; rw [h2div, add_div]; linarith [hq1, hq2, hq3]
      have hsub : {ω | RHS < Z ω} ⊆ E_yurᶜ ∪ E_bad := fun ω hω ↦ by
        by_contra hnot; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
        have h1 : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, T i ω‖ < q_yur := hnot.1
        have h2 : Z ω ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, T i ω‖ + bias := hZ_good ω hnot.2
        simp only [Set.mem_ofPred_eq] at hω; linarith
      exact (measureReal_mono hsub (measure_ne_top P' _)).trans
        ((measureReal_union_le _ _).trans (by linarith))
    · let η : ℝ := 2 * C_A ^ 2 * Real.sqrt (Γ.operatorTrace * Γ.effectiveDimension lam / n)
      have hη_pos : 0 < η := by dsimp only [η]; positivity
      have hη_le : η ≤ RHS := by
        have h1 : 0 ≤ C * (Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) / n +
            Real.sqrt (Γ.effectiveDimension lam / n)) * Real.log (n / δ) := by positivity
        have h2 : Real.sqrt (Γ.effectiveDimension lam / n) ≤
            2 * Real.sqrt (Γ.effectiveDimension lam * δ / n) := by
          rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (by
            rw [show (2 : ℝ) ^ 2 * (Γ.effectiveDimension lam * δ / n) =
              4 * δ * (Γ.effectiveDimension lam / n) by ring]
            exact le_mul_of_one_le_left (by positivity) (by linarith))
        have h3 : η ≤ (4 * C_A ^ 2 * Real.sqrt Γ.operatorTrace) *
            Real.sqrt (Γ.effectiveDimension lam * δ / n) := by
          dsimp only [η]
          rw [show Γ.operatorTrace * Γ.effectiveDimension lam / n =
              Γ.operatorTrace * (Γ.effectiveDimension lam / n) by ring,
            Real.sqrt_mul htr_pos.le]
          calc 2 * C_A ^ 2 *
                (Real.sqrt Γ.operatorTrace * Real.sqrt (Γ.effectiveDimension lam / n))
              ≤ 2 * C_A ^ 2 * (Real.sqrt Γ.operatorTrace *
                  (2 * Real.sqrt (Γ.effectiveDimension lam * δ / n))) := by gcongr
            _ = (4 * C_A ^ 2 * Real.sqrt Γ.operatorTrace) *
                  Real.sqrt (Γ.effectiveDimension lam * δ / n) := by ring
        dsimp only [RHS]
        linarith [h3.trans (mul_le_mul_of_nonneg_right hC_CA (Real.sqrt_nonneg _))]
      have hmk := TauCeti.meas_gt_le_div_sq_of_integral_sq_le hZ_sq_int hZ_mse hη_pos
      have hmk_real : P'.real {ω | η < Z ω} ≤
          (C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam / n) / η ^ 2 := by
        rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmk
      have htr0 : Γ.operatorTrace ≠ 0 := htr_pos.ne'
      have heff0 : Γ.effectiveDimension lam ≠ 0 := heff_pos.ne'
      have hdiv_eq :
          (C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam / n) / η ^ 2 = 1 / 4 := by
        dsimp only [η]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hCA_pos.ne', htr0, heff0, hn_pos.ne']; ring
      exact (measureReal_mono (fun ω (hω : ω ∈ {ω | RHS < Z ω}) ↦
          (hη_le.trans_lt hω : ω ∈ {ω | η < Z ω})) (measure_ne_top P' _)).trans
        (hmk_real.trans (by rw [hdiv_eq]; linarith))
  have hc := measureReal_compl₀ (μ := P') (s := {ω | RHS < Z ω})
    (hZ_meas measurableSet_Ioi).nullMeasurableSet
  rw [show ({ω | RHS < Z ω})ᶜ = {ω | Z ω ≤ RHS} by ext ω; simp [not_lt], probReal_univ] at hc
  dsimp only [RHS] at hc; linarith

end ExpPrivate

/-- **Lemma `prp:ttn`, explicit-constant exponential tail bound for
$\Gamma - \Gamma_n$**. -/
theorem prp_ttn_exp_explicit {Ω Ω' H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n : ℕ} (hn : 0 < n)
    {X₀ : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A)
    {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0} (hE : IsFLRAssumpE P X₀ e s K)
    {X : Fin n → Ω' → H} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P')
    (hX_law : ∀ i, P'.map (X i) = P.map X₀) {lam δ : ℝ} (hlam : 0 < lam)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    1 - δ ≤ P'.real {ω | ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
        (Γ - flrSampleCov X ω)).hilbertSchmidtNorm ≤
      flrCovExpConst C_A K Γ.operatorTrace (∑' j, s j ^ 2) *
        (Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) / n +
          Real.sqrt (Γ.effectiveDimension lam / n)) * Real.log (n / δ) +
        flrCovExpConst C_A K Γ.operatorTrace (∑' j, s j ^ 2) *
          Real.sqrt (Γ.effectiveDimension lam * δ / n)} := by
  intro Γ
  let _ : MeasurableSpace (TauCeti.HilbertSchmidtOp ℝ H H) := borel _
  have _ : BorelSpace (TauCeti.HilbertSchmidtOp ℝ H H) := ⟨rfl⟩
  have hΓ_hs := isHilbertSchmidt_of_traceClass_pos (centeredCovarianceOperator_nonneg P X₀)
    hA.traceClass_cov
  let A := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  let S : H → TauCeti.HilbertSchmidtOp ℝ H H :=
    fun x ↦ TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne x x)
  let G : TauCeti.HilbertSchmidtOp ℝ H H :=
    TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt Γ hΓ_hs)
  let Z : Ω' → ℝ := fun ω ↦ (A.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm
  have hZ_eq (ω : Ω') : Z ω = ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (S (X i ω) - G)‖ :=
    (norm_average_rankOne_sub_eq hn Γ hΓ_hs A X ω).symm
  have hS_cont := continuous_postComp_rankOne A
  have hZ_meas : Measurable Z := by
    rw [show Z = fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (S (X i ω) - G)‖ from funext hZ_eq]
    exact continuous_norm.measurable.comp ((Finset.measurable_sum Finset.univ fun i _ ↦
      (hS_cont.measurable.comp (hX_meas i)).sub_const G).const_smul ((n : ℝ)⁻¹))
  have hSY (i : Fin n) :=
    memLp_and_integral_sq_postComp_invSqrt_rankOne_le hA (hX_meas i) (hX_law i) hlam
  have hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) P' := by
    have hmem : MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (S (X i ω) - G)) 2 P' :=
      (memLp_finset_sum' Finset.univ fun i _ ↦ (hSY i).1.sub (memLp_const G)).const_smul
        ((n : ℝ)⁻¹)
    simpa only [hZ_eq] using (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  refine prp_ttn_exp_core hn hA hE hlam hδ₀ hδ₁ hZ_meas hZ_sq_int
    (prp_ttn_mse_of_law hn hA hX_meas hX_indep hX_law hlam)
    fun _ E₀ B hB_pos hE₀_meas hS_bd hE₀_tail ↦ ?_
  let g : H → TauCeti.HilbertSchmidtOp ℝ H H := Set.indicator E₀ S
  obtain ⟨hg_meas, hg_bd, hg_le_S⟩ := trunc_indicator_props A hB_pos hE₀_meas hS_bd
  let i₀ : Fin n := ⟨0, hn⟩
  let μ_g : TauCeti.HilbertSchmidtOp ℝ H H := ∫ ω', g (X i₀ ω') ∂P'
  have hgi_int (i : Fin n) : Integrable (fun ω ↦ g (X i ω)) P' :=
    (integrable_const B).mono' (hg_meas.comp (hX_meas i)).aestronglyMeasurable
      (ae_of_all P' fun ω ↦ hg_bd _)
  have hgi_mean (i : Fin n) : ∫ ω, g (X i ω) ∂P' = μ_g := by
    rw [← integral_map (hX_meas i).aemeasurable hg_meas.aestronglyMeasurable, hX_law i,
      ← hX_law i₀, integral_map (hX_meas i₀).aemeasurable hg_meas.aestronglyMeasurable]
  have hμ_g_bd : ‖μ_g‖ ≤ B :=
    (norm_integral_le_integral_norm _).trans ((integral_mono (hgi_int i₀).norm
      (integrable_const B) fun ω' ↦ hg_bd _).trans_eq (by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
  let T : Fin n → Ω' → TauCeti.HilbertSchmidtOp ℝ H H := fun i ω ↦ g (X i ω) - μ_g
  have hbias_le : ‖G - μ_g‖ ≤ (1 / 2) * C_A ^ 2 * Real.sqrt Γ.operatorTrace *
      Real.sqrt (Γ.effectiveDimension lam * δ / n) := by
    have hG_eq : G = ∫ ω', S (X i₀ ω') ∂P' :=
      (integral_postComp_rankOne_eq hA.2.1 hA.2.2.1 (hX_meas i₀) (hX_law i₀) hΓ_hs A).symm
    have hdiff_eq : G - μ_g = ∫ ω', (S (X i₀ ω') - g (X i₀ ω')) ∂P' := by
      rw [hG_eq, integral_sub ((hSY i₀).1.integrable one_le_two) (hgi_int i₀)]
    let bad₀ : Set Ω' := {ω' | X i₀ ω' ∉ E₀}
    have hbad₀_meas : MeasurableSet bad₀ := (hX_meas i₀) hE₀_meas.compl
    have hind_mem : MemLp (bad₀.indicator (fun _ ↦ (1 : ℝ))) 2 P' :=
      (memLp_const (1 : ℝ)).mono' ((measurable_const.indicator hbad₀_meas).aestronglyMeasurable)
        (ae_of_all P' fun ω' ↦ by by_cases hω : ω' ∈ bad₀ <;> simp [hω])
    have hind_sq : ∫ ω', (bad₀.indicator (fun _ ↦ (1 : ℝ)) ω') ^ 2 ∂P' = P'.real bad₀ := by
      rw [show (fun ω' ↦ (bad₀.indicator (fun _ ↦ (1 : ℝ)) ω') ^ 2) = bad₀.indicator 1 from
        funext fun ω' ↦ by by_cases hω : ω' ∈ bad₀ <;> simp [hω],
        integral_indicator_one hbad₀_meas]
    have hbad₀_prob : P'.real bad₀ ≤ δ / (4 * ((n : ℝ) + 1)) := by
      have heq : P' bad₀ = P {ω | X₀ ω ∉ E₀} := by
        change P' (X i₀ ⁻¹' E₀ᶜ) = P (X₀ ⁻¹' E₀ᶜ)
        rw [← Measure.map_apply (hX_meas i₀) hE₀_meas.compl, hX_law i₀,
          Measure.map_apply_of_aemeasurable hA.2.1.aestronglyMeasurable.aemeasurable
            hE₀_meas.compl]
      rwa [measureReal_def, heq, ← measureReal_def]
    have hcs : ‖G - μ_g‖ ≤
        Real.sqrt (P'.real bad₀) * Real.sqrt (∫ ω', ‖S (X i₀ ω')‖ ^ 2 ∂P') := by
      rw [hdiff_eq, ← hind_sq]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [show (fun ω' ↦ ‖S (X i₀ ω') - g (X i₀ ω')‖) =
          fun ω' ↦ bad₀.indicator (fun _ ↦ (1 : ℝ)) ω' * ‖S (X i₀ ω')‖ from
        funext fun ω' ↦ by by_cases hx : X i₀ ω' ∈ E₀ <;> simp [g, bad₀, hx]]
      exact integral_mul_le_sqrt_mul_sqrt (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (fun _ ↦ norm_nonneg _) hind_mem (hSY i₀).1.norm
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have htr_nn : 0 ≤ Γ.operatorTrace := (operatorTrace_centeredCovarianceOperator_map_eq_tsum
      hA.memLp_two hA.2.2.1 e s hE.2.2.2.1).1.symm ▸ tsum_nonneg fun j ↦ (hE.2.1 j).le
    have h1 : Real.sqrt (P'.real bad₀) ≤ Real.sqrt (δ / (4 * n)) :=
      Real.sqrt_le_sqrt (hbad₀_prob.trans (div_le_div_of_nonneg_left hδ₀.le (by positivity)
        (by linarith)))
    have h2 : Real.sqrt (∫ ω', ‖S (X i₀ ω')‖ ^ 2 ∂P') ≤
        C_A ^ 2 * Real.sqrt (Γ.operatorTrace * Γ.effectiveDimension lam) := by
      have heq2 : C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam =
          (C_A ^ 2 * Real.sqrt (Γ.operatorTrace * Γ.effectiveDimension lam)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg htr_nn
          (ContinuousLinearMap.effectiveDimension_nonneg Γ lam))]; ring
      exact (Real.sqrt_le_sqrt (hSY i₀).2).trans_eq (by rw [heq2, Real.sqrt_sq (by positivity)])
    calc ‖G - μ_g‖ ≤ Real.sqrt (δ / (4 * n)) *
            (C_A ^ 2 * Real.sqrt (Γ.operatorTrace * Γ.effectiveDimension lam)) :=
          hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (1 / 2) * C_A ^ 2 * Real.sqrt Γ.operatorTrace *
            Real.sqrt (Γ.effectiveDimension lam * δ / n) := by
          rw [show δ / (4 * (n : ℝ)) = (1 / 2) ^ 2 * (δ / n) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num), Real.sqrt_mul htr_nn,
            show Γ.effectiveDimension lam * δ / n = Γ.effectiveDimension lam * (δ / n) by ring,
            Real.sqrt_mul (ContinuousLinearMap.effectiveDimension_nonneg Γ lam)]
          ring
  refine ⟨T, ‖G - μ_g‖, ⋃ i : Fin n, {ω | X i ω ∉ E₀},
    fun i ↦ (hg_meas.comp (hX_meas i)).sub_const μ_g,
    hX_indep.comp (fun _ x ↦ g x - μ_g) fun _ ↦ hg_meas.sub_const μ_g,
    fun i ↦ by rw [integral_sub (hgi_int i) (integrable_const μ_g), hgi_mean i, integral_const,
      probReal_univ, one_smul, sub_self],
    fun i ↦ ae_of_all P' fun ω ↦ (norm_sub_le _ _).trans (by linarith [hg_bd (X i ω), hμ_g_bd]),
    fun i ↦ ?_, norm_nonneg _, hbias_le,
    measureReal_iUnion_not_mem_le hA.2.1.aestronglyMeasurable.aemeasurable hX_meas hX_law
      hE₀_meas hδ₀ hE₀_tail,
    fun ω hω ↦ ?_⟩
  · have hgi_mem : MemLp (fun ω ↦ g (X i ω)) 2 P' :=
      (memLp_const B).mono' (hg_meas.comp (hX_meas i)).aestronglyMeasurable
        (ae_of_all P' fun ω ↦ hg_bd _)
    have hvar : ∫ ω, ‖T i ω‖ ^ 2 ∂P' ≤ ∫ ω, ‖g (X i ω)‖ ^ 2 ∂P' := by
      dsimp only [T]; rw [← hgi_mean i]; exact integral_norm_sub_integral_sq_le hgi_mem
    have hle : ∫ ω, ‖g (X i ω)‖ ^ 2 ∂P' ≤ ∫ ω, ‖S (X i ω)‖ ^ 2 ∂P' :=
      integral_mono ((memLp_two_iff_integrable_sq_norm hgi_mem.aestronglyMeasurable).1 hgi_mem)
        ((memLp_two_iff_integrable_sq_norm (hSY i).1.aestronglyMeasurable).1 (hSY i).1)
        fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hg_le_S (X i ω)) 2
    exact hvar.trans (hle.trans (hSY i).2)
  · have hall : ∀ i : Fin n, X i ω ∈ E₀ := fun i ↦ by
      by_contra hni; exact hω (Set.mem_iUnion.mpr ⟨i, hni⟩)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsum_eq : (n : ℝ)⁻¹ • ∑ i : Fin n, (S (X i ω) - G) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, T i ω - (G - μ_g) := by
      have hTi (i : Fin n) : T i ω = (S (X i ω) - G) + (G - μ_g) := by
        dsimp only [T, g]; rw [Set.indicator_of_mem (hall i)]; abel
      simp_rw [hTi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hn0, one_smul]
      abel
    change Z ω ≤ _; rw [hZ_eq, hsum_eq]; exact norm_sub_le _ _

/-- **Lemma `prp:ttn`, existential-constant exponential tail bound for
$\Gamma - \Gamma_n$**. -/
theorem prp_ttn_exp {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A)
    {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0} (hE : IsFLRAssumpE P X₀ e s K) :
    ∃ C > 0, ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {n : ℕ}, 0 < n → ∀ {X : Fin n → Ω' → H},
      (∀ i, Measurable (X i)) → iIndepFun X P' → (∀ i, P'.map (X i) = P.map X₀) →
      ∀ {lam δ : ℝ}, 0 < lam → 0 < δ → δ < 1 →
      let Γ := centeredCovarianceOperator (P.map X₀)
      1 - δ ≤ P'.real {ω | ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
          (Γ - flrSampleCov X ω)).hilbertSchmidtNorm ≤
        C * (Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) / n +
          Real.sqrt (Γ.effectiveDimension lam / n)) * Real.log (n / δ) +
          C * Real.sqrt (Γ.effectiveDimension lam * δ / n)} :=
  ⟨flrCovExpConst C_A K (centeredCovarianceOperator (P.map X₀)).operatorTrace (∑' j, s j ^ 2),
    flrCovExpConst_pos _ _ _ _,
    fun {_ _ _ _ _} hn {_} hX_meas hX_indep hX_law {_ _} hlam hδ₀ hδ₁ ↦
      prp_ttn_exp_explicit hn hA hE hX_meas hX_indep hX_law hlam hδ₀ hδ₁⟩

/-- **Lemma `prp:ttn`, explicit-constant exponential tail bound for the
Rademacher symmetrized covariance $\Gamma_{n,\sigma}$**. -/
theorem prp_ttn_exp_rademacher_explicit {Ω Ω' H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n : ℕ} (hn : 0 < n)
    {X₀ : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A)
    {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0} (hE : IsFLRAssumpE P X₀ e s K)
    {X : Fin n → Ω' → H} {σ : Fin n → Ω' → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hσ_meas : ∀ i, Measurable (σ i))
    (hσ_law : ∀ i, HasLaw (σ i) TauCeti.Probability.rademacherMeasure P')
    (hXσ_indep : iIndepFun (fun i ω ↦ (X i ω, σ i ω)) P')
    (hXσ_pair : ∀ i, IndepFun (X i) (σ i) P')
    (hX_law : ∀ i, P'.map (X i) = P.map X₀) {lam δ : ℝ} (hlam : 0 < lam)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let Γ := centeredCovarianceOperator (P.map X₀)
    1 - δ ≤ P'.real {ω | ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
        (flrRademacherCov X (fun i ↦ σ i ω) ω)).hilbertSchmidtNorm ≤
      flrCovExpConst C_A K Γ.operatorTrace (∑' j, s j ^ 2) *
        (Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) / n +
          Real.sqrt (Γ.effectiveDimension lam / n)) * Real.log (n / δ) +
        flrCovExpConst C_A K Γ.operatorTrace (∑' j, s j ^ 2) *
          Real.sqrt (Γ.effectiveDimension lam * δ / n)} := by
  intro Γ
  let _ : MeasurableSpace (TauCeti.HilbertSchmidtOp ℝ H H) := borel _
  have _ : BorelSpace (TauCeti.HilbertSchmidtOp ℝ H H) := ⟨rfl⟩
  let A := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  let S : H → TauCeti.HilbertSchmidtOp ℝ H H :=
    fun x ↦ TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne x x)
  let Z : Ω' → ℝ := fun ω ↦ (A.comp (flrRademacherCov X (fun i ↦ σ i ω) ω)).hilbertSchmidtNorm
  have hZ_eq (ω : Ω') : Z ω = ‖(n : ℝ)⁻¹ • ∑ i : Fin n, σ i ω • S (X i ω)‖ :=
    (norm_average_rademacher_rankOne_eq A X σ ω).symm
  have hS_cont := continuous_postComp_rankOne A
  have hσ_abs (i : Fin n) : ∀ᵐ ω ∂P', |σ i ω| = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hσ_law i).map_eq).mono fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  have hZ_meas : Measurable Z := by
    rw [show Z = fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, σ i ω • S (X i ω)‖ from funext hZ_eq]
    exact continuous_norm.measurable.comp ((Finset.measurable_sum Finset.univ fun i _ ↦
      (hσ_meas i).smul (hS_cont.measurable.comp (hX_meas i))).const_smul ((n : ℝ)⁻¹))
  have hSY (i : Fin n) :=
    memLp_and_integral_sq_postComp_invSqrt_rankOne_le hA (hX_meas i) (hX_law i) hlam
  have hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) P' := by
    have hmem : MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, σ i ω • S (X i ω)) 2 P' :=
      (memLp_finset_sum' Finset.univ fun i _ ↦
        (hSY i).1.mono
          ((hσ_meas i).smul (hS_cont.measurable.comp (hX_meas i))).aestronglyMeasurable
          ((hσ_abs i).mono fun ω hω ↦ by
            change ‖σ i ω • S (X i ω)‖ ≤ ‖S (X i ω)‖
            rw [norm_smul, Real.norm_eq_abs, hω, one_mul])).const_smul ((n : ℝ)⁻¹)
    simpa only [hZ_eq] using (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  refine prp_ttn_exp_core hn hA hE hlam hδ₀ hδ₁ hZ_meas hZ_sq_int
    (prp_ttn_mse_rademacher_of_law hn hA hX_meas hσ_meas hσ_law hXσ_indep hXσ_pair hX_law hlam)
    fun _ E₀ B hB_pos hE₀_meas hS_bd hE₀_tail ↦ ?_
  let g : H → TauCeti.HilbertSchmidtOp ℝ H H := Set.indicator E₀ S
  obtain ⟨hg_meas, hg_bd, hg_le_S⟩ := trunc_indicator_props A hB_pos hE₀_meas hS_bd
  let T : Fin n → Ω' → TauCeti.HilbertSchmidtOp ℝ H H := fun i ω ↦ σ i ω • g (X i ω)
  refine ⟨T, 0, ⋃ i : Fin n, {ω | X i ω ∉ E₀},
    fun i ↦ (hσ_meas i).smul (hg_meas.comp (hX_meas i)),
    hXσ_indep.comp (fun _ p ↦ p.2 • g p.1)
      fun _ ↦ (measurable_snd.smul (hg_meas.comp measurable_fst)),
    fun i ↦ integral_rademacher_smul_eq_zero (hX_meas i) (hσ_meas i) (hσ_law i)
      (hXσ_pair i) hg_meas,
    fun i ↦ (hσ_abs i).mono fun ω hω ↦ ?_, fun i ↦ ?_, le_rfl, by positivity,
    measureReal_iUnion_not_mem_le hA.2.1.aestronglyMeasurable.aemeasurable hX_meas hX_law
      hE₀_meas hδ₀ hE₀_tail, fun ω hω ↦ ?_⟩
  · dsimp only [T]; rw [norm_smul, Real.norm_eq_abs, hω, one_mul]; linarith [hg_bd (X i ω)]
  · have h_norm (ω : Ω') (hω : |σ i ω| = 1) : ‖T i ω‖ ^ 2 = ‖g (X i ω)‖ ^ 2 := by
      dsimp only [T]; rw [norm_smul, Real.norm_eq_abs, hω, one_mul]
    rw [integral_congr_ae ((hσ_abs i).mono h_norm)]
    have hg_mem : MemLp (fun ω ↦ g (X i ω)) 2 P' :=
      (memLp_const B).mono' (hg_meas.comp (hX_meas i)).aestronglyMeasurable
        (ae_of_all P' fun ω ↦ hg_bd _)
    exact (integral_mono ((memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).1 hg_mem)
      ((memLp_two_iff_integrable_sq_norm (hSY i).1.aestronglyMeasurable).1 (hSY i).1)
      fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hg_le_S (X i ω)) 2).trans (hSY i).2
  · have hall : ∀ i : Fin n, X i ω ∈ E₀ := fun i ↦ by
      by_contra hni; exact hω (Set.mem_iUnion.mpr ⟨i, hni⟩)
    have hsum_eq : ∑ i : Fin n, σ i ω • S (X i ω) = ∑ i : Fin n, T i ω :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [T, g]; rw [Set.indicator_of_mem (hall i)]
    change Z ω ≤ _; rw [hZ_eq, hsum_eq, add_zero]

/-- **Lemma `prp:ttn`, existential-constant exponential tail bound for the
Rademacher symmetrized covariance $\Gamma_{n,\sigma}$**. -/
theorem prp_ttn_exp_rademacher {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A)
    {e : HilbertBasis ℕ ℝ H} {s : ℕ → ℝ} {K : ℝ≥0} (hE : IsFLRAssumpE P X₀ e s K) :
    ∃ C > 0, ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {n : ℕ}, 0 < n → ∀ {X : Fin n → Ω' → H} {σ : Fin n → Ω' → ℝ},
      (∀ i, Measurable (X i)) → (∀ i, Measurable (σ i)) →
      (∀ i, HasLaw (σ i) TauCeti.Probability.rademacherMeasure P') →
      iIndepFun (fun i ω ↦ (X i ω, σ i ω)) P' → (∀ i, IndepFun (X i) (σ i) P') →
      (∀ i, P'.map (X i) = P.map X₀) → ∀ {lam δ : ℝ}, 0 < lam → 0 < δ → δ < 1 →
      let Γ := centeredCovarianceOperator (P.map X₀)
      1 - δ ≤ P'.real {ω | ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
          (flrRademacherCov X (fun i ↦ σ i ω) ω)).hilbertSchmidtNorm ≤
        C * (Real.sqrt (flrCovTailM1 s n δ * flrCovTailM2 Γ n lam δ) / n +
          Real.sqrt (Γ.effectiveDimension lam / n)) * Real.log (n / δ) +
          C * Real.sqrt (Γ.effectiveDimension lam * δ / n)} :=
  ⟨flrCovExpConst C_A K (centeredCovarianceOperator (P.map X₀)).operatorTrace (∑' j, s j ^ 2),
    flrCovExpConst_pos _ _ _ _,
    fun {_ _ _ _ _} hn {_ _} hX_meas hσ_meas hσ_law hXσ_indep hXσ_pair hX_law {_ _}
      hlam hδ₀ hδ₁ ↦
      prp_ttn_exp_rademacher_explicit hn hA hE hX_meas hσ_meas hσ_law hXσ_indep hXσ_pair hX_law
        hlam hδ₀ hδ₁⟩

end ExponentialTail

end Papers.arxiv_2409_11053
