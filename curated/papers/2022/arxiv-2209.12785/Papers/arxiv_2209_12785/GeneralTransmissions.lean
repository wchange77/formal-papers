module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Feng, Zheng Shi, Guanghua Yang,
   Nikolaos I. Miridakis, Shaodan Ma, Theodoros A. Tsiftsis, "Outage Performance of Cross-Packet
   HARQ", arXiv:2209.12785 (v1), https://arxiv.org/abs/2209.12785. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxH.Generalized
public import Papers.arxiv_2209_12785.SystemModel
public import Papers.arxiv_2209_12785.AsymptoticRecursion
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Filter.Pi
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.Determinant
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# General K-Round Cross-Packet HARQ Outage Analysis

This module formalizes the general `K`-round outage probability analysis for cross-packet hybrid
automatic repeat request (XP-HARQ) over independent Rayleigh block-fading channels under standard
Lean axioms.

## Main declarations

- `outageProb_ge_lowerBound`, `outageProb_le_upperBound`: closed-form lower bound and
  information-accumulation upper bound on `K`-round XP-HARQ outage probability.
- `outageProbUpperBound_eq_foxHY`: representation of the outage upper bound via the generalized
  Fox's `H` function `Complex.generalizedFoxHY`.
- `cumProdTransform`, `invCumProdTransform`, `xpJacobian`, `orderedSimplex`: cumulative product
  coordinate transformation, its inverse, its lower-triangular Jacobian matrix, and the ordered
  integration simplex.
- `det_xpJacobian`, `hasFDerivAt_invCumProdTransform`: determinant and Fréchet derivative of
  `invCumProdTransform`.
- `outageProb_eq_integral_orderedSimplex`, `outageProb_eq_tsum_orderedSimplex`: exact integral and
  multi-index power series representations of `outageProb` on `orderedSimplex`.
- `integral_orderedSimplex_jacobian_eq_hbar`, `integral_orderedSimplex_init_eq_hbar`: exact
  identification of the leading high-SNR integral with `hbar R 1 1`.
- `outageProb_isLittleO`, `hasDiversityOrder_outageProb`, `diversityOrder_outageProb`,
  `diversityOrder_outageProb_canonical`: high-SNR asymptotic outage formula, proof that `K`-round
  XP-HARQ achieves full time diversity `K`, and canonical Rayleigh product instantiation.

## Source correspondence

Formalizes Section III-B of `arXiv:2209.12785v1` (`shi_WCL2022_0705.tex`): outage bounds
`\eqref{eqn:out_bounds}` and `\eqref{eqn:out_lower_fin}`, Fox's `H` upper bound
`\eqref{eqn:out_upp}`, Jacobian transformation `\eqref{eqn:out_gene_1}`–`\eqref{eqn:out_toxk_rew1}`,
series expansion `\eqref{eqn:out_gen_mani}`, high-SNR asymptotic expression
`\eqref{eqn:out_asy_exa}`, and diversity order `\eqref{div_ord}`.
-/

namespace Papers.arxiv_2209_12785

@[expose] public section

open MeasureTheory Filter
open scoped Topology Asymptotics ENNReal

private lemma continuousOn_prod {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    {f : ι → X → ℝ} {t : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma real_hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable x).hasSum

section OutageBounds

private lemma ae_pos_of_hasLaw_exp {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {γ : Fin K → Ω → ℝ} {r : Fin K → ℝ}
    (hlaw : ∀ k, ProbabilityTheory.HasLaw (γ k) (ProbabilityTheory.expMeasure (r k)) ℙ) :
    ∀ᵐ ω ∂ℙ, ∀ k : Fin K, 0 < γ k ω :=
  ae_all_iff.mpr fun k ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw k)

private lemma expMeasure_real_Iio {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (ProbabilityTheory.expMeasure r).real (Set.Iio x) = 1 - Real.exp (-(r * x)) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hIic : (ProbabilityTheory.expMeasure r).real (Set.Iio x) =
      (ProbabilityTheory.expMeasure r).real (Set.Iic x) := by
    rw [← Set.Iio_union_right,
      measureReal_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton _)]
    simp only [measureReal_def, measure_singleton, ENNReal.toReal_zero, add_zero]
  rw [hIic, ← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq hr x,
    ite_eq_left hx]

/-- Closed-form lower bound on the `K`-round XP-HARQ outage probability over independent Rayleigh
fading channels (`\eqref{eqn:out_bounds}` and `\eqref{eqn:out_lower_fin}`). -/
theorem outageProb_ge_lowerBound {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {γ : Fin K → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun γ ℙ)
    {P : Fin K → ℝ} (hP : ∀ k, 0 < P k) {σsq : ℝ} (hσ : 0 < σsq)
    (hlaw : ∀ k, ProbabilityTheory.HasLaw (γ k) (ProbabilityTheory.expMeasure (σsq / P k)) ℙ)
    {R : Fin K → ℝ} (hR : ∀ k, 0 ≤ R k) :
    outageProbLowerBound P σsq R ≤ outageProb ℙ R γ := by
  let E_low : Set Ω := {ω | ∀ k : Fin K, roundMI (γ k ω) < R k}
  have hsub : E_low ⊆ outageEvent R γ := by
    intro ω hω
    rw [outageEvent_def]
    intro k
    rw [accumMI_def, accumRate_def, accumRate_def]
    refine Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨k, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact (hω l).le
      · exact le_rfl
    · have hk : (k : ℕ) < k.1 + 1 := Nat.lt_succ_self k.1
      simp [hk, hω k]
  have hmono : ℙ.real E_low ≤ outageProb ℙ R γ := by
    rw [outageProb_def]
    exact measureReal_mono hsub
  let μ : Fin K → Measure ℝ := fun k ↦ ProbabilityTheory.expMeasure (σsq / P k)
  have hμ_prob : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (div_pos hσ (hP k))
  have hpi : ProbabilityTheory.HasLaw (fun ω k ↦ γ k ω) (Measure.pi μ) ℙ :=
    hind.hasLaw_pi hlaw
  let S : Set (Fin K → ℝ) := {u | ∀ k : Fin K, roundMI (u k) < R k}
  let T : Set (Fin K → ℝ) := Set.univ.pi (fun k : Fin K ↦ Set.Iio ((2 : ℝ) ^ R k - 1))
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = ⋂ k : Fin K, {u : Fin K → ℝ | roundMI (u k) < R k} := by
      ext u
      simp [S]
    rw [hS_eq]
    refine MeasurableSet.iInter fun k ↦ measurableSet_lt ?_ measurable_const
    have hmeas_rmi : Measurable roundMI := by
      have hfn : roundMI = fun x : ℝ ↦ Real.log (1 + x) / Real.log 2 := by
        ext x
        rw [roundMI_def, Real.logb]
      rw [hfn]
      exact (Real.measurable_log.comp (measurable_const.add measurable_id)).div_const _
    exact hmeas_rmi.comp (measurable_pi_apply k)
  have hAE : S =ᵐ[Measure.pi μ] T := by
    have hae_pos : ∀ᵐ u ∂(Measure.pi μ), ∀ k : Fin K, 0 < u k :=
      ae_all_iff.mpr fun k ↦
        TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
          ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval μ k).map_eq⟩
    filter_upwards [hae_pos] with u hu
    simp only [S, T, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Iio]
    refine forall_congr' fun k ↦ ?_
    rw [roundMI_lt_iff (by linarith [hu k]), lt_sub_iff_add_lt']
  have hT_eval : (Measure.pi μ).real T = outageProbLowerBound P σsq R := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, outageProbLowerBound_def]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    change (μ k).real (Set.Iio ((2 : ℝ) ^ R k - 1)) =
      1 - Real.exp (-(σsq / P k) * (2 ^ R k - 1))
    have hnonneg : 0 ≤ (2 : ℝ) ^ R k - 1 :=
      sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (hR k))
    rw [expMeasure_real_Iio (div_pos hσ (hP k)) hnonneg, neg_mul]
  have hpi_eq := hpi.measureReal_eq hS_meas
  dsimp only at hpi_eq
  have hmono' : ℙ.real {ω | ∀ k : Fin K, roundMI (γ k ω) < R k} ≤ outageProb ℙ R γ := hmono
  rw [hpi_eq, measureReal_congr hAE, hT_eval] at hmono'
  exact hmono'

/-- Information-accumulation upper bound on the `K`-round XP-HARQ outage probability
(`\eqref{eqn:out_bounds}`). -/
theorem outageProb_le_upperBound {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {γ : Fin K → Ω → ℝ} {R : Fin K → ℝ} :
    outageProb ℙ R γ ≤ outageProbUpperBound ℙ R γ := by
  rw [outageProb_def, outageProbUpperBound_def]
  refine measureReal_mono fun ω hω ↦ ?_
  rw [outageEvent_def] at hω
  have hk := hω ⟨K - 1, Nat.sub_lt hK one_pos⟩
  dsimp only at hk
  have hsub1 : K - 1 + 1 = K := by omega
  rw [hsub1] at hk
  exact hk

/-- Closed-form expression for the `K`-round XP-HARQ outage probability upper bound in terms of
the generalized Fox's `H` function (`\eqref{eqn:out_upp}`). -/
theorem outageProbUpperBound_eq_foxHY {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {γ : Fin K → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun γ ℙ) {P : Fin K → ℝ} (hP : ∀ k, 0 < P k)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hlaw : ∀ k, ProbabilityTheory.HasLaw (γ k) (ProbabilityTheory.expMeasure (σsq / P k)) ℙ)
    {R : Fin K → ℝ} (hR : ∀ k, 0 < R k) {c : ℝ} (hc : 0 < c) :
    (outageProbUpperBound ℙ R γ : ℂ) =
      Complex.generalizedFoxHY 1 K
        (Fin.snoc (fun k : Fin K ↦ ((0 : ℂ), (1 : ℝ), σsq / P k, (1 : ℂ)))
          ((1 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
        (fun _ : Fin 1 ↦ ((0 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
        c (((∏ k : Fin K, P k / σsq) / (2 : ℝ) ^ accumRate R K : ℝ) : ℂ) := by
  have hlam : ∀ k : Fin K, 0 < σsq / P k := fun k ↦ div_pos hσ (hP k)
  have hx : 1 < (2 : ℝ) ^ accumRate R K :=
    Real.one_lt_rpow (by norm_num) (accumRate_pos hR hK le_rfl)
  have hae : {ω | accumMI (fun l ↦ γ l ω) K < accumRate R K} =ᵐ[ℙ]
      {ω | ∏ k : Fin K, (1 + γ k ω) < (2 : ℝ) ^ accumRate R K} := by
    filter_upwards [ae_pos_of_hasLaw_exp hlaw] with ω hω
    have hprod : (∏ l : Fin K, if (l : ℕ) < K then 1 + γ l ω else 1) =
        ∏ k : Fin K, (1 + γ k ω) :=
      Finset.prod_congr rfl fun l _ ↦ by simp [l.isLt]
    rw [accumMI_lt_accumRate_iff (fun l ↦ by linarith [hω l]) R K, hprod]
  have hprob : outageProbUpperBound ℙ R γ =
      ℙ.real {ω | ∏ k : Fin K, (1 + γ k ω) < (2 : ℝ) ^ accumRate R K} := by
    rw [outageProbUpperBound_def]
    exact measureReal_congr hae
  rw [hprob]
  have hfox := Complex.prob_prod_one_add_exp_lt_eq_foxHY hK hind hlam hlaw hx hc
  have hprod_inv : (∏ k : Fin K, (σsq / P k)⁻¹) = ∏ k : Fin K, P k / σsq :=
    Finset.prod_congr rfl fun k _ ↦ inv_div σsq (P k)
  rwa [hprod_inv] at hfox

end OutageBounds

section JacobianTransform

/-- Forward cumulative product coordinate transformation `x_k = ∏_{l ≤ k} (1 + γ_l)`. -/
def cumProdTransform {K : ℕ} (γ : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ ∏ l : Fin K, if (l : ℕ) ≤ (k : ℕ) then 1 + γ l else 1

/-- Unfolding lemma for `cumProdTransform`. -/
theorem cumProdTransform_def {K : ℕ} (γ : Fin K → ℝ) :
    cumProdTransform γ =
      fun (k : Fin K) ↦ ∏ l : Fin K, if (l : ℕ) ≤ (k : ℕ) then 1 + γ l else 1 := rfl

/-- Inverse cumulative product transformation `γ_k = x_k / x_{k - 1} - 1` (with `x_{-1} = 1`). -/
noncomputable def invCumProdTransform {K : ℕ} (x : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ x k / (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩ else 1) - 1

/-- Unfolding lemma for `invCumProdTransform`. -/
theorem invCumProdTransform_def {K : ℕ} (x : Fin K → ℝ) :
    invCumProdTransform x =
      fun (k : Fin K) ↦
        x k / (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩ else 1) - 1 :=
  rfl

/-- Lower-triangular Jacobian matrix `∂γ / ∂x` of `invCumProdTransform` (`\eqref{eqn:jacobian}`). -/
noncomputable def xpJacobian {K : ℕ} (x : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  fun i j ↦
    if i = j then
      (if 0 < (i : ℕ) then x ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩ else 1)⁻¹
    else if 0 < (i : ℕ) ∧ j.1 + 1 = i.1 then
      -x i / (x ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩) ^ 2
    else 0

/-- Unfolding lemma for `xpJacobian`. -/
theorem xpJacobian_def {K : ℕ} (x : Fin K → ℝ) :
    xpJacobian x = fun (i j : Fin K) ↦
      if i = j then
        (if 0 < (i : ℕ) then x ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩ else 1)⁻¹
      else if 0 < (i : ℕ) ∧ j.1 + 1 = i.1 then
        -x i / (x ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩) ^ 2
      else 0 := rfl

/-- Ordered integration simplex `{x | x_{k - 1} < x_k < 2 ^ R_k^Σ}` (`x_{-1} = 1`). -/
def orderedSimplex {K : ℕ} (R : Fin K → ℝ) : Set (Fin K → ℝ) :=
  {x | ∀ k : Fin K,
    (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩ else 1) < x k ∧
      x k < (2 : ℝ) ^ accumRate R (k.1 + 1)}

/-- Unfolding lemma for `orderedSimplex`. -/
theorem orderedSimplex_def {K : ℕ} (R : Fin K → ℝ) :
    orderedSimplex R = {x : Fin K → ℝ | ∀ k : Fin K,
      (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩ else 1) < x k ∧
        x k < (2 : ℝ) ^ accumRate R (k.1 + 1)} := rfl

private lemma cumProdTransform_eq_prev_mul {K : ℕ} (γ : Fin K → ℝ) (k : Fin K) :
    cumProdTransform γ k =
      (if 0 < (k : ℕ) then
        cumProdTransform γ ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩
      else 1) * (1 + γ k) := by
  rw [cumProdTransform_def]
  dsimp only
  split_ifs with hk
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
    have hnotk : ¬ ((k : ℕ) ≤ k.1 - 1) := by omega
    simp only [le_refl, ↓reduceIte, hnotk, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hne : (l : ℕ) ≠ k.1 := fun h ↦ Finset.ne_of_mem_erase hl (Fin.ext h)
    have hle : (l : ℕ) ≤ k.1 - 1 ↔ (l : ℕ) ≤ k.1 := by omega
    simp [hle]
  · have hk0 : (k : ℕ) = 0 := Nat.eq_zero_of_not_pos hk
    rw [one_mul]
    have hsingle : (∏ l : Fin K, if (l : ℕ) ≤ k.1 then 1 + γ l else 1) =
        ∏ l : Fin K, if l = k then 1 + γ l else 1 := by
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      have hle : (l : ℕ) ≤ k.1 ↔ l = k := by
        rw [Fin.ext_iff, hk0]
        omega
      simp [hle]
    rw [hsingle, Finset.prod_ite_eq' Finset.univ k (fun l ↦ 1 + γ l)]
    simp

private lemma cumProdTransform_pos {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (k : Fin K) :
    0 < cumProdTransform γ k := by
  rw [cumProdTransform_def]
  refine Finset.prod_pos fun l _ ↦ ?_
  split_ifs
  · linarith [hγ l]
  · exact zero_lt_one

private lemma invCumProdTransform_cumProdTransform {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) :
    invCumProdTransform (cumProdTransform γ) = γ := by
  ext k
  rw [invCumProdTransform_def]
  dsimp only
  have hprev_pos : 0 <
      if 0 < (k : ℕ) then
        cumProdTransform γ ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩
      else 1 := by
    split_ifs <;> [exact cumProdTransform_pos hγ _; exact zero_lt_one]
  rw [cumProdTransform_eq_prev_mul γ k, mul_div_cancel_left₀ _ hprev_pos.ne', add_sub_cancel_left]

private lemma cumProdTransform_invCumProdTransform_aux {K : ℕ} {x : Fin K → ℝ}
    (hx : ∀ k, x k ≠ 0) :
    ∀ n : ℕ, ∀ hn : n < K, cumProdTransform (invCumProdTransform x) ⟨n, hn⟩ = x ⟨n, hn⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let k : Fin K := ⟨n, hn⟩
    rw [cumProdTransform_eq_prev_mul (invCumProdTransform x) k]
    have hinv_add : 1 + invCumProdTransform x k =
        x k / (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩ else 1) := by
      rw [invCumProdTransform_def]
      ring
    rw [hinv_add]
    by_cases hk : 0 < n
    · have hk' : 0 < (k : ℕ) := hk
      have hih := ih (n - 1) (Nat.sub_lt hk one_pos) ((Nat.sub_le n 1).trans_lt hn)
      simp only [hk', ↓reduceIte] at hih ⊢
      rw [hih, mul_div_cancel₀ _ (hx _)]
    · have hk' : ¬ 0 < (k : ℕ) := hk
      rw [ite_eq_right hk', ite_eq_right hk', div_one, one_mul]

private lemma cumProdTransform_invCumProdTransform {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, x k ≠ 0) :
    cumProdTransform (invCumProdTransform x) = x := by
  ext k
  exact cumProdTransform_invCumProdTransform_aux hx k.1 k.isLt

private lemma one_lt_of_mem_orderedSimplex_aux {K : ℕ} {R : Fin K → ℝ} {x : Fin K → ℝ}
    (hx : x ∈ orderedSimplex R) :
    ∀ n : ℕ, ∀ hn : n < K, 1 < x ⟨n, hn⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rw [orderedSimplex_def] at hx
    have hxk := (hx ⟨n, hn⟩).1
    by_cases hn0 : 0 < n
    · have hih := ih (n - 1) (Nat.sub_lt hn0 one_pos) ((Nat.sub_le n 1).trans_lt hn)
      simp only [hn0, ↓reduceIte] at hxk
      exact lt_trans hih hxk
    · simp only [hn0, ↓reduceIte] at hxk
      exact hxk

private lemma one_lt_of_mem_orderedSimplex {K : ℕ} {R : Fin K → ℝ} {x : Fin K → ℝ}
    (hx : x ∈ orderedSimplex R) (k : Fin K) : 1 < x k :=
  one_lt_of_mem_orderedSimplex_aux hx k.1 k.isLt

private lemma pos_of_mem_orderedSimplex {K : ℕ} {R : Fin K → ℝ} {x : Fin K → ℝ}
    (hx : x ∈ orderedSimplex R) (k : Fin K) : 0 < x k :=
  zero_lt_one.trans (one_lt_of_mem_orderedSimplex hx k)

private lemma norm_prod_inv_le_one_of_mem_orderedSimplex {K : ℕ} {R : Fin K → ℝ}
    {x : Fin K → ℝ} (hx : x ∈ orderedSimplex R) :
    ‖∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1‖ ≤ 1 := by
  have hnonneg : ∀ i : Fin K, 0 ≤ if (i : ℕ) + 1 < K then (x i)⁻¹ else 1 := fun i ↦ by
    split_ifs
    · exact (inv_pos.mpr (pos_of_mem_orderedSimplex hx i)).le
    · exact zero_le_one
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hnonneg i)]
  refine Finset.prod_le_one₀ (fun i _ ↦ hnonneg i) fun i _ ↦ ?_
  split_ifs
  · exact (inv_lt_one_of_one_lt₀ (one_lt_of_mem_orderedSimplex hx i)).le
  · exact le_rfl

private lemma isOpen_orderedSimplex {K : ℕ} (R : Fin K → ℝ) : IsOpen (orderedSimplex R) := by
  have heq : orderedSimplex R =
      ⋂ k : Fin K,
        ({x : Fin K → ℝ |
          (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩ else 1) < x k} ∩
         {x : Fin K → ℝ | x k < (2 : ℝ) ^ accumRate R (k.1 + 1)}) := by
    ext x
    simp [orderedSimplex_def]
  rw [heq]
  refine isOpen_iInter_of_finite fun k ↦
    IsOpen.inter ?_ (isOpen_lt (continuous_apply k) continuous_const)
  refine isOpen_lt ?_ (continuous_apply k)
  split_ifs <;> [exact continuous_apply _; exact continuous_const]

private lemma orderedSimplex_subset_pi_Icc {K : ℕ} (R : Fin K → ℝ) :
    orderedSimplex R ⊆
      Set.univ.pi (fun k : Fin K ↦ Set.Icc (1 : ℝ) ((2 : ℝ) ^ accumRate R (k.1 + 1))) := by
  intro x hx k _
  rw [orderedSimplex_def] at hx
  exact ⟨(one_lt_of_mem_orderedSimplex hx k).le, (hx k).2.le⟩

private lemma volume_orderedSimplex_lt_top {K : ℕ} (R : Fin K → ℝ) :
    volume (orderedSimplex R) < ⊤ :=
  lt_of_le_of_lt (measure_mono (orderedSimplex_subset_pi_Icc R))
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top

private lemma xpJacobian_apply {K : ℕ} (x : Fin K → ℝ) (i j : Fin K) :
    xpJacobian x i j =
      if i = j then
        (if 0 < (i : ℕ) then x ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩ else 1)⁻¹
      else if 0 < (i : ℕ) ∧ j.1 + 1 = i.1 then
        -x i / (x ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩) ^ 2
      else 0 := rfl

/-- Determinant of the XP-HARQ Jacobian matrix `xpJacobian x` (`\eqref{eqn:jacobian}`). -/
theorem det_xpJacobian {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, x k ≠ 0) :
    (xpJacobian x).det = ∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1 := by
  have htri : (xpJacobian x).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    rw [xpJacobian_apply, ite_eq_right (Fin.ne_of_lt hij')]
    split_ifs with h
    · omega
    · rfl
  rw [Matrix.det_of_isLowerTriangular (xpJacobian x) htri]
  cases K with
  | zero => simp
  | succ K' =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have h0 : xpJacobian x 0 0 = 1 := by simp [xpJacobian_apply]
    have hlast : (if (Fin.last K' : ℕ) + 1 < K' + 1 then (x (Fin.last K'))⁻¹ else 1) = 1 := by
      simp
    rw [h0, hlast, one_mul, mul_one]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (j.castSucc : ℕ) + 1 < K' + 1 := Nat.succ_lt_succ j.isLt
    have hsucc : 0 < ((j.succ : Fin (K' + 1)) : ℕ) := Nat.succ_pos j.1
    have hidx : (⟨((j.succ : Fin (K' + 1)) : ℕ) - 1,
        (Nat.sub_le _ 1).trans_lt j.succ.isLt⟩ : Fin (K' + 1)) = j.castSucc := rfl
    rw [xpJacobian_apply, ite_eq_left rfl, ite_eq_left hsucc, ite_eq_left hj, hidx]

/-- Fréchet derivative of `invCumProdTransform` at any nonzero vector `x`
(`\eqref{eqn:jacobian}`). -/
theorem hasFDerivAt_invCumProdTransform {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, x k ≠ 0) :
    HasFDerivAt invCumProdTransform (Matrix.toLin' (xpJacobian x)).toContinuousLinearMap x := by
  have hL : (Matrix.toLin' (xpJacobian x)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i).comp
          (Matrix.toLin' (xpJacobian x)).toContinuousLinearMap := by
    ext dx i; simp
  rw [hL, hasFDerivAt_pi]
  intro i
  have hcoord : (fun y : Fin K → ℝ ↦ invCumProdTransform y i) =
      fun y : Fin K → ℝ ↦
        y i / (if 0 < (i : ℕ) then y ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩ else 1) - 1 := by
    ext y; rw [invCumProdTransform_def]
  rw [hcoord]
  by_cases hi : 0 < (i : ℕ)
  · let i' : Fin K := ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩
    have hne : i ≠ i' := by
      intro h; have hval := congrArg Fin.val h; dsimp [i'] at hval; omega
    have hsimp : (fun y : Fin K → ℝ ↦
        y i / (if 0 < (i : ℕ) then y ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩ else 1) - 1) =
        fun y : Fin K → ℝ ↦ y i / y i' - 1 := by
      ext y; simp [hi, i']
    have hL_eq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i).comp
        (Matrix.toLin' (xpJacobian x)).toContinuousLinearMap =
        x i • ((ContinuousLinearMap.toSpanSingleton ℝ (-(x i' ^ 2)⁻¹)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i')) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i).smulRight (x i')⁻¹ := by
      ext dx
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, add_apply, smul_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      have hsum : (∑ j : Fin K, xpJacobian x i j * dx j) =
          xpJacobian x i i * dx i + xpJacobian x i i' * dx i' := by
        have hterm : ∀ j : Fin K, xpJacobian x i j * dx j =
            (if j = i then xpJacobian x i i * dx i else 0) +
            (if j = i' then xpJacobian x i i' * dx i' else 0) := by
          intro j
          by_cases hji : j = i
          · subst hji; simp [hne]
          · by_cases hji' : j = i'
            · subst hji'; simp [hne.symm]
            · have h0 : xpJacobian x i j = 0 := by
                rw [xpJacobian_apply, ite_eq_right (Ne.symm hji)]
                have hcond : ¬ (0 < (i : ℕ) ∧ j.1 + 1 = i.1) := by
                  rintro ⟨_, hj1⟩; apply hji'; ext; dsimp [i']; omega
                exact ite_eq_right hcond
              simp [hji, hji', h0]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ i, Finset.sum_ite_eq' Finset.univ i']
        simp
      have hii : xpJacobian x i i = (x i')⁻¹ := by
        rw [xpJacobian_apply, ite_eq_left rfl, ite_eq_left hi]
      have hii' : xpJacobian x i i' = -x i / (x i') ^ 2 := by
        rw [xpJacobian_apply, ite_eq_right hne, ite_eq_left ⟨hi, Nat.sub_add_cancel hi⟩]
      rw [hsum, hii, hii']
      have hxi' : x i' ≠ 0 := hx i'
      field_simp
      ring
    rw [hsimp, hL_eq]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i).hasFDerivAt.smul
      ((hasFDerivAt_inv (hx i')).comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i').hasFDerivAt)).sub_const
      (1 : ℝ)
  · have hsimp : (fun y : Fin K → ℝ ↦
        y i / (if 0 < (i : ℕ) then y ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩ else 1) - 1) =
        fun y : Fin K → ℝ ↦ y i - 1 := by
      ext y; simp [hi]
    have hL_eq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i).comp
        (Matrix.toLin' (xpJacobian x)).toContinuousLinearMap =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i := by
      ext dx
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ContinuousLinearMap.proj_apply]
      have hterm : ∀ j : Fin K, xpJacobian x i j * dx j = if j = i then dx i else 0 := by
        intro j
        rw [xpJacobian_apply]
        by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [Ne.symm hji, hi, hji]
      simp_rw [hterm, Finset.sum_ite_eq' Finset.univ i (fun _ ↦ dx i)]
      simp
    rw [hsimp, hL_eq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) i).hasFDerivAt.sub_const
      (1 : ℝ)

end JacobianTransform

section ExactIntegralAndSeries

private lemma pi_expMeasure_apply {K : ℕ} {r : Fin K → ℝ} (hr : ∀ k, 0 < r k)
    {S : Set (Fin K → ℝ)} (hS : MeasurableSet S) :
    Measure.pi (fun k ↦ ProbabilityTheory.expMeasure (r k)) S =
      ∫⁻ u in S, ∏ k : Fin K, ProbabilityTheory.exponentialPDF (r k) (u k) ∂volume := by
  induction K with
  | zero =>
    have hσ_fin : ∀ k : Fin 0, SigmaFinite (ProbabilityTheory.expMeasure (r k)) :=
      fun k ↦ Fin.elim0 k
    have hpi_vol : Measure.pi (fun k : Fin 0 ↦ ProbabilityTheory.expMeasure (r k)) = volume := by
      refine Measure.pi_eq fun s _ ↦ ?_
      have hs : Set.pi Set.univ s = Set.univ := by
        ext x
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left, iff_true]
        exact fun i ↦ Fin.elim0 i
      rw [hs, Fintype.prod_empty, volume_pi, Measure.pi_univ, Fintype.prod_empty]
    rw [hpi_vol]
    simp
  | succ K ih =>
    let μ : Fin (K + 1) → Measure ℝ := fun k ↦ ProbabilityTheory.expMeasure (r k)
    have hσ_fin : ∀ k, SigmaFinite (μ k) := fun k ↦
      have _ := ProbabilityTheory.isProbabilityMeasure_expMeasure (hr k)
      inferInstance
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℝ) 0
    have he := measurePreserving_piFinSuccAbove μ 0
    have he_vol := volume_preserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℝ) 0
    have hpre_eq : e ⁻¹' (e.symm ⁻¹' S) = S := by
      ext x
      simp
    change (Measure.pi μ) S = _
    rw [← hpre_eq, he.measure_preimage_emb e.measurableEmbedding]
    have hS' : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
    have htail_eq : Measure.pi (fun j : Fin K ↦ μ (Fin.succAbove 0 j)) =
        volume.withDensity
          (fun v : Fin K → ℝ ↦ ∏ j : Fin K, ProbabilityTheory.exponentialPDF (r j.succ) (v j)) := by
      refine Measure.ext fun T hT ↦ ?_
      rw [withDensity_apply _ hT]
      exact ih (fun j ↦ hr j.succ) hT
    have h0_eq : μ 0 = volume.withDensity (ProbabilityTheory.exponentialPDF (r 0)) :=
      TauCeti.Probability.expMeasure_eq_withDensity (r 0)
    have hprod_eq : (μ 0).prod (Measure.pi (fun j : Fin K ↦ μ (Fin.succAbove 0 j))) =
        (volume.prod volume).withDensity
          (fun p : ℝ × (Fin K → ℝ) ↦
            ProbabilityTheory.exponentialPDF (r 0) p.1 *
              ∏ j : Fin K, ProbabilityTheory.exponentialPDF (r j.succ) (p.2 j)) := by
      rw [h0_eq, htail_eq]
      refine prod_withDensity ?_ ?_
      · exact (ProbabilityTheory.measurable_exponentialPDFReal (r 0)).ennreal_ofReal
      · refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
        exact ((ProbabilityTheory.measurable_exponentialPDFReal (r j.succ)).comp
          (measurable_pi_apply j)).ennreal_ofReal
    rw [hprod_eq, withDensity_apply _ hS']
    have hcomp := he_vol.symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
      (fun u : Fin (K + 1) → ℝ ↦
        ∏ k : Fin (K + 1), ProbabilityTheory.exponentialPDF (r k) (u k)) S
    rw [Measure.volume_eq_prod] at hcomp
    rw [hpre_eq, ← hcomp]
    refine setLIntegral_congr_fun hS' fun p _ ↦ ?_
    have he_eq : e.symm p = Fin.cons p.1 p.2 := by simp [e]
    rw [he_eq, Fin.prod_univ_succ]
    rfl

private lemma invCumProdTransform_image_orderedSimplex {K : ℕ} (R : Fin K → ℝ) :
    invCumProdTransform '' orderedSimplex R =
      {u : Fin K → ℝ | (∀ k, 0 < u k) ∧ cumProdTransform u ∈ orderedSimplex R} := by
  ext u
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx_ne : ∀ k, x k ≠ 0 := fun k ↦ (pos_of_mem_orderedSimplex hx k).ne'
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [invCumProdTransform_def]
      rw [orderedSimplex_def] at hx
      have hxk := (hx k).1
      have hprev_pos : 0 <
          if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩ else 1 := by
        split_ifs
        · exact pos_of_mem_orderedSimplex hx _
        · exact zero_lt_one
      rw [sub_pos, one_lt_div hprev_pos]
      exact hxk
    · rwa [cumProdTransform_invCumProdTransform hx_ne]
  · rintro ⟨hu_pos, hcum⟩
    refine ⟨cumProdTransform u, hcum, invCumProdTransform_cumProdTransform hu_pos⟩

private lemma injOn_invCumProdTransform_orderedSimplex {K : ℕ} (R : Fin K → ℝ) :
    Set.InjOn invCumProdTransform (orderedSimplex R) := by
  intro x hx y hy hxy
  have hx_ne : ∀ k, x k ≠ 0 := fun k ↦ (pos_of_mem_orderedSimplex hx k).ne'
  have hy_ne : ∀ k, y k ≠ 0 := fun k ↦ (pos_of_mem_orderedSimplex hy k).ne'
  calc x = cumProdTransform (invCumProdTransform x) :=
        (cumProdTransform_invCumProdTransform hx_ne).symm
    _ = cumProdTransform (invCumProdTransform y) := congrArg cumProdTransform hxy
    _ = y := cumProdTransform_invCumProdTransform hy_ne

private noncomputable def prevCoord {K : ℕ} (x : Fin K → ℝ) (k : Fin K) : ℝ :=
  if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩ else 1

private lemma prevCoord_eq {K : ℕ} (x : Fin K → ℝ) (k : Fin K) :
    prevCoord x k = if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩ else 1 :=
  rfl

private lemma measurable_prevCoord {K : ℕ} (k : Fin K) :
    Measurable (fun x : Fin K → ℝ ↦ prevCoord x k) := by
  dsimp [prevCoord]
  split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]

private lemma prevCoord_pos_of_mem_orderedSimplex {K : ℕ} {R : Fin K → ℝ}
    {x : Fin K → ℝ} (hx : x ∈ orderedSimplex R) (k : Fin K) : 0 < prevCoord x k := by
  dsimp [prevCoord]
  split_ifs <;> [exact pos_of_mem_orderedSimplex hx _; exact zero_lt_one]

private lemma one_le_prevCoord_of_mem_orderedSimplex {K : ℕ} {R : Fin K → ℝ}
    {x : Fin K → ℝ} (hx : x ∈ orderedSimplex R) (k : Fin K) : 1 ≤ prevCoord x k := by
  dsimp [prevCoord]
  split_ifs <;> [exact (one_lt_of_mem_orderedSimplex hx _).le; exact le_rfl]

/-- Exact `K`-dimensional integral representation of the `K`-round XP-HARQ outage probability
over `orderedSimplex R` (`\eqref{eqn:out_toxk}` and `\eqref{eqn:out_toxk_rew1}`). -/
theorem outageProb_eq_integral_orderedSimplex {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {γ : Fin K → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun γ ℙ) {P : Fin K → ℝ} (hP : ∀ k, 0 < P k)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hlaw : ∀ k, ProbabilityTheory.HasLaw (γ k) (ProbabilityTheory.expMeasure (σsq / P k)) ℙ)
    (R : Fin K → ℝ) :
    outageProb ℙ R γ =
      (∏ k : Fin K, (σsq / P k) * Real.exp (σsq / P k)) *
        ∫ x in orderedSimplex R,
          (∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1) *
            ∏ k : Fin K, Real.exp (-(σsq / P k) *
              (x k /
                (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩ else 1))) := by
  let r : Fin K → ℝ := fun k ↦ σsq / P k
  have hr : ∀ k, 0 < r k := fun k ↦ div_pos hσ (hP k)
  let μ : Fin K → Measure ℝ := fun k ↦ ProbabilityTheory.expMeasure (r k)
  have hμ_prob : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hr k)
  have hpi : ProbabilityTheory.HasLaw (fun ω k ↦ γ k ω) (Measure.pi μ) ℙ :=
    hind.hasLaw_pi hlaw
  let T : Set (Fin K → ℝ) := {u | (∀ k, 0 < u k) ∧ cumProdTransform u ∈ orderedSimplex R}
  have hT_meas : MeasurableSet T := by
    have hcont_cum : Continuous (cumProdTransform (K := K)) := by
      rw [continuous_pi_iff]
      intro k
      simp only [cumProdTransform_def]
      refine continuous_prod Finset.univ fun l _ ↦ ?_
      split_ifs <;> [exact continuous_const.add (continuous_apply l); exact continuous_const]
    have hT_eq : T = (⋂ k : Fin K, {u : Fin K → ℝ | 0 < u k}) ∩
        cumProdTransform ⁻¹' orderedSimplex R := by
      ext u; simp [T]
    rw [hT_eq]
    exact (MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const (measurable_pi_apply k)).inter
      ((isOpen_orderedSimplex R).measurableSet.preimage hcont_cum.measurable)
  have hae_out : outageEvent R γ =ᵐ[ℙ] (fun ω k ↦ γ k ω) ⁻¹' T := by
    filter_upwards [ae_pos_of_hasLaw_exp hlaw] with ω hω
    have hprod_eq : ∀ k : Fin K,
        (∏ l : Fin K, if (l : ℕ) ≤ k.1 then 1 + γ l ω else 1) =
          ∏ l : Fin K, if (l : ℕ) < k.1 + 1 then 1 + γ l ω else 1 := fun k ↦
      Finset.prod_congr rfl fun l _ ↦ by
        by_cases hle : (l : ℕ) ≤ k.1
        · simp [hle, Nat.lt_succ_of_le hle]
        · have hlt : ¬ ((l : ℕ) < k.1 + 1) := fun h ↦ hle (Nat.lt_succ_iff.mp h)
          simp [hle, hlt]
    simp only [outageEvent_def, Set.mem_preimage, Set.mem_ofPred_eq, T]
    refine ⟨fun h ↦ ⟨hω, fun k ↦ ?_⟩, fun ⟨_, hcum⟩ k ↦ ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [cumProdTransform_eq_prev_mul (fun l ↦ γ l ω) k]
        have hprev_pos : 0 <
            if 0 < (k : ℕ) then
              cumProdTransform (fun l ↦ γ l ω) ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩
            else 1 := by
          split_ifs <;> [exact cumProdTransform_pos hω _; exact zero_lt_one]
        exact lt_mul_of_one_lt_right hprev_pos (by linarith [hω k])
      · have hk_lt := (accumMI_lt_accumRate_iff (fun l ↦ by linarith [hω l]) R (k.1 + 1)).mp (h k)
        rw [cumProdTransform_def]; dsimp only; rwa [hprod_eq k]
    · rw [accumMI_lt_accumRate_iff (fun l ↦ by linarith [hω l]) R (k.1 + 1)]
      have hk_lt := (hcum k).2
      rw [cumProdTransform_def] at hk_lt; dsimp only at hk_lt; rwa [← hprod_eq k]
  have hout_eq : outageProb ℙ R γ = (Measure.pi μ).real T := by
    have h1 : outageProb ℙ R γ =
        ℙ.real {ω | (∀ k : Fin K, 0 < γ k ω) ∧
          cumProdTransform (fun k ↦ γ k ω) ∈ orderedSimplex R} := by
      rw [outageProb_def, measureReal_congr hae_out]; rfl
    exact h1.trans (hpi.measureReal_eq hT_meas)
  rw [hout_eq, measureReal_def, pi_expMeasure_apply hr hT_meas]
  change (∫⁻ u in {u : Fin K → ℝ | (∀ k, 0 < u k) ∧ cumProdTransform u ∈ orderedSimplex R},
    ∏ k : Fin K, ProbabilityTheory.exponentialPDF (r k) (u k) ∂volume).toReal = _
  rw [← invCumProdTransform_image_orderedSimplex R]
  let f' : (Fin K → ℝ) → (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) :=
    fun x ↦ (Matrix.toLin' (xpJacobian x)).toContinuousLinearMap
  have hf' : ∀ x ∈ orderedSimplex R,
      HasFDerivWithinAt invCumProdTransform (f' x) (orderedSimplex R) x :=
    fun x hx ↦ (hasFDerivAt_invCumProdTransform
      fun k ↦ (pos_of_mem_orderedSimplex hx k).ne').hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (isOpen_orderedSimplex R).measurableSet hf' (injOn_invCumProdTransform_orderedSimplex R)]
  let integrand : (Fin K → ℝ) → ℝ := fun x ↦
    (∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1) *
      ∏ k : Fin K, Real.exp (-(r k) * (x k / prevCoord x k))
  have hcongr_lint :
      (∫⁻ x in orderedSimplex R,
        ENNReal.ofReal |(f' x).det| *
          ∏ k : Fin K, ProbabilityTheory.exponentialPDF (r k) (invCumProdTransform x k) ∂volume) =
      ∫⁻ x in orderedSimplex R,
        ENNReal.ofReal ((∏ k : Fin K, r k * Real.exp (r k)) * integrand x) ∂volume := by
    refine setLIntegral_congr_fun (isOpen_orderedSimplex R).measurableSet fun x hx ↦ ?_
    have hdet_eq : (f' x).det = ∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1 := by
      change LinearMap.det (Matrix.toLin' (xpJacobian x)) = _
      rw [LinearMap.det_toLin', det_xpJacobian fun k ↦ (pos_of_mem_orderedSimplex hx k).ne']
    have hdet_nonneg : 0 ≤ (f' x).det := hdet_eq ▸ Finset.prod_nonneg fun i _ ↦ by
      split_ifs <;> [exact (inv_pos.mpr (pos_of_mem_orderedSimplex hx i)).le; exact zero_le_one]
    have hu_nonneg : ∀ k : Fin K, 0 ≤ invCumProdTransform x k := fun k ↦ by
      have hu_mem := Set.mem_image_of_mem invCumProdTransform hx
      rw [invCumProdTransform_image_orderedSimplex] at hu_mem; exact (hu_mem.1 k).le
    have hpdf_eq : (∏ k : Fin K, ProbabilityTheory.exponentialPDF (r k) (invCumProdTransform x k)) =
        ENNReal.ofReal ((∏ k : Fin K, r k * Real.exp (r k)) *
          ∏ k : Fin K, Real.exp (-(r k) * (x k / prevCoord x k))) := by
      have hterm : ∀ k : Fin K,
          ProbabilityTheory.exponentialPDF (r k) (invCumProdTransform x k) = ENNReal.ofReal
            ((r k * Real.exp (r k)) * Real.exp (-(r k) * (x k / prevCoord x k))) := by
        intro k
        rw [ProbabilityTheory.exponentialPDF_of_nonneg (hu_nonneg k), invCumProdTransform_def,
          mul_assoc]
        congr 2; rw [← Real.exp_add]; congr 1
        change -(r k * (x k / prevCoord x k - 1)) = r k + -(r k) * (x k / prevCoord x k)
        ring
      have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin K)),
          0 ≤ (r k * Real.exp (r k)) * Real.exp (-(r k) * (x k / prevCoord x k)) :=
        fun k _ ↦ mul_nonneg (mul_nonneg (hr k).le (Real.exp_pos _).le) (Real.exp_pos _).le
      simp_rw [hterm]
      rw [← ENNReal.ofReal_prod_of_nonneg hterm_nonneg, Finset.prod_mul_distrib]
    rw [abs_of_nonneg hdet_nonneg, hdet_eq, hpdf_eq, ← ENNReal.ofReal_mul (hdet_eq ▸ hdet_nonneg)]
    congr 1; dsimp [integrand]; ring
  rw [hcongr_lint]
  have hint_integrand : IntegrableOn integrand (orderedSimplex R) volume := by
    let K_box : Set (Fin K → ℝ) :=
      Set.univ.pi (fun k : Fin K ↦ Set.Icc (1 : ℝ) ((2 : ℝ) ^ accumRate R (k.1 + 1)))
    have hcont : ContinuousOn integrand K_box := by
      refine ContinuousOn.mul (continuousOn_prod fun i _ ↦ ?_) (continuousOn_prod fun k _ ↦ ?_)
      · split_ifs
        · exact (continuous_apply i).continuousOn.inv₀ fun x hx ↦
            (zero_lt_one.trans_le (hx i (Set.mem_univ i)).1).ne'
        · exact continuousOn_const
      · refine ContinuousOn.rexp (continuousOn_const.mul ((continuous_apply k).continuousOn.div ?_
          fun x hx ↦ ?_))
        · dsimp [prevCoord]
          split_ifs <;> [exact (continuous_apply _).continuousOn; exact continuousOn_const]
        · dsimp [prevCoord]
          split_ifs
          · exact (zero_lt_one.trans_le (hx _ (Set.mem_univ _)).1).ne'
          · exact one_ne_zero
    exact (hcont.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
      (orderedSimplex_subset_pi_Icc R)
  have hnonneg_full : ∀ᵐ x ∂(volume.restrict (orderedSimplex R)),
      0 ≤ (∏ k : Fin K, r k * Real.exp (r k)) * integrand x := by
    filter_upwards [ae_restrict_mem (isOpen_orderedSimplex R).measurableSet] with x hx
    have h1 : 0 ≤ ∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1 :=
      Finset.prod_nonneg fun i _ ↦ by
        split_ifs <;> [exact (inv_pos.mpr (pos_of_mem_orderedSimplex hx i)).le; exact zero_le_one]
    exact mul_nonneg (Finset.prod_nonneg fun k _ ↦ mul_nonneg (hr k).le (Real.exp_pos _).le)
      (mul_nonneg h1 (Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le))
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_integrand.const_mul _) hnonneg_full,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg_full), integral_const_mul]
  rfl

private lemma zpow_integrand_eq {K : ℕ} (hK : 0 < K) {x : Fin K → ℝ} (hx : ∀ i, x i ≠ 0)
    (n : Fin K → ℕ) :
    (∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1) *
      ∏ k : Fin K, (x k / prevCoord x k) ^ (n k) =
      ∏ i : Fin K,
        if h : (i : ℕ) + 1 < K then
          (x i) ^ ((n i : ℤ) - (n ⟨i.1 + 1, h⟩ : ℤ) - 1)
        else
          (x i) ^ (n i) := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  have hdiv : (∏ k : Fin (K' + 1), (x k / prevCoord x k) ^ (n k)) =
      (∏ i : Fin (K' + 1), (x i) ^ (n i)) *
      (∏ i : Fin (K' + 1),
        if h : (i : ℕ) + 1 < K' + 1 then (x i)⁻¹ ^ (n ⟨i.1 + 1, h⟩) else 1) := by
    simp_rw [div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib]
    congr 1
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have h0 : (prevCoord x 0)⁻¹ ^ (n 0) = 1 := by simp [prevCoord]
    have hlast : (if h : ((Fin.last K' : Fin (K' + 1)) : ℕ) + 1 < K' + 1 then
        (x (Fin.last K'))⁻¹ ^ (n ⟨(Fin.last K' : Fin (K' + 1)).1 + 1, h⟩) else 1) = 1 := by simp
    rw [h0, hlast, one_mul, mul_one]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj_succ : 0 < ((j.succ : Fin (K' + 1)) : ℕ) := Nat.succ_pos j.1
    have hj_lt : (j.castSucc : ℕ) + 1 < K' + 1 := Nat.succ_lt_succ j.isLt
    simp_rw [prevCoord]
    rw [ite_eq_left hj_succ, dite_eq_left hj_lt]; rfl
  rw [hdiv, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) + 1 < K' + 1
  · rw [ite_eq_left hi, dite_eq_left hi, dite_eq_left hi]
    rw [← zpow_neg_one (x i), ← zpow_natCast (x i) (n i), ← zpow_natCast (x i ^ (-1 : ℤ)),
      ← zpow_mul, ← zpow_add₀ (hx i), ← zpow_add₀ (hx i)]
    congr 1; ring
  · rw [ite_eq_right hi, dite_eq_right hi, dite_eq_right hi, one_mul, mul_one]

private lemma hasSum_fin_prod (K : ℕ) :
    ∀ (f : Fin K → ℕ → ℝ) (a : Fin K → ℝ),
      (∀ k, Summable fun n ↦ ‖f k n‖) → (∀ k, HasSum (f k) (a k)) →
      HasSum (fun n : Fin K → ℕ ↦ ∏ k : Fin K, f k (n k)) (∏ k : Fin K, a k) := by
  induction K with
  | zero =>
    intro f a _ _
    have heq : (fun n : Fin 0 → ℕ ↦ ∏ k : Fin 0, f k (n k)) = fun _ ↦ (1 : ℝ) := by ext n; simp
    rw [heq, Finset.univ_eq_empty, Finset.prod_empty]; simp
  | succ K ih =>
    intro f a hnorm hsum
    let g : (Fin K → ℕ) → ℝ := fun n ↦ ∏ j : Fin K, f j.succ (n j)
    let b : ℝ := ∏ j : Fin K, a j.succ
    have ih_val : HasSum g b :=
      ih (fun j ↦ f j.succ) (fun j ↦ a j.succ) (fun j ↦ hnorm j.succ) (fun j ↦ hsum j.succ)
    have ih_norm : Summable fun n : Fin K → ℕ ↦ ∏ j : Fin K, ‖f j.succ (n j)‖ :=
      (ih (fun j n ↦ ‖f j.succ n‖) (fun j ↦ ∑' n, ‖f j.succ n‖)
        (fun j ↦ (hnorm j.succ).norm) (fun j ↦ (hnorm j.succ).hasSum)).summable
    have hg_norm : Summable fun n : Fin K → ℕ ↦ ‖g n‖ := by
      have heq : (fun n : Fin K → ℕ ↦ ‖g n‖) = fun n ↦ ∏ j : Fin K, ‖f j.succ (n j)‖ := by
        ext n; dsimp [g]; rw [Finset.abs_prod]
      exact heq ▸ ih_norm
    have hmul : HasSum (fun p : ℕ × (Fin K → ℕ) ↦ f 0 p.1 * g p.2) (a 0 * b) :=
      (hsum 0).mul ih_val (summable_mul_of_summable_norm (hnorm 0) hg_norm)
    let e : (Fin (K + 1) → ℕ) ≃ ℕ × (Fin K → ℕ) :=
      { toFun := fun n ↦ (n 0, fun j ↦ n j.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun n ↦ by ext k; refine Fin.cases rfl (fun _ ↦ rfl) k
        right_inv := fun ⟨n₀, n'⟩ ↦ rfl }
    simp_rw [Fin.prod_univ_succ]
    exact e.hasSum_iff.mpr hmul

/-- Multi-index power series representation of the `K`-round XP-HARQ outage probability over
`orderedSimplex R` (`\eqref{eqn:out_gen_mani}`). -/
theorem outageProb_eq_tsum_orderedSimplex {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {γ : Fin K → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun γ ℙ) {P : Fin K → ℝ} (hP : ∀ k, 0 < P k)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hlaw : ∀ k, ProbabilityTheory.HasLaw (γ k) (ProbabilityTheory.expMeasure (σsq / P k)) ℙ)
    {R : Fin K → ℝ} (hR : ∀ k, 0 < R k) :
    outageProb ℙ R γ =
      (∏ k : Fin K, (σsq / P k) * Real.exp (σsq / P k)) *
        ∑' n : Fin K → ℕ,
          (∏ k : Fin K, (-(σsq / P k)) ^ (n k) / (Nat.factorial (n k) : ℝ)) *
            ∫ x in orderedSimplex R,
              ∏ i : Fin K,
                if h : (i : ℕ) + 1 < K then
                  (x i) ^ ((n i : ℤ) - (n ⟨i.1 + 1, h⟩ : ℤ) - 1)
                else
                  (x i) ^ (n i) := by
  rw [outageProb_eq_integral_orderedSimplex hind hP hσ hlaw R]
  congr 1
  let F : (Fin K → ℕ) → (Fin K → ℝ) → ℝ := fun n x ↦
    (∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1) *
      ∏ k : Fin K, (-(σsq / P k) * (x k / prevCoord x k)) ^ (n k) / (Nat.factorial (n k) : ℝ)
  let f : (Fin K → ℝ) → ℝ := fun x ↦
    (∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1) *
      ∏ k : Fin K, Real.exp (-(σsq / P k) * (x k / prevCoord x k))
  let M : ℝ := (2 : ℝ) ^ accumRate R K
  let bound : (Fin K → ℕ) → (Fin K → ℝ) → ℝ := fun n _ ↦
    ∏ k : Fin K, ((σsq / P k * M) ^ (n k) / (Nat.factorial (n k) : ℝ))
  let μ : Measure (Fin K → ℝ) := volume.restrict (orderedSimplex R)
  have hvol_fin : Fact (volume (orderedSimplex R) < ⊤) := ⟨volume_orderedSimplex_lt_top R⟩
  have hF_meas : ∀ n : Fin K → ℕ, AEStronglyMeasurable (F n) μ := fun n ↦
    AEStronglyMeasurable.restrict (Measurable.mul
      (Finset.measurable_prod Finset.univ fun i _ ↦ by
        split_ifs <;> [exact (measurable_pi_apply i).inv; exact measurable_const])
      (Finset.measurable_prod Finset.univ fun k _ ↦
        Measurable.div_const (Measurable.pow_const
          (measurable_const.mul ((measurable_pi_apply k).div (measurable_prevCoord k))) _)
          _)).aestronglyMeasurable
  have h_bound : ∀ n : Fin K → ℕ, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound n x := by
    intro n
    filter_upwards [ae_restrict_mem (isOpen_orderedSimplex R).measurableSet] with x hx
    dsimp [F, bound]; rw [abs_mul]
    refine (mul_le_mul (norm_prod_inv_le_one_of_mem_orderedSimplex hx) ?_
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun k _ ↦ abs_nonneg _) fun k _ ↦ ?_
    rw [abs_div,
      show |(Nat.factorial (n k) : ℝ)| = (Nat.factorial (n k) : ℝ) from
        abs_of_nonneg (Nat.cast_nonneg _),
      abs_pow, abs_mul, abs_of_neg (neg_lt_zero.mpr (div_pos hσ (hP k))), neg_neg]
    have hxk_lt : x k < (2 : ℝ) ^ accumRate R (k.1 + 1) := by
      rw [orderedSimplex_def] at hx; exact (hx k).2
    have hrate_le : accumRate R (k.1 + 1) ≤ accumRate R K := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.isLt) with h_eq | h_lt
      · have h_eq' : k.1 + 1 = K := h_eq; rw [h_eq']
      · exact (accumRate_strictMonoOn hR (Nat.succ_le_of_lt k.isLt) (le_rfl : K ≤ K) h_lt).le
    have hratio_pos : 0 < x k / prevCoord x k :=
      div_pos (pos_of_mem_orderedSimplex hx k) (prevCoord_pos_of_mem_orderedSimplex hx k)
    have hrate_pos : 0 < σsq / P k := div_pos hσ (hP k)
    have hratio_le : x k / prevCoord x k ≤ M :=
      (div_le_self (pos_of_mem_orderedSimplex hx k).le
        (one_le_prevCoord_of_mem_orderedSimplex hx k)).trans
        (hxk_lt.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hrate_le))
    rw [abs_of_pos hratio_pos]; gcongr
  have bound_summable : ∀ᵐ x ∂μ, Summable fun n : Fin K → ℕ ↦ bound n x :=
    Eventually.of_forall fun _ ↦
      (hasSum_fin_prod K (fun k m ↦ (σsq / P k * M) ^ m / (Nat.factorial m : ℝ))
        (fun k ↦ Real.exp (σsq / P k * M))
        (fun k ↦ (Real.summable_pow_div_factorial _).norm)
        (fun k ↦ real_hasSum_pow_div_factorial _)).summable
  have h_lim : ∀ᵐ x ∂μ, HasSum (fun n : Fin K → ℕ ↦ F n x) (f x) :=
    Eventually.of_forall fun x ↦
      (hasSum_fin_prod K
        (fun k m ↦ (-(σsq / P k) * (x k / prevCoord x k)) ^ m / (Nat.factorial m : ℝ))
        (fun k ↦ Real.exp (-(σsq / P k) * (x k / prevCoord x k)))
        (fun k ↦ (Real.summable_pow_div_factorial _).norm)
        (fun k ↦ real_hasSum_pow_div_factorial _)).mul_left _
  have hsum := hasSum_integral_of_dominated_convergence bound hF_meas h_bound bound_summable
    (integrable_const (∑' n : Fin K → ℕ, ∏ k : Fin K,
      (σsq / P k * M) ^ (n k) / (Nat.factorial (n k) : ℝ))) h_lim
  change (∫ x in orderedSimplex R, f x) = _
  rw [← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hF_eq : (fun x : Fin K → ℝ ↦ F n x) =
      fun x : Fin K → ℝ ↦
        (∏ k : Fin K, (-(σsq / P k)) ^ (n k) / (Nat.factorial (n k) : ℝ)) *
          ((∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1) *
            ∏ k : Fin K, (x k / prevCoord x k) ^ (n k)) := by
    ext x; dsimp [F]
    have hprod_split :
        (∏ k : Fin K, (-(σsq / P k) * (x k / prevCoord x k)) ^ (n k) / (Nat.factorial (n k) : ℝ)) =
        (∏ k : Fin K, (-(σsq / P k)) ^ (n k) / (Nat.factorial (n k) : ℝ)) *
          ∏ k : Fin K, (x k / prevCoord x k) ^ (n k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [mul_pow, mul_div_right_comm]
    rw [hprod_split, mul_left_comm]
  rw [hF_eq, integral_const_mul]
  congr 1
  exact setIntegral_congr_fun (isOpen_orderedSimplex R).measurableSet fun x hx ↦
    zpow_integrand_eq hK (fun i ↦ (pos_of_mem_orderedSimplex hx i).ne') n

end ExactIntegralAndSeries

section HighSNRAsymptoticsAndDiversity

private def tailSimplex {K : ℕ} (R : Fin K → ℝ) (k m : ℕ) (y : ℝ) : Set (Fin m → ℝ) :=
  {z | ∀ j : Fin m,
    (if 0 < (j : ℕ) then z ⟨j.1 - 1, (Nat.sub_le j.1 1).trans_lt j.isLt⟩ else y) < z j ∧
      z j < (2 : ℝ) ^ accumRate R (k + j.1 + 1)}

private lemma tailSimplex_zero_eq {K : ℕ} (R : Fin K → ℝ) :
    tailSimplex R 0 K 1 = orderedSimplex R := by
  ext x
  simp [tailSimplex, orderedSimplex_def]

private lemma isOpen_tailSimplex {K : ℕ} (R : Fin K → ℝ) (k m : ℕ) (y : ℝ) :
    IsOpen (tailSimplex R k m y) := by
  have heq : tailSimplex R k m y =
      ⋂ j : Fin m,
        ({z : Fin m → ℝ |
          (if 0 < (j : ℕ) then z ⟨j.1 - 1, (Nat.sub_le j.1 1).trans_lt j.isLt⟩ else y) < z j} ∩
         {z : Fin m → ℝ | z j < (2 : ℝ) ^ accumRate R (k + j.1 + 1)}) := by
    ext z
    simp [tailSimplex]
  rw [heq]
  refine isOpen_iInter_of_finite fun j ↦
    IsOpen.inter ?_ (isOpen_lt (continuous_apply j) continuous_const)
  refine isOpen_lt ?_ (continuous_apply j)
  split_ifs <;> [exact continuous_apply _; exact continuous_const]

private lemma lt_of_mem_tailSimplex_aux {K : ℕ} {R : Fin K → ℝ} {k m : ℕ} {y : ℝ}
    {z : Fin m → ℝ} (hz : z ∈ tailSimplex R k m y) :
    ∀ n : ℕ, ∀ hn : n < m, y < z ⟨n, hn⟩ := by
  change ∀ j : Fin m, _ at hz
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hzn := (hz ⟨n, hn⟩).1
    by_cases hn0 : 0 < n
    · have hih := ih (n - 1) (Nat.sub_lt hn0 one_pos) ((Nat.sub_le n 1).trans_lt hn)
      simp only [hn0, ↓reduceIte] at hzn
      exact lt_trans hih hzn
    · simp only [hn0, ↓reduceIte] at hzn
      exact hzn

private lemma tailSimplex_subset_pi_Icc {K : ℕ} (R : Fin K → ℝ) (k m : ℕ) (y : ℝ) :
    tailSimplex R k m y ⊆
      Set.univ.pi (fun j : Fin m ↦ Set.Icc y ((2 : ℝ) ^ accumRate R (k + j.1 + 1))) := by
  intro z hz j _
  have hz' : ∀ l : Fin m, _ := hz
  exact ⟨(lt_of_mem_tailSimplex_aux hz j.1 j.isLt).le, (hz' j).2.le⟩

private lemma cons_mem_tailSimplex_iff {K : ℕ} (R : Fin K → ℝ) (k m : ℕ) (y z₀ : ℝ)
    (z' : Fin m → ℝ) :
    Fin.cons z₀ z' ∈ tailSimplex R k (m + 1) y ↔
      z₀ ∈ Set.Ioo y ((2 : ℝ) ^ accumRate R (k + 1)) ∧ z' ∈ tailSimplex R (k + 1) m z₀ := by
  change (∀ j : Fin (m + 1), _) ↔ _
  rw [Fin.forall_fin_succ]
  simp only [Set.mem_Ioo, Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.cons_zero, add_zero]
  refine and_congr Iff.rfl (forall_congr' fun j ↦ ?_)
  have hrate : k + (j.succ : ℕ) + 1 = (k + 1) + j.1 + 1 := by simp; omega
  have hj_pos : 0 < ((j.succ : Fin (m + 1)) : ℕ) := Nat.succ_pos j.1
  rw [hrate, Fin.cons_succ, ite_eq_left hj_pos]
  by_cases hj : 0 < (j : ℕ)
  · have hidx : (⟨((j.succ : Fin (m + 1)) : ℕ) - 1,
        (Nat.sub_le ((j.succ : Fin (m + 1)) : ℕ) 1).trans_lt j.succ.isLt⟩ : Fin (m + 1)) =
        (⟨j.1 - 1, (Nat.sub_le j.1 1).trans_lt j.isLt⟩ : Fin m).succ := by
      ext; have hjlt := j.isLt; simp; omega
    rw [ite_eq_left hj, hidx, Fin.cons_succ]
  · have hj0 : j.1 = 0 := Nat.eq_zero_of_not_pos hj
    have hidx : (⟨((j.succ : Fin (m + 1)) : ℕ) - 1,
        (Nat.sub_le ((j.succ : Fin (m + 1)) : ℕ) 1).trans_lt j.succ.isLt⟩ : Fin (m + 1)) = 0 := by
      ext; simp [hj0]
    rw [ite_eq_right hj, hidx, Fin.cons_zero]

private noncomputable def tailJacobian {m : ℕ} (z : Fin m → ℝ) : ℝ :=
  ∏ j : Fin m, if (j : ℕ) + 1 < m then (z j)⁻¹ else 1

private lemma tailJacobian_cons {m : ℕ} (z₀ : ℝ) (z' : Fin (m + 1) → ℝ) :
    tailJacobian (Fin.cons z₀ z') = z₀⁻¹ * tailJacobian z' := by
  dsimp [tailJacobian]
  have h0 : ((0 : Fin (m + 2)) : ℕ) + 1 < m + 2 := Nat.one_lt_succ_succ m
  rw [Fin.prod_univ_succ, ite_eq_left h0, Fin.cons_zero]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hlt : (j.succ : ℕ) + 1 < m + 2 ↔ (j : ℕ) + 1 < m + 1 := by simp
  simp only [hlt, Fin.cons_succ]

private lemma integrableOn_tailJacobian {K : ℕ} (R : Fin K → ℝ) (k m : ℕ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (tailJacobian (m := m)) (tailSimplex R k m y) volume := by
  let K_box : Set (Fin m → ℝ) :=
    Set.univ.pi (fun j : Fin m ↦ Set.Icc y ((2 : ℝ) ^ accumRate R (k + j.1 + 1)))
  have hcont : ContinuousOn (tailJacobian (m := m)) K_box := by
    refine continuousOn_prod fun j _ ↦ ?_
    split_ifs
    · exact (continuous_apply j).continuousOn.inv₀ fun z hz ↦
        (hy.trans_le (hz j (Set.mem_univ j)).1).ne'
    · exact continuousOn_const
  exact (hcont.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    (tailSimplex_subset_pi_Icc R k m y)

private lemma integral_tailSimplex_eq_hbar_aux {K : ℕ} {R : Fin K → ℝ} (hR : ∀ l, 0 < R l) :
    ∀ m' : ℕ, ∀ k : ℕ, k + (m' + 1) = K → ∀ {y : ℝ}, 0 < y →
      y < (2 : ℝ) ^ accumRate R (k + 1) →
      (∫ z in tailSimplex R k (m' + 1) y, tailJacobian z) = hbar R (k + 1) y
  | 0, k, hk, y, hy0, hyb => by
    have hkK : k + 1 = K := by omega
    rw [hkK, hbar_self, show (fun z : Fin 1 → ℝ ↦ tailJacobian z) = fun _ ↦ 1 from by
      ext z; simp [tailJacobian]]
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have he := volume_preserving_funUnique (Fin 1) ℝ
    have hpre : e.symm ⁻¹' tailSimplex R k 1 y = Set.Ioo y ((2 : ℝ) ^ (∑ l : Fin K, R l)) := by
      ext t; change (∀ j : Fin 1, _) ↔ _; rw [Unique.forall_iff]; simp [e, hkK]
    have hcomp_eq : (∫ z : Fin 1 → ℝ, (tailSimplex R k 1 y).indicator (fun _ ↦ (1 : ℝ)) z) =
        ∫ t : ℝ, (Set.Ioo y ((2 : ℝ) ^ (∑ l : Fin K, R l))).indicator (fun _ ↦ (1 : ℝ)) t := by
      refine (he.symm.integral_comp'
        (g := (tailSimplex R k 1 y).indicator (fun _ ↦ (1 : ℝ)))).symm.trans ?_
      congr 1; ext t; rw [← hpre]; rfl
    have hsum_eq : accumRate R (k + 1) = ∑ l : Fin K, R l := by rw [hkK, accumRate_self]
    rw [← integral_indicator (isOpen_tailSimplex R k 1 y).measurableSet, hcomp_eq,
      integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hsum_eq ▸ hyb.le)]
    simp
  | m' + 1, k, hk, y, hy0, hyb => by
    have hk1_lt : k + 1 < K := by omega
    have hk1_eq : (k + 1) + (m' + 1) = K := by omega
    rw [hbar_eq_integral R hk1_lt y]
    change (∫ z in tailSimplex R k (m' + 2) y, tailJacobian z) =
      ∫ z₀ in y..((2 : ℝ) ^ accumRate R (k + 1)), z₀⁻¹ * hbar R (k + 2) z₀
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 2) ↦ ℝ) 0
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 2) ↦ ℝ) 0
    have hint_prod : Integrable ((tailSimplex R k (m' + 2) y).indicator tailJacobian ∘ e.symm)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod, he.symm.integrable_comp_emb e.symm.measurableEmbedding]
      exact (integrable_indicator_iff (isOpen_tailSimplex R k (m' + 2) y).measurableSet).mpr
        (integrableOn_tailJacobian R k (m' + 2) hy0)
    have hmp := he.symm.integral_comp' (g := (tailSimplex R k (m' + 2) y).indicator tailJacobian)
    rw [Measure.volume_eq_prod] at hmp
    rw [← integral_indicator (isOpen_tailSimplex R k (m' + 2) y).measurableSet, ← hmp,
      integral_prod (fun p ↦ ((tailSimplex R k (m' + 2) y).indicator tailJacobian) (e.symm p))
        hint_prod]
    have houter : (fun z₀ : ℝ ↦ ∫ z' : Fin (m' + 1) → ℝ,
        ((tailSimplex R k (m' + 2) y).indicator tailJacobian) (e.symm (z₀, z')) ∂volume) =
        (Set.Ioo y ((2 : ℝ) ^ accumRate R (k + 1))).indicator
          (fun z₀ : ℝ ↦ z₀⁻¹ * hbar R (k + 2) z₀) := by
      ext z₀
      have he_apply : ∀ z' : Fin (m' + 1) → ℝ, e.symm (z₀, z') = Fin.cons z₀ z' :=
        fun z' ↦ by simp [e]
      by_cases hz₀ : z₀ ∈ Set.Ioo y ((2 : ℝ) ^ accumRate R (k + 1))
      · rw [Set.indicator_of_mem hz₀]
        have hslice : (fun z' : Fin (m' + 1) → ℝ ↦
            ((tailSimplex R k (m' + 2) y).indicator tailJacobian) (e.symm (z₀, z'))) =
            (tailSimplex R (k + 1) (m' + 1) z₀).indicator
              (fun z' : Fin (m' + 1) → ℝ ↦ z₀⁻¹ * tailJacobian z') := by
          ext z'; rw [he_apply]
          by_cases hz' : z' ∈ tailSimplex R (k + 1) (m' + 1) z₀
          · rw [Set.indicator_of_mem ((cons_mem_tailSimplex_iff R k (m' + 1) y z₀ z').mpr
              ⟨hz₀, hz'⟩), Set.indicator_of_mem hz', tailJacobian_cons]
          · have hnot : Fin.cons z₀ z' ∉ tailSimplex R k (m' + 2) y := by
              rw [cons_mem_tailSimplex_iff]; exact fun h ↦ hz' h.2
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hz']
        rw [hslice, integral_indicator (isOpen_tailSimplex R (k + 1) (m' + 1) z₀).measurableSet,
          integral_const_mul]
        congr 1
        have hk1_le : k + 1 ≤ K := by omega
        have hk2_le : k + 2 ≤ K := by omega
        have hrate_lt : accumRate R (k + 1) < accumRate R (k + 2) :=
          accumRate_strictMonoOn hR hk1_le hk2_le (Nat.lt_succ_self (k + 1))
        exact integral_tailSimplex_eq_hbar_aux hR m' (k + 1) hk1_eq (hy0.trans hz₀.1)
          (hz₀.2.trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hrate_lt))
      · rw [Set.indicator_of_notMem hz₀]
        have hzero : (fun z' : Fin (m' + 1) → ℝ ↦
            ((tailSimplex R k (m' + 2) y).indicator tailJacobian) (e.symm (z₀, z'))) = 0 := by
          ext z'
          have hnot : e.symm (z₀, z') ∉ tailSimplex R k (m' + 2) y := by
            rw [he_apply, cons_mem_tailSimplex_iff]; exact fun h ↦ hz₀ h.1
          simp [hnot]
        simp [hzero]
    rw [houter, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hyb.le]

/-- Identification of the leading high-SNR integral on `orderedSimplex R` with `hbar R 1 1`
for all `0 < K` (`\eqref{eqn:out_asy_exa}`). -/
theorem integral_orderedSimplex_jacobian_eq_hbar {K : ℕ} (hK : 0 < K)
    {R : Fin K → ℝ} (hR : ∀ k, 0 < R k) :
    (∫ x in orderedSimplex R,
      ∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1) = hbar R 1 1 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [← tailSimplex_zero_eq R]
  have h1_lt : (1 : ℝ) < (2 : ℝ) ^ accumRate R 1 := by
    rw [← Real.rpow_zero 2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (accumRate_pos hR one_pos hK)
  exact integral_tailSimplex_eq_hbar_aux hR m' 0 (zero_add _) zero_lt_one h1_lt

/-- Slice reduction of the leading high-SNR integral over the first `K - 1` variables for `K ≥ 2`
(`\eqref{eqn:out_asy_exa}`). -/
theorem integral_orderedSimplex_init_eq_hbar {m : ℕ}
    {R : Fin (m + 2) → ℝ} (hR : ∀ k, 0 < R k) :
    (∫ x in orderedSimplex (fun i : Fin (m + 1) ↦ R i.castSucc),
      (∏ i : Fin (m + 1), (x i)⁻¹) *
        ((2 : ℝ) ^ accumRate R (m + 2) - x (Fin.last m))) = hbar R 1 1 := by
  rw [← integral_orderedSimplex_jacobian_eq_hbar (Nat.succ_pos (m + 1)) hR]
  let R' : Fin (m + 1) → ℝ := fun i ↦ R i.castSucc
  have hrate_eq : ∀ n : ℕ, n ≤ m + 1 → accumRate R n = accumRate R' n := fun n hn ↦ by
    rw [accumRate_def, accumRate_def, Fin.sum_univ_castSucc]
    simp [not_lt.mpr hn]; rfl
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
  let F : (Fin (m + 2) → ℝ) → ℝ := fun x ↦
    ∏ i : Fin (m + 2), if (i : ℕ) + 1 < m + 2 then (x i)⁻¹ else 1
  have hint_prod : Integrable ((orderedSimplex R).indicator F ∘ e.symm) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, he.symm.integrable_comp_emb e.symm.measurableEmbedding]
    exact (integrable_indicator_iff (isOpen_orderedSimplex R).measurableSet).mpr
      (tailSimplex_zero_eq R ▸ integrableOn_tailJacobian R 0 (m + 2) zero_lt_one)
  have hmp := he.symm.integral_comp' (g := (orderedSimplex R).indicator F)
  rw [Measure.volume_eq_prod] at hmp
  rw [← integral_indicator (isOpen_orderedSimplex R).measurableSet, ← hmp,
    integral_prod_symm (fun p ↦ ((orderedSimplex R).indicator F) (e.symm p)) hint_prod]
  have hmem_iff : ∀ (t : ℝ) (x' : Fin (m + 1) → ℝ),
      e.symm (t, x') ∈ orderedSimplex R ↔
        x' ∈ orderedSimplex R' ∧ t ∈ Set.Ioo (x' (Fin.last m)) ((2 : ℝ) ^ accumRate R (m + 2)) := by
    intro t x'
    have he_cast : ∀ i : Fin (m + 1), e.symm (t, x') i.castSucc = x' i := fun i ↦ by simp [e]
    have he_last : e.symm (t, x') (Fin.last (m + 1)) = t := by simp [e]
    change (∀ k : Fin (m + 2), _) ↔ (∀ k : Fin (m + 1), _) ∧ _
    rw [Fin.forall_fin_succ']
    simp only [Set.mem_Ioo, he_last]
    have hlast_idx : (⟨((Fin.last (m + 1) : Fin (m + 2)) : ℕ) - 1,
        (Nat.sub_le _ 1).trans_lt (Fin.last (m + 1)).isLt⟩ : Fin (m + 2)) =
        (Fin.last m).castSucc := by ext; simp
    have hlast_pos : 0 < ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) := Nat.succ_pos m
    have hlast_cond :
        ((if 0 < ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) then
            e.symm (t, x') ⟨((Fin.last (m + 1) : Fin (m + 2)) : ℕ) - 1,
              (Nat.sub_le _ 1).trans_lt (Fin.last (m + 1)).isLt⟩
          else 1) < t ∧
          t < (2 : ℝ) ^ accumRate R (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)) ↔
        (x' (Fin.last m) < t ∧ t < (2 : ℝ) ^ accumRate R (m + 2)) := by
      rw [ite_eq_left hlast_pos, hlast_idx, he_cast]; rfl
    have hinit_cond : (∀ i : Fin (m + 1),
        (if 0 < ((i.castSucc : Fin (m + 2)) : ℕ) then
            e.symm (t, x') ⟨((i.castSucc : Fin (m + 2)) : ℕ) - 1,
              (Nat.sub_le _ 1).trans_lt i.castSucc.isLt⟩
          else 1) < e.symm (t, x') i.castSucc ∧
          e.symm (t, x') i.castSucc <
            (2 : ℝ) ^ accumRate R (((i.castSucc : Fin (m + 2)) : ℕ) + 1)) ↔
        (∀ i : Fin (m + 1),
          (if 0 < (i : ℕ) then x' ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩ else 1) < x' i ∧
            x' i < (2 : ℝ) ^ accumRate R' (i.1 + 1)) := by
      refine forall_congr' fun i ↦ ?_
      simp only [Fin.val_castSucc]
      rw [he_cast, hrate_eq (i.1 + 1) i.isLt]
      by_cases hi : 0 < (i : ℕ)
      · have hidx : (⟨(i : ℕ) - 1,
            (Nat.sub_le _ 1).trans_lt i.castSucc.isLt⟩ : Fin (m + 2)) =
            (⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩ : Fin (m + 1)).castSucc := rfl
        rw [ite_eq_left hi, ite_eq_left hi, hidx, he_cast]
      · rw [ite_eq_right hi, ite_eq_right hi]
    rw [hlast_cond, hinit_cond, and_comm]
  have hF_eval : ∀ (t : ℝ) (x' : Fin (m + 1) → ℝ),
      F (e.symm (t, x')) = ∏ i : Fin (m + 1), (x' i)⁻¹ := by
    intro t x'
    have he_cast : ∀ i : Fin (m + 1), e.symm (t, x') i.castSucc = x' i := fun i ↦ by simp [e]
    dsimp [F]
    rw [Fin.prod_univ_castSucc]
    have hlast_f : (if ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1 < m + 2 then
        (e.symm (t, x') (Fin.last (m + 1)))⁻¹ else 1) = 1 := by simp
    rw [hlast_f, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : ((i.castSucc : Fin (m + 2)) : ℕ) + 1 < m + 2 := Nat.succ_lt_succ i.isLt
    rw [ite_eq_left hi, he_cast]
  have hinner : (fun x' : Fin (m + 1) → ℝ ↦ ∫ t : ℝ,
      ((orderedSimplex R).indicator F) (e.symm (t, x')) ∂volume) =
      (orderedSimplex R').indicator
        (fun x' : Fin (m + 1) → ℝ ↦
          (∏ i : Fin (m + 1), (x' i)⁻¹) * ((2 : ℝ) ^ accumRate R (m + 2) - x' (Fin.last m))) := by
    ext x'
    by_cases hx' : x' ∈ orderedSimplex R'
    · rw [Set.indicator_of_mem hx']
      have hslice : (fun t : ℝ ↦ ((orderedSimplex R).indicator F) (e.symm (t, x'))) =
          (Set.Ioo (x' (Fin.last m)) ((2 : ℝ) ^ accumRate R (m + 2))).indicator
            (fun _ : ℝ ↦ ∏ i : Fin (m + 1), (x' i)⁻¹) := by
        ext t
        by_cases ht : t ∈ Set.Ioo (x' (Fin.last m)) ((2 : ℝ) ^ accumRate R (m + 2))
        · rw [Set.indicator_of_mem ((hmem_iff t x').mpr ⟨hx', ht⟩), Set.indicator_of_mem ht,
            hF_eval]
        · have hnot : e.symm (t, x') ∉ orderedSimplex R := by
            rw [hmem_iff]; exact fun h ↦ ht h.2
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ht]
      have hle : x' (Fin.last m) ≤ (2 : ℝ) ^ accumRate R (m + 2) := by
        have hx_ub : x' (Fin.last m) < (2 : ℝ) ^ accumRate R' (m + 1) := by
          rw [orderedSimplex_def] at hx'; exact (hx' (Fin.last m)).2
        have hrate_lt : accumRate R (m + 1) < accumRate R (m + 2) :=
          accumRate_strictMonoOn hR (Nat.le_succ (m + 1)) (le_rfl : m + 2 ≤ m + 2)
            (Nat.lt_succ_self (m + 1))
        rw [← hrate_eq (m + 1) le_rfl] at hx_ub
        exact (hx_ub.trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hrate_lt)).le
      rw [hslice, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hle]
      simp [mul_comm]
    · rw [Set.indicator_of_notMem hx', show (fun t : ℝ ↦
        ((orderedSimplex R).indicator F) (e.symm (t, x'))) = 0 from funext fun t ↦
          Set.indicator_of_notMem (f := F) (fun h ↦ hx' ((hmem_iff t x').mp h).1)]
      simp
  rw [hinner, integral_indicator (isOpen_orderedSimplex R').measurableSet]

private lemma tendsto_orderedSimplex_factor {K : ℕ} (hK : 0 < K) {R : Fin K → ℝ}
    (hR : ∀ k, 0 < R k) {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {r : α → Fin K → ℝ} (hr_pos : ∀ᶠ a in l, ∀ k, 0 < r a k)
    (hr_lim : Filter.Tendsto r l (𝓝 0)) :
    Filter.Tendsto
      (fun a ↦ (∏ k : Fin K, Real.exp (r a k)) *
        ∫ x in orderedSimplex R,
          (∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1) *
            ∏ k : Fin K, Real.exp (-(r a k) * (x k / prevCoord x k)))
      l (𝓝 (hbar R 1 1)) := by
  have hpre : Filter.Tendsto (fun a ↦ ∏ k : Fin K, Real.exp (r a k)) l (𝓝 1) := by
    rw [show (1 : ℝ) = ∏ _ : Fin K, Real.exp 0 by simp]
    exact tendsto_prod Finset.univ fun k _ ↦
      (Real.continuous_exp.tendsto 0).comp ((continuous_apply k).tendsto 0 |>.comp hr_lim)
  let F : α → (Fin K → ℝ) → ℝ := fun a x ↦
    (∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1) *
      ∏ k : Fin K, Real.exp (-(r a k) * (x k / prevCoord x k))
  let f : (Fin K → ℝ) → ℝ := fun x ↦
    ∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1
  let μ : Measure (Fin K → ℝ) := volume.restrict (orderedSimplex R)
  have hvol_fin : Fact (volume (orderedSimplex R) < ⊤) := ⟨volume_orderedSimplex_lt_top R⟩
  have hF_meas : ∀ᶠ a in l, AEStronglyMeasurable (F a) μ :=
    Eventually.of_forall fun a ↦ AEStronglyMeasurable.restrict (Measurable.mul
      (Finset.measurable_prod Finset.univ fun i _ ↦ by
        split_ifs <;> [exact (measurable_pi_apply i).inv; exact measurable_const])
      (Finset.measurable_prod Finset.univ fun k _ ↦
        Real.measurable_exp.comp (measurable_const.mul
          ((measurable_pi_apply k).div (measurable_prevCoord k))))).aestronglyMeasurable
  have h_bound : ∃ C : ℝ, ∀ᶠ a in l, ∀ᵐ x ∂μ, ‖F a x‖ ≤ C := by
    refine ⟨1, ?_⟩
    filter_upwards [hr_pos] with a ha
    filter_upwards [ae_restrict_mem (isOpen_orderedSimplex R).measurableSet] with x hx
    dsimp [F]; rw [abs_mul]
    have hexp_le : |∏ k : Fin K, Real.exp (-(r a k) * (x k / prevCoord x k))| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le)]
      refine Finset.prod_le_one₀ (fun k _ ↦ (Real.exp_pos _).le) fun k _ ↦
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha k).le)
          (div_pos (pos_of_mem_orderedSimplex hx k) (prevCoord_pos_of_mem_orderedSimplex hx k)).le)
    exact (mul_le_mul (norm_prod_inv_le_one_of_mem_orderedSimplex hx) hexp_le
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h_lim : ∀ᵐ x ∂μ, Filter.Tendsto (fun a ↦ F a x) l (𝓝 (f x)) :=
    Eventually.of_forall fun x ↦ by
      have hexp_lim : Filter.Tendsto
          (fun a ↦ ∏ k : Fin K, Real.exp (-(r a k) * (x k / prevCoord x k))) l (𝓝 1) := by
        rw [show (1 : ℝ) = ∏ _ : Fin K, Real.exp 0 by simp]
        refine tendsto_prod Finset.univ fun k _ ↦ (Real.continuous_exp.tendsto 0).comp ?_
        simpa using ((continuous_apply k).tendsto 0 |>.comp hr_lim).neg.mul_const
          (x k / prevCoord x k)
      simpa [F, f] using tendsto_const_nhds.mul hexp_lim
  have hint_lim : Filter.Tendsto (fun a ↦ ∫ x in orderedSimplex R, F a x) l (𝓝 (hbar R 1 1)) := by
    rw [← integral_orderedSimplex_jacobian_eq_hbar hK hR]
    exact tendsto_integral_filter_of_norm_le_const hF_meas h_bound h_lim
  simpa [F] using hpre.mul hint_lim

/-- High-SNR asymptotic expansion of the `K`-round XP-HARQ outage probability
(`\eqref{eqn:out_asy_exa}`). -/
theorem outageProb_isLittleO {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    (γ : (Fin K → ℝ) → Fin K → Ω → ℝ) {ℙ : Measure Ω}
    (σsq : ℝ) (hσ : 0 < σsq)
    (hind : ∀ P, (∀ k, 0 < P k) → ProbabilityTheory.iIndepFun (γ P) ℙ)
    (hlaw : ∀ P, (∀ k, 0 < P k) → ∀ k,
      ProbabilityTheory.HasLaw (γ P k) (ProbabilityTheory.expMeasure (σsq / P k)) ℙ)
    {R : Fin K → ℝ} (hR : ∀ k, 0 < R k) :
    (fun P : Fin K → ℝ ↦
      outageProb ℙ R (γ P) - (∏ k : Fin K, σsq / P k) * hbar R 1 1)
      =o[Filter.pi (fun _ : Fin K ↦ Filter.atTop)]
    (fun P : Fin K → ℝ ↦ ∏ k : Fin K, σsq / P k) := by
  let L : Filter (Fin K → ℝ) := Filter.pi (fun _ : Fin K ↦ Filter.atTop)
  have hP_pos : ∀ᶠ P in L, ∀ k : Fin K, 0 < P k := Filter.eventually_all.mpr fun k ↦
    (Filter.tendsto_eval_pi _ k).eventually (Filter.eventually_gt_atTop 0)
  have hr_lim : Filter.Tendsto (fun P : Fin K → ℝ ↦ fun k ↦ σsq / P k) L (𝓝 0) :=
    tendsto_pi_nhds.mpr fun k ↦ tendsto_const_nhds.div_atTop (Filter.tendsto_eval_pi _ k)
  have hfactor := tendsto_orderedSimplex_factor hK hR
    (hP_pos.mono fun P hP k ↦ div_pos hσ (hP k)) hr_lim
  have hdiff_zero : Filter.Tendsto
      (fun P : Fin K → ℝ ↦
        (∏ k : Fin K, Real.exp (σsq / P k)) *
          (∫ x in orderedSimplex R,
            (∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1) *
              ∏ k : Fin K, Real.exp (-(σsq / P k) * (x k / prevCoord x k))) -
          hbar R 1 1)
      L (𝓝 0) := by simpa using hfactor.sub_const (hbar R 1 1)
  have ho_prod := ((Asymptotics.isLittleO_one_iff ℝ).mpr hdiff_zero).mul_isBigO
    (Asymptotics.isBigO_refl (fun P : Fin K → ℝ ↦ ∏ k : Fin K, σsq / P k) L)
  refine ho_prod.congr' ?_ (Eventually.of_forall fun P ↦ one_mul _)
  filter_upwards [hP_pos] with P hP
  rw [outageProb_eq_integral_orderedSimplex (hind P hP) hP hσ (hlaw P hP) R,
    Finset.prod_mul_distrib]
  simp_rw [← prevCoord_eq]; ring

/-- `K`-round XP-HARQ achieves full time diversity order `d_K = K` for all `0 < K`
(`\eqref{div_ord}`). -/
theorem hasDiversityOrder_outageProb {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    (γ : ℝ → Fin K → Ω → ℝ) {ℙ : Measure Ω}
    (hind : ∀ γbar, 0 < γbar → ProbabilityTheory.iIndepFun (γ γbar) ℙ)
    (hlaw : ∀ γbar, 0 < γbar → ∀ k : Fin K,
      ProbabilityTheory.HasLaw (γ γbar k) (ProbabilityTheory.expMeasure γbar⁻¹) ℙ)
    {R : Fin K → ℝ} (hR : ∀ k, 0 < R k) :
    HasDiversityOrder (fun γbar ↦ outageProb ℙ R (γ γbar)) K := by
  rw [hasDiversityOrder_def]
  let factor : ℝ → ℝ := fun γbar ↦
    (∏ _ : Fin K, Real.exp γbar⁻¹) *
      ∫ x in orderedSimplex R,
        (∏ i : Fin K, if (i : ℕ) + 1 < K then (x i)⁻¹ else 1) *
          ∏ k : Fin K, Real.exp (-(γbar⁻¹) * (x k / prevCoord x k))
  have hfactor : Filter.Tendsto factor Filter.atTop (𝓝 (hbar R 1 1)) :=
    tendsto_orderedSimplex_factor hK hR
      ((Filter.eventually_gt_atTop 0).mono fun γbar hγ _ ↦ inv_pos.mpr hγ)
      (tendsto_pi_nhds.mpr fun _ ↦ tendsto_inv_atTop_zero)
  have hhbar_pos : 0 < hbar R 1 1 := hbar_one_one_pos hK hR
  have hfactor_pos : ∀ᶠ γbar : ℝ in Filter.atTop, 0 < factor γbar :=
    (tendsto_order.1 hfactor).1 0 hhbar_pos
  have hlog_eq : ∀ᶠ γbar : ℝ in Filter.atTop,
      -Real.log (outageProb ℙ R (γ γbar)) / Real.log γbar =
        (K : ℝ) - Real.log (factor γbar) / Real.log γbar := by
    filter_upwards [Filter.eventually_gt_atTop 1, hfactor_pos] with γbar hγ1 hfpos
    have hγ0 : 0 < γbar := zero_lt_one.trans hγ1
    let σsq : ℝ := 1
    have hσ : 0 < σsq := zero_lt_one
    let P : Fin K → ℝ := fun _ ↦ γbar * σsq
    have hP : ∀ k, 0 < P k := fun _ ↦ mul_pos hγ0 hσ
    have hrate : ∀ k, σsq / P k = γbar⁻¹ := fun _ ↦ by dsimp [P]; field_simp [hσ.ne']
    have hout : outageProb ℙ R (γ γbar) = (γbar⁻¹) ^ K * factor γbar := by
      rw [outageProb_eq_integral_orderedSimplex (hind γbar hγ0) hP hσ
        (fun k ↦ hrate k ▸ hlaw γbar hγ0 k) R]
      simp_rw [hrate]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_assoc]; rfl
    have hlog_γ : 0 < Real.log γbar := Real.log_pos hγ1
    rw [hout, Real.log_mul (by positivity) hfpos.ne', Real.log_pow, Real.log_inv]
    field_simp [hlog_γ.ne']; ring
  have hratio : Filter.Tendsto (fun γbar ↦ Real.log (factor γbar) / Real.log γbar)
      Filter.atTop (𝓝 0) :=
    ((Real.continuousAt_log hhbar_pos.ne').tendsto.comp hfactor).div_atTop Real.tendsto_log_atTop
  have hlim : Filter.Tendsto (fun γbar ↦ (K : ℝ) - Real.log (factor γbar) / Real.log γbar)
      Filter.atTop (𝓝 K) := by simpa using tendsto_const_nhds.sub hratio
  exact hlim.congr' (EventuallyEq.symm hlog_eq)

/-- `diversityOrder` of `K`-round XP-HARQ equals `K` for all `0 < K` (`\eqref{div_ord}`). -/
theorem diversityOrder_outageProb {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    (γ : ℝ → Fin K → Ω → ℝ) {ℙ : Measure Ω}
    (hind : ∀ γbar, 0 < γbar → ProbabilityTheory.iIndepFun (γ γbar) ℙ)
    (hlaw : ∀ γbar, 0 < γbar → ∀ k : Fin K,
      ProbabilityTheory.HasLaw (γ γbar k) (ProbabilityTheory.expMeasure γbar⁻¹) ℙ)
    {R : Fin K → ℝ} (hR : ∀ k, 0 < R k) :
    diversityOrder (fun γbar ↦ outageProb ℙ R (γ γbar)) = K :=
  (hasDiversityOrder_outageProb hK γ hind hlaw hR).diversityOrder_eq

/-- Canonical Rayleigh-fading instantiation of `diversityOrder_outageProb` on
`canonicalRayleighMeasure K (fun _ ↦ 1) 1`. -/
theorem diversityOrder_outageProb_canonical {K : ℕ} (hK : 0 < K) {R : Fin K → ℝ}
    (hR : ∀ k, 0 < R k) : diversityOrder (fun γbar ↦ outageProb
      (canonicalRayleighMeasure K (fun _ ↦ 1) 1) R (fun k ω ↦ γbar * ω k)) = K :=
  @diversityOrder_outageProb K hK (Fin K → ℝ) _ (fun γbar k ω ↦ γbar * ω k)
    (canonicalRayleighMeasure K (fun _ ↦ 1) 1)
    (fun γbar _ ↦ (iIndepFun_canonicalRayleighMeasure (fun _ ↦ zero_lt_one) zero_lt_one).comp
      (fun _ x ↦ γbar * x) (fun _ ↦ by fun_prop))
    (fun γbar hγbar k ↦ by
      have hmul : ProbabilityTheory.HasLaw (fun x : ℝ ↦ γbar * x)
          ((ProbabilityTheory.expMeasure 1).map (fun x : ℝ ↦ γbar * x))
          (ProbabilityTheory.expMeasure 1) := ProbabilityTheory.hasLaw_map (by fun_prop)
      have hcomp := hmul.comp (div_one (1 : ℝ) ▸
        hasLaw_canonicalRayleighMeasure (fun _ ↦ zero_lt_one) zero_lt_one k)
      rwa [TauCeti.Probability.expMeasure_map_const_mul hγbar, one_div] at hcomp) R hR

end HighSNRAsymptoticsAndDiversity

end

end Papers.arxiv_2209_12785
