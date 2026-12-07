module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Cowen-Breen, Alekh Agarwal,
   Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and Adam Fisch,
   "Multiple-Prediction-Powered Inference", arXiv:2603.27414 (v1),
   https://arxiv.org/abs/2603.27414v1. Original paper copyright (c) 2026 Charlie Cowen-Breen,
   Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and
   Adam Fisch, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2603_27414.ContinuousObjective
public import Papers.arxiv_2603_27414.Defs
public import Papers.arxiv_2603_27414.WeightDirection

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Papers.arxiv_2603_27414.BlockCLT
import Papers.arxiv_2603_27414.ContinuousProblem
import Papers.arxiv_2603_27414.WeightStability

/-!
# Asymptotic Normality of MultiPPI Under Arbitrary Dependence

Asymptotic normality of MultiPPI under general multi-budget scalings (`\label{thm:asymptotic2}`,
`sections/appendix/proofs.tex:92–97`) and single-budget scalings (`\label{thm:asymptotic_revised}`,
`sections/draft_charlie_method.tex:135–141`), allowing `Shat` and `nHat` to depend arbitrarily on
the sample stream `Z` for `arXiv:2603.27414v1`.

## Source correspondence

* `sections/draft_charlie_method.tex`: `\label{thm:asymptotic_revised}` (lines 135–141).
* `sections/appendix/proofs.tex`: `\label{eqn:condition}`, `\label{thm:asymptotic2}`
  (lines 78–142).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27414

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Matrix.Norms.L2Operator NNReal

/-! ### 4. Main asymptotic normality theorems -/

section MainAsymptoticNormality

variable {k m : ℕ}

/-- Borel almost-everywhere measurability of plug-in `multiPPISampleEval` with random
`Shat` and `nHat`. -/
theorem aemeasurable_multiPPISampleEval {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {ℐ : Finset (Finset (Fin k))} (a : Fin k → ℝ) {Shat : Ω → Matrix (Fin k) (Fin k) ℝ}
    (hShat : AEMeasurable Shat μ_prob) {nHat : Ω → Finset (Fin k) → ℕ}
    (hnHat : ∀ I, AEMeasurable (fun ω ↦ nHat ω I) μ_prob) {Z : (I : ℐ) → ℕ → Ω → (I.1 → ℝ)}
    (hZ : ∀ I j, AEMeasurable (Z I j) μ_prob) :
    AEMeasurable (fun ω ↦ multiPPISampleEval ℐ (nHat ω)
      (optWeights ℐ (Shat ω) a (fun K ↦ (nHat ω K : ℝ))) (fun I j ↦ Z I j ω)) μ_prob := by
  simp_rw [multiPPISampleEval_eq_sum]; refine Finset.aemeasurable_fun_sum Finset.univ fun I _ ↦ ?_
  let w (ω : Ω) := optDirWeights ℐ (Shat ω) a (fun K ↦ (nHat ω K : ℝ) / 1) I.1
  have hw := aemeasurable_optDirWeights ℐ a hShat hnHat (t := 1) I.1
  let g (n : ℕ) (ω : Ω) : ℝ := if 0 < n then w ω ⬝ᵥ ∑ j ∈ Finset.range n, Z I j ω else 0
  have hg (n : ℕ) : AEMeasurable (g n) μ_prob := by
    by_cases hm : 0 < n
    · simp only [g, hm, ↓reduceIte, dotProduct, Finset.sum_apply]
      exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (hw.eval i).mul (Finset.aemeasurable_fun_sum _ fun j _ ↦ (hZ I j).eval i)
    · simp [g, hm, aemeasurable_const]
  refine (aemeasurable_eval_randomIndex hg (hnHat I.1)).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp [g, w]; split_ifs with hn
  · have hlam : optWeights ℐ (Shat ω) a (fun K ↦ (nHat ω K : ℝ)) I.1 =
        (nHat ω I.1 : ℝ) • optDirWeights ℐ (Shat ω) a (fun K ↦ (nHat ω K : ℝ) / 1) I.1 := by
      simp_rw [div_one]; exact optWeights_eq_smul_optDirWeights ℐ (Shat ω) a _ I.1
    simp_rw [hlam, smul_dotProduct, smul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul, dotProduct_sum]
  · rfl

/-- Sum of two sequences converging to `0` in probability converges to `0` in probability. -/
theorem tendstoInMeasure_add_zero {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {X Y : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ_prob X atTop (fun _ ↦ 0))
    (hY : TendstoInMeasure μ_prob Y atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ_prob (fun N ω ↦ X N ω + Y N ω) atTop (fun _ ↦ 0) :=
  tendstoInMeasure_iff_measureReal_norm.mpr fun _ hε ↦ tendsto_measureReal_of_union
    ((tendstoInMeasure_iff_measureReal_norm.mp hX) _ (half_pos hε))
    ((tendstoInMeasure_iff_measureReal_norm.mp hY) _ (half_pos hε))
    (Eventually.of_forall fun N ↦ ae_of_all _ fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union, sub_zero, Real.norm_eq_abs] at hω ⊢
      by_contra! h; linarith [abs_add_le (X N ω) (Y N ω)])

/-- Finite sum of sequences converging in probability to constants converges to the sum. -/
theorem tendstoInMeasure_finset_sum_const {Ω ι : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] (s : Finset ι) {X : ι → ℕ → Ω → ℝ}
    {c : ι → ℝ} (hX : ∀ i ∈ s, TendstoInMeasure μ_prob (X i) atTop (fun _ ↦ c i)) :
    TendstoInMeasure μ_prob (fun N ω ↦ ∑ i ∈ s, X i N ω) atTop (fun _ ↦ ∑ i ∈ s, c i) := by
  classical
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  by_cases hs : s.Nonempty
  · have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun N ↦ (measureReal_mono
        (s₂ := ⋃ i ∈ s, {ω | ε / s.card ≤ ‖X i N ω - c i‖}) (fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
          by_contra! hall
          have htri : ‖∑ i ∈ s, X i N ω - ∑ i ∈ s, c i‖ ≤ ∑ i ∈ s, ‖X i N ω - c i‖ := by
            rw [← Finset.sum_sub_distrib]; exact norm_sum_le _ _
          have hlt : ∑ i ∈ s, ‖X i N ω - c i‖ < ε := by
            simpa [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne'] using
              Finset.sum_lt_sum_of_nonempty hs fun i hi ↦ hall i hi
          linarith) (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _))
      (by simpa using tendsto_finsetSum s fun i hi ↦
        (tendstoInMeasure_iff_measureReal_norm.mp (hX i hi)) (ε / s.card) (by positivity))
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simp [hε.not_ge]

/-- Product of sequences converging in probability to constants converges to the product. -/
theorem tendstoInMeasure_mul_const {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure μ_prob X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure μ_prob Y atTop (fun _ ↦ b)) :
    TendstoInMeasure μ_prob (fun N ω ↦ X N ω * Y N ω) atTop (fun _ ↦ a * b) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  let δ : ℝ := min 1 (ε / (3 * (|a| + |b| + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  refine tendsto_measureReal_of_union ((tendstoInMeasure_iff_measureReal_norm.mp hX) δ hδ_pos)
    ((tendstoInMeasure_iff_measureReal_norm.mp hY) δ hδ_pos)
    (Eventually.of_forall fun N ↦ ae_of_all _ fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs] at hω ⊢
      by_contra! hnot; obtain ⟨hx, hy⟩ := hnot
      have htri : |X N ω * Y N ω - a * b| ≤
          |X N ω - a| * |Y N ω - b| + |X N ω - a| * |b| + |a| * |Y N ω - b| := by
        rw [show X N ω * Y N ω - a * b =
          (X N ω - a) * (Y N ω - b) + (X N ω - a) * b + a * (Y N ω - b) by ring]
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul])))
          (by rw [abs_mul]))
      have hδ3 : δ * (|a| + |b| + 1) ≤ ε / 3 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
          (by field_simp [show |a| + |b| + 1 ≠ 0 by positivity])
      have hm1 : |X N ω - a| * |Y N ω - b| < δ := (mul_lt_mul' hx.le hy (abs_nonneg _)
        (by positivity)).trans_le ((mul_le_mul_of_nonneg_right (min_le_left _ _)
          hδ_pos.le).trans_eq (one_mul _))
      linarith [mul_le_mul_of_nonneg_right hx.le (abs_nonneg b),
        (mul_le_mul_of_nonneg_right hy.le (abs_nonneg a)).trans_eq (mul_comm _ _)])

private lemma tendstoInMeasure_mul_of_tight_of_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {W U : ℕ → Ω → ℝ}
    (hW : ∀ η > 0, ∃ C > 0, ∀ᶠ N in atTop, μ_prob.real {ω | C ≤ |W N ω|} < η)
    (hU : TendstoInMeasure μ_prob U atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ_prob (fun N ω ↦ W N ω * U N ω) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨C, hC_pos, hWC⟩ := hW (η / 2) (half_pos hη)
  let δ : ℝ := ε / (C + 1)
  have hU_p := ((tendstoInMeasure_iff_measureReal_norm.mp hU) δ (by positivity)).eventually
    (gt_mem_nhds (half_pos hη))
  filter_upwards [hWC, hU_p] with N hWN hUN
  have hsub : {ω | ε ≤ ‖W N ω * U N ω - 0‖} ⊆ {ω | C ≤ |W N ω|} ∪ {ω | δ ≤ ‖U N ω - 0‖} :=
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union, sub_zero, Real.norm_eq_abs] at hω ⊢
      by_contra! hnot; rw [abs_mul] at hω
      have h1 : |W N ω| * |U N ω| < C * δ :=
        (mul_le_mul_of_nonneg_right hnot.1.le (abs_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left hnot.2 hC_pos)
      have h2 : C * δ < ε := by
        dsimp [δ]; rw [mul_div_assoc', mul_comm C ε, ← mul_div_assoc']
        exact mul_lt_of_lt_one_right hε ((div_lt_one (by linarith)).mpr (by linarith))
      linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
    ((measureReal_union_le _ _).trans_lt ((add_lt_add hWN hUN).trans_eq (add_halves η)))

/-- Each coordinate of a `coordProj` observation belongs to `L²` when `MemLp id 2 P`. -/
theorem memLp_Z_coord {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {P : Measure (EuclideanSpace ℝ (Fin k))}
    (hP2 : MemLp id 2 P) {I : Finset (Fin k)} {Z : Ω → (I → ℝ)}
    (hZ : HasLaw Z (P.map (coordProj I)) μ_prob) (i : I) :
    MemLp (fun ω ↦ Z ω i) 2 μ_prob :=
  (memLp_map_measure_iff (continuous_apply i).aestronglyMeasurable hZ.aemeasurable).mp <| by
    simpa only [hZ.map_eq, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      memLp_dotProduct_map_coordProj hP2 I (Pi.single i 1)

/-- Coordinate projection of `nHat / t → ν₀` in probability. -/
theorem tendstoInMeasure_coord_div {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {t : ℕ → ℝ} {nHat : ℕ → Ω → Finset (Fin k) → ℕ}
    {ν₀ : Finset (Fin k) → ℝ}
    (hν : TendstoInMeasure μ_prob (fun N ω I ↦ (nHat N ω I : ℝ) / t N) atTop (fun _ ↦ ν₀))
    (I : Finset (Fin k)) :
    TendstoInMeasure μ_prob (fun N ω ↦ (nHat N ω I : ℝ) / t N) atTop (fun _ ↦ ν₀ I) :=
  tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε ↦ squeeze_zero
    (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono (fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, Real.dist_eq] at hω; rw [Set.mem_ofPred_eq]
      exact hω.trans ((Real.norm_eq_abs _ ▸ norm_le_pi_norm
        ((fun K ↦ (nHat N ω K : ℝ) / t N) - ν₀) I).trans_eq (dist_eq_norm _ _).symm))
      (measure_ne_top _ _)) ((tendstoInMeasure_iff_measureReal_dist.mp hν) ε hε)

private lemma tendstoInMeasure_of_Shat_νHat {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {α : Type*} [NormedAddCommGroup α]
    {S : Matrix (Fin k) (Fin k) ℝ} {Shat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hShat : TendstoInMeasure μ_prob Shat atTop (fun _ ↦ S))
    {ν₀ : Finset (Fin k) → ℝ} {νHat : ℕ → Ω → Finset (Fin k) → ℝ}
    (hν : TendstoInMeasure μ_prob νHat atTop (fun _ ↦ ν₀)) {X : ℕ → Ω → α} {c : α}
    (hgood : ∀ ε > 0, ∃ δ > 0, ∀ᶠ N in atTop,
      ∀ ω : Ω, dist (Shat N ω) S < δ → dist (νHat N ω) ν₀ < δ → ‖X N ω - c‖ < ε) :
    TendstoInMeasure μ_prob X atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδ_pos, hev⟩ := hgood ε hε
  filter_upwards [hev,
    ((tendstoInMeasure_iff_measureReal_dist.mp hShat) δ hδ_pos).eventually
      (gt_mem_nhds (half_pos hη)),
    ((tendstoInMeasure_iff_measureReal_dist.mp hν) δ hδ_pos).eventually
      (gt_mem_nhds (half_pos hη))] with N hωN hSN hνN
  have hsub : {ω | ε ≤ ‖X N ω - c‖} ⊆
      {ω | δ ≤ dist (Shat N ω) S} ∪ {ω | δ ≤ dist (νHat N ω) ν₀} := fun ω hge ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hge ⊢; by_contra! hnot
    exact absurd (hωN ω hnot.1 hnot.2) (not_lt_of_ge hge)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
    ((measureReal_union_le _ _).trans_lt ((add_lt_add hSN hνN).trans_eq (add_halves η)))

/-- Convergence in probability of active plug-in `optDirWeights` coordinates. -/
theorem tendstoInMeasure_optDirWeights_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {ℐ : Finset (Finset (Fin k))}
    {a : Fin k → ℝ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    {ν₀ : Finset (Fin k) → ℝ} (hν₀ : ∀ I ∈ ℐ, 0 ≤ ν₀ I) (hcov₀ : CoversSupportReal ℐ a ν₀)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {Shat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hShat_herm : ∀ N ω, (Shat N ω).IsHermitian)
    (hShat : TendstoInMeasure μ_prob Shat atTop (fun _ ↦ S)) {nHat : ℕ → Ω → Finset (Fin k) → ℕ}
    (hν : TendstoInMeasure μ_prob (fun N ω I ↦ (nHat N ω I : ℝ) / t N) atTop (fun _ ↦ ν₀))
    {I : ℐ} (hIpos : 0 < ν₀ I.1) (i : I.1) :
    TendstoInMeasure μ_prob (fun N ω ↦
        optDirWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ) / t N) I.1 i)
      atTop (fun _ ↦ optDirWeights ℐ S a ν₀ I.1 i) := by
  refine tendstoInMeasure_of_Shat_νHat hShat hν fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_sub_optDirWeights_lt hν₀ hcov₀ hS ε hε
  refine ⟨δ, hδ_pos, (ht.eventually_gt_atTop 0).mono fun N htN ω hSd hνd ↦ ?_⟩
  rw [dist_eq_norm] at hSd
  have hν_d : ∀ K ∈ ℐ, |(nHat N ω K : ℝ) / t N - ν₀ K| < δ := fun K _ ↦
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm ((fun K ↦ (nHat N ω K : ℝ) / t N) - ν₀) K).trans_lt
      (by rwa [← dist_eq_norm])
  exact Real.norm_eq_abs _ ▸ (hδ _ (Shat N ω) (hShat_herm N ω) hSd
    (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) htN.le) hν_d).2.2 I.1
    (Finset.mem_filter.mpr ⟨I.2, hIpos⟩) i


/-- General asymptotic normality of `MultiPPI` (`\label{thm:asymptotic2}`,
`sections/appendix/proofs.tex:92–97`): under `P ∈ covDistSet S` with `S.PosDef`, unique continuous
minimizer `contMinSet ℐ c B₀ a S = {ν₀}`, Hermitian covariance estimates
`Shat N → S` in operator-norm measure, and optimal allocations
`nHat N ∈ discreteMinSet ℐ c B₀ a (t N) (Shat N)` (with `Shat, nHat` arbitrarily dependent on `Z`),
`√(t N) * (θ_hat_N - θ*)` converges in distribution to `𝒩(0, contOptimalVariance ℐ c B₀ S a)`. -/
theorem tendstoInDistribution_multiPPI_sub_targetParam {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} {S : Matrix (Fin k) (Fin k) ℝ}
    (hP : P ∈ covDistSet S) (hS : S.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {ν₀ : Finset (Fin k) → ℝ} (huniq : contMinSet ℐ c B₀ a S = {ν₀})
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Shat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} (hShat_herm : ∀ N ω, (Shat N ω).IsHermitian)
    (hShat_meas : ∀ N, AEMeasurable (Shat N) μ_prob)
    (hShat : TendstoInMeasure μ_prob Shat atTop (fun _ ↦ S))
    {nHat : ℕ → Ω → Finset (Fin k) → ℕ}
    (hnHat_meas : ∀ N I, AEMeasurable (fun ω ↦ nHat N ω I) μ_prob)
    (hnHat : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ_prob, nHat N ω ∈ discreteMinSet ℐ c B₀ a (t N) (Shat N ω))
    {Z : (I : ℐ) → ℕ → Ω → (I.1 → ℝ)}
    (hZ_ind : iIndepFun (fun p : ℐ × ℕ ↦ Z p.1 p.2) μ_prob)
    (hZ_law : ∀ (I : ℐ) (j : ℕ), HasLaw (Z I j) (P.map (coordProj I.1)) μ_prob) :
    TendstoInDistribution (fun N ω ↦ √(t N) * (multiPPISampleEval ℐ (nHat N ω)
        (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω) -
        targetParam a P))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ_prob)
      (gaussianReal 0 (contOptimalVariance ℐ c B₀ S a).toNNReal) := by
  classical
  have hZ_aem (I : ℐ) (j : ℕ) : AEMeasurable (Z I j) μ_prob := (hZ_law I j).aemeasurable
  have hν₀_mem : ν₀ ∈ contMinSet ℐ c B₀ a S := by simp [huniq]
  have hν₀_cov := contMinSet_subset_contFeasibleSetCover hcov hν₀_mem
  have hν₀_nn : ∀ I ∈ ℐ, 0 ≤ ν₀ I := ((satisfiesContBudget_iff.mp
    ((mem_contFeasibleSet_iff.mp (mem_contFeasibleSetCover_iff.mp hν₀_cov).1).1)).1)
  have hcov₀ := (mem_contFeasibleSetCover_iff.mp hν₀_cov).2
  have hopt_eq := ((mem_contMinSet_iff_contOptimalVariance hS.posSemidef hcov).mp hν₀_mem).2
  have hν_conv := tendstoInMeasure_discreteMinSet_div_general ht hS hc_nonneg hc_pos hcov huniq
    hShat_herm hShat hnHat
  let νHat (N : ℕ) (ω : Ω) (I : Finset (Fin k)) : ℝ := (nHat N ω I : ℝ) / t N
  let wHat (N : ℕ) (ω : Ω) (I : Finset (Fin k)) := optDirWeights ℐ (Shat N ω) a (νHat N ω) I
  let w₀ (I : Finset (Fin k)) := optDirWeights ℐ S a ν₀ I
  let μ := meanVec P
  let Y (I : ℐ) (i : I.1) (j : ℕ) (ω : Ω) : ℝ := Z I j ω i - μ i.1
  let U_hat (I : ℐ) (i : I.1) (N : ℕ) (ω : Ω) : ℝ :=
    (√(t N))⁻¹ * ∑ j ∈ Finset.range (nHat N ω I.1), Y I i j ω
  let U_star (I : ℐ) (i : I.1) (N : ℕ) (ω : Ω) : ℝ :=
    (√(t N))⁻¹ * ∑ j ∈ Finset.range ⌊t N * ν₀ I.1⌋₊, Y I i j ω
  let S_main (N : ℕ) (ω : Ω) := ∑ I : ℐ, if 0 < ν₀ I.1 then
    w₀ I.1 ⬝ᵥ ((√(t N))⁻¹ • ∑ j ∈ Finset.range ⌊t N * ν₀ I.1⌋₊,
      (Z I j ω - coordProjVec I.1 μ)) else 0
  let est (N : ℕ) (ω : Ω) : ℝ := √(t N) * (multiPPISampleEval ℐ (nHat N ω)
    (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω) -
    targetParam a P)
  have hmain_clt : TendstoInDistribution S_main atTop (id : ℝ → ℝ) (fun _ ↦ μ_prob)
      (gaussianReal 0 (contOptimalVariance ℐ c B₀ S a).toNNReal) :=
    hopt_eq ▸ tendstoInDistribution_block_clt hP hS hν₀_nn hcov₀ hZ_ind hZ_law ht
  have hest_aem (N : ℕ) : AEMeasurable (est N) μ_prob :=
    ((aemeasurable_multiPPISampleEval a (hShat_meas N) (hnHat_meas N) hZ_aem).sub_const
      (targetParam a P)).const_mul √(t N)
  obtain ⟨_, hP2, _⟩ := (mem_covDistSet_iff).mp hP
  have hZ_Lp (I : ℐ) (i : I.1) := memLp_Z_coord hP2 (hZ_law I 0) i
  have hY_Lp (I : ℐ) (i : I.1) : MemLp (Y I i 0) 2 μ_prob := (hZ_Lp I i).sub (memLp_const _)
  have hY_ind (I : ℐ) (i : I.1) : iIndepFun (Y I i) μ_prob :=
    (hZ_ind.precomp (g := fun j : ℕ ↦ (I, j)) (fun _ _ h ↦ (Prod.ext_iff.mp h).2)).comp
      (fun _ y ↦ y i - μ i.1) fun _ ↦ ((continuous_apply i).sub continuous_const).measurable
  have hY_ident (I : ℐ) (i : I.1) (j : ℕ) : IdentDistrib (Y I i j) (Y I i 0) μ_prob μ_prob :=
    ((hZ_law I j).identDistrib (hZ_law I 0)).comp
      ((continuous_apply i).sub continuous_const).measurable
  have hY_mean0 (I : ℐ) (i : I.1) : ∫ ω, Y I i 0 ω ∂μ_prob = 0 := by
    have hZi : ∫ ω, Z I 0 ω i ∂μ_prob = μ i.1 := by
      have hm := integral_dotProduct_map_coordProj (hP2.integrable one_le_two) I.1 (Pi.single i 1)
      have hL : ∫ ω, Z I 0 ω i ∂μ_prob =
          ∫ y : I.1 → ℝ, (Pi.single i (1 : ℝ)) ⬝ᵥ y ∂P.map (coordProj I.1) := by
        simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        exact (integral_map (hZ_aem I 0) (continuous_apply i).aestronglyMeasurable).symm.trans
          (by rw [(hZ_law I 0).map_eq])
      simpa [coordEmbed_dotProduct, coordProjVec_apply] using hL.trans hm
    rw [integral_sub ((hZ_Lp I i).integrable one_le_two) (integrable_const _), hZi,
      integral_const]; simp
  have hU_diff (I : ℐ) (i : I.1) := tendstoInMeasure_stopped_sum_sub_floor_eq_zero (hY_Lp I i)
    (hY_ind I i) (hY_ident I i) (hY_mean0 I i) ht (hν₀_nn I.1 I.2)
    (tendstoInMeasure_coord_div hν_conv I.1)
  have hU_tight (I : ℐ) (i : I.1) : ∀ η > 0, ∃ C > 0, ∀ᶠ N in atTop,
      μ_prob.real {ω | C ≤ |U_hat I i N ω|} < η := fun η hη ↦ by
    obtain ⟨C, _, hC_ev⟩ := tight_inv_sqrt_mul_sum_floor (hY_Lp I i) (hY_ind I i)
      (hY_ident I i) (hY_mean0 I i) ht (ν₀ I.1) (half_pos hη)
    have hD_ev := ((tendstoInMeasure_iff_measureReal_norm.mp (hU_diff I i)) 1
      zero_lt_one).eventually (gt_mem_nhds (half_pos hη))
    refine ⟨C + 1, by positivity, ?_⟩
    filter_upwards [hC_ev, hD_ev] with N hCN hDN
    refine (measureReal_mono (fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union, sub_zero, Real.norm_eq_abs] at hω ⊢
      by_contra! hnot
      have htri : |U_hat I i N ω| ≤ |U_star I i N ω| + |U_hat I i N ω - U_star I i N ω| := by
        simpa using abs_add_le (U_star I i N ω) (U_hat I i N ω - U_star I i N ω)
      linarith) (measure_ne_top _ _)).trans_lt
      ((measureReal_union_le _ _).trans_lt ((add_lt_add hCN hDN).trans_eq (add_halves η)))
  have hw_tight : ∀ η > 0, ∃ C > 0, ∀ᶠ N in atTop,
      ∀ (I : ℐ) (i : I.1), μ_prob.real {ω | C ≤ |wHat N ω I.1 i|} < η := fun η hη ↦ by
    obtain ⟨δ, hδ_pos, C, _, hC⟩ := exists_pos_forall_norm_optDirWeights_le hν₀_nn hcov₀ hS
    refine ⟨C + 1, by positivity, ?_⟩
    filter_upwards [ht.eventually_gt_atTop 0,
      ((tendstoInMeasure_iff_measureReal_dist.mp hShat) δ hδ_pos).eventually
        (gt_mem_nhds (half_pos hη)),
      ((tendstoInMeasure_iff_measureReal_dist.mp hν_conv) δ hδ_pos).eventually
        (gt_mem_nhds (half_pos hη))] with N htN hSN hνN I i
    refine (measureReal_mono (fun ω hge ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hge ⊢; by_contra! hnot
      obtain ⟨hSd, hνd⟩ := hnot; rw [dist_eq_norm] at hSd
      have hν_d : ∀ K ∈ ℐ, |νHat N ω K - ν₀ K| < δ := fun K _ ↦
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (νHat N ω - ν₀) K).trans_lt
          (by rwa [← dist_eq_norm])
      linarith [(hC _ (Shat N ω) (hShat_herm N ω) hSd
        (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) htN.le) hν_d).2.2 I.1 I.2 i])
      (measure_ne_top _ _)).trans_lt
      ((measureReal_union_le _ _).trans_lt ((add_lt_add hSN hνN).trans_eq (add_halves η)))
  let rem (N : ℕ) (ω : Ω) : ℝ := ∑ I : ℐ, ∑ i : I.1, if 0 < ν₀ I.1 then
    (wHat N ω I.1 i - w₀ I.1 i) * U_hat I i N ω + w₀ I.1 i * (U_hat I i N ω - U_star I i N ω)
    else wHat N ω I.1 i * U_hat I i N ω
  have hrem_zero : TendstoInMeasure μ_prob rem atTop (fun _ ↦ 0) := by
    rw [show (fun _ : Ω ↦ (0 : ℝ)) = fun _ ↦ ∑ _I : ℐ, ∑ _i : _I.1, (0 : ℝ) by simp]
    refine tendstoInMeasure_finset_sum_const Finset.univ fun I _ ↦
      tendstoInMeasure_finset_sum_const Finset.univ fun i _ ↦ ?_
    by_cases hIpos : 0 < ν₀ I.1
    · simp only [hIpos, ↓reduceIte]
      refine tendstoInMeasure_add_zero ?_ (tendstoInMeasure_mul_of_tight_of_tendsto_zero
        (fun _ _ ↦ ⟨|w₀ I.1 i| + 1, by positivity, Eventually.of_forall fun _ ↦ by
          rw [Set.eq_empty_of_forall_notMem (s := {ω | |w₀ I.1 i| + 1 ≤ |w₀ I.1 i|}) fun _ h ↦ by
            rw [Set.mem_ofPred_eq] at h; linarith, measureReal_empty]; positivity⟩) (hU_diff I i))
      have hw_diff : TendstoInMeasure μ_prob (fun N ω ↦ wHat N ω I.1 i - w₀ I.1 i)
          atTop (fun _ ↦ 0) := tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε ↦ by
        simpa only [sub_zero] using (tendstoInMeasure_iff_measureReal_norm.mp
          (tendstoInMeasure_optDirWeights_sub hS hν₀_nn hcov₀ ht hShat_herm hShat hν_conv hIpos i))
          ε hε
      simpa only [mul_comm (U_hat I i _ _)] using
        tendstoInMeasure_mul_of_tight_of_tendsto_zero (hU_tight I i) hw_diff
    · simp only [hIpos, ↓reduceIte]
      have hν_zero : ν₀ I.1 = 0 := le_antisymm (not_lt.mp hIpos) (hν₀_nn I.1 I.2)
      have hU_zero : TendstoInMeasure μ_prob (fun N ω ↦ U_hat I i N ω) atTop (fun _ ↦ 0) := by
        simpa only [U_star, hν_zero, mul_zero, Nat.floor_zero, Finset.range_zero,
          Finset.sum_empty, mul_zero, sub_zero] using hU_diff I i
      exact tendstoInMeasure_mul_of_tight_of_tendsto_zero
        (fun η hη ↦ let ⟨C, hCp, hCev⟩ := hw_tight η hη; ⟨C, hCp, hCev.mono fun _ h ↦ h I i⟩)
        hU_zero
  obtain ⟨δ_pd, hδ_pd_pos, hball_pd⟩ := exists_pos_forall_isHermitian_posDef hS
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hmain_clt hest_aem fun ε hε ↦ ?_
  refine tendsto_measureReal_of_union
    ((tendstoInMeasure_iff_measureReal_dist.mp hShat) δ_pd hδ_pd_pos)
    ((tendstoInMeasure_iff_measureReal_norm.mp hrem_zero) ε hε) ?_
  filter_upwards [ht.eventually_gt_atTop 0, hnHat] with N htN hnm
  filter_upwards [hnm] with ω hω hge
  simp only [Set.mem_ofPred_eq, Set.mem_union, sub_zero, Real.norm_eq_abs] at hge ⊢
  by_cases hSd : δ_pd ≤ dist (Shat N ω) S; · exact Or.inl hSd
  refine Or.inr ?_; have hApd := hball_pd (Shat N ω) (hShat_herm N ω) (not_le.mp hSd)
  have hdis := (mem_discreteMinSet_iff.mp hω).1; rw [mem_discreteFeasibleSetCover_iff] at hdis
  have heq_sub : est N ω - S_main N ω = rem N ω := by
    dsimp only [est]; rw [targetParam_def, sub_targetParam_eq_sum_optDirWeights hApd hdis.2.2 htN]
    dsimp only [S_main, rem]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hdot (w : I.1 → ℝ) (n : ℕ) : w ⬝ᵥ ((√(t N))⁻¹ • ∑ j ∈ Finset.range n,
        (Z I j ω - coordProjVec I.1 μ)) = ∑ i : I.1, w i * ((√(t N))⁻¹ *
          ∑ j ∈ Finset.range n, Y I i j ω) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply,
        coordProjVec_apply, Y]
    rw [hdot (wHat N ω I.1)]; split_ifs with hIpos
    · rw [hdot (w₀ I.1), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by dsimp [U_hat, U_star]; ring
    · rw [sub_zero]
  rwa [Real.dist_eq, heq_sub] at hge

/-- Asymptotic normality of `MultiPPI` along the natural budget scale `t N = N`. -/
theorem tendstoInDistribution_multiPPI_nat_sub_targetParam {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} {S : Matrix (Fin k) (Fin k) ℝ}
    (hP : P ∈ covDistSet S) (hS : S.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {ν₀ : Finset (Fin k) → ℝ} (huniq : contMinSet ℐ c B₀ a S = {ν₀})
    {Shat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} (hShat_herm : ∀ N ω, (Shat N ω).IsHermitian)
    (hShat_meas : ∀ N, AEMeasurable (Shat N) μ_prob)
    (hShat : TendstoInMeasure μ_prob Shat atTop (fun _ ↦ S))
    {nHat : ℕ → Ω → Finset (Fin k) → ℕ}
    (hnHat_meas : ∀ N I, AEMeasurable (fun ω ↦ nHat N ω I) μ_prob)
    (hnHat : ∀ᶠ (N : ℕ) in atTop, ∀ᵐ ω ∂μ_prob,
      nHat N ω ∈ discreteMinSet ℐ c B₀ a (N : ℝ) (Shat N ω))
    {Z : (I : ℐ) → ℕ → Ω → (I.1 → ℝ)}
    (hZ_ind : iIndepFun (fun p : ℐ × ℕ ↦ Z p.1 p.2) μ_prob)
    (hZ_law : ∀ (I : ℐ) (j : ℕ), HasLaw (Z I j) (P.map (coordProj I.1)) μ_prob) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (multiPPISampleEval ℐ (nHat N ω)
        (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω) -
        targetParam a P))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ_prob)
      (gaussianReal 0 (contOptimalVariance ℐ c B₀ S a).toNNReal) :=
  tendstoInDistribution_multiPPI_sub_targetParam hP hS hc_nonneg hc_pos hcov huniq
    tendsto_natCast_atTop_atTop hShat_herm hShat_meas hShat hnHat_meas hnHat hZ_ind hZ_law

/-- Single-budget asymptotic normality (`\label{thm:asymptotic_revised}`,
`sections/draft_charlie_method.tex:135–141`): specialization of
`tendstoInDistribution_multiPPI_sub_targetParam` to one budget constraint `∑ I ∈ ℐ, n_I c_I ≤ B N`
(`m = 1`, unit baseline `B₀ = 1`) as `B N → ∞`, where the asymptotic variance equals
`lim_{B → ∞} B * optimalVariance ℐ (fun I _ ↦ c₁ I) (fun _ ↦ B) S a`. -/
theorem tendstoInDistribution_multiPPI_singleBudget {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {ℐ : Finset (Finset (Fin k))}
    {c₁ : Finset (Fin k) → ℝ} (hc₁ : ∀ I ∈ ℐ, 0 < c₁ I) {a : Fin k → ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} {S : Matrix (Fin k) (Fin k) ℝ}
    (hP : P ∈ covDistSet S) (hS : S.PosDef)
    (hcov : (contFeasibleSetCover ℐ (fun I _ ↦ c₁ I) (fun _ : Fin 1 ↦ 1) a).Nonempty)
    {ν₀ : Finset (Fin k) → ℝ}
    (huniq : contMinSet ℐ (fun I _ ↦ c₁ I) (fun _ : Fin 1 ↦ 1) a S = {ν₀})
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    {Shat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} (hShat_herm : ∀ N ω, (Shat N ω).IsHermitian)
    (hShat_meas : ∀ N, AEMeasurable (Shat N) μ_prob)
    (hShat : TendstoInMeasure μ_prob Shat atTop (fun _ ↦ S))
    {nHat : ℕ → Ω → Finset (Fin k) → ℕ}
    (hnHat_meas : ∀ N I, AEMeasurable (fun ω ↦ nHat N ω I) μ_prob)
    (hnHat : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ_prob,
      nHat N ω ∈ discreteMinSet ℐ (fun I _ ↦ c₁ I) (fun _ : Fin 1 ↦ 1) a (B N) (Shat N ω))
    {Z : (I : ℐ) → ℕ → Ω → (I.1 → ℝ)}
    (hZ_ind : iIndepFun (fun p : ℐ × ℕ ↦ Z p.1 p.2) μ_prob)
    (hZ_law : ∀ (I : ℐ) (j : ℕ), HasLaw (Z I j) (P.map (coordProj I.1)) μ_prob) :
    TendstoInDistribution (fun N ω ↦ √(B N) * (multiPPISampleEval ℐ (nHat N ω)
        (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω) -
        targetParam a P))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ_prob)
      (gaussianReal 0
        (contOptimalVariance ℐ (fun I _ ↦ c₁ I) (fun _ : Fin 1 ↦ 1) S a).toNNReal) :=
  tendstoInDistribution_multiPPI_sub_targetParam hP hS (fun I hI _ ↦ (hc₁ I hI).le)
    (fun I hI ↦ ⟨0, hc₁ I hI⟩) hcov huniq hB hShat_herm hShat_meas hShat hnHat_meas hnHat hZ_ind
    hZ_law

end MainAsymptoticNormality

end Papers.arxiv_2603_27414
