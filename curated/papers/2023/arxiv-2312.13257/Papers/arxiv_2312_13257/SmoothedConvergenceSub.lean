module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.MEstimator.GaussianStein
public import Papers.arxiv_2312_13257.Asymptotics
public import Papers.arxiv_2312_13257.Invariance

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.MatrixNormal.PDF
import TauCeti.Topology.Instances.Matrix

/-!
# Smoothed M-Estimator Convergence, Residual Score Difference, and Absolute Continuity

Formalizes the convergence lemmas `lm:h_diff` and `lm:psi_diff` together with Lebesgue absolute
continuity and matrix-norm/measurability helpers supporting `lm:str_smoothed`:
1. Convergence of unregularized and vanishing-ridge M-estimators:
   `toReal_ne_zero_pos_of_ne_dirac`, `existsUnique_systemSol_of_ne_dirac`,
   `ridgeMEstimator_rpow_isBigOP_cgmt`, `lm_h_diff_cgmt`, and `lm_h_diff`.
2. Residual score convergence:
   `lm_psi_diff_cgmt` and `lm_psi_diff`.
3. Lebesgue absolute continuity (`absContinuous_stdGaussianMatrix`,
   `absContinuous_cgmtNoiseMeasure`, `absContinuous_iidNoiseMeasure`) and matrix-operator /
   measurability utilities for `SmoothedConvergence.lean`.

## Main declarations

- `Papers.arxiv_2312_13257.toReal_ne_zero_pos_of_ne_dirac`
- `Papers.arxiv_2312_13257.existsUnique_systemSol_of_ne_dirac`
- `Papers.arxiv_2312_13257.ridgeMEstimator_rpow_isBigOP_cgmt`
- `Papers.arxiv_2312_13257.lm_h_diff_cgmt`, `Papers.arxiv_2312_13257.lm_h_diff`
- `Papers.arxiv_2312_13257.lm_psi_diff_cgmt`, `Papers.arxiv_2312_13257.lm_psi_diff`
- `Papers.arxiv_2312_13257.absContinuous_stdGaussianMatrix`,
  `Papers.arxiv_2312_13257.absContinuous_cgmtNoiseMeasure`,
  `Papers.arxiv_2312_13257.absContinuous_iidNoiseMeasure`

## Source correspondence

`main.tex` (`arXiv:2312.13257`): lines 1291–1553.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2312_13257

/-! ### 1. Asymptotic Helpers and Ridge / Unregularized Convergence (`lm:h_diff`, `lm:psi_diff`) -/

section EstimatorAndScoreConvergence

private lemma tendstoInProbability_sub {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {L : ℕ → ℝ}
    (hX : TendstoInProbability P X L) (hY : TendstoInProbability P Y L) :
    TendstoInProbability P (fun n q ↦ X n q - Y n q) (fun _ ↦ 0) := by
  rw [tendstoInProbability_def] at hX hY ⊢
  intro δ hδ
  have hsum : Tendsto (fun n ↦ (P n).real {q | δ / 2 < |X n q - L n|} +
      (P n).real {q | δ / 2 < |Y n q - L n|}) atTop (𝓝 (0 + 0)) :=
    (hX (δ / 2) (half_pos hδ)).add (hY (δ / 2) (half_pos hδ))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hsub : {q | δ < |(X n q - Y n q) - 0|} ⊆
      {q | δ / 2 < |X n q - L n|} ∪ {q | δ / 2 < |Y n q - L n|} := fun q hq ↦ by
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    have h1 : δ < |X n q - Y n q| := by simpa using hq
    have h2 : |X n q - Y n q| ≤ |X n q - L n| + |Y n q - L n| := by
      simpa [sub_sub_sub_cancel_right] using abs_sub (X n q - L n) (Y n q - L n)
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

private lemma isBigOP_sqrt_of_sq_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ}
    (hX : IsBigOP P (fun n q ↦ (X n q) ^ 2) (fun _ ↦ 1)) :
    IsBigOP P X (fun _ ↦ 1) := by
  rw [isBigOP_def] at hX ⊢
  intro ε hε
  obtain ⟨M, hM, hev⟩ := hX ε hε
  refine ⟨Real.sqrt M + 1, by positivity, ?_⟩
  filter_upwards [hev] with n hn
  refine (measureReal_mono (fun q hq ↦ ?_) (measure_ne_top _ _)).trans hn
  have hq' : (Real.sqrt M + 1) * |(1 : ℝ)| < |X n q| := hq
  rw [abs_one, mul_one] at hq'
  have hMlt : M < (Real.sqrt M + 1) ^ 2 := by
    have hstrict : (Real.sqrt M) ^ 2 < (Real.sqrt M + 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg M]
    linarith [Real.sq_sqrt hM.le]
  have hXlt : (Real.sqrt M + 1) ^ 2 < |X n q| ^ 2 :=
    pow_lt_pow_left₀ hq' (by positivity) two_ne_zero
  change M * |(1 : ℝ)| < |(X n q) ^ 2|
  rw [abs_one, mul_one, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact hMlt.trans hXlt

private lemma isLittleOP_sqrt_of_sq_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ}
    (hX : IsLittleOP P (fun n q ↦ (X n q) ^ 2) (fun _ ↦ 1)) :
    IsLittleOP P X (fun _ ↦ 1) := by
  rw [isLittleOP_def] at hX ⊢
  intro δ hδ
  have heq : (fun n : ℕ ↦ (P n).real {q | δ * |(1 : ℝ)| < |X n q|}) =
      fun n : ℕ ↦ (P n).real {q | δ ^ 2 * |(1 : ℝ)| < |(X n q) ^ 2|} := by
    funext n
    congr 1
    ext q
    simp only [mem_ofPred_eq, abs_one, mul_one]
    rw [abs_of_nonneg (sq_nonneg (X n q)), ← sq_abs (X n q)]
    exact (sq_lt_sq₀ hδ.le (abs_nonneg (X n q))).symm
  rw [heq]
  exact hX (δ ^ 2) (sq_pos_of_pos hδ)

private lemma isLittleOP_norm_of_sq_rpow {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {a : ℝ}
    (hX : IsLittleOP P (fun n q ↦ (X n q) ^ 2) (fun n ↦ (n : ℝ) ^ a)) :
    IsLittleOP P X (fun n ↦ (n : ℝ) ^ (a / 2)) := by
  rw [isLittleOP_def] at hX ⊢
  intro δ hδ
  have h1 := hX (δ ^ 2) (sq_pos_of_pos hδ)
  have heq : ∀ᶠ n : ℕ in atTop,
      (P n).real {q | δ * |(n : ℝ) ^ (a / 2)| < |X n q|} =
        (P n).real {q | δ ^ 2 * |(n : ℝ) ^ a| < |(X n q) ^ 2|} := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hr1 : 0 ≤ (n : ℝ) ^ (a / 2) := Real.rpow_nonneg hn_nn _
    have hr2 : 0 ≤ (n : ℝ) ^ a := Real.rpow_nonneg hn_nn _
    have hsq : ((n : ℝ) ^ (a / 2)) ^ 2 = (n : ℝ) ^ a := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_nn]
      congr 1
      norm_num
    congr 1
    ext q
    simp only [mem_ofPred_eq, abs_of_nonneg hr1, abs_of_nonneg hr2]
    rw [abs_of_nonneg (sq_nonneg (X n q)), ← sq_abs (X n q)]
    have hmul_nn : 0 ≤ δ * (n : ℝ) ^ (a / 2) := mul_nonneg hδ.le hr1
    have hpow := (sq_lt_sq₀ hmul_nn (abs_nonneg (X n q))).symm
    rw [mul_pow, hsq] at hpow
    exact hpow
  exact h1.congr' (heq.mono fun _ h ↦ h.symm)

private lemma isLittleOP_det_mul {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {r s : ℕ → ℝ}
    (hX : IsLittleOP P X r) :
    IsLittleOP P (fun n q ↦ s n * X n q) (fun n ↦ s n * r n) := by
  rw [isLittleOP_def] at hX ⊢
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX δ hδ)
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  by_cases hs : s n = 0
  · simp [hs]
  · have hs_pos : 0 < |s n| := abs_pos.mpr hs
    have heq : {q | δ * |s n * r n| < |s n * X n q|} = {q | δ * |r n| < |X n q|} := by
      ext q
      simp only [mem_ofPred_eq, abs_mul]
      rw [show δ * (|s n| * |r n|) = |s n| * (δ * |r n|) by ring]
      exact mul_lt_mul_iff_of_pos_left hs_pos
    rw [heq]

private lemma isLittleOP_const_mul {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {r : ℕ → ℝ} (C : ℝ)
    (hX : IsLittleOP P X r) :
    IsLittleOP P (fun n q ↦ C * X n q) r := by
  rw [isLittleOP_def] at hX ⊢
  intro δ hδ
  rcases eq_or_ne C 0 with rfl | hC
  · have h0 : ∀ n : ℕ, {q : Ω n | δ * |r n| < 0} = ∅ := fun n ↦
      Set.eq_empty_of_forall_notMem fun _ hq ↦
        not_le_of_gt hq (mul_nonneg hδ.le (abs_nonneg (r n)))
    simp only [zero_mul, abs_zero]
    simp [h0]
  · have hCpos : 0 < |C| := abs_pos.mpr hC
    have heq : (fun n : ℕ ↦ (P n).real {q | δ * |r n| < |C * X n q|}) =
        fun n : ℕ ↦ (P n).real {q | (δ / |C|) * |r n| < |X n q|} := by
      funext n
      congr 1
      ext q
      simp only [mem_ofPred_eq, abs_mul]
      rw [← div_lt_iff₀' hCpos, div_mul_eq_mul_div]
    rw [heq]
    exact hX (δ / |C|) (div_pos hδ hCpos)

/-- If a probability measure `F` on `ℝ` is not `Measure.dirac 0`, then `F {w | w ≠ 0}` has
strictly positive measure. -/
theorem toReal_ne_zero_pos_of_ne_dirac (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : F ≠ Measure.dirac 0) : 0 < (F {w : ℝ | w ≠ 0}).toReal := by
  refine lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm fun h0 ↦ hF ?_)
  have hne0 : F ({0} : Set ℝ)ᶜ = 0 := by
    have hsub : F {w : ℝ | w ≠ 0} = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top F _)
    simpa [Set.compl_def] using hsub
  have hzero : F {0} = 1 := by
    have hcomp := prob_compl_eq_one_sub (μ := F) (measurableSet_singleton (0 : ℝ))
    rw [hne0] at hcomp
    have h1 : (1 : ℝ≥0∞) - F {0} = 0 := hcomp.symm
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h1)
  refine Measure.ext fun s hs ↦ ?_
  by_cases h0s : (0 : ℝ) ∈ s
  · have hle : 1 ≤ F s := hzero ▸ measure_mono (Set.singleton_subset_iff.mpr h0s)
    rw [le_antisymm prob_le_one hle, Measure.dirac_apply' _ hs, Set.indicator_of_mem h0s,
      Pi.one_apply]
  · have hle : F s ≤ 0 := hne0 ▸ measure_mono (Set.subset_compl_singleton_iff.mpr h0s)
    rw [le_antisymm hle bot_le, Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0s]

private lemma system_integral_subdiffDistSq_ge_one {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    (F : Measure ℝ) [IsProbabilityMeasure F] (lam : ℝ) :
    1 ≤ ∫ p : ℝ × ℝ, subdiffDistSq ρ p.1 p.2 lam ∂((gaussianReal 0 1).prod F) := by
  have hM_pos : 0 < psiSupNorm ρ := hρ.psiSupNorm_pos
  have heq : (fun p : ℝ × ℝ ↦ subdiffDistSq ρ p.1 p.2 lam) =
      fun p : ℝ × ℝ ↦ (p.1 - lam * deriv ρ p.2) ^ 2 :=
    funext fun p ↦ subdiffDistSq_eq_of_differentiableAt hρ.convex (hρ.differentiable p.2) p.1 lam
  rw [heq]
  have hmeas_d : Measurable (deriv ρ) := measurable_deriv ρ
  have hsq_g : Integrable (fun g : ℝ ↦ g ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hid_g : Integrable (fun g : ℝ ↦ g) (gaussianReal 0 1) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono' measurable_id.aestronglyMeasurable
      (ae_of_all _ fun g ↦ by simp)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (p.1 - lam * deriv ρ p.2) ^ 2)
      ((gaussianReal 0 1).prod F) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ 2 * p.1 ^ 2 + 2 * (lam * psiSupNorm ρ) ^ 2)
        ((gaussianReal 0 1).prod F) :=
      ((hsq_g.comp_fst F).const_mul 2).add (integrable_const _)
    refine hdom.mono'
      ((measurable_fst.sub (measurable_const.mul (hmeas_d.comp measurable_snd))).pow_const
        2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |lam * deriv ρ p.2| ≤ |lam| * psiSupNorm ρ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hρ.abs_deriv_le p.2) (abs_nonneg lam)
    have h2 : (lam * deriv ρ p.2) ^ 2 ≤ (lam * psiSupNorm ρ) ^ 2 := by
      rw [← sq_abs (lam * deriv ρ p.2), ← sq_abs (lam * psiSupNorm ρ),
        abs_mul lam (psiSupNorm ρ), abs_of_pos hM_pos]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (p.1 + lam * deriv ρ p.2)]
  rw [MeasureTheory.integral_prod_symm _ hprod_int]
  have hslice (w : ℝ) : 1 ≤ ∫ g : ℝ, (g - lam * deriv ρ w) ^ 2 ∂(gaussianReal 0 1) := by
    set c := lam * deriv ρ w
    have hexp : ∀ g : ℝ, (g - c) ^ 2 = g ^ 2 + (-2 * c * g + c ^ 2) := fun g ↦ by ring
    simp_rw [hexp]
    have hint2 : Integrable (fun g : ℝ ↦ -2 * c * g + c ^ 2) (gaussianReal 0 1) :=
      (hid_g.const_mul (-2 * c)).add (integrable_const (c ^ 2))
    rw [integral_add hsq_g hint2, integral_add (hid_g.const_mul (-2 * c))
      (integrable_const (c ^ 2)), TauCeti.Probability.integral_sq_gaussianReal 0 1,
      integral_const_mul, integral_id_gaussianReal, integral_const]
    simp only [zero_pow two_ne_zero, NNReal.coe_one, zero_add, mul_zero, add_zero, probReal_univ,
      one_smul]
    linarith [sq_nonneg c]
  have h1 : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂F := by simp
  rw [h1]
  exact integral_mono_ae (integrable_const 1) hprod_int.integral_prod_right (ae_of_all F hslice)

/-- For any probability measure `F_tilde ≠ Measure.dirac 0`, under `AsLoss ρ` and `0 < γ < 1`,
the nonlinear M-estimator system admits a unique solution `systemSol ρ F_tilde γ`. -/
theorem existsUnique_systemSol_of_ne_dirac
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    (F_tilde : Measure ℝ) [IsProbabilityMeasure F_tilde] (hF : F_tilde ≠ Measure.dirac 0) :
    ∃! sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F_tilde γ sol.1 sol.2 := by
  have hM := hρ.psiSupNorm_pos
  have hLip : LipschitzWith ⟨psiSupNorm ρ, hM.le⟩ ρ :=
    lipschitzWith_of_nnNorm_deriv_le hρ.differentiable fun x ↦ hρ.abs_deriv_le x
  have hW := toReal_ne_zero_pos_of_ne_dirac F_tilde hF
  have hdom : ∃ δ > (0 : ℝ), ∀ lam > (0 : ℝ),
      1 - γ + δ ≤ ∫ p : ℝ × ℝ, subdiffDistSq ρ p.1 p.2 lam ∂((gaussianReal 0 1).prod F_tilde) :=
    ⟨γ, hγ0, fun lam _ ↦ by linarith [system_integral_subdiffDistSq_ge_one hρ F_tilde lam]⟩
  obtain ⟨c, -, -, hsys_apply⟩ := mEstimatorSystem_existsUnique_and_bound hγ0 hγ1
  exact (hsys_apply ρ F_tilde (psiSupNorm ρ) hM hLip hρ.convex hρ.strictMinZero hW hdom).1

private lemma ridgeMEstimator_sq_tendstoInProbability_cgmt
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    (F_tilde F_smooth : Measure ℝ) [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth]
    {μ σ : ℕ → ℝ} (hμ0 : ∀ n : ℕ, 0 ≤ μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (hσ : Tendsto σ atTop (𝓝 0))
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ᶠ n in atTop, ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)),
      IsMinOn (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
        (1 / (n : ℝ)) * ∑ i : Fin n, ρ (q.2 i - (q.1.toEuclideanLin h) i) +
          (μ n / 2) * ‖h‖ ^ 2) Set.univ (hHat n q)) :
    let P := fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)
    let α := @ite ℝ (F_tilde = Measure.dirac 0) (Classical.propDecidable _)
      0 (systemAlpha ρ F_tilde γ)
    TendstoInProbability P (fun n q ↦ ‖hHat n q‖ ^ 2) (fun _ ↦ α ^ 2) := by
  intro P α
  rw [tendstoInProbability_def]
  intro δ hδ
  have hM := hρ.psiSupNorm_pos
  have hLip : LipschitzWith ⟨psiSupNorm ρ, hM.le⟩ ρ :=
    lipschitzWith_of_nnNorm_deriv_le hρ.differentiable fun x ↦ hρ.abs_deriv_le x
  by_cases hF : F_tilde = Measure.dirac 0
  · have hα : α = 0 := by simp [α, hF]
    rw [hα]
    exact cgmt_mEstimator_norm_sq_tendstoInProbability hγ0 hγ1 hp hμ0 hμ hσ hM hLip hρ.convex
      hρ.strictMinZero F_tilde F_smooth (Or.inl ⟨hF, rfl⟩) hmeas hopt hδ
  · have hα : α = systemAlpha ρ F_tilde γ := by simp [α, hF]
    rw [hα]
    have huniq := existsUnique_systemSol_of_ne_dirac hγ0 hγ1 hρ F_tilde hF
    have hW := toReal_ne_zero_pos_of_ne_dirac F_tilde hF
    have hdom : ∃ δ > (0 : ℝ), ∀ lam > (0 : ℝ), 1 - γ + δ ≤
        ∫ p : ℝ × ℝ, subdiffDistSq ρ p.1 p.2 lam ∂((gaussianReal 0 1).prod F_tilde) :=
      ⟨γ, hγ0, fun lam _ ↦ by linarith [system_integral_subdiffDistSq_ge_one hρ F_tilde lam]⟩
    have hsol := isMEstimatorSystemSol_systemSol huniq.exists
    have huniq_pair : ∀ α' κ' : ℝ, IsMEstimatorSystemSol ρ F_tilde γ α' κ' →
        α' = systemAlpha ρ F_tilde γ ∧ κ' = systemKappa ρ F_tilde γ := fun α' κ' h' ↦
      ⟨eq_systemAlpha_of_isMEstimatorSystemSol huniq h',
        eq_systemKappa_of_isMEstimatorSystemSol huniq h'⟩
    exact cgmt_mEstimator_norm_sq_tendstoInProbability hγ0 hγ1 hp hμ0 hμ hσ hM hLip hρ.convex
      hρ.strictMinZero F_tilde F_smooth
      (Or.inr ⟨hW, hdom, systemKappa ρ F_tilde γ, hsol, huniq_pair⟩) hmeas hopt hδ

/-- Joint Borel measurability of `(G, ε) ↦ ridgeMEstimator ρ ((n : ℝ) ^ (-c)) G ε`. -/
theorem measurable_ridgeMEstimator_nat {ρ : ℝ → ℝ} (hρ : AsLoss ρ) (p : ℕ → ℕ)
    (c : ℝ) (n : ℕ) :
    Measurable (fun q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) ↦
      ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2) := by
  by_cases hn : n = 0
  · subst hn
    exact Subsingleton.measurable
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hμ_pos : 0 < (n : ℝ) ^ (-c) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn_pos) (-c)
    let : BorelSpace (Matrix (Fin n) (Fin (p n)) ℝ) :=
      let hB : @BorelSpace (Matrix (Fin n) (Fin (p n)) ℝ) Pi.topologicalSpace inferInstance :=
        inferInstanceAs (BorelSpace (Fin n → Fin (p n) → ℝ))
      ⟨hB.measurable_eq⟩
    have hcont : Continuous (fun q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) ↦
        ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2) := by
      have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin (p n)) ℝ ↦
          ridgeMEstimator ρ ((n : ℝ) ^ (-c)) z.2 z.1) := by
        open scoped Matrix.Norms.Frobenius in
        exact (locallyLipschitz_ridgeMEstimator (p := p n) hn_pos hμ_pos hρ.convex
          hρ.differentiable hρ.lipschitzOne hρ.abs_deriv_le).continuous
      exact hcont0.comp continuous_swap
    exact hcont.measurable

/-- Convergence in probability and stochastic boundedness of `‖ridgeMEstimator ρ (n^{-c})‖²`
under `cgmtNoiseMeasure`. -/
theorem ridgeMEstimator_rpow_isBigOP_cgmt
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    (F_tilde F_smooth : Measure ℝ) [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth]
    {c : ℝ} (hc : 0 < c) {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0)) :
    let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
    let P := fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)
    let α := @ite ℝ (F_tilde = Measure.dirac 0) (Classical.propDecidable _)
      0 (systemAlpha ρ F_tilde γ)
    TendstoInProbability P (fun n q ↦ ‖ridgeMEstimator ρ (μ n) q.1 q.2‖ ^ 2) (fun _ ↦ α ^ 2) ∧
      IsBigOP P (fun n q ↦ ‖ridgeMEstimator ρ (μ n) q.1 q.2‖ ^ 2) (fun _ ↦ 1) := by
  intro μ P α
  have hμ0 : ∀ n : ℕ, 0 ≤ μ n := fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) (-c)
  have hμ : Tendsto μ atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  have hmeas_μ : ∀ n : ℕ, Measurable (fun q : Matrix (Fin n) (Fin (p n)) ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ ridgeMEstimator ρ (μ n) q.1 q.2) :=
    measurable_ridgeMEstimator_nat hρ p c
  have hopt_μ : ∀ᶠ n in atTop, ∀ᵐ q ∂(P n),
      IsMinOn (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
        (1 / (n : ℝ)) * ∑ i : Fin n, ρ (q.2 i - (q.1.toEuclideanLin h) i) +
          (μ n / 2) * ‖h‖ ^ 2) Set.univ (ridgeMEstimator ρ (μ n) q.1 q.2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-c)
    refine ae_of_all _ fun q ↦ ?_
    have hfn : (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
        (1 / (n : ℝ)) * ∑ i : Fin n, ρ (q.2 i - (q.1.toEuclideanLin h) i) +
          (μ n / 2) * ‖h‖ ^ 2) = ridgeMEstimatorObj ρ (μ n) q.1 q.2 :=
      funext fun h ↦ by rw [ridgeMEstimatorObj_def, mEstimatorObj_def]
    rw [hfn]
    exact isMinOn_ridgeMEstimator hμ_pos hρ.convex hρ.differentiable q.1 q.2
  have htend := ridgeMEstimator_sq_tendstoInProbability_cgmt hγ0 hγ1 hp hρ F_tilde F_smooth
    hμ0 hμ hσ hmeas_μ hopt_μ
  refine ⟨htend, isBigOP_one_of_tendstoInProbability (Eventually.of_forall fun _ ↦ le_rfl) htend⟩

/-- **Convergence of smoothed and unsmoothed estimators (`\label{lm:h_diff}`, CGMT form)**:
under `0 < γ < 1`, `p n / n → γ`, `AsLoss ρ`, `μ n = n ^ (-c)` (`c > 0`), and vanishing smoothing
`σ n → 0`, both `‖hHat n‖²` and `‖h_{μ n}‖²` converge in probability to `α²` (`α = 0` when
`F_tilde = δ₀`, otherwise `systemAlpha ρ F_tilde γ`), and `‖hHat n - h_{μ n}‖² = o_P(1)`. -/
theorem lm_h_diff_cgmt
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    (F_tilde F_smooth : Measure ℝ) [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth]
    {c : ℝ} (hc : 0 < c) {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0))
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ᶠ n in atTop, ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)),
      IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q)) :
    let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
    let P := fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)
    let α := @ite ℝ (F_tilde = Measure.dirac 0) (Classical.propDecidable _)
      0 (systemAlpha ρ F_tilde γ)
    TendstoInProbability P (fun n q ↦ ‖hHat n q‖ ^ 2) (fun _ ↦ α ^ 2) ∧
      TendstoInProbability P (fun n q ↦ ‖ridgeMEstimator ρ (μ n) q.1 q.2‖ ^ 2)
        (fun _ ↦ α ^ 2) ∧
      IsLittleOP P (fun n q ↦ ‖hHat n q - ridgeMEstimator ρ (μ n) q.1 q.2‖ ^ 2)
        (fun _ ↦ 1) ∧
      IsBigOP P (fun n q ↦ ‖ridgeMEstimator ρ (μ n) q.1 q.2‖ ^ 2) (fun _ ↦ 1) ∧
      IsBigOP P (fun n q ↦ ‖hHat n q‖ ^ 2) (fun _ ↦ 1) := by
  intro μ P α
  have hopt_unreg : ∀ᶠ n in atTop, ∀ᵐ q ∂(P n),
      IsMinOn (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
        (1 / (n : ℝ)) * ∑ i : Fin n, ρ (q.2 i - (q.1.toEuclideanLin h) i) +
          ((0 : ℝ) / 2) * ‖h‖ ^ 2) Set.univ (hHat n q) := by
    filter_upwards [hopt] with n hq
    filter_upwards [hq] with q hmin
    have hfn : (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
        (1 / (n : ℝ)) * ∑ i : Fin n, ρ (q.2 i - (q.1.toEuclideanLin h) i) +
          ((0 : ℝ) / 2) * ‖h‖ ^ 2) = mEstimatorObj ρ q.1 q.2 :=
      funext fun h ↦ by simp [mEstimatorObj_def]
    rw [hfn]
    exact hmin
  have ht_h0 := ridgeMEstimator_sq_tendstoInProbability_cgmt hγ0 hγ1 hp hρ F_tilde F_smooth
    (fun _ ↦ le_rfl) tendsto_const_nhds hσ hmeas hopt_unreg
  obtain ⟨ht_hμ, hbig_hμ⟩ := ridgeMEstimator_rpow_isBigOP_cgmt hγ0 hγ1 hp hρ F_tilde
    F_smooth hc hσ
  have hdiff_little : IsLittleOP P
      (fun n q ↦ ‖hHat n q - ridgeMEstimator ρ (μ n) q.1 q.2‖ ^ 2) (fun _ ↦ 1) := by
    have hsub_tend := tendstoInProbability_sub ht_h0 ht_hμ
    have hsub_little := (isLittleOP_one_iff_tendstoInProbability P _).mpr hsub_tend
    refine IsLittleOP.of_eventually_ae_le ?_ hsub_little
    filter_upwards [eventually_ge_atTop 1, hopt] with n hn hq
    have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-c)
    filter_upwards [hq] with q hmin₀
    have hmin_μ := isMinOn_ridgeMEstimator hμ_pos hρ.convex hρ.differentiable q.1 q.2
    have hbd := norm_sub_ridgeMEstimator_sq_le hn hμ_pos hρ.convex hρ.differentiable hmin₀ hmin_μ
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hbd.trans (le_abs_self _)
  exact ⟨ht_h0, ht_hμ, hdiff_little, hbig_hμ,
    isBigOP_one_of_tendstoInProbability (Eventually.of_forall fun _ ↦ le_rfl) ht_h0⟩

/-- **Convergence of smoothed and unsmoothed estimators (`\label{lm:h_diff}`,
`main.tex:1445-1517`)** under `AsLoss ρ` and `AsNoise F_eps F F_tilde φ` on
`(stdGaussianMatrix n (p n)).prod (iidNoiseMeasure F_eps n)`. -/
theorem lm_h_diff
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {c : ℝ} (hc : 0 < c)
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ᶠ n in atTop, ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        (iidNoiseMeasure F_eps n)),
      IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q)) :
    let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
    let P := fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (iidNoiseMeasure F_eps n)
    let α := systemAlpha ρ F_eps γ
    TendstoInProbability P (fun n q ↦ ‖hHat n q‖ ^ 2) (fun _ ↦ α ^ 2) ∧
      TendstoInProbability P (fun n q ↦ ‖ridgeMEstimator ρ (μ n) q.1 q.2‖ ^ 2)
        (fun _ ↦ α ^ 2) ∧
      IsLittleOP P (fun n q ↦ ‖hHat n q - ridgeMEstimator ρ (μ n) q.1 q.2‖ ^ 2)
        (fun _ ↦ 1) ∧
      IsBigOP P (fun n q ↦ ‖ridgeMEstimator ρ (μ n) q.1 q.2‖ ^ 2) (fun _ ↦ 1) ∧
      IsBigOP P (fun n q ↦ ‖hHat n q‖ ^ 2) (fun _ ↦ 1) := by
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  have : IsProbabilityMeasure F := hnoise.isProbF
  have hne : F_eps ≠ Measure.dirac 0 := by
    intro heq
    have h0 := hnoise.toReal_singleton_zero
    rw [heq, Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_mem rfl,
      Pi.one_apply, ENNReal.toReal_one] at h0
    norm_num at h0
  have hcgmt := lm_h_diff_cgmt hγ0 hγ1 hp hρ F_eps F hc tendsto_const_nhds hmeas (by
    simpa only [← iidNoiseMeasure_eq_cgmtNoiseMeasure_zero F F_eps] using hopt)
  simpa only [← iidNoiseMeasure_eq_cgmtNoiseMeasure_zero F F_eps, hne, ↓reduceIte] using hcgmt

private lemma lm_psi_diff_of_h_diff {p : ℕ → ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ) {c : ℝ}
    {P_ε : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))} [∀ n, IsProbabilityMeasure (P_ε n)]
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hopt : ∀ᶠ n in atTop, ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n)),
      IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q))
    (hdiff_h : IsLittleOP (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ ‖hHat n q - ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2‖ ^ 2) (fun _ ↦ 1))
    (hbig_hμ : IsBigOP (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ ‖ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2‖ ^ 2) (fun _ ↦ 1)) :
    IsLittleOP (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ ‖vecMap (deriv ρ)
          (q.2 - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2)) -
        vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (hHat n q))‖ ^ 2)
      (fun n ↦ (n : ℝ) ^ (1 - c)) ∧
      IsLittleOP (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
        (fun n q ↦ ‖vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (hHat n q))‖ ^ 2 -
          ‖vecMap (deriv ρ)
            (q.2 - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2))‖ ^ 2)
        (fun n ↦ (n : ℝ) ^ (1 - c / 2)) := by
  let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
  let P := fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n)
  let ψ_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 q.2))
  let ψ₀ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (hHat n q))
  change IsLittleOP P (fun n q ↦ ‖ψ_μ n q - ψ₀ n q‖ ^ 2) (fun n ↦ (n : ℝ) ^ (1 - c)) ∧
    IsLittleOP P (fun n q ↦ ‖ψ₀ n q‖ ^ 2 - ‖ψ_μ n q‖ ^ 2) (fun n ↦ (n : ℝ) ^ (1 - c / 2))
  have hbig_norm : IsBigOP P (fun n q ↦ ‖ridgeMEstimator ρ (μ n) q.1 q.2‖) (fun _ ↦ 1) :=
    isBigOP_sqrt_of_sq_one hbig_hμ
  have hlittle_norm : IsLittleOP P
      (fun n q ↦ ‖hHat n q - ridgeMEstimator ρ (μ n) q.1 q.2‖) (fun _ ↦ 1) :=
    isLittleOP_sqrt_of_sq_one hdiff_h
  have hprod : IsLittleOP P (fun n q ↦
      ‖ridgeMEstimator ρ (μ n) q.1 q.2‖ * ‖hHat n q - ridgeMEstimator ρ (μ n) q.1 q.2‖)
      (fun _ ↦ 1) := by
    simpa using hbig_norm.mul_isLittleOP hlittle_norm
  have hscaled : IsLittleOP P (fun n q ↦ (n : ℝ) ^ (1 - c) *
      (‖ridgeMEstimator ρ (μ n) q.1 q.2‖ * ‖hHat n q - ridgeMEstimator ρ (μ n) q.1 q.2‖))
      (fun n ↦ (n : ℝ) ^ (1 - c)) := by
    simpa using isLittleOP_det_mul (s := fun n : ℕ ↦ (n : ℝ) ^ (1 - c)) hprod
  have hpsi_sq : IsLittleOP P (fun n q ↦ ‖ψ_μ n q - ψ₀ n q‖ ^ 2) (fun n ↦ (n : ℝ) ^ (1 - c)) := by
    refine IsLittleOP.of_eventually_ae_le ?_ hscaled
    filter_upwards [eventually_ge_atTop 1, hopt] with n hn hq
    have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-c)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_mul : (n : ℝ) * μ n = (n : ℝ) ^ (1 - c) := by
      dsimp [μ]
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
    filter_upwards [hq] with q hmin₀
    have hmin_μ := isMinOn_ridgeMEstimator hμ_pos hρ.convex hρ.differentiable q.1 q.2
    have hbd := norm_vecMap_ridge_sub_unreg_sq_le hn hμ_pos.le hρ.convex hρ.differentiable
      hρ.lipschitzOne hmin₀ hmin_μ
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
    calc ‖ψ_μ n q - ψ₀ n q‖ ^ 2
        ≤ (n : ℝ) * μ n * ‖ridgeMEstimator ρ (μ n) q.1 q.2‖ *
            ‖hHat n q - ridgeMEstimator ρ (μ n) q.1 q.2‖ := hbd
      _ = (n : ℝ) ^ (1 - c) *
            (‖ridgeMEstimator ρ (μ n) q.1 q.2‖ *
              ‖hHat n q - ridgeMEstimator ρ (μ n) q.1 q.2‖) := by
          rw [hn_mul, mul_assoc]
  have hpsi_norm : IsLittleOP P (fun n q ↦ ‖ψ_μ n q - ψ₀ n q‖)
      (fun n ↦ (n : ℝ) ^ ((1 - c) / 2)) :=
    isLittleOP_norm_of_sq_rpow hpsi_sq
  have hsqrt_norm : IsLittleOP P (fun n q ↦ Real.sqrt (n : ℝ) * ‖ψ_μ n q - ψ₀ n q‖)
      (fun n ↦ Real.sqrt (n : ℝ) * (n : ℝ) ^ ((1 - c) / 2)) :=
    isLittleOP_det_mul hpsi_norm
  have hrate_eq : ∀ᶠ n : ℕ in atTop,
      (fun n ↦ Real.sqrt (n : ℝ) * (n : ℝ) ^ ((1 - c) / 2)) n = (n : ℝ) ^ (1 - c / 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
    congr 1
    ring
  have hsqrt_norm' : IsLittleOP P (fun n q ↦ Real.sqrt (n : ℝ) * ‖ψ_μ n q - ψ₀ n q‖)
      (fun n ↦ (n : ℝ) ^ (1 - c / 2)) := by
    rw [isLittleOP_def] at hsqrt_norm ⊢
    intro δ hδ
    refine (hsqrt_norm δ hδ).congr' ?_
    filter_upwards [hrate_eq] with n hne
    rw [hne]
  have hconst_mul := isLittleOP_const_mul (2 * psiSupNorm ρ) hsqrt_norm'
  refine ⟨hpsi_sq, IsLittleOP.of_eventually_ae_le ?_ hconst_mul⟩
  filter_upwards [eventually_ge_atTop 1] with n _
  refine ae_of_all _ fun q ↦ ?_
  have hM_nn : 0 ≤ psiSupNorm ρ := psiSupNorm_nonneg ρ
  have hnorm_le (r : EuclideanSpace ℝ (Fin n)) :
      ‖vecMap (deriv ρ) r‖ ≤ Real.sqrt (n : ℝ) * psiSupNorm ρ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hsum : ∑ i : Fin n, ‖(vecMap (deriv ρ) r) i‖ ^ 2 ≤
        ∑ _ : Fin n, psiSupNorm ρ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [vecMap_apply, Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [hρ.abs_deriv_le (r i), abs_nonneg (deriv ρ (r i))])
        (hρ.abs_deriv_le (r i))
    exact hsum.trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hsum_bd : ‖ψ₀ n q‖ + ‖ψ_μ n q‖ ≤ 2 * (Real.sqrt (n : ℝ) * psiSupNorm ρ) := by
    linarith [hnorm_le (q.2 - q.1.toEuclideanLin (hHat n q)),
      hnorm_le (q.2 - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 q.2))]
  have hdiff_bd : |‖ψ₀ n q‖ ^ 2 - ‖ψ_μ n q‖ ^ 2| ≤
      ‖ψ_μ n q - ψ₀ n q‖ * (‖ψ₀ n q‖ + ‖ψ_μ n q‖) := by
    have hadd_nn : 0 ≤ ‖ψ₀ n q‖ + ‖ψ_μ n q‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [sq_sub_sq, mul_comm, abs_mul, abs_of_nonneg hadd_nn]
    have hrev : |‖ψ₀ n q‖ - ‖ψ_μ n q‖| ≤ ‖ψ_μ n q - ψ₀ n q‖ := by
      rw [norm_sub_rev (ψ_μ n q) (ψ₀ n q)]
      exact abs_norm_sub_norm_le (ψ₀ n q) (ψ_μ n q)
    exact mul_le_mul_of_nonneg_right hrev hadd_nn
  have hbd2 : |‖ψ₀ n q‖ ^ 2 - ‖ψ_μ n q‖ ^ 2| ≤
      2 * psiSupNorm ρ * (Real.sqrt (n : ℝ) * ‖ψ_μ n q - ψ₀ n q‖) := by
    calc |‖ψ₀ n q‖ ^ 2 - ‖ψ_μ n q‖ ^ 2|
        ≤ ‖ψ_μ n q - ψ₀ n q‖ * (‖ψ₀ n q‖ + ‖ψ_μ n q‖) := hdiff_bd
      _ ≤ ‖ψ_μ n q - ψ₀ n q‖ * (2 * (Real.sqrt (n : ℝ) * psiSupNorm ρ)) :=
          mul_le_mul_of_nonneg_left hsum_bd (norm_nonneg _)
      _ = 2 * psiSupNorm ρ * (Real.sqrt (n : ℝ) * ‖ψ_μ n q - ψ₀ n q‖) := by ring
  exact hbd2.trans (le_abs_self _)

/-- **Residual score convergence (`\label{lm:psi_diff}`, CGMT form)**:
`‖ψ_{μ n} - ψ₀‖² = o_P(n^{1 - c})` and `‖ψ₀‖² - ‖ψ_{μ n}‖² = o_P(n^{1 - c/2})`. -/
theorem lm_psi_diff_cgmt
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    (F_tilde F_smooth : Measure ℝ) [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth]
    {c : ℝ} (hc : 0 < c) {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0))
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ᶠ n in atTop, ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)),
      IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q)) :
    let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
    let P := fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (cgmtNoiseMeasure F_tilde F_smooth (σ n) n)
    let ψ_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 q.2))
    let ψ₀ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (hHat n q))
    IsLittleOP P (fun n q ↦ ‖ψ_μ n q - ψ₀ n q‖ ^ 2) (fun n ↦ (n : ℝ) ^ (1 - c)) ∧
      IsLittleOP P (fun n q ↦ ‖ψ₀ n q‖ ^ 2 - ‖ψ_μ n q‖ ^ 2) (fun n ↦ (n : ℝ) ^ (1 - c / 2)) := by
  have hh := lm_h_diff_cgmt hγ0 hγ1 hp hρ F_tilde F_smooth hc hσ hmeas hopt
  exact lm_psi_diff_of_h_diff hρ hopt hh.2.2.1 hh.2.2.2.1

/-- **Residual score convergence (`\label{lm:psi_diff}`, `main.tex:1519-1553`)** under
`AsLoss ρ` and `AsNoise F_eps F F_tilde φ`. -/
theorem lm_psi_diff
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {c : ℝ} (hc : 0 < c)
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ᶠ n in atTop, ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        (iidNoiseMeasure F_eps n)),
      IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q)) :
    let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
    let P := fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (iidNoiseMeasure F_eps n)
    let ψ_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 q.2))
    let ψ₀ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (hHat n q))
    IsLittleOP P (fun n q ↦ ‖ψ_μ n q - ψ₀ n q‖ ^ 2) (fun n ↦ (n : ℝ) ^ (1 - c)) ∧
      IsLittleOP P (fun n q ↦ ‖ψ₀ n q‖ ^ 2 - ‖ψ_μ n q‖ ^ 2) (fun n ↦ (n : ℝ) ^ (1 - c / 2)) := by
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  have hh := lm_h_diff hγ0 hγ1 hp hρ hnoise hc hmeas hopt
  exact lm_psi_diff_of_h_diff hρ hopt hh.2.2.1 hh.2.2.2.1

end EstimatorAndScoreConvergence

/-! ### 2. Lebesgue Absolute Continuity, Matrix Norm, and Measurability Helpers -/

section AbsoluteContinuityAndMatrixHelpers

/-- `stdGaussianMatrix n p` is absolutely continuous with respect to Lebesgue measure on
`Matrix (Fin n) (Fin p) ℝ`. -/
theorem absContinuous_stdGaussianMatrix (n p : ℕ) :
    TauCeti.Probability.stdGaussianMatrix n p ≪
      (volume : Measure (Matrix (Fin n) (Fin p) ℝ)) := by
  rw [TauCeti.Probability.stdGaussianMatrix_def,
    TauCeti.Probability.matrixNormalMeasure_eq_withDensity 0
      Matrix.PosDef.one Matrix.PosDef.one]
  exact withDensity_absolutelyContinuous _ _

/-- Whenever `F_smooth ≪ volume` and `σ ≠ 0`, `cgmtNoiseMeasure F_tilde F_smooth σ n` is
absolutely continuous with respect to Lebesgue measure on `EuclideanSpace ℝ (Fin n)`. -/
theorem absContinuous_cgmtNoiseMeasure (F_tilde F_smooth : Measure ℝ)
    [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth]
    (hF : F_smooth ≪ volume) {σ : ℝ} (hσ : σ ≠ 0) (n : ℕ) :
    cgmtNoiseMeasure F_tilde F_smooth σ n ≪ (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  let ν : Measure ℝ := (F_tilde.prod F_smooth).map (fun q : ℝ × ℝ ↦ q.1 + σ * q.2)
  have hν_ac : ν ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
    dsimp only [ν]
    have hf : Measurable (fun q : ℝ × ℝ ↦ q.1 + σ * q.2) :=
      measurable_fst.add (measurable_const.mul measurable_snd)
    rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
    have hzero (x : ℝ) :
        F_smooth (Prod.mk x ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 + σ * q.2) ⁻¹' s)) = 0 := by
      refine hF ?_
      have heq : Prod.mk x ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 + σ * q.2) ⁻¹' s) =
          (fun y : ℝ ↦ σ * y) ⁻¹' ((fun z : ℝ ↦ x + z) ⁻¹' s) := rfl
      rw [heq, Real.volume_preimage_mul_left hσ, measure_preimage_add, hvol, mul_zero]
    rw [lintegral_congr (fun x ↦ hzero x), lintegral_zero]
  have hpi_ac : (Measure.pi fun _ : Fin n ↦ ν) ≪
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) :=
    Measure.AbsolutelyContinuous.pi fun _ ↦ hν_ac
  rw [← MeasureTheory.volume_pi] at hpi_ac
  have hvol_map : ((volume : Measure (Fin n → ℝ)).map (WithLp.equiv 2 (Fin n → ℝ)).symm) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (PiLp.volume_preserving_toLp (Fin n)).map_eq
  rw [cgmtNoiseMeasure_def, ← hvol_map]
  exact hpi_ac.map (WithLp.measurable_toLp 2 (Fin n → ℝ))

/-- Under `AsNoise F_eps F F_tilde φ`, `iidNoiseMeasure F_eps n` is absolutely continuous with
respect to Lebesgue measure on `EuclideanSpace ℝ (Fin n)`. -/
theorem absContinuous_iidNoiseMeasure {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ}
    (hnoise : AsNoise F_eps F F_tilde φ) (n : ℕ) :
    iidNoiseMeasure F_eps n ≪ (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have : IsProbabilityMeasure F := hnoise.isProbF
  have : IsProbabilityMeasure F_tilde := hnoise.isProbTilde
  rw [hnoise.eq_conv, iidNoiseMeasure_conv_eq_cgmtNoiseMeasure_one]
  refine absContinuous_cgmtNoiseMeasure F_tilde F ?_ one_ne_zero n
  rw [hnoise.eq_logDensity]
  exact logDensityMeasure_absolutelyContinuous φ

/-- Frobenius-norm bound on `‖A.toEuclideanLin x‖`. -/
theorem frobenius_opNorm_le_toEuclideanLin {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    open scoped Matrix.Norms.Frobenius in
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  open scoped Matrix.Norms.Frobenius in
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply]
  simpa [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin k ↦ A i j) (fun j : Fin k ↦ x j)

/-- Operator norm of `Aᵀ.toEuclideanLin.toContinuousLinearMap` equals that of `A`. -/
theorem norm_toEuclideanCLM_transpose {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _

/-- Operator norm of a `[0, 1]` diagonal matrix is at most `1`. -/
theorem norm_diagonal_toEuclideanCLM_le_one {n : ℕ} {d : Fin n → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    Real.norm_eq_abs, sq_abs, mul_pow]
  have hdsq : (d i) ^ 2 ≤ 1 := by nlinarith [hd0 i, hd1 i]
  exact mul_le_of_le_one_left (sq_nonneg _) hdsq

/-- `‖G‖_op²` is integrable under `stdGaussianMatrix n p`. -/
theorem integrable_opNorm_sq_stdGaussianMatrix (n p : ℕ) :
    Integrable (fun G : Matrix (Fin n) (Fin p) ℝ ↦
      ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      (TauCeti.Probability.stdGaussianMatrix n p) := by
  open scoped Matrix.Norms.Frobenius in
  let L : Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun G ↦ G.toEuclideanLin.toContinuousLinearMap
      map_add' := fun G H ↦ by ext x i; simp [Matrix.toLpLin_apply]
      map_smul' := fun r G ↦ by ext x i; simp [Matrix.toLpLin_apply] }
  have hlin : Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦
      G.toEuclideanLin.toContinuousLinearMap) :=
    L.continuous_of_finiteDimensional
  have hcont : Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦
      ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2) := (hlin.norm).pow 2
  have hdom : Integrable (fun G : Matrix (Fin n) (Fin p) ℝ ↦
      ∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2)
      (TauCeti.Probability.stdGaussianMatrix n p) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (memLp_apply_stdGaussianMatrix i j 2).integrable_sq
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hop_frob : ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖G‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (frobenius_opNorm_le_toEuclideanLin G)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hop_frob 2
  have h2 : ‖G‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin p, (G i j) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs, sq_abs]
  exact h1.trans_eq h2

/-- Sum of squared column norms is bounded by `k * ‖M‖_op²`. -/
theorem sum_toEuclideanLin_single_norm_sq {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    ∑ j : Fin k, ‖M.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 ≤
      (k : ℝ) * ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  have hle : ∀ j : Fin k, ‖M.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 ≤
      ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := fun j ↦ by
    have h1 : ‖M.toEuclideanLin.toContinuousLinearMap (EuclideanSpace.single j (1 : ℝ))‖ ≤
        ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
      M.toEuclideanLin.toContinuousLinearMap.le_opNorm _
    have h2 : ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by simp [EuclideanSpace.single]
    have h3 : ‖M.toEuclideanLin (EuclideanSpace.single j 1)‖ ≤
        ‖M.toEuclideanLin.toContinuousLinearMap‖ :=
      h1.trans (mul_le_of_le_one_right (norm_nonneg _) h2)
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  exact (Finset.sum_le_sum fun j _ ↦ hle j).trans_eq (by simp)

/-- Frobenius norm symmetry for sums of squared standard-basis images of `M` and `Mᵀ`. -/
theorem sum_toEuclideanLin_single_norm_sq_transpose {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    ∑ j : Fin k, ‖M.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 =
      ∑ i : Fin m, ‖Mᵀ.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 := by
  have hcoord (r c : ℕ) (A : Matrix (Fin r) (Fin c) ℝ) (j : Fin c) :
      ‖A.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 = ∑ i : Fin r, (A i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toLpLin_apply, Matrix.mulVec_single, Real.norm_eq_abs, sq_abs]
  simp_rw [hcoord, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Matrix multiplication corresponds to composition of `toEuclideanLin`. -/
theorem toEuclideanLin_mul_eq {m k r : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma measurable_matrix_inv_sc {p : ℕ} :
    Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A⁻¹) := by
  have hsmul : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦
      (A.det)⁻¹ • A.adjugate) :=
    (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have heq : (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A⁻¹) =
      fun A ↦ (A.det)⁻¹ • A.adjugate := by
    ext A i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  exact hsmul

/-- Joint Borel measurability of the matrix trace of `smoothedJacobianMatrix` at `(G, ε)`. -/
theorem measurable_smoothedJacobianTrace {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hρ : AsLoss ρ) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      (smoothedJacobianMatrix q.1 (fun i ↦ deriv (deriv ρ)
        (q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i))
        ((n : ℝ) * μ)).trace) := by
  have hcont_h : Continuous (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      ridgeMEstimator ρ μ q.1 q.2) := by
    have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
        ridgeMEstimator ρ μ z.2 z.1) := by
      open scoped Matrix.Norms.Frobenius in
      exact (locallyLipschitz_ridgeMEstimator hn hμ hρ.convex hρ.differentiable hρ.lipschitzOne
        hρ.abs_deriv_le).continuous
    exact hcont0.comp continuous_swap
  have hmeas_r : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      fun i : Fin n ↦ q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hm1 : Measurable
        (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦ q.2 i) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).measurable
    have hm2 : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
        (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i) := by
      have heq : (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
          (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i) =
          fun q ↦ ∑ j : Fin p, q.1 i j * (ridgeMEstimator ρ μ q.1 q.2) j := by
        ext q; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (Matrix.measurable_apply.comp measurable_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hcont_h).measurable
    exact hm1.sub hm2
  have hmeas_d : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      fun i : Fin n ↦ deriv (deriv ρ)
        (q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i)) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_deriv (deriv ρ)).comp ((measurable_pi_apply i).comp hmeas_r)
  have hmeas_D : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      Matrix.diagonal (fun i ↦ deriv (deriv ρ)
        (q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i))) :=
    Matrix.measurable_iff.mpr fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        exact (measurable_pi_apply i).comp hmeas_d
      · simp [Matrix.diagonal_apply_ne _ hij]
  have hmeas_G :
      Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦ q.1) :=
    measurable_fst
  have hmeas_Gt :
      Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦ q.1ᵀ) :=
    continuous_fst.matrix_transpose.measurable
  have hmeas_mul {m k r : ℕ}
      {A : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin k) ℝ}
      {B : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → Matrix (Fin k) (Fin r) ℝ}
      (hA : Measurable A) (hB : Measurable B) : Measurable (fun q ↦ A q * B q) :=
    Matrix.measurable_iff.mpr fun i j ↦ Finset.measurable_sum Finset.univ fun l _ ↦
      ((Matrix.measurable_apply (i := i) (j := l)).comp hA).mul
        ((Matrix.measurable_apply (i := l) (j := j)).comp hB)
  have hmeas_add {m k : ℕ}
      {A B : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin k) ℝ}
      (hA : Measurable A) (hB : Measurable B) : Measurable (fun q ↦ A q + B q) :=
    Matrix.measurable_iff.mpr fun i j ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp hA).add
        ((Matrix.measurable_apply (i := i) (j := j)).comp hB)
  have hmeas_sub {m k : ℕ}
      {A B : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin k) ℝ}
      (hA : Measurable A) (hB : Measurable B) : Measurable (fun q ↦ A q - B q) :=
    Matrix.measurable_iff.mpr fun i j ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp hA).sub
        ((Matrix.measurable_apply (i := i) (j := j)).comp hB)
  have hmeas_M : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      q.1ᵀ * Matrix.diagonal (fun i ↦ deriv (deriv ρ)
        (q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i)) * q.1 +
        ((n : ℝ) * μ) • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
    hmeas_add (hmeas_mul (hmeas_mul hmeas_Gt hmeas_D) hmeas_G) measurable_const
  have hmeas_A : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      smoothedInvHessian q.1 (fun i ↦ deriv (deriv ρ)
        (q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i)) ((n : ℝ) * μ)) :=
    measurable_matrix_inv_sc.comp hmeas_M
  have hmeas_V : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      smoothedJacobianMatrix q.1 (fun i ↦ deriv (deriv ρ)
        (q.2 i - (q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 q.2)) i)) ((n : ℝ) * μ)) :=
    hmeas_sub hmeas_D
      (hmeas_mul (hmeas_mul (hmeas_mul (hmeas_mul hmeas_D hmeas_G) hmeas_A) hmeas_Gt) hmeas_D)
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (Matrix.measurable_apply (i := i) (j := i)).comp hmeas_V

end AbsoluteContinuityAndMatrixHelpers

end Papers.arxiv_2312_13257

end
