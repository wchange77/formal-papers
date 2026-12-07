module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Klooster, Bent Nielsen, "On
   (in)consistency of M-estimators under contamination", arXiv:2502.09145,
   https://arxiv.org/abs/2502.09145. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09145.Assumptions
public import Papers.arxiv_2502_09145.Boundedness

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Inconsistency of Non-Redescending M-Estimators Under Asymmetric Contamination

Asymptotic inconsistency of non-redescending (`ψStar > 0`) location M-estimators under fixed-level
asymmetric contamination (`arXiv:2502.09145`).

## Main declarations

- `Papers.arxiv_2502_09145.IsAssumpNonConsistency.toAssumpBoundedness`: verification that
  `IsAssumpNonConsistency` implies `IsAssumpBoundedness` with `ς = 1` and
  `rhoTilde α = ∫ x, ρ (x / α) ∂gaussianReal 0 1`.
- `Papers.arxiv_2502_09145.tendstoToTopInProb_sup'_gaussianReal`: divergence to `+∞` in
  probability of
  the sample maximum of i.i.d. standard normal good errors over `ζ n`.
- `Papers.arxiv_2502_09145.nonRedescending_mEstimator_inconsistent`: asymptotic separation of all
  sample
  M-estimator minimizers away from the true location `μ₀`.
- `Papers.arxiv_2502_09145.not_tendstoInProb_of_isMinOn_nonRedescending`: corollary showing that
  no
  sequence of sample M-estimator minimizers converges in probability to `μ₀`.

## Source correspondence

- `\label{assumption-non-consistency}` and `\label{theorem-non-consistency}` in Section 3.3 and
  Appendix A of `main.tex` (`arXiv:2502.09145`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09145

/-! ### Private WLLN, tail-integrability, and grid-covering helpers -/

private lemma memLp_sq_gaussianReal :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 1) := by
  have h4 : MemLp (fun x : ℝ ↦ x) 4 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 4 (by simp)
  have hint4 : Integrable (fun x : ℝ ↦ (x ^ 2) ^ 2) (gaussianReal 0 1) := by
    have hnorm := h4.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)
    refine hnorm.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Real.norm_eq_abs, show (x ^ 2) ^ 2 = |x| ^ 4 by rw [← sq_abs x]; ring]
  exact (memLp_two_iff_integrable_sq (continuous_pow 2).aestronglyMeasurable).mpr hint4

private lemma memLp_two_of_linear_growth {g : ℝ → ℝ} (hg_meas : Measurable g)
    {C₁ C₂ : ℝ} (hg_bound : ∀ x : ℝ, |g x| ≤ C₁ + C₂ * |x|) :
    MemLp g 2 (gaussianReal 0 1) := by
  have h1 : MemLp (fun _ : ℝ ↦ C₁) 2 (gaussianReal 0 1) := memLp_const C₁
  have h2 : MemLp (fun x : ℝ ↦ C₂ * |x|) 2 (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 2 (by simp)).norm).const_mul C₂
  refine (h1.add h2).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simpa only [Real.norm_eq_abs, Pi.add_apply] using hg_bound x

private lemma tendstoInProb_avg_iid_gaussianReal {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {lam : ℝ}
    (hζ : IsContaminationIndexSeq ζ lam)
    (hindep : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hLaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) (gaussianReal 0 1) (P n))
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_memLp : MemLp g 2 (gaussianReal 0 1)) :
    TendstoInProb P
      (fun n ω ↦ ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, g (ε n ω i))
      (∫ x, g x ∂gaussianReal 0 1) := by
  set μg : ℝ := ∫ x, g x ∂gaussianReal 0 1
  set v : ℝ := Var[g; gaussianReal 0 1]
  intro η hη
  have hbound : ∀ᶠ n in atTop,
      P n {ω | η ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, g (ε n ω i) - μg|} ≤
        ENNReal.ofReal (v / (((ζ n).card : ℝ) * η ^ 2)) := by
    filter_upwards [hζ.eventually_nonempty] with n hne
    have hcard_pos : (0 : ℝ) < ((ζ n).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    let X : ζ n → Ω n → ℝ := fun i ω ↦ g (ε n ω i.1)
    have hX_memLp : ∀ i : ζ n, MemLp (X i) 2 (P n) := fun i ↦ (hLaw n i).memLp_comp hg_memLp
    have hX_int : ∀ i : ζ n, Integrable (X i) (P n) := fun i ↦ (hX_memLp i).integrable one_le_two
    have hX_mean : ∀ i : ζ n, (P n)[X i] = μg := fun i ↦ by
      simpa only [X, Function.comp_def] using
        (hLaw n i).integral_comp hg_meas.aestronglyMeasurable
    have hX_var : ∀ i : ζ n, Var[X i; P n] = v := fun i ↦ by
      have hmap := variance_map (μ := P n) (X := g) (Y := fun ω ↦ ε n ω i.1)
        ((hLaw n i).map_eq.symm ▸ hg_meas.aemeasurable) (hLaw n i).aemeasurable
      rw [(hLaw n i).map_eq] at hmap
      exact hmap.symm
    have hX_indep : iIndepFun X (P n) := (hindep n).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    let S : Ω n → ℝ := fun ω ↦ ((ζ n).card : ℝ)⁻¹ * ∑ i : ζ n, X i ω
    have hS_eq : S = fun ω ↦ ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, g (ε n ω i) := by
      ext ω
      simp only [S, X]
      congr 1
      exact Finset.sum_coe_sort (ζ n) (fun i ↦ g (ε n ω i))
    have hsum_memLp : MemLp (fun ω ↦ ∑ i : ζ n, X i ω) 2 (P n) :=
      memLp_finsetSum Finset.univ fun i _ ↦ hX_memLp i
    have hS_memLp : MemLp S 2 (P n) := hsum_memLp.const_mul ((ζ n).card : ℝ)⁻¹
    have hS_mean : (P n)[S] = μg := by
      have hsum_int : (P n)[fun ω ↦ ∑ i : ζ n, X i ω] = ∑ i : ζ n, (P n)[X i] :=
        integral_finsetSum Finset.univ fun i _ ↦ hX_int i
      change ∫ ω, ((ζ n).card : ℝ)⁻¹ * ∑ i : ζ n, X i ω ∂(P n) = μg
      rw [integral_const_mul, hsum_int]
      simp only [hX_mean, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ hcard_pos.ne' μg
    have hS_var : Var[S; P n] = v / ((ζ n).card : ℝ) := by
      have hS_fun : S = fun ω ↦ ((ζ n).card : ℝ)⁻¹ * (∑ i : ζ n, X i) ω := by
        ext ω; simp [S]
      rw [hS_fun, variance_const_mul,
        IndepFun.variance_sum (fun i _ ↦ hX_memLp i)
          (fun i _ j _ hij ↦ hX_indep.indepFun hij)]
      simp only [hX_var, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
    have hcheb := meas_ge_le_variance_div_sq hS_memLp hη
    rw [hS_mean, hS_var, div_div, hS_eq] at hcheb
    exact hcheb
  have hlim_real : Tendsto (fun n ↦ v / (((ζ n).card : ℝ) * η ^ 2)) atTop (𝓝 0) := by
    have hdenom : Tendsto (fun n ↦ ((ζ n).card : ℝ) * η ^ 2) atTop atTop :=
      hζ.tendsto_card_real.atTop_mul_const (sq_pos_of_pos hη)
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hdenom).const_mul v
  have hlim_enn : Tendsto (fun n ↦ ENNReal.ofReal (v / (((ζ n).card : ℝ) * η ^ 2)))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim_real
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
    (Eventually.of_forall fun _ ↦ bot_le) hbound

private lemma tendsto_tail_integral_gaussianReal (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    Tendsto (fun m : ℕ ↦
      ∫ x, (if (m : ℝ) < |x| then C₁ + C₂ * |x| else 0) ∂gaussianReal 0 1) atTop (𝓝 0) := by
  have hbound_int : Integrable (fun x : ℝ ↦ C₁ + C₂ * |x|) (gaussianReal 0 1) :=
    (integrable_const C₁).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul C₂)
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable
      (fun x : ℝ ↦ if (m : ℝ) < |x| then C₁ + C₂ * |x| else 0) (gaussianReal 0 1) := fun m ↦
    (Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      (measurable_const.add (measurable_const.mul continuous_abs.measurable))
      measurable_const).aestronglyMeasurable
  have hdom : ∀ m : ℕ, ∀ᵐ x ∂gaussianReal 0 1,
      ‖if (m : ℝ) < |x| then C₁ + C₂ * |x| else 0‖ ≤ C₁ + C₂ * |x| := fun m ↦
    ae_of_all _ fun x ↦ by
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [norm_zero]; positivity
  have hpt : ∀ᵐ x ∂gaussianReal 0 1,
      Tendsto (fun m : ℕ ↦ if (m : ℝ) < |x| then C₁ + C₂ * |x| else 0) atTop (𝓝 0) :=
    ae_of_all _ fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ by
        have hle : |x| ≤ (m : ℝ) := hN.le.trans (Nat.cast_le.mpr hm)
        dsimp only
        rw [ite_eq_right (not_lt.mpr hle)]⟩)
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ C₁ + C₂ * |x|) hmeas hbound_int hdom hpt

private lemma tendsto_finset_sum_ennreal_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ≥0∞}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma rho_div_le_linear_on_ball {ρ : ℝ → ℝ} {xStar ρStar ψStar : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar)
    {α : ℝ} (hα : α ∈ Metric.ball (1 : ℝ) (1 / 2)) (x : ℝ) :
    ρ (x / α) ≤ ρStar + 2 * ψStar * |x| := by
  rw [Metric.mem_ball, Real.dist_eq] at hα
  have hα_lo : (1 / 2 : ℝ) < α := by linarith [(abs_lt.mp hα).1]
  have hα_pos : 0 < α := by linarith
  refine (hρ.le_rhoStar_add_mul_abs (x / α)).trans ?_
  rw [abs_div, abs_of_pos hα_pos]
  have hdiv : |x| / α ≤ 2 * |x| := by
    rw [div_le_iff₀ hα_pos]
    nlinarith [abs_nonneg x]
  linarith [mul_le_mul_of_nonneg_left hdiv hρ.psiStar_nonneg]

private lemma exists_grid_ball_one_half {r : ℝ} (hr : 0 < r) :
    ∃ grid : Finset ℝ,
      (∀ c ∈ grid, c ∈ Metric.ball (1 : ℝ) (1 / 2)) ∧
      ∀ α ∈ Metric.ball (1 : ℝ) (1 / 2), ∃ c ∈ grid, |α - c| < r := by
  obtain ⟨tSet, htSub, htFin, htCov⟩ :=
    (isCompact_Icc (a := (1 / 2 : ℝ)) (b := (3 / 2 : ℝ))).finite_cover_balls (half_pos hr)
  have hstep_pos : 0 < min (r / 4) (1 / 4 : ℝ) := lt_min (by positivity) (by norm_num)
  let adj : ℝ → ℝ := fun c ↦
    if c ≤ 1 / 2 then 1 / 2 + min (r / 4) (1 / 4)
    else if 3 / 2 ≤ c then 3 / 2 - min (r / 4) (1 / 4)
    else c
  have hadj_mem : ∀ c ∈ tSet, adj c ∈ Metric.ball (1 : ℝ) (1 / 2) := fun c hc ↦ by
    have hc_icc := htSub hc
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [adj]
    split_ifs with h1 h2
    · constructor <;> linarith [min_le_right (r / 4) (1 / 4 : ℝ)]
    · constructor <;> linarith [min_le_right (r / 4) (1 / 4 : ℝ)]
    · constructor <;> linarith [not_le.mp h1, not_le.mp h2]
  have hadj_dist : ∀ c ∈ tSet, |adj c - c| ≤ r / 4 := fun c hc ↦ by
    have hc_icc := htSub hc
    dsimp only [adj]
    split_ifs with h1 h2
    · have hceq : c = 1 / 2 := le_antisymm h1 hc_icc.1
      rw [hceq, show 1 / 2 + min (r / 4) (1 / 4) - 1 / 2 = min (r / 4) (1 / 4) by ring,
        abs_of_pos hstep_pos]
      exact min_le_left _ _
    · have hceq : c = 3 / 2 := le_antisymm hc_icc.2 h2
      rw [hceq, show 3 / 2 - min (r / 4) (1 / 4) - 3 / 2 = -min (r / 4) (1 / 4) by ring,
        abs_neg, abs_of_pos hstep_pos]
      exact min_le_left _ _
    · rw [sub_self, abs_zero]; linarith
  refine ⟨htFin.toFinset.image adj, fun c hc ↦ ?_, fun α hα ↦ ?_⟩
  · rcases Finset.mem_image.mp hc with ⟨c₀, hc₀, rfl⟩
    exact hadj_mem c₀ (htFin.mem_toFinset.mp hc₀)
  · have hα_icc : α ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hα
      exact ⟨by linarith, by linarith⟩
    obtain ⟨c₀, hc₀, hαc₀⟩ := Set.mem_iUnion₂.mp (htCov hα_icc)
    rw [Metric.mem_ball, Real.dist_eq] at hαc₀
    refine ⟨adj c₀, Finset.mem_image.mpr ⟨c₀, htFin.mem_toFinset.mpr hc₀, rfl⟩, ?_⟩
    have htri : |α - adj c₀| ≤ |α - c₀| + |adj c₀ - c₀| := by
      simpa only [abs_sub_comm (adj c₀) c₀] using abs_sub_le α c₀ (adj c₀)
    linarith [hadj_dist c₀ hc₀]

private lemma tendsto_unif_rho_div_ball {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar ψStar lam : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar)
    (hζ : IsContaminationIndexSeq ζ lam)
    (hindep : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hLaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) (gaussianReal 0 1) (P n))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n ↦ P n {ω | ∃ α ∈ Metric.ball (1 : ℝ) (1 / 2),
      η ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / α) -
        ∫ x, ρ (x / α) ∂gaussianReal 0 1|}) atTop (𝓝 0) := by
  let B_fn : ℝ → ℝ := fun x ↦ ρStar + (2 * ψStar) * |x|
  have hB_nn : ∀ x : ℝ, 0 ≤ B_fn x := fun x ↦ by
    dsimp only [B_fn]
    linarith [hρ.rhoStar_pos, mul_nonneg hρ.psiStar_nonneg (abs_nonneg x)]
  have htail_lim := tendsto_tail_integral_gaussianReal ρStar (2 * ψStar) hρ.rhoStar_pos.le
    (by linarith [hρ.psiStar_nonneg])
  obtain ⟨M, hM_tail⟩ :=
    (htail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 12))).exists
  let tFn : ℝ → ℝ := fun x ↦ if (M : ℝ) < |x| then B_fn x else 0
  have htFn_meas : Measurable tFn :=
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      (measurable_const.add (measurable_const.mul continuous_abs.measurable)) measurable_const
  have htFn_memLp : MemLp tFn 2 (gaussianReal 0 1) := by
    refine memLp_two_of_linear_growth (C₁ := ρStar) (C₂ := 2 * ψStar) htFn_meas fun x ↦ ?_
    dsimp only [tFn, B_fn]
    split_ifs
    · rw [abs_of_nonneg (hB_nn x)]
    · rw [abs_zero]; exact hB_nn x
  have htFn_mean : ∫ x, tFn x ∂gaussianReal 0 1 < η / 12 := hM_tail
  obtain ⟨δu, hδu, huc⟩ :=
    Metric.uniformContinuous_iff.mp hρ.uniformContinuous (η / 6) (by positivity)
  let r : ℝ := δu / (4 * ((M : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  obtain ⟨grid, hgrid_mem, hgrid_cov⟩ := exists_grid_ball_one_half hr_pos
  have hpt_diff : ∀ α ∈ Metric.ball (1 : ℝ) (1 / 2), ∀ c ∈ Metric.ball (1 : ℝ) (1 / 2),
      |α - c| < r → ∀ x : ℝ, |ρ (x / α) - ρ (x / c)| ≤ η / 6 + 2 * tFn x := by
    intro α hα c hc hαc x
    by_cases hx : |x| ≤ (M : ℝ)
    · have hα_lo : (1 / 2 : ℝ) < α := by
        rw [Metric.mem_ball, Real.dist_eq] at hα; linarith [(abs_lt.mp hα).1]
      have hc_lo : (1 / 2 : ℝ) < c := by
        rw [Metric.mem_ball, Real.dist_eq] at hc; linarith [(abs_lt.mp hc).1]
      have hα_pos : 0 < α := by linarith
      have hc_pos : 0 < c := by linarith
      have hdist : dist (x / α) (x / c) < δu := by
        rw [Real.dist_eq,
          show x / α - x / c = x * (c - α) / (α * c) by field_simp [hα_pos.ne', hc_pos.ne'],
          abs_div, abs_mul, abs_of_pos (mul_pos hα_pos hc_pos), abs_sub_comm]
        have hprod : (1 / 4 : ℝ) < α * c := by nlinarith
        have hnum : |x| * |α - c| < ((M : ℝ) + 1) * r :=
          (mul_le_mul_of_nonneg_left hαc.le (abs_nonneg x)).trans_lt
            (mul_lt_mul_of_pos_right (by linarith) hr_pos)
        have hdiv : |x| * |α - c| / (α * c) < (((M : ℝ) + 1) * r) / (1 / 4) :=
          (div_lt_div_of_pos_right hnum (mul_pos hα_pos hc_pos)).trans_le
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hprod.le)
        have heq : (((M : ℝ) + 1) * r) / (1 / 4) = δu := by
          dsimp only [r]; field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]
        linarith
      have hρ_lt : |ρ (x / α) - ρ (x / c)| < η / 6 := by
        simpa only [Real.dist_eq] using huc hdist
      have htFn_nn : 0 ≤ tFn x := by dsimp only [tFn]; split_ifs <;> [exact hB_nn x; exact le_rfl]
      linarith
    · have htFn_eq : tFn x = B_fn x := ite_eq_left (not_le.mp hx)
      have h1 : ρ (x / α) ≤ B_fn x := rho_div_le_linear_on_ball hρ hα x
      have h2 : ρ (x / c) ≤ B_fn x := rho_div_le_linear_on_ball hρ hc x
      have h3 : |ρ (x / α) - ρ (x / c)| ≤ ρ (x / α) + ρ (x / c) := by
        calc |ρ (x / α) - ρ (x / c)| ≤ |ρ (x / α)| + |ρ (x / c)| := abs_sub _ _
          _ = ρ (x / α) + ρ (x / c) := by
              rw [abs_of_nonneg (hρ.nonneg _), abs_of_nonneg (hρ.nonneg _)]
      rw [htFn_eq]; linarith
  have hint_diff : ∀ α ∈ Metric.ball (1 : ℝ) (1 / 2), ∀ c ∈ Metric.ball (1 : ℝ) (1 / 2),
      |α - c| < r →
      |∫ x, ρ (x / α) ∂gaussianReal 0 1 - ∫ x, ρ (x / c) ∂gaussianReal 0 1| ≤ η / 3 := by
    intro α hα c hc hαc
    have hB_int : Integrable B_fn (gaussianReal 0 1) :=
      (integrable_const ρStar).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (2 * ψStar))
    have hint_of : ∀ β ∈ Metric.ball (1 : ℝ) (1 / 2),
        Integrable (fun x ↦ ρ (x / β)) (gaussianReal 0 1) := fun β hβ ↦
      hB_int.mono' (hρ.continuous.comp (continuous_id.div_const β)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hρ.nonneg _)]
          exact rho_div_le_linear_on_ball hρ hβ x)
    have hint_α := hint_of α hα
    have hint_c := hint_of c hc
    have htFn_int : Integrable tFn (gaussianReal 0 1) := htFn_memLp.integrable one_le_two
    rw [← integral_sub hint_α hint_c]
    calc |∫ x, (ρ (x / α) - ρ (x / c)) ∂gaussianReal 0 1|
        ≤ ∫ x, |ρ (x / α) - ρ (x / c)| ∂gaussianReal 0 1 := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun x ↦ ρ (x / α) - ρ (x / c))
      _ ≤ ∫ x, (η / 6 + 2 * tFn x) ∂gaussianReal 0 1 :=
          integral_mono (hint_α.sub hint_c).abs
            ((integrable_const (η / 6)).add (htFn_int.const_mul 2)) (hpt_diff α hα c hc hαc)
      _ = η / 6 + 2 * ∫ x, tFn x ∂gaussianReal 0 1 := by
          rw [integral_add (integrable_const (η / 6)) (htFn_int.const_mul 2),
            integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
      _ ≤ η / 3 := by linarith
  have htFn_wlln : Tendsto (fun n ↦ P n {ω | η / 12 ≤ |((ζ n).card : ℝ)⁻¹ *
      ∑ i ∈ ζ n, tFn (ε n ω i) - ∫ x, tFn x ∂gaussianReal 0 1|}) atTop (𝓝 0) :=
    tendstoInProb_avg_iid_gaussianReal hζ hindep hLaw htFn_meas htFn_memLp (η / 12) (by positivity)
  have hgrid_wlln : ∀ c ∈ grid, Tendsto (fun n ↦ P n {ω | η / 6 ≤ |((ζ n).card : ℝ)⁻¹ *
      ∑ i ∈ ζ n, ρ (ε n ω i / c) - ∫ x, ρ (x / c) ∂gaussianReal 0 1|}) atTop (𝓝 0) := by
    intro c hc
    have hρc_memLp : MemLp (fun x : ℝ ↦ ρ (x / c)) 2 (gaussianReal 0 1) :=
      memLp_two_of_linear_growth (C₁ := ρStar) (C₂ := 2 * ψStar)
        (hρ.continuous.comp (continuous_id.div_const c)).measurable
        fun x ↦ by
          rw [abs_of_nonneg (hρ.nonneg _)]
          exact rho_div_le_linear_on_ball hρ (hgrid_mem c hc) x
    exact tendstoInProb_avg_iid_gaussianReal hζ hindep hLaw
      (hρ.continuous.comp (continuous_id.div_const c)).measurable hρc_memLp (η / 6) (by positivity)
  have hsum_zero : Tendsto (fun n ↦
      P n {ω | η / 12 ≤ |((ζ n).card : ℝ)⁻¹ *
        ∑ i ∈ ζ n, tFn (ε n ω i) - ∫ x, tFn x ∂gaussianReal 0 1|} +
      ∑ c ∈ grid, P n {ω | η / 6 ≤ |((ζ n).card : ℝ)⁻¹ *
        ∑ i ∈ ζ n, ρ (ε n ω i / c) - ∫ x, ρ (x / c) ∂gaussianReal 0 1|})
      atTop (𝓝 0) := by
    simpa only [add_zero] using htFn_wlln.add (tendsto_finset_sum_ennreal_zero grid hgrid_wlln)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hζ.eventually_nonempty] with n hne
  have hcard_pos : (0 : ℝ) < ((ζ n).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  refine (measure_mono fun ω hω ↦ ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le grid _)))
  obtain ⟨α, hα_ball, hα_ge⟩ := hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hnot
  obtain ⟨c, hc_grid, hαc⟩ := hgrid_cov α hα_ball
  have hc_ball := hgrid_mem c hc_grid
  have ht_lt : ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, tFn (ε n ω i) < η / 6 := by
    linarith [(abs_lt.mp hnot.1).2, htFn_mean]
  have hgrid_lt := hnot.2 c hc_grid
  have havg_diff : |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / α) -
      ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / c)| ≤ η / 6 + 2 * (((ζ n).card : ℝ)⁻¹ *
      ∑ i ∈ ζ n, tFn (ε n ω i)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    have hsum_le : |∑ i ∈ ζ n, (ρ (ε n ω i / α) - ρ (ε n ω i / c))| ≤
        ∑ i ∈ ζ n, (η / 6 + 2 * tFn (ε n ω i)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hpt_diff α hα_ball c hc_ball hαc (ε n ω i))
    refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      mul_add, inv_mul_cancel_left₀ hcard_pos.ne', mul_left_comm]
  have h1 := abs_sub_le (((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / α))
    (((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / c)) (∫ x, ρ (x / α) ∂gaussianReal 0 1)
  have h2 := abs_sub_le (((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / c))
    (∫ x, ρ (x / c) ∂gaussianReal 0 1) (∫ x, ρ (x / α) ∂gaussianReal 0 1)
  rw [abs_sub_comm (∫ x, ρ (x / c) ∂gaussianReal 0 1)] at h2
  have hint_le := hint_diff α hα_ball c hc_ball hαc
  linarith

/-! ### Implication `IsAssumpNonConsistency → IsAssumpBoundedness` -/

/-- Under `IsMEstimatorLoss` and `IsContaminationIndexSeq`, `IsAssumpNonConsistency` implies
`IsAssumpBoundedness` with `ς = 1` and `rhoTilde α = ∫ x, ρ (x / α) ∂gaussianReal 0 1`. -/
theorem IsAssumpNonConsistency.toAssumpBoundedness
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar ψStar σ₀ lam : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar)
    (hζ : IsContaminationIndexSeq ζ lam)
    (hnc : IsAssumpNonConsistency P ε σHat ζ ρ σ₀) :
    IsAssumpBoundedness P ε σHat ζ ρ σ₀ 1 (fun α ↦ ∫ x, ρ (x / α) ∂gaussianReal 0 1) := by
  obtain ⟨hσ_eq, hindep, hLaw, _, _, _⟩ := isAssumpNonConsistency_iff.mp hnc
  rw [isAssumpBoundedness_iff]
  refine ⟨zero_lt_one, ?_, ?_, 1 / 2, by norm_num, ?_, ?_⟩
  · have hconst : TendstoInProb P (fun _ _ ↦ σ₀) (1 * σ₀) := by
      simpa only [one_mul] using tendstoInProb_const P σ₀
    exact hconst.congr' (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ (hσ_eq n ω).symm)
  · exact (tendstoInProb_avg_iid_gaussianReal hζ hindep hLaw (continuous_pow 2).measurable
      memLp_sq_gaussianReal).boundedInProb
  · let bound : ℝ → ℝ := fun x ↦ ρStar + (2 * ψStar) * |x|
    have hbound_int : Integrable bound (gaussianReal 0 1) :=
      (integrable_const ρStar).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (2 * ψStar))
    refine continuousOn_of_dominated (bound := bound)
      (fun α _ ↦ (hρ.continuous.comp (continuous_id.div_const α)).aestronglyMeasurable)
      (fun α hα ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hρ.nonneg _)]
        exact rho_div_le_linear_on_ball hρ hα x)
      hbound_int (ae_of_all _ fun x ↦ hρ.continuous.continuousOn.comp
        (continuousOn_const.div continuousOn_id fun α hα ↦ by
          rw [Metric.mem_ball, Real.dist_eq] at hα; linarith [(abs_lt.mp hα).1])
        (Set.mapsTo_univ _ _))
  · exact fun η hη ↦ tendsto_unif_rho_div_ball hρ hζ hindep hLaw hη

/-! ### Divergence of the standard normal good-sample maximum -/

/-- The sample maximum of i.i.d. standard normal good errors over `ζ n` diverges to `+∞` in
probability: for every threshold `M : ℝ`,
`P n {ω | ∃ hζ : (ζ n).Nonempty, (ζ n).sup' hζ (fun i ↦ ε n ω i) ≤ M} → 0`. -/
theorem tendstoToTopInProb_sup'_gaussianReal
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {lam : ℝ}
    (hζ : IsContaminationIndexSeq ζ lam)
    (hindep : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hLaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) (gaussianReal 0 1) (P n)) (M : ℝ) :
    Tendsto (fun n ↦
      P n {ω | ∃ hne : (ζ n).Nonempty, (ζ n).sup' hne (fun i ↦ ε n ω i) ≤ M})
      atTop (𝓝 0) := by
  let p : ℝ≥0∞ := gaussianReal 0 1 (Set.Iic M)
  have hp_lt_one : p < 1 := by
    have hreal : p.toReal < 1 := by
      have hcdf : cdf (gaussianReal 0 1) M = p.toReal := by
        rw [cdf_eq_real, measureReal_def]
      rw [← hcdf]
      exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero M
    have hp_ne_top : p ≠ ⊤ := measure_ne_top (gaussianReal 0 1) (Set.Iic M)
    rwa [← ENNReal.ofReal_toReal hp_ne_top, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  have heq : ∀ᶠ n in atTop,
      P n {ω | ∃ hne : (ζ n).Nonempty, (ζ n).sup' hne (fun i ↦ ε n ω i) ≤ M} =
        p ^ (ζ n).card := by
    filter_upwards [hζ.eventually_nonempty] with n hne
    have hset : {ω | ∃ h : (ζ n).Nonempty, (ζ n).sup' h (fun i ↦ ε n ω i) ≤ M} =
        ⋂ i ∈ (Finset.univ : Finset (ζ n)), (fun ω ↦ ε n ω i.1) ⁻¹' Set.Iic M := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic,
        Finset.mem_univ, true_implies]
      constructor
      · rintro ⟨h, hle⟩ i
        exact (Finset.sup'_le_iff h _).mp hle i.1 i.2
      · intro hall
        exact ⟨hne, (Finset.sup'_le_iff hne _).mpr fun i hi ↦ hall ⟨i, hi⟩⟩
    rw [hset, (hindep n).measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ measurableSet_Iic)]
    have hterm : ∀ i : ζ n, P n ((fun ω ↦ ε n ω i.1) ⁻¹' Set.Iic M) = p := fun i ↦
      (hLaw n i).measure_eq (p := fun x ↦ x ≤ M) measurableSet_Iic
    simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  exact ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp_lt_one).comp hζ.tendsto_card).congr'
    (heq.mono fun _ h ↦ h.symm)

/-! ### Inconsistency of non-redescending M-estimators -/

private lemma exists_gap_of_hasDerivAt_neg {g : ℝ → ℝ} {d δ₀ : ℝ}
    (hg : HasDerivAt g d 0) (hd : d < 0) (hδ₀ : 0 < δ₀) :
    ∃ μ₁ ∈ Metric.ball (0 : ℝ) δ₀, ∃ δ₁ > 0, δ₁ < δ₀ ∧ ∃ η > 0,
      ∀ μ : ℝ, |μ| ≤ δ₁ → g μ₁ + 2 * η ≤ g μ := by
  have hslope := hg.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (g t - g 0) < d / 2 := by
    have hlt : d < d / 2 := by linarith
    simpa only [zero_add, smul_eq_mul] using hslope.eventually (gt_mem_nhds hlt)
  have hmem : {t : ℝ | t⁻¹ * (g t - g 0) < d / 2} ∩ Metric.ball 0 δ₀ ∈ 𝓝[>] (0 : ℝ) :=
    Filter.inter_mem hev (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ₀))
  obtain ⟨μ₁, ⟨hμ₁_slope, hμ₁_ball⟩, hμ₁_pos⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem hmem self_mem_nhdsWithin)
  have hμ₁_gt : (0 : ℝ) < μ₁ := hμ₁_pos
  have hg_lt : g μ₁ < g 0 := by
    have hmul := mul_lt_mul_of_pos_left hμ₁_slope hμ₁_gt
    rw [mul_inv_cancel_left₀ hμ₁_gt.ne'] at hmul
    have hneg : μ₁ * (d / 2) < 0 := mul_neg_of_pos_of_neg hμ₁_gt (by linarith)
    linarith
  let η : ℝ := (g 0 - g μ₁) / 4
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  obtain ⟨δ₂, hδ₂_pos, hδ₂_ball⟩ := Metric.continuousAt_iff.mp hg.continuousAt η hη_pos
  let δ₁ : ℝ := min (δ₀ / 2) (δ₂ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀) (half_pos hδ₂_pos)
  refine ⟨μ₁, hμ₁_ball, δ₁, hδ₁_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀),
    η, hη_pos, fun μ hμ ↦ ?_⟩
  have hdist : dist μ 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero]
    exact hμ.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂_pos))
  have hg_close : |g μ - g 0| < η := by simpa only [Real.dist_eq] using hδ₂_ball hdist
  have hη_eq : 4 * η = g 0 - g μ₁ := by dsimp only [η]; ring
  linarith [(abs_lt.mp hg_close).1]

private lemma sampleLoss_decomp_right_outliers
    {ρ : ℝ → ℝ} {xStar ρStar ψStar ξ B : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar)
    {n : ℕ} {ζ : Finset (Fin n)} (hne : ζ.Nonempty)
    {e : Fin n → ℝ}
    (hout : ∀ j ∉ ζ, e j = ζ.sup' hne e + ξ)
    (hmax : xStar + B ≤ ζ.sup' hne e + ξ)
    {μ : ℝ} (hμ : |μ| ≤ B) :
    sampleLoss ρ e 1 μ =
      (∑ i ∈ ζ, ρ (e i - μ)) - ((ζᶜ.card : ℝ) * ψStar) * μ +
        ((ζᶜ.card : ℝ) * (ρStar + ψStar * (ζ.sup' hne e + ξ - xStar))) := by
  rw [sampleLoss_apply, ← Finset.sum_add_sum_compl ζ]
  have hgood : ∑ i ∈ ζ, ρ ((e i - μ) / 1) = ∑ i ∈ ζ, ρ (e i - μ) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [div_one]
  have hbad : ∑ j ∈ ζᶜ, ρ ((e j - μ) / 1) =
      (ζᶜ.card : ℝ) * (ρStar + ψStar * (ζ.sup' hne e + ξ - xStar)) -
        ((ζᶜ.card : ℝ) * ψStar) * μ := by
    have hterm : ∀ j ∈ ζᶜ, ρ ((e j - μ) / 1) =
        ρStar + ψStar * (ζ.sup' hne e + ξ - xStar) - ψStar * μ := by
      intro j hj
      rw [div_one, hout j (Finset.mem_compl.mp hj)]
      have hge : xStar ≤ ζ.sup' hne e + ξ - μ := by linarith [(abs_le.mp hμ).2]
      have hpos : 0 ≤ ζ.sup' hne e + ξ - μ := hρ.xStar_pos.le.trans hge
      rw [hρ.tail_eq (by rw [abs_of_nonneg hpos]; exact hge), abs_of_nonneg hpos]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hgood, hbad]
  ring

private lemma measurable_sup'_pi {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {f : Ω → Fin n → ℝ} (hf : Measurable f) (t : Finset (Fin n)) (ht : t.Nonempty) :
    Measurable (fun ω : Ω ↦ t.sup' ht (fun i ↦ f ω i)) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hcomp : (fun ω : Ω ↦ f ω a) = (fun g : Fin n → ℝ ↦ g a) ∘ f := rfl
    simpa only [Finset.sup'_singleton, hcomp] using (measurable_pi_apply a).comp hf
  | cons a s ha hne_s ih =>
    have heq : (fun ω : Ω ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha)
        (fun i ↦ f ω i)) = fun ω ↦ max (f ω a) (s.sup' hne_s (fun i ↦ f ω i)) := by
      ext ω; exact Finset.sup'_cons hne_s _
    rw [heq]
    exact ((measurable_pi_apply a).comp hf).max ih

private lemma exists_measurable_unif_set {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {e : Ω → Fin n → ℝ} (he : Measurable e) (ζ : Finset (Fin n))
    {ρ : ℝ → ℝ} {xStar ρStar ψStar δ₀ r : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar) :
    ∃ S : Set Ω, MeasurableSet S ∧
      Sᶜ ⊆ {ω | ∃ μ ∈ Metric.ball (0 : ℝ) δ₀,
        r ≤ |((ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, ρ (e ω i - μ) -
          ∫ x, ρ (x - μ) ∂gaussianReal 0 1)|} ∧
      ∀ ω ∈ S, ∀ μ ∈ Metric.ball (0 : ℝ) δ₀,
        |((ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, ρ (e ω i - μ) -
          ∫ x, ρ (x - μ) ∂gaussianReal 0 1)| ≤ r := by
  let Q₀ : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∩ Metric.ball (0 : ℝ) δ₀
  have hQ₀_cnt : Q₀.Countable := (Set.countable_range _).mono Set.inter_subset_left
  let S : Set Ω := ⋂ q ∈ Q₀, {ω | |(ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, ρ (e ω i - q) -
    ∫ x, ρ (x - q) ∂gaussianReal 0 1| < r}
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.biInter hQ₀_cnt fun q _ ↦ ?_
    refine measurableSet_lt (continuous_abs.measurable.comp (Measurable.sub_const ?_ _))
      measurable_const
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
    exact hρ.continuous.measurable.comp (((measurable_pi_apply i).comp he).sub_const q)
  have hEρ_cont : ContinuousOn (fun μ : ℝ ↦ ∫ x, ρ (x - μ) ∂gaussianReal 0 1)
      (Metric.ball (0 : ℝ) δ₀) := by
    let bnd : ℝ → ℝ := fun x ↦ ρStar + ψStar * (|x| + δ₀)
    have hbnd_int : Integrable bnd (gaussianReal 0 1) :=
      (integrable_const ρStar).add
        (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).add
          (integrable_const δ₀)).const_mul ψStar)
    refine continuousOn_of_dominated (bound := bnd)
      (fun μ _ ↦ (hρ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (fun μ hμ ↦ ae_of_all _ fun x ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hμ
        rw [Real.norm_eq_abs, abs_of_nonneg (hρ.nonneg _)]
        refine (hρ.le_rhoStar_add_mul_abs (x - μ)).trans ?_
        have htri : |x - μ| ≤ |x| + δ₀ := (abs_sub x μ).trans (by linarith)
        dsimp only [bnd]
        linarith [mul_le_mul_of_nonneg_left htri hρ.psiStar_nonneg])
      hbnd_int
      (ae_of_all _ fun x ↦ (hρ.continuous.comp (continuous_const.sub continuous_id)).continuousOn)
  refine ⟨S, hS_meas, fun ω hω ↦ ?_, fun ω hω μ hμ_ball ↦ ?_⟩
  · simp only [S, Set.mem_compl_iff, Set.mem_iInter, not_forall] at hω
    obtain ⟨q, hq, hge⟩ := hω
    exact ⟨q, hq.2, not_lt.mp hge⟩
  · let F : ℝ → ℝ := fun m ↦ |(ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, ρ (e ω i - m) -
      ∫ x, ρ (x - m) ∂gaussianReal 0 1|
    have hF_cont : ContinuousAt F μ := by
      have h1 : Continuous (fun m : ℝ ↦ (ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, ρ (e ω i - m)) :=
        continuous_const.mul (continuous_finsetSum _ fun i _ ↦
          hρ.continuous.comp (continuous_const.sub continuous_id))
      have h2 := hEρ_cont.continuousAt (Metric.isOpen_ball.mem_nhds hμ_ball)
      exact continuous_abs.continuousAt.comp (h1.continuousAt.sub h2)
    by_contra hgt
    have hnhds : {m : ℝ | r < F m} ∩ Metric.ball (0 : ℝ) δ₀ ∈ 𝓝 μ :=
      Filter.inter_mem (hF_cont.eventually (lt_mem_nhds (not_le.mp hgt)))
        (Metric.isOpen_ball.mem_nhds hμ_ball)
    obtain ⟨q_rat, hq_mem⟩ := Rat.denseRange_cast.exists_mem_open isOpen_interior
      ⟨μ, mem_interior_iff_mem_nhds.mpr hnhds⟩
    have hq_in : (q_rat : ℝ) ∈ {m : ℝ | r < F m} ∩ Metric.ball (0 : ℝ) δ₀ :=
      interior_subset hq_mem
    have hq_lt : F (q_rat : ℝ) < r := (Set.mem_iInter₂.mp hω) (q_rat : ℝ) ⟨⟨q_rat, rfl⟩, hq_in.2⟩
    exact not_lt_of_ge hq_lt.le hq_in.1

private lemma nonRedescending_mEstimator_inconsistent_normalized
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar ψStar lam : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar) (hψ : 0 < ψStar)
    (hζ : IsContaminationIndexSeq ζ lam) (hlam_lt : lam < 1)
    (hε_meas : ∀ n, Measurable (ε n)) (hσ_meas : ∀ n, Measurable (σHat n))
    (hnc : IsAssumpNonConsistency P ε σHat ζ ρ 1) :
    ∃ δ > 0, ∀ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - γ < (P n).real S ∧
      ∀ ω ∈ S, ∀ μ : ℝ, IsMinOn (sampleLoss ρ (ε n ω) (σHat n ω)) Set.univ μ → δ ≤ |μ| := by
  obtain ⟨hσ_eq, hindep, hLaw, ⟨δ₀, hδ₀, hunif⟩, hderiv, ⟨ξ, hξ, hout⟩⟩ :=
    isAssumpNonConsistency_iff.mp hnc
  let cLam : ℝ := (1 / lam - 1) * ψStar
  have hcLam_pos : 0 < cLam := mul_pos (sub_pos.mpr ((one_lt_div hζ.lam_pos).mpr hlam_lt)) hψ
  let g : ℝ → ℝ := fun μ ↦ (∫ x, ρ (x - μ) ∂gaussianReal 0 1) - cLam * μ
  have hg_deriv : HasDerivAt g (-cLam) 0 := by
    have hlin : HasDerivAt (fun μ : ℝ ↦ cLam * μ) cLam 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul cLam
    simpa only [zero_sub] using hderiv.fun_sub hlin
  obtain ⟨μ₁, hμ₁_ball, δ₁, hδ₁_pos, hδ₁_lt, η, hη_pos, hgap⟩ :=
    exists_gap_of_hasDerivAt_neg hg_deriv (neg_lt_zero.mpr hcLam_pos) hδ₀
  have hpart1 := (mEstimator_bounded_normalized hρ hζ hε_meas hσ_meas
    (hnc.toAssumpBoundedness hρ hζ) (Or.inl ⟨hψ, hζ.lam_gt_half⟩)).1
  refine ⟨δ₁, hδ₁_pos, fun γ hγ ↦ ?_⟩
  obtain ⟨B₀, _, n₁, hn₁⟩ := hpart1 (γ / 4) (by positivity)
  let B : ℝ := max B₀ (|μ₁| + 1)
  let M : ℝ := xStar + B - ξ
  have hmax_tend : Tendsto (fun n ↦ (P n).real
      {ω | ∃ hne : (ζ n).Nonempty, (ζ n).sup' hne (fun i ↦ ε n ω i) ≤ M}) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendstoToTopInProb_sup'_gaussianReal hζ hindep hLaw M)
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp
    (hmax_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < γ / 4)))
  have hunif_real : Tendsto (fun n ↦ (P n).real {ω | ∃ μ ∈ Metric.ball (0 : ℝ) δ₀,
      η / 2 ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i - μ) -
        ∫ x, ρ (x - μ) ∂gaussianReal 0 1|}) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hunif (η / 2) (by positivity))
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.mp
    (hunif_real.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < γ / 4)))
  obtain ⟨n₄, hn₄⟩ := eventually_atTop.mp hζ.eventually_nonempty
  have hc_tend : Tendsto (fun n : ℕ ↦
      (((ζ n)ᶜ.card : ℝ) / ((ζ n).card : ℝ)) * ψStar) atTop (𝓝 cLam) := by
    have hcard_eq : ∀ᶠ n in atTop,
        (((ζ n)ᶜ.card : ℝ) / ((ζ n).card : ℝ)) * ψStar =
          ((n : ℝ) / ((ζ n).card : ℝ) - 1) * ψStar := by
      filter_upwards [hζ.eventually_nonempty] with n hne
      have hh_pos : (0 : ℝ) < ((ζ n).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hle : (ζ n).card ≤ n := by simpa using Finset.card_le_univ (ζ n)
      rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle, sub_div, div_self hh_pos.ne']
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((ζ n).card : ℝ) - 1) * ψStar) atTop (𝓝 cLam) := by
      simpa only [cLam, one_div] using
        (hζ.tendsto_inv_ratio.sub tendsto_const_nhds).mul_const ψStar
    exact hlim.congr' (hcard_eq.mono fun _ h ↦ h.symm)
  let r_c : ℝ := η / (2 * δ₀)
  obtain ⟨n₅, hn₅⟩ := eventually_atTop.mp
    (hc_tend.eventually (Metric.ball_mem_nhds cLam (by positivity : 0 < r_c)))
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ n₅))), fun n hn ↦ ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : n₃ ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn4 : n₄ ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn5 : n₅ ≤ n := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hne : (ζ n).Nonempty := hn₄ n hn4
  have hh_pos : (0 : ℝ) < ((ζ n).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  obtain ⟨S₁, hS₁_meas, hS₁_prob, hS₁_bdd⟩ := hn₁ n hn1
  let S₂ : Set (Ω n) := {ω | M < (ζ n).sup' hne (fun i ↦ ε n ω i)}
  have hS₂_meas : MeasurableSet S₂ :=
    measurableSet_lt measurable_const (measurable_sup'_pi (hε_meas n) (ζ n) hne)
  obtain ⟨S₃, hS₃_meas, hS₃_compl_sub, hS₃_unif⟩ :=
    exists_measurable_unif_set (hε_meas n) (ζ n) hρ (δ₀ := δ₀) (r := η / 2)
  let S : Set (Ω n) := S₁ ∩ S₂ ∩ S₃
  have hS_meas : MeasurableSet S := (hS₁_meas.inter hS₂_meas).inter hS₃_meas
  have hS₁_compl : (P n).real S₁ᶜ < γ / 4 := by
    have hadd := measureReal_add_measureReal_compl (μ := P n) hS₁_meas
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hadd
    rw [measureReal_def] at hS₁_prob ⊢; linarith
  have hS₂_compl : (P n).real S₂ᶜ < γ / 4 := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans_lt (hn₂ n hn2)
    simp only [S₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    exact ⟨hne, hω⟩
  have hS₃_compl : (P n).real S₃ᶜ < γ / 4 :=
    (measureReal_mono hS₃_compl_sub).trans_lt (hn₃ n hn3)
  have hS_compl_lt : (P n).real Sᶜ < γ := by
    have hsub : Sᶜ ⊆ S₁ᶜ ∪ S₂ᶜ ∪ S₃ᶜ := fun ω hω ↦ by
      simp only [S, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, not_and] at hω ⊢; tauto
    have h1 := (measureReal_mono hsub).trans (measureReal_union_le (μ := P n) (S₁ᶜ ∪ S₂ᶜ) S₃ᶜ)
    have h2 := add_le_add (measureReal_union_le (μ := P n) S₁ᶜ S₂ᶜ) (le_refl ((P n).real S₃ᶜ))
    linarith
  have hS_prob : 1 - γ < (P n).real S := by
    have hadd := measureReal_add_measureReal_compl (μ := P n) hS_meas
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hadd
    rw [measureReal_def] at hS_compl_lt ⊢; linarith
  refine ⟨S, hS_meas, hS_prob, fun ω ⟨⟨hω₁, hω₂⟩, hω₃⟩ μ hμ_min ↦ ?_⟩
  by_contra hμ_lt
  have hμ_le_δ₁ : |μ| ≤ δ₁ := (not_le.mp hμ_lt).le
  have hμ_ball : μ ∈ Metric.ball (0 : ℝ) δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hμ_le_δ₁.trans_lt hδ₁_lt
  have hμ_le_B : |μ| ≤ B := (hS₁_bdd ω hω₁ μ hμ_min).trans (le_max_left _ _)
  have hμ₁_le_B : |μ₁| ≤ B := le_trans (by linarith) (le_max_right _ _)
  have hmax_ge : xStar + B ≤ (ζ n).sup' hne (fun i ↦ ε n ω i) + ξ := by
    have hgt : M < (ζ n).sup' hne (fun i ↦ ε n ω i) := hω₂
    dsimp only [M] at hgt; linarith
  have hmin_le : sampleLoss ρ (ε n ω) 1 μ ≤ sampleLoss ρ (ε n ω) 1 μ₁ := by
    rw [← hσ_eq n ω]; exact hμ_min (Set.mem_univ μ₁)
  rw [sampleLoss_decomp_right_outliers hρ hne (hout n ω hne) hmax_ge hμ_le_B,
    sampleLoss_decomp_right_outliers hρ hne (hout n ω hne) hmax_ge hμ₁_le_B] at hmin_le
  let c_n : ℝ := (((ζ n)ᶜ.card : ℝ) / ((ζ n).card : ℝ)) * ψStar
  have hc_close : |c_n - cLam| < r_c := by
    simpa only [Metric.mem_ball, Real.dist_eq, c_n] using hn₅ n hn5
  have hRtilde_le : ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i - μ) - c_n * μ ≤
      ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i - μ₁) - c_n * μ₁ := by
    have hsub : (∑ i ∈ ζ n, ρ (ε n ω i - μ)) - (((ζ n)ᶜ.card : ℝ) * ψStar) * μ ≤
        (∑ i ∈ ζ n, ρ (ε n ω i - μ₁)) - (((ζ n)ᶜ.card : ℝ) * ψStar) * μ₁ := by linarith
    refine (Eq.le ?_).trans ((mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hh_pos.le)).trans_eq
      ?_) <;> (dsimp only [c_n]; ring)
  have hlin_of : ∀ m ∈ Metric.ball (0 : ℝ) δ₀, |(c_n - cLam) * m| < η / 2 := fun m hm ↦ by
    rw [abs_mul]
    have hm_lt : |m| < δ₀ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hm
    calc |c_n - cLam| * |m| ≤ |c_n - cLam| * δ₀ :=
          mul_le_mul_of_nonneg_left hm_lt.le (abs_nonneg _)
      _ < r_c * δ₀ := mul_lt_mul_of_pos_right hc_close hδ₀
      _ = η / 2 := by dsimp only [r_c]; field_simp [hδ₀.ne']
  have hunif_μ := hS₃_unif ω hω₃ μ hμ_ball
  have hunif_μ₁ := hS₃_unif ω hω₃ μ₁ hμ₁_ball
  have hlin_μ := hlin_of μ hμ_ball
  have hlin_μ₁ := hlin_of μ₁ hμ₁_ball
  have hgap_μ : g μ₁ + 2 * η ≤ g μ := hgap μ hμ_le_δ₁
  have hdiff_μ : g μ - (((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i - μ) - c_n * μ) < η := by
    dsimp only [g]; linarith [(abs_le.mp hunif_μ).1, (abs_lt.mp hlin_μ).2]
  have hdiff_μ₁ : (((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i - μ₁) - c_n * μ₁) - g μ₁ < η := by
    dsimp only [g]; linarith [(abs_le.mp hunif_μ₁).2, (abs_lt.mp hlin_μ₁).1]
  linarith

/-- Inconsistency of non-redescending M-estimators: under
`IsMEstimatorLoss` with `ψStar > 0`, `IsContaminationIndexSeq` with `1 / 2 < lam < 1`, and
`IsAssumpNonConsistency`, there exists `δ > 0` such that for large `n`, high-probability
measurable sets exist on which every sample M-estimator minimizer satisfies `δ ≤ |μ - μ₀|`. -/
theorem nonRedescending_mEstimator_inconsistent
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar ψStar : ℝ} (μ₀ : ℝ) {σ₀ lam : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar) (hψ : 0 < ψStar) (hσ₀ : 0 < σ₀)
    (hζ : IsContaminationIndexSeq ζ lam) (hlam_lt : lam < 1)
    (hε_meas : ∀ n, Measurable (ε n)) (hσ_meas : ∀ n, Measurable (σHat n))
    (hnc : IsAssumpNonConsistency P ε σHat ζ ρ σ₀) :
    ∃ δ > 0, ∀ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - γ < (P n).real S ∧
      ∀ ω ∈ S, ∀ μ : ℝ,
        IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ μ →
          δ ≤ |μ - μ₀| := by
  let σHat' : (n : ℕ) → Ω n → ℝ := fun n ω ↦ σHat n ω / σ₀
  have hσ'_meas : ∀ n, Measurable (σHat' n) := fun n ↦ (hσ_meas n).div_const σ₀
  have hnc' : IsAssumpNonConsistency P ε σHat' ζ ρ 1 := by
    obtain ⟨hσ_eq, hrest⟩ := isAssumpNonConsistency_iff.mp hnc
    rw [isAssumpNonConsistency_iff]
    exact ⟨fun n ω ↦ by dsimp only [σHat']; rw [hσ_eq n ω, div_self hσ₀.ne'], hrest⟩
  obtain ⟨δ₀, hδ₀_pos, hnorm⟩ := nonRedescending_mEstimator_inconsistent_normalized
    hρ hψ hζ hlam_lt hε_meas hσ'_meas hnc'
  refine ⟨σ₀ * δ₀, mul_pos hσ₀ hδ₀_pos, fun γ hγ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hnorm γ hγ
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨S, hS_meas, hS_prob, hS_sep⟩ := hn₀ n hn
  refine ⟨S, hS_meas, hS_prob, fun ω hω μ hμ_min ↦ ?_⟩
  have hν_min : IsMinOn (sampleLoss ρ (ε n ω) (σHat' n ω)) Set.univ ((μ - μ₀) / σ₀) := by
    intro ν _
    change sampleLoss ρ (ε n ω) (σHat' n ω) ((μ - μ₀) / σ₀) ≤
      sampleLoss ρ (ε n ω) (σHat' n ω) ν
    have h1 : sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω) μ ≤
        sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω) (μ₀ + σ₀ * ν) :=
      hμ_min (Set.mem_univ (μ₀ + σ₀ * ν))
    rw [sampleLoss_location_scale ρ (ε n ω) μ₀ hσ₀.ne' (σHat n ω) μ,
      sampleLoss_location_scale ρ (ε n ω) μ₀ hσ₀.ne' (σHat n ω) (μ₀ + σ₀ * ν),
      add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne'] at h1
    exact h1
  have hge := hS_sep ω hω ((μ - μ₀) / σ₀) hν_min
  rw [abs_div, abs_of_pos hσ₀, le_div_iff₀ hσ₀] at hge
  linarith

/-- No sequence of sample M-estimator minimizers `μHat` can converge in probability to the true
location `μ₀` under `IsMEstimatorLoss` with `ψStar > 0`, `IsContaminationIndexSeq` with
`1 / 2 < lam < 1`, and `IsAssumpNonConsistency`. -/
theorem not_tendstoInProb_of_isMinOn_nonRedescending
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar ψStar : ℝ} (μ₀ : ℝ) {σ₀ lam : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar) (hψ : 0 < ψStar) (hσ₀ : 0 < σ₀)
    (hζ : IsContaminationIndexSeq ζ lam) (hlam_lt : lam < 1)
    (hε_meas : ∀ n, Measurable (ε n)) (hσ_meas : ∀ n, Measurable (σHat n))
    (hnc : IsAssumpNonConsistency P ε σHat ζ ρ σ₀)
    {μHat : (n : ℕ) → Ω n → ℝ}
    (hmin : ∀ᶠ n in atTop, ∀ ω,
      IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ (μHat n ω)) :
    ¬ TendstoInProb P μHat μ₀ := by
  intro htend
  obtain ⟨δ, hδ_pos, hsep⟩ := nonRedescending_mEstimator_inconsistent μ₀ hρ hψ hσ₀ hζ hlam_lt
    hε_meas hσ_meas hnc
  obtain ⟨n₁, hn₁⟩ := hsep (1 / 4) (by norm_num)
  have htend_real : Tendsto (fun n ↦ (P n).real {ω | δ ≤ |μHat n ω - μ₀|}) atTop (𝓝 0) :=
    (tendstoInProb_iff_measureReal.mp htend) δ hδ_pos
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp
    (htend_real.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.mp hmin
  let n : ℕ := max n₁ (max n₂ n₃)
  obtain ⟨S, _, hS_prob, hS_sep⟩ := hn₁ n (le_max_left _ _)
  have hsub : S ⊆ {ω | δ ≤ |μHat n ω - μ₀|} := fun ω hω ↦
    hS_sep ω hω (μHat n ω) (hn₃ n (le_trans (le_max_right _ _) (le_max_right _ _)) ω)
  have hle : (P n).real S ≤ (P n).real {ω | δ ≤ |μHat n ω - μ₀|} := measureReal_mono hsub
  have hlt : (P n).real {ω | δ ≤ |μHat n ω - μ₀|} < 1 / 4 :=
    hn₂ n (le_trans (le_max_left _ _) (le_max_right _ _))
  linarith

end Papers.arxiv_2502_09145
