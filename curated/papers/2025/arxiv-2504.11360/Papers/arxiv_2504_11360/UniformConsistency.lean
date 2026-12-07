module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Bariletto, Bernardo Flores, Stephen
   G. Walker, "Posterior Consistency in Parametric Models via a Tighter Notion of
   Identifiability", arXiv:2504.11360, https://arxiv.org/abs/2504.11360. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11360.SieveConsistency

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Papers.arxiv_2504_11360.SequentialConsistency

/-!
# Polynomial-Tail Posterior Consistency at the Uniform Density (Theorem 5)

This module formalizes Theorem 5 (`thm:our_consistency`, Section 5.3, line 716, and Supplementary
Material, lines 1286–1382) of `arXiv:2504.11360`, proving Bayesian posterior consistency of
`cosineDensity` at the sequentially unidentifiable uniform parameter `θ_⋆ = ⟨0, le_rfl⟩` under any
polynomial prior tail `dens(θ) ≤ C * θ ^ (-(1 + α))` (`α > 0`), together with exponential and
heavier-than-Cauchy Lomax / shifted Pareto prior witnesses (`α ∈ (0, 1)`, Section 6, line 745) and
strict tail separations from Propositions 3 and 4, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11360.ae_eventually_sSup_prod_sqrt_cosineDensity_lt`: restricted sieve
  supremum root-likelihood exponential decay (`eq:sieve_MLE_consistent`).
* `Papers.arxiv_2504_11360.tendsto_sieve_hellingerCompl_cosineDensity_zero`: almost-sure
  vanishing posterior mass on `[0, exp (c * n)] ∩ A_ε^c`.
* `Papers.arxiv_2504_11360.tendsto_posteriorMeasure_polynomial_tail_cosineDensity_zero`:
  almost-sure vanishing posterior mass on `(exp (c * n), ∞)` under polynomial tails.
* `Papers.arxiv_2504_11360.isPosteriorConsistentAt_cosineDensity_zero_of_polynomial_tail`:
  Theorem 5 (`thm:our_consistency`).
* `Papers.arxiv_2504_11360.expPriorDensity`, `Papers.arxiv_2504_11360.paretoPriorDensity`,
  `Papers.arxiv_2504_11360.isPosteriorConsistentAt_cosineDensity_zero_paretoPrior`,
  `Papers.arxiv_2504_11360.not_walker2004_tail_paretoPrior_of_lt_one`,
  `Papers.arxiv_2504_11360.not_superlinear_log_tail_paretoPrior`: concrete non-vacuity and strict
  separation witnesses.

## Source correspondence

* `arxiv.tex`:
  Section 5.3 (Theorem 5, lines 712–722), Section 6 (heavier-than-Cauchy tail discussion, line
  745), and Supplementary Material (proof of Theorem 5, lines 1286–1382).

## Formalization Notes

None.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_11360

/-! ### 1. Theorem 5: Restricted sieve MLE decay and polynomial tail consistency -/

private lemma point_prob_prod_sqrt_add_ge {ε b : ℝ} (hε : 0 < ε) (θ : CosineParam) (n : ℕ)
    (hθ : ε ≤ densityHellingerDist (cosineDensity θ) (cosineDensity ⟨0, le_rfl⟩)) :
    let η₀ := min ε (1 / 2); let δ := η₀ ^ 2 / 4; (iidSampleMeasure cosineDensity ⟨0, le_rfl⟩)
      {ω : ℕ → ℝ | ENNReal.ofReal (Real.exp (-b * (n : ℝ) / 2)) ≤
        ENNReal.ofReal (∏ i ∈ Finset.range n, (√(cosineDensity θ (ω i)) + δ))} ≤
      ENNReal.ofReal (Real.exp (b * (n : ℝ) / 2) * (1 - η₀ ^ 2 / 4) ^ n) := by
  intro η₀ δ; let θ₀ : CosineParam := ⟨0, le_rfl⟩
  have hg₀ := isLebesgueDensity_cosineDensity θ₀; have hθ_dens := isLebesgueDensity_cosineDensity θ
  let G : Measure ℝ := densityMeasure (cosineDensity θ₀)
  let _ : IsProbabilityMeasure G := hg₀.isProbabilityMeasure_densityMeasure
  let _ : IsProbabilityMeasure (iidSampleMeasure cosineDensity θ₀) :=
    hg₀.isProbabilityMeasure_iidSampleMeasure
  have hη₀_pos : 0 < η₀ := lt_min hε (by norm_num); have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let ψ : ℝ → ℝ := fun x ↦ √(cosineDensity θ x) + δ
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦ add_nonneg (Real.sqrt_nonneg _) hδ_pos.le
  have hψ_meas : Measurable ψ := hθ_dens.measurable.sqrt.add measurable_const
  have hψ_int_G : Integrable ψ G := Integrable.of_bound hψ_meas.aestronglyMeasurable (√3 + δ)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hψ_nn x)]
      exact add_le_add (Real.sqrt_le_sqrt (cosineDensity_le_three θ x)) le_rfl)
  have hψ_mean : ∫ x, ψ x ∂G ≤ 1 - η₀ ^ 2 / 4 := by
    have h_sqrt_int : Integrable (fun x ↦ √(cosineDensity θ x)) G := Integrable.of_bound
      hθ_dens.measurable.sqrt.aestronglyMeasurable √3 (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (cosineDensity_le_three θ x))
    have h_eq : ∫ x, √(cosineDensity θ x) ∂G = ∫ x, √(cosineDensity θ x * cosineDensity θ₀ x) := by
      change ∫ x, √(cosineDensity θ x) ∂(densityMeasure (cosineDensity θ₀)) = _
      rw [hg₀.integral_densityMeasure]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [θ₀, hx, cosineDensity_of_notMem_Icc]
    have hsq := pow_le_pow_left₀ hη₀_pos.le ((min_le_left _ _).trans hθ) 2
    rw [sq_densityHellingerDist_eq_two_sub_two_integral_sqrt_mul hθ_dens hg₀] at hsq
    have hδ_eq : δ = η₀ ^ 2 / 4 := rfl
    rw [integral_add h_sqrt_int (integrable_const δ), h_eq, integral_const, probReal_univ,
      smul_eq_mul, one_mul]; linarith
  have h_lint_le := (lintegral_ofReal_prod_range_eq_pow hg₀ n hψ_meas hψ_nn hψ_int_G).trans_le
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (integral_nonneg hψ_nn) hψ_mean n))
  set thr : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-b * (n : ℝ) / 2))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := iidSampleMeasure cosineDensity θ₀)
    (Finset.measurable_prod (Finset.range n) fun i _ ↦
      hψ_meas.comp (measurable_pi_apply i)).ennreal_ofReal.aemeasurable thr
  have h_mul_eq : thr * ENNReal.ofReal (Real.exp (b * (n : ℝ) / 2) * (1 - η₀ ^ 2 / 4) ^ n) =
      ENNReal.ofReal ((1 - η₀ ^ 2 / 4) ^ n) := by
    dsimp [thr]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add,
      show -b * (n : ℝ) / 2 + b * (n : ℝ) / 2 = 0 by ring, Real.exp_zero, one_mul]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top).mp (hmarkov.trans (h_lint_le.trans_eq h_mul_eq.symm))

/-- **Restricted sieve supremum root-likelihood decay (`eq:sieve_MLE_consistent`)**: for every
`ε > 0`, there exist `b > 0` and `C_ε > 0` such that for any `c ∈ (0, C_ε)`, almost surely under
`iidSampleMeasure cosineDensity ⟨0, le_rfl⟩`, eventually for large `n` the supremum of
`∏ i < n, √(cosineDensity θ (ω i))` over `[0, exp (c * n)] ∩ A_ε^c` is strictly less than
`exp (-b * n / 2)`. -/
theorem ae_eventually_sSup_prod_sqrt_cosineDensity_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, ∃ C_ε > 0, ∀ c ∈ Set.Ioo (0 : ℝ) C_ε,
      ∀ᵐ ω ∂(iidSampleMeasure cosineDensity ⟨0, le_rfl⟩), ∀ᶠ n : ℕ in atTop,
        sSup ((fun θ : CosineParam ↦ ∏ i ∈ Finset.range n, √(cosineDensity θ (ω i))) ''
          ({θ : CosineParam | (θ : ℝ) ≤ Real.exp (c * (n : ℝ))} ∩ {θ : CosineParam | ε ≤
              densityHellingerDist (cosineDensity θ) (cosineDensity ⟨0, le_rfl⟩)})) <
          Real.exp (-b * (n : ℝ) / 2) := by
  let θ₀ : CosineParam := ⟨0, le_rfl⟩
  let _ : IsProbabilityMeasure (iidSampleMeasure cosineDensity θ₀) :=
    (isLebesgueDensity_cosineDensity θ₀).isProbabilityMeasure_iidSampleMeasure
  set η₀ : ℝ := min ε (1 / 2); have hη₀_pos : 0 < η₀ := lt_min hε (by norm_num)
  set δ : ℝ := η₀ ^ 2 / 4; have hδ_pos : 0 < δ := by positivity
  set C_ε : ℝ := η₀ ^ 2 / 8; set b : ℝ := η₀ ^ 2 / 8
  refine ⟨b, by positivity, C_ε, by positivity, fun c hc ↦ ?_⟩
  let S_eps : Set CosineParam :=
    {θ : CosineParam | ε ≤ densityHellingerDist (cosineDensity θ) (cosineDensity θ₀)}
  let Bad : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω : ℕ → ℝ | Real.exp (-b * (n : ℝ) / 2) ≤
    sSup ((fun θ : CosineParam ↦ ∏ i ∈ Finset.range n, √(cosineDensity θ (ω i))) ''
      ({θ : CosineParam | (θ : ℝ) ≤ Real.exp (c * (n : ℝ))} ∩ S_eps))}
  let α_gap : ℝ := η₀ ^ 2 / 4 - b / 2 - c
  have hα_pos : 0 < α_gap := by
    have hc_lt : c < η₀ ^ 2 / 8 := hc.2
    have h1 : α_gap = 3 / 16 * η₀ ^ 2 - c := by dsimp [α_gap, b]; ring
    rw [h1]; linarith [sq_pos_of_pos hη₀_pos]
  have hBad_le : ∀ n : ℕ, (iidSampleMeasure cosineDensity θ₀) (Bad n) ≤
      ENNReal.ofReal (δ⁻¹ + 1) * ENNReal.ofReal (Real.exp (-α_gap * (n : ℝ))) := fun n ↦ by
    classical
    set Mn : ℝ := Real.exp (c * (n : ℝ)); set m : ℕ := Nat.floor (Mn / δ) + 1
    let θs : Fin m → CosineParam := fun j ↦
      ⟨((j : ℝ) + 1 / 2) * δ, mul_nonneg (by positivity) hδ_pos.le⟩
    let Sn : Set CosineParam := {θ : CosineParam | (θ : ℝ) ≤ Mn} ∩ S_eps
    let goodCell : Fin m → Prop := fun j ↦ ∃ θ ∈ Sn, |(θ : ℝ) - (θs j : ℝ)| ≤ δ / 2
    let pick : Fin m → CosineParam := fun j ↦ if h : goodCell j then Classical.choose h else θ₀
    let active : Finset (Fin m) := Finset.univ.filter goodCell
    have hpick_mem : ∀ j ∈ active, pick j ∈ S_eps ∧ |(pick j : ℝ) - (θs j : ℝ)| ≤ δ / 2 :=
      fun j hj ↦ by
        have hj' := (Finset.mem_filter.mp hj).2; dsimp only [pick]; rw [dite_eq_left hj']
        exact ⟨(Classical.choose_spec hj').1.2, (Classical.choose_spec hj').2⟩
    have h_cell_of_mem : ∀ {θ : CosineParam}, θ ∈ Sn →
        ∃ j : Fin m, |(θ : ℝ) - (θs j : ℝ)| ≤ δ / 2 := fun {θ} hθ ↦ by
      set k : ℕ := Nat.floor ((θ : ℝ) / δ)
      have h1 := (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg θ.2 hδ_pos.le))
      have h2 := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one ((θ : ℝ) / δ))
      exact ⟨⟨k, Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hθ.1 hδ_pos.le))⟩,
        abs_le.mpr ⟨by dsimp [θs]; linarith, by dsimp [θs]; linarith⟩⟩
    let Ev : Fin m → Set (ℕ → ℝ) := fun j ↦ {ω : ℕ → ℝ | ENNReal.ofReal
      (Real.exp (-b * (n : ℝ) / 2)) ≤ ENNReal.ofReal
        (∏ i ∈ Finset.range n, (√(cosineDensity (pick j) (ω i)) + δ))}
    have hBad_sub : Bad n ⊆ ⋃ j ∈ active, Ev j := by
      intro ω hω; simp only [Bad, Set.mem_ofPred_eq] at hω
      by_cases h_empty : Sn = ∅
      · exfalso
        have h_img : (fun θ : CosineParam ↦ ∏ i ∈ Finset.range n,
            √(cosineDensity θ (ω i))) '' Sn = ∅ := by rw [h_empty, Set.image_empty]
        change Real.exp (-b * (n : ℝ) / 2) ≤ sSup ((fun θ : CosineParam ↦
            ∏ i ∈ Finset.range n, √(cosineDensity θ (ω i))) '' Sn) at hω
        rw [h_img, Real.sSup_empty] at hω; linarith [Real.exp_pos (-b * (n : ℝ) / 2)]
      · have h_set_ne : Sn.Nonempty := Set.nonempty_iff_ne_empty.mpr h_empty
        have h_active_ne : active.Nonempty := by
          obtain ⟨θ, hθ⟩ := h_set_ne; obtain ⟨j, hj⟩ := h_cell_of_mem hθ
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ, hθ, hj⟩⟩
        by_contra hnot; let Msup : ℝ := active.sup' h_active_ne fun j ↦
          ∏ i ∈ Finset.range n, (√(cosineDensity (pick j) (ω i)) + δ)
        have hMsup_lt : Msup < Real.exp (-b * (n : ℝ) / 2) := (Finset.sup'_lt_iff h_active_ne).mpr
          fun j hj ↦ (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp
            (not_le.mp fun hmem ↦ hnot (Set.mem_iUnion₂.mpr ⟨j, hj, hmem⟩))
        have h_sSup_le : sSup ((fun θ : CosineParam ↦ ∏ i ∈ Finset.range n,
            √(cosineDensity θ (ω i))) '' Sn) ≤ Msup := by
          refine csSup_le (h_set_ne.image _) ?_; rintro _ ⟨θ, hθ_Sn, rfl⟩
          obtain ⟨j, hθj⟩ := h_cell_of_mem hθ_Sn
          have hj_act : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ, hθ_Sn, hθj⟩
          have hdist : |(θ : ℝ) - (pick j : ℝ)| ≤ δ := by
            have htri := abs_sub ((θ : ℝ) - (θs j : ℝ)) ((pick j : ℝ) - (θs j : ℝ))
            rw [sub_sub_sub_cancel_right] at htri; linarith [(hpick_mem j hj_act).2]
          exact (Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun i _ ↦ by
            have := (le_abs_self _).trans (abs_sqrt_cosineDensity_sub_le θ (pick j) (ω i))
            linarith).trans (Finset.le_sup' (fun q ↦
              ∏ i ∈ Finset.range n, (√(cosineDensity (pick q) (ω i)) + δ)) hj_act)
        linarith
    have hcard_le : (active.card : ℝ≥0∞) ≤ ENNReal.ofReal (δ⁻¹ + 1) * ENNReal.ofReal Mn := by
      have hm1 : (m : ℝ) ≤ (δ⁻¹ + 1) * Mn := by
        have hm_fl : ((Nat.floor (Mn / δ) : ℕ) : ℝ) ≤ Mn / δ :=
          Nat.floor_le (div_nonneg (Real.exp_nonneg _) hδ_pos.le)
        have hMn_ge1 : (1 : ℝ) ≤ Mn := Real.one_le_exp (mul_nonneg hc.1.le (Nat.cast_nonneg n))
        dsimp only [m]; push_cast; rw [div_eq_mul_inv] at hm_fl ⊢; linarith
      exact (Nat.cast_le.mpr ((Finset.card_le_univ active).trans_eq
        (Fintype.card_fin m))).trans ((ENNReal.ofReal_natCast m).symm.trans_le
          ((ENNReal.ofReal_le_ofReal hm1).trans_eq (ENNReal.ofReal_mul (by positivity))))
    have h_base_nn : 0 ≤ 1 - η₀ ^ 2 / 4 := by have := min_le_right ε (1 / 2); nlinarith [hη₀_pos]
    have hexp_le : 1 - η₀ ^ 2 / 4 ≤ Real.exp (-(η₀ ^ 2 / 4)) := by
      linarith [Real.add_one_le_exp (-(η₀ ^ 2 / 4))]
    have hpow : (1 - η₀ ^ 2 / 4) ^ n ≤ Real.exp (-(η₀ ^ 2 / 4) * (n : ℝ)) :=
      (pow_le_pow_left₀ h_base_nn hexp_le n).trans_eq (by rw [mul_comm _ (n : ℝ), Real.exp_nat_mul])
    calc (iidSampleMeasure cosineDensity θ₀) (Bad n)
        ≤ ∑ j ∈ active, (iidSampleMeasure cosineDensity θ₀) (Ev j) :=
          (measure_mono hBad_sub).trans (measure_biUnion_finset_le active Ev)
      _ ≤ (active.card : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (b * (n : ℝ) / 2) * (1 - η₀ ^ 2 / 4) ^ n) := by
          have hsum := Finset.sum_le_sum (s := active) fun j hj ↦
            point_prob_prod_sqrt_add_ge (b := b) hε (pick j) n (hpick_mem j hj).1
          dsimp only [Ev, θ₀, η₀, δ]; simpa [Finset.sum_const] using hsum
      _ ≤ (ENNReal.ofReal (δ⁻¹ + 1) * ENNReal.ofReal Mn) * ENNReal.ofReal
            (Real.exp (b * (n : ℝ) / 2) * Real.exp (-(η₀ ^ 2 / 4) * (n : ℝ))) :=
          mul_le_mul' hcard_le (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)))
      _ = ENNReal.ofReal (δ⁻¹ + 1) * ENNReal.ofReal (Real.exp (-α_gap * (n : ℝ))) := by
          rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          congr 2; rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [α_gap]; ring
  have hBad_sum : (∑' n : ℕ, (iidSampleMeasure cosineDensity θ₀) (Bad n)) ≠ ⊤ :=
    tsum_ennreal_ne_top_of_eventually_le (fun n ↦ measure_ne_top _ (Bad n))
      (by rw [ENNReal.tsum_mul_left]; exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (tsum_ofReal_exp_neg_lt_top hα_pos).ne)) (Eventually.of_forall hBad_le)
  filter_upwards [ae_eventually_notMem hBad_sum] with ω hω
  filter_upwards [hω] with n hn; simpa only [Bad, Set.mem_ofPred_eq, not_le] using hn

/-- **Sieve-region consistency in the cosine model at `θ_⋆ = 0`**: for small `c > 0`, the
posterior mass of `[0, exp (c * n)] ∩ A_ε^c` converges to `0` almost surely under
`iidSampleMeasure cosineDensity ⟨0, le_rfl⟩`. -/
theorem tendsto_sieve_hellingerCompl_cosineDensity_zero
    {π₀ : Measure CosineParam} [IsProbabilityMeasure π₀]
    (hkls : IsInKLS cosineDensity π₀ ⟨0, le_rfl⟩) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ᵐ ω ∂(iidSampleMeasure cosineDensity ⟨0, le_rfl⟩),
      Tendsto (fun n ↦ (posteriorMeasure cosineDensity π₀ n ω).real
        ({θ : CosineParam | (θ : ℝ) ≤ Real.exp (c * (n : ℝ))} ∩ {θ : CosineParam | ε ≤
            densityHellingerDist (cosineDensity θ) (cosineDensity ⟨0, le_rfl⟩)}))
        atTop (𝓝 0) := by
  let θ₀ : CosineParam := ⟨0, le_rfl⟩
  obtain ⟨b, _, C_ε, hC_ε, hsSup⟩ := ae_eventually_sSup_prod_sqrt_cosineDensity_lt hε
  set c : ℝ := C_ε / 2; have hc_mem : c ∈ Set.Ioo (0 : ℝ) C_ε := ⟨half_pos hC_ε, half_lt_self hC_ε⟩
  refine ⟨c, hc_mem.1, ?_⟩; set S_eps : Set CosineParam :=
    {θ : CosineParam | ε ≤ densityHellingerDist (cosineDensity θ) (cosineDensity θ₀)}
  let Sieve : ℕ → Set CosineParam := fun n ↦
    {θ : CosineParam | (θ : ℝ) ≤ Real.exp (c * (n : ℝ))} ∩ S_eps
  have hSieve_meas : ∀ n, MeasurableSet (Sieve n) := fun n ↦
    (measurableSet_le measurable_subtype_coe measurable_const).inter
      (isDensityModel_cosineDensity.measurableSet_le_densityHellingerDist
        (isLebesgueDensity_cosineDensity θ₀) ε)
  set d : ℝ := min (b / 4) (ε ^ 2 / 8)
  have hd_pos : 0 < d := lt_min (by positivity) (by positivity)
  filter_upwards [ae_forall_pos_true_density isDensityModel_cosineDensity θ₀,
    ae_eventually_posteriorMarginalENNReal_gt_exp_neg isDensityModel_cosineDensity hkls hd_pos,
    ae_eventually_integral_likelihoodRatio_gt_exp_neg isDensityModel_cosineDensity hkls hd_pos,
    hsSup c hc_mem, ae_eventually_integrableOn_and_integral_sqrt_likelihoodRatio_lt (π₀ := π₀)
      isDensityModel_cosineDensity (θ_star := θ₀) hε (B := S_eps) Subset.rfl]
    with ω hω_star ⟨hω_Z, _⟩ hω_den hω_sup hω_sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_exp_neg_nat hd_pos)
  filter_upwards [hω_den, hω_sup, hω_sqrt] with n hn_den hn_sup ⟨hint_sqrt, hlt_sqrt⟩
  have hL_star_eq1 : sampleLikelihood cosineDensity n ω θ₀ = 1 := by
    rw [sampleLikelihood_apply]; refine Finset.prod_eq_one fun i _ ↦ ?_
    have hx_mem : ω i ∈ Set.Icc (0 : ℝ) 1 := by
      by_contra hnot; have := hω_star i
      rw [cosineDensity_of_notMem_Icc hnot] at this; exact lt_irrefl 0 this
    simp [θ₀, cosineDensity_zero_apply, hx_mem]
  have hL_nn : ∀ θ, 0 ≤ sampleLikelihood cosineDensity n ω θ := fun θ ↦ by
    rw [sampleLikelihood_apply]; exact Finset.prod_nonneg fun i _ ↦ cosineDensity_nonneg θ (ω i)
  have hint_L := integrable_sampleLikelihood_of_marginal_lt_top
    isDensityModel_cosineDensity π₀ n ω (hω_Z n).2.lt_top
  have h_bdd_img : BddAbove ((fun θ : CosineParam ↦
      ∏ i ∈ Finset.range n, √(cosineDensity θ (ω i))) '' Sieve n) := ⟨(√3) ^ n, by
    rintro _ ⟨θ, _, rfl⟩; exact (Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _)
      fun i _ ↦ Real.sqrt_le_sqrt (cosineDensity_le_three θ (ω i))).trans_eq (by simp)⟩
  have hnum_le : ∫ θ in Sieve n,
      (sampleLikelihood cosineDensity n ω θ / sampleLikelihood cosineDensity n ω θ₀) ∂π₀ ≤
      Real.exp (-(b / 2 + ε ^ 2 / 4) * (n : ℝ)) := by
    calc ∫ θ in Sieve n,
          (sampleLikelihood cosineDensity n ω θ / sampleLikelihood cosineDensity n ω θ₀) ∂π₀
        ≤ ∫ θ in Sieve n, Real.exp (-b * (n : ℝ) / 2) *
            √(sampleLikelihood cosineDensity n ω θ / sampleLikelihood cosineDensity n ω θ₀) ∂π₀ :=
          setIntegral_mono_on (hint_L.div_const _).integrableOn
            ((hint_sqrt.mono_set Set.inter_subset_right).const_mul _) (hSieve_meas n) fun θ hθ ↦ by
              have hr_nn : 0 ≤ sampleLikelihood cosineDensity n ω θ /
                  sampleLikelihood cosineDensity n ω θ₀ := by
                rw [hL_star_eq1, div_one]; exact hL_nn θ
              have hsqrt_le : √(sampleLikelihood cosineDensity n ω θ /
                  sampleLikelihood cosineDensity n ω θ₀) ≤ Real.exp (-b * (n : ℝ) / 2) := by
                rw [hL_star_eq1, div_one, sampleLikelihood_apply,
                  Real.sqrt_prod _ fun i _ ↦ cosineDensity_nonneg θ (ω i)]
                exact (le_csSup h_bdd_img ⟨θ, hθ, rfl⟩).trans hn_sup.le
              exact (Real.mul_self_sqrt hr_nn).symm.trans_le
                (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _))
      _ ≤ Real.exp (-b * (n : ℝ) / 2) * ∫ θ in S_eps,
            √(sampleLikelihood cosineDensity n ω θ / sampleLikelihood cosineDensity n ω θ₀) ∂π₀ :=
          by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_sqrt
              (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) Set.inter_subset_right.eventuallySubset)
              (Real.exp_nonneg _)
      _ ≤ Real.exp (-b * (n : ℝ) / 2) * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlt_sqrt.le (Real.exp_nonneg _)
      _ = Real.exp (-(b / 2 + ε ^ 2 / 4) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [isDensityModel_cosineDensity.posteriorMeasure_real_apply_eq_likelihoodRatio_div π₀
    (fun i _ ↦ hω_star i) (hω_Z n).1 (hω_Z n).2 (hSieve_meas n)]
  calc (∫ θ in Sieve n,
          (sampleLikelihood cosineDensity n ω θ / sampleLikelihood cosineDensity n ω θ₀) ∂π₀) /
        (∫ θ, (sampleLikelihood cosineDensity n ω θ / sampleLikelihood cosineDensity n ω θ₀) ∂π₀)
      ≤ Real.exp (-(b / 2 + ε ^ 2 / 4) * (n : ℝ)) / Real.exp (-d * (n : ℝ)) :=
        (div_le_div_of_nonneg_right hnum_le (integral_nonneg fun θ ↦ by
          rw [hL_star_eq1, div_one]; exact hL_nn θ)).trans
          (div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hn_den.le)
    _ ≤ Real.exp (-d * (n : ℝ)) := by
        rw [← Real.exp_sub]; apply Real.exp_le_exp.mpr
        have : d ≤ b / 4 := min_le_left _ _; have : d ≤ ε ^ 2 / 8 := min_le_right _ _
        nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Polynomial-tail complement consistency in the cosine model at `θ_⋆ = 0`**: when
`π₀ = cosinePriorWithDensity dens` satisfies `0 ∈ KLS(Π)` and `dens(θ) ≤ C * θ ^ (-(1 + α))`
eventually as `θ → ∞`, for any `c > 0` the posterior mass of `{θ | exp (c * n) < θ}` tends to `0`
almost surely under `iidSampleMeasure cosineDensity ⟨0, le_rfl⟩`. -/
theorem tendsto_posteriorMeasure_polynomial_tail_cosineDensity_zero
    {π₀ : Measure CosineParam} [IsProbabilityMeasure π₀] {dens : ℝ → ℝ}
    (hπ₀ : π₀ = cosinePriorWithDensity dens) (hkls : IsInKLS cosineDensity π₀ ⟨0, le_rfl⟩)
    {α C c : ℝ} (hα : 0 < α) (hC : 0 < C) (hc : 0 < c)
    (htail : ∀ᶠ θ : ℝ in atTop, dens θ ≤ C * θ ^ (-(1 + α))) :
    ∀ᵐ ω ∂(iidSampleMeasure cosineDensity ⟨0, le_rfl⟩),
      Tendsto (fun n ↦ (posteriorMeasure cosineDensity π₀ n ω).real
        {θ : CosineParam | Real.exp (c * (n : ℝ)) < (θ : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀_tail⟩ := eventually_atTop.mp htail
  let Tail : ℕ → Set CosineParam := fun n ↦ {θ : CosineParam | Real.exp (c * (n : ℝ)) < (θ : ℝ)}
  have hprior : ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, (likelihoodRatioSetLIntegral cosineDensity π₀ ⟨0, le_rfl⟩ (Tail n) n ω) ^ (1 : ℝ)
        ∂(iidSampleMeasure cosineDensity ⟨0, le_rfl⟩) ≤
        ENNReal.ofReal ((C / α) * Real.exp (-(α * c) * (n : ℝ))) := by
    filter_upwards [(Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).eventually_ge_atTop M₀] with n hMn
    set Mn : ℝ := Real.exp (c * (n : ℝ)); have hMn_pos : 0 < Mn := Real.exp_pos _
    have hint_tail : IntegrableOn (fun t : ℝ ↦ C * t ^ (-(1 + α))) (Set.Ioi Mn) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hMn_pos).const_mul C
    have h_int_eval : ∫ t in Set.Ioi Mn, C * t ^ (-(1 + α)) =
        (C / α) * Real.exp (-(α * c) * (n : ℝ)) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hMn_pos,
        show -(1 + α) + 1 = -α by ring,
        show C * (-Mn ^ (-α) / -α) = (C / α) * Mn ^ (-α) by field_simp [hα.ne']]
      congr 1; dsimp only [Mn]; rw [← Real.exp_mul]; congr 1; ring
    calc ∫⁻ ω, (likelihoodRatioSetLIntegral cosineDensity π₀ ⟨0, le_rfl⟩ (Tail n) n ω) ^ (1 : ℝ)
          ∂(iidSampleMeasure cosineDensity ⟨0, le_rfl⟩)
        ≤ π₀ (Tail n) := by simpa only [ENNReal.rpow_one] using
          lintegral_likelihoodRatioSetLIntegral_le_prior isDensityModel_cosineDensity π₀ _ _ n
      _ ≤ ∫⁻ t in Set.Ioi Mn, ENNReal.ofReal (C * t ^ (-(1 + α))) ∂volume := by
          rw [hπ₀, cosinePriorWithDensity_Ioi dens hMn_pos.le]
          exact setLIntegral_mono' measurableSet_Ioi fun t ht ↦
            ENNReal.ofReal_le_ofReal (hM₀_tail t (hMn.trans (mem_Ioi.mp ht).le))
      _ = ENNReal.ofReal ((C / α) * Real.exp (-(α * c) * (n : ℝ))) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_tail ((ae_restrict_mem
            measurableSet_Ioi).mono
            fun t ht ↦ mul_nonneg hC.le (Real.rpow_nonneg (hMn_pos.trans ht).le _)), h_int_eval]
  exact ae_eventually_posteriorMeasure_lt_of_setLIntegral_lt isDensityModel_cosineDensity hkls
    (fun _ ↦ measurableSet_lt measurable_const measurable_subtype_coe)
    (by positivity : 0 < (α * c) / 2)
    (ae_eventually_setLIntegral_lt_of_markov isDensityModel_cosineDensity ⟨0, le_rfl⟩ Tail
      (div_nonneg hC.le hα.le) (by positivity : 0 < α * c) (1 : ℝ) (Or.inl rfl) hprior)

/-- **Theorem 5 (`thm:our_consistency`)**: if `π₀ = cosinePriorWithDensity dens` satisfies
`0 ∈ KLS(Π)` and `dens(θ) ≤ C * θ ^ (-(1 + α))` eventually as `θ → ∞` for some `α, C > 0`, then
the posterior is parameter consistent (and hence Hellinger consistent) at `θ_⋆ = 0`. -/
theorem isPosteriorConsistentAt_cosineDensity_zero_of_polynomial_tail
    {π₀ : Measure CosineParam} [IsProbabilityMeasure π₀] {dens : ℝ → ℝ}
    (hπ₀ : π₀ = cosinePriorWithDensity dens) (hkls : IsInKLS cosineDensity π₀ ⟨0, le_rfl⟩)
    {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (htail : ∀ᶠ θ : ℝ in atTop, dens θ ≤ C * θ ^ (-(1 + α))) :
    IsPosteriorConsistentAt cosineDensity π₀ ⟨0, le_rfl⟩ := by
  rw [isDensityModel_cosineDensity.isPosteriorConsistentAt_iff_isHellingerConsistentAt π₀
    isMetricHellingerEquiv_cosineDensity, isHellingerConsistentAt_iff]; intro ε hε
  obtain ⟨c, hc_pos, hae_sieve⟩ := tendsto_sieve_hellingerCompl_cosineDensity_zero hkls hε
  filter_upwards [hae_sieve, tendsto_posteriorMeasure_polynomial_tail_cosineDensity_zero
    hπ₀ hkls hα hC hc_pos htail] with ω hω_sieve hω_tail
  let _ := fun n ↦ isDensityModel_cosineDensity.isProbabilityMeasure_posteriorMeasure π₀ n ω
  exact tendsto_measureReal_of_subset_union (fun n ↦ posteriorMeasure cosineDensity π₀ n ω)
    (fun n θ hθ ↦ by
      by_cases hθn : (θ : ℝ) ≤ Real.exp (c * (n : ℝ))
      exacts [Or.inl ⟨hθn, hθ⟩, Or.inr (lt_of_not_ge hθn)])
    hω_sieve hω_tail

/-! ### 2. Concrete non-vacuity and separation witnesses: exponential and Pareto priors -/

private lemma isProbabilityMeasure_and_isInKLS_of_continuousOn_pos {dens : ℝ → ℝ}
    (hnn : ∀ t ≥ 0, 0 ≤ dens t) (hone : ∫ t in Set.Ici (0 : ℝ), dens t = 1)
    (hcont : ContinuousOn dens (Set.Ici 0)) (hpos : ∀ t ≥ 0, 0 < dens t) :
    IsProbabilityMeasure (cosinePriorWithDensity dens) ∧
    Measure.IsOpenPosMeasure (cosinePriorWithDensity dens) ∧
    IsInKLS cosineDensity (cosinePriorWithDensity dens) ⟨0, le_rfl⟩ := by
  let _ := isProbabilityMeasure_cosinePriorWithDensity hnn hone
  let _ := isOpenPosMeasure_cosinePriorWithDensity hcont hpos
  exact ⟨inferInstance, inferInstance,
    isInKLS_cosineDensity_zero_of_isOpenPosMeasure (cosinePriorWithDensity dens)⟩

/-- Standard exponential prior density `t ↦ exp (-t)` on `[0, ∞)` (and `0` for `t < 0`). -/
noncomputable def expPriorDensity (t : ℝ) : ℝ := if 0 ≤ t then Real.exp (-t) else 0

/-- Definitional formula for `expPriorDensity`. -/
theorem expPriorDensity_def (t : ℝ) :
    expPriorDensity t = if 0 ≤ t then Real.exp (-t) else 0 := by rfl

/-- Evaluation of `expPriorDensity t` for `0 ≤ t`. -/
@[simp, grind =]
theorem expPriorDensity_of_nonneg {t : ℝ} (ht : 0 ≤ t) : expPriorDensity t = Real.exp (-t) :=
  ite_eq_left ht

private lemma expPriorDensity_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ expPriorDensity t := by
  rw [expPriorDensity_of_nonneg ht]; exact (Real.exp_pos _).le

/-- Properness, open positivity, and KL support at `0` for `expPriorDensity`. -/
theorem isProbabilityMeasure_and_isInKLS_expPrior :
    IsProbabilityMeasure (cosinePriorWithDensity expPriorDensity) ∧
    Measure.IsOpenPosMeasure (cosinePriorWithDensity expPriorDensity) ∧
    IsInKLS cosineDensity (cosinePriorWithDensity expPriorDensity) ⟨0, le_rfl⟩ :=
  isProbabilityMeasure_and_isInKLS_of_continuousOn_pos (fun _ ht ↦ expPriorDensity_nonneg ht)
    (by rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ expPriorDensity_of_nonneg ht.le,
      integral_exp_neg_Ioi_zero])
    (continuous_id.neg.rexp.continuousOn.congr fun _ ht ↦ expPriorDensity_of_nonneg ht)
    (fun t ht ↦ by rw [expPriorDensity_of_nonneg ht]; exact Real.exp_pos _)

/-- Posterior consistency at `θ_⋆ = 0` for the exponential prior via Proposition 3 (`φ = exp`). -/
theorem isPosteriorConsistentAt_cosineDensity_zero_expPrior :
    IsPosteriorConsistentAt cosineDensity (cosinePriorWithDensity expPriorDensity)
      ⟨0, le_rfl⟩ := by
  have ⟨_, _, hkls⟩ := isProbabilityMeasure_and_isInKLS_expPrior
  have hint : IntegrableOn expPriorDensity (Set.Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact (integrableOn_exp_neg_Ioi 0).congr_fun
      (fun t ht ↦ (expPriorDensity_of_nonneg (mem_Ioi.mp ht).le).symm) measurableSet_Ioi
  refine isPosteriorConsistentAt_cosineDensity_zero_of_superlinear_log_tail hkls (φ := Real.exp)
    (by simpa using Real.tendsto_exp_div_pow_atTop 1) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
  rw [cosinePriorWithDensity_real_Ioi (fun _ ht ↦ expPriorDensity_nonneg ht) hint hθ.le,
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      expPriorDensity_of_nonneg (hθ.le.trans ht.le), integral_exp_neg_Ioi θ, Real.exp_log hθ]

/-- Exponential-prior consistency derived also via Theorem 5 (polynomial-tail criterion). -/
theorem isPosteriorConsistentAt_cosineDensity_zero_expPrior_of_polynomial_tail :
    IsPosteriorConsistentAt cosineDensity (cosinePriorWithDensity expPriorDensity)
      ⟨0, le_rfl⟩ := by
  have ⟨_, _, hkls⟩ := isProbabilityMeasure_and_isInKLS_expPrior
  refine isPosteriorConsistentAt_cosineDensity_zero_of_polynomial_tail rfl hkls
    (α := 1) (C := 2) zero_lt_one zero_lt_two ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with θ hθ
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ; have hθ2_pos : 0 < θ ^ 2 := sq_pos_of_pos hθ_pos
  have h1 : θ ^ 2 / 2 ≤ Real.exp θ := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp θ hθ_pos.le 2
  rw [expPriorDensity_of_nonneg hθ_pos.le, show -((1 : ℝ) + 1) = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hθ_pos.le, Real.rpow_natCast, Real.exp_neg,
    inv_le_iff_one_le_mul₀ (Real.exp_pos θ)]
  calc (1 : ℝ) = θ ^ 2 / θ ^ 2 := (div_self hθ2_pos.ne').symm
    _ ≤ (2 * Real.exp θ) / θ ^ 2 := div_le_div_of_nonneg_right (by linarith) hθ2_pos.le
    _ = (2 * (θ ^ 2)⁻¹) * Real.exp θ := by ring

/-- Exponential-prior consistency derived also via Proposition 4 (Walker 2004 criterion). -/
theorem isPosteriorConsistentAt_cosineDensity_zero_expPrior_of_walker2004 :
    IsPosteriorConsistentAt cosineDensity (cosinePriorWithDensity expPriorDensity)
      ⟨0, le_rfl⟩ := by
  have ⟨_, _, hkls⟩ := isProbabilityMeasure_and_isInKLS_expPrior
  refine isPosteriorConsistentAt_cosineDensity_zero_of_walker2004 rfl hkls
    (β := 1) (C := 120) (M₀ := 2) zero_lt_one (by norm_num) one_lt_two
    (fun x hx y hy hxy ↦ by
      rw [expPriorDensity_of_nonneg (zero_le_two.trans (mem_Ici.mp hx)),
        expPriorDensity_of_nonneg (zero_le_two.trans (mem_Ici.mp hy))]
      exact Real.exp_le_exp.mpr (neg_le_neg hxy)) (fun θ hθ ↦ ?_)
  have hθ_pos : 0 < θ := zero_lt_two.trans_le hθ
  have hlog_pos := Real.log_pos (by linarith : 1 < θ)
  have hlog_le : Real.log θ ≤ θ := (Real.log_le_sub_one_of_pos hθ_pos).trans (by linarith)
  have h5 : θ ^ 5 / 120 ≤ Real.exp θ := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp θ hθ_pos.le 5
  have hmul : θ ^ 2 * Real.log θ ^ 3 ≤ θ ^ 5 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hlog_pos.le hlog_le 3) (by positivity)).trans_eq (by ring)
  rw [expPriorDensity_of_nonneg hθ_pos.le, Real.exp_neg, le_div_iff₀ (by positivity),
    show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simpa [div_eq_inv_mul] using (div_le_iff₀ (Real.exp_pos θ)).mpr (by linarith)

/-- Heavy-tailed Lomax / shifted Pareto prior density `t ↦ α * (1 + t) ^ (-(1 + α))` on `[0, ∞)`
(and `0` for `t < 0`). -/
noncomputable def paretoPriorDensity (α t : ℝ) : ℝ :=
  if 0 ≤ t then α * (1 + t) ^ (-(1 + α)) else 0

/-- Definitional formula for `paretoPriorDensity`. -/
theorem paretoPriorDensity_def (α t : ℝ) :
    paretoPriorDensity α t = if 0 ≤ t then α * (1 + t) ^ (-(1 + α)) else 0 := by rfl

/-- Evaluation of `paretoPriorDensity α t` for `0 ≤ t`. -/
@[simp, grind =]
theorem paretoPriorDensity_of_nonneg {α t : ℝ} (ht : 0 ≤ t) :
    paretoPriorDensity α t = α * (1 + t) ^ (-(1 + α)) := ite_eq_left ht

private lemma paretoPriorDensity_nonneg {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    0 ≤ paretoPriorDensity α t := by
  rw [paretoPriorDensity_of_nonneg ht]; exact mul_nonneg hα.le (Real.rpow_nonneg (by linarith) _)

private lemma integral_paretoPriorDensity_Ioi {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M) :
    ∫ t in Set.Ioi M, paretoPriorDensity α t = (1 + M) ^ (-α) := by
  have hd : ∀ t ∈ Set.Ici M,
      HasDerivAt (fun u ↦ -((u + 1) ^ (-α))) (α * (t + 1) ^ (-(1 + α))) t := fun t ht ↦ by
    have hdr := ((hasDerivAt_id' t).add_const 1).rpow_const (p := -α)
      (Or.inl (by linarith [mem_Ici.mp ht] : t + 1 ≠ 0))
    convert hdr.neg using 1; rw [show -α - 1 = -(1 + α) by ring]; ring
  calc ∫ t in Set.Ioi M, paretoPriorDensity α t
      = ∫ t in Set.Ioi M, α * (t + 1) ^ (-(1 + α)) := setIntegral_congr_fun measurableSet_Ioi
        fun t ht ↦ by rw [paretoPriorDensity_of_nonneg (hM.trans (mem_Ioi.mp ht).le), add_comm 1 t]
    _ = 0 - -((M + 1) ^ (-α)) := integral_Ioi_of_hasDerivAt_of_tendsto' hd
        ((integrableOn_add_rpow_Ioi_of_lt (a := -(1 + α)) (c := M) (m := 1)
          (by linarith) (by linarith)).const_mul α)
        (by simpa using ((tendsto_rpow_neg_atTop hα).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).neg)
    _ = (1 + M) ^ (-α) := by rw [zero_sub, neg_neg, add_comm M 1]

/-- Properness, open positivity, and KL support at `0` for `paretoPriorDensity α` (`0 < α`). -/
theorem isProbabilityMeasure_and_isInKLS_paretoPrior {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (cosinePriorWithDensity (paretoPriorDensity α)) ∧
    Measure.IsOpenPosMeasure (cosinePriorWithDensity (paretoPriorDensity α)) ∧
    IsInKLS cosineDensity (cosinePriorWithDensity (paretoPriorDensity α)) ⟨0, le_rfl⟩ :=
  isProbabilityMeasure_and_isInKLS_of_continuousOn_pos (fun _ ht ↦ paretoPriorDensity_nonneg hα ht)
    (by rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
      integral_paretoPriorDensity_Ioi hα le_rfl]; simp)
    ((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
      fun _ ht ↦ Or.inl (by dsimp; linarith [mem_Ici.mp ht]))).congr
      fun _ ht ↦ paretoPriorDensity_of_nonneg ht)
    (fun t ht ↦ by
      rw [paretoPriorDensity_of_nonneg ht]; exact mul_pos hα (Real.rpow_pos_of_pos (by linarith) _))

/-- **Heavier-than-Cauchy Pareto posterior consistency (`α > 0`)**: for every `α > 0`, the
posterior under `cosinePriorWithDensity (paretoPriorDensity α)` is parameter-consistent (and hence
Hellinger-consistent) at `θ_⋆ = 0` by Theorem 5. -/
theorem isPosteriorConsistentAt_cosineDensity_zero_paretoPrior {α : ℝ} (hα : 0 < α) :
    IsPosteriorConsistentAt cosineDensity (cosinePriorWithDensity (paretoPriorDensity α))
      ⟨0, le_rfl⟩ := by
  have ⟨_, _, hkls⟩ := isProbabilityMeasure_and_isInKLS_paretoPrior hα
  refine isPosteriorConsistentAt_cosineDensity_zero_of_polynomial_tail rfl hkls hα hα ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with θ hθ
  rw [paretoPriorDensity_of_nonneg (by linarith)]; exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) hα.le

/-- **Strict separation from Proposition 4**: for `α ∈ (0, 1)` (heavier-than-Cauchy tails),
`paretoPriorDensity α` violates the Walker (2004) square-root summability tail bound
`O(1 / (θ^2 * (ln θ)^(2 + β)))` for every `β, C > 0` and `1 < M₀`. -/
theorem not_walker2004_tail_paretoPrior_of_lt_one {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ β C M₀ : ℝ, 0 < β ∧ 0 < C ∧ 1 < M₀ ∧
      ∀ θ ≥ M₀, paretoPriorDensity α θ ≤ C / (θ ^ 2 * Real.log θ ^ (2 + β)) := by
  rintro ⟨β, C, M₀, hβ, hC, hM₀, htail⟩
  have htend : Tendsto (fun θ : ℝ ↦
      paretoPriorDensity α θ / (C / (θ ^ 2 * Real.log θ ^ (2 + β)))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (sub_pos.mpr hα.2)).const_mul_atTop
      (div_pos (mul_pos hα.1 (Real.rpow_pos_of_pos zero_lt_two (-(1 + α)))) hC))
    filter_upwards [eventually_ge_atTop M₀,
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with θ hθ hlog
    have hθ_pos : 0 < θ := zero_lt_one.trans (hM₀.trans_le hθ)
    have h_rpow : θ ^ (-(1 + α)) * θ ^ 2 = θ ^ (1 - α) := by
      rw [← Real.rpow_two θ, ← Real.rpow_add hθ_pos]; congr 1; ring
    have h1 : α * ((2 : ℝ) ^ (-(1 + α)) * θ ^ (-(1 + α))) * θ ^ 2 ≤
        α * (1 + θ) ^ (-(1 + α)) * θ ^ 2 := by
      rw [← Real.mul_rpow (by positivity) hθ_pos.le]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
          (by linarith [hα.1])) hα.1.le) (sq_nonneg θ)
    have h2 : α * (1 + θ) ^ (-(1 + α)) * θ ^ 2 ≤
        α * (1 + θ) ^ (-(1 + α)) * (θ ^ 2 * Real.log θ ^ (2 + β)) := (le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg hα.1.le (Real.rpow_nonneg (by linarith) _)) (sq_nonneg θ))
      (Real.one_le_rpow hlog (by positivity))).trans_eq (mul_assoc _ _ _)
    rw [paretoPriorDensity_of_nonneg (by linarith), div_div_eq_mul_div, mul_assoc]
    calc (α * (2 : ℝ) ^ (-(1 + α)) / C) * θ ^ (1 - α)
        = (α * ((2 : ℝ) ^ (-(1 + α)) * θ ^ (-(1 + α))) * θ ^ 2) / C := by rw [← h_rpow]; ring
      _ ≤ (α * (1 + θ) ^ (-(1 + α)) * (θ ^ 2 * Real.log θ ^ (2 + β))) / C :=
          div_le_div_of_nonneg_right (h1.trans h2) hC.le
      _ = α * ((1 + θ) ^ (-(1 + α)) * (θ ^ 2 * Real.log θ ^ (2 + β))) / C := by ring
  obtain ⟨θ, hθ_ge, hθ_gt⟩ :=
    ((eventually_ge_atTop (max M₀ 2)).and (htend.eventually_gt_atTop 1)).exists
  have hθ_ge2 : 2 ≤ θ := (le_max_right M₀ 2).trans hθ_ge
  have hden_pos : 0 < C / (θ ^ 2 * Real.log θ ^ (2 + β)) := div_pos hC
    (mul_pos (sq_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _))
  linarith [(one_lt_div hden_pos).mp hθ_gt, htail θ ((le_max_left M₀ 2).trans hθ_ge)]

/-- **Strict separation from Proposition 3**: for every `α > 0`, `paretoPriorDensity α` has
exact polynomial tail `1 - Π(θ) = (1 + θ) ^ (-α)`, violating `1 - Π(θ) ≤ exp (-φ (ln θ))` for
every superlinear `φ`. -/
theorem not_superlinear_log_tail_paretoPrior {α : ℝ} (hα : 0 < α) :
    ¬ ∃ φ : ℝ → ℝ, Tendsto (fun t ↦ φ t / t) atTop atTop ∧
      ∀ᶠ θ : ℝ in atTop,
        (cosinePriorWithDensity (paretoPriorDensity α)).real {ϑ : CosineParam | θ < (ϑ : ℝ)} ≤
          Real.exp (-φ (Real.log θ)) := by
  rintro ⟨φ, hφ_super, htail⟩
  have hint : IntegrableOn (paretoPriorDensity α) (Set.Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have h_int : IntegrableOn (fun t : ℝ ↦ α * (t + 1) ^ (-(1 + α))) (Set.Ioi 0) volume :=
      (integrableOn_add_rpow_Ioi_of_lt (a := -(1 + α)) (c := 0) (m := 1)
        (by linarith) (by norm_num)).const_mul α
    exact h_int.congr_fun
      (fun t ht ↦ by rw [paretoPriorDensity_of_nonneg (mem_Ioi.mp ht).le, add_comm 1 t])
      measurableSet_Ioi
  obtain ⟨θ, ⟨hθ1, hθ_tail⟩, ⟨hφ_ge, hlog_gt⟩⟩ := (((eventually_ge_atTop (1 : ℝ)).and htail).and
    ((Real.tendsto_log_atTop.eventually (hφ_super.eventually_ge_atTop (α + 2))).and
      (Real.tendsto_log_atTop.eventually_gt_atTop (α * Real.log 2)))).exists
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ1; have hlog_pos : 0 < Real.log θ :=
    (mul_nonneg hα.le (Real.log_nonneg one_le_two)).trans_lt hlog_gt
  rw [cosinePriorWithDensity_real_Ioi (fun _ ht ↦ paretoPriorDensity_nonneg hα ht) hint hθ_pos.le,
    integral_paretoPriorDensity_Ioi hα hθ_pos.le] at hθ_tail
  have hpow_lb : (2 * θ) ^ (-α) ≤ (1 + θ) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hα.le)
  have h_eq : (2 * θ) ^ (-α) = Real.exp (-(α * Real.log 2 + α * Real.log θ)) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_mul two_ne_zero hθ_pos.ne']; ring_nf
  have hφ_le := neg_le_neg_iff.mp (Real.exp_le_exp.mp ((h_eq ▸ hpow_lb).trans hθ_tail))
  have h1 : (α + 2) * Real.log θ ≤ φ (Real.log θ) := (le_div_iff₀ hlog_pos).mp hφ_ge; linarith

end Papers.arxiv_2504_11360
