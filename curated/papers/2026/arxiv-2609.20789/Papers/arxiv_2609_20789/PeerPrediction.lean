module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zachary Robertson, "Mutual Evaluation and Supervision without Peers", arXiv:2609.20789 (v1),
https://arxiv.org/abs/2609.20789v1. Original paper copyright (c) 2026 Zachary Robertson, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2609_20789.Game

import Mathlib.Probability.ProbabilityMassFunction.Monad
import Papers.arxiv_2609_20789.MutualInfo

/-!
# Total-Variation Boolean Game and Peer-Prediction Timing Comparison

This module formalizes the Section 7.2–7.3 total-variation cross-worker game objective
(`J(c, \rho)` and `T(\rho)`), exact attainment of total-variation distance by binary critics,
weak robustness under worker garblings, equilibrium transfer, and the worked Boolean bit-flip
example comparing committed (CA) and reoptimized (VPP) timing from Zachary Robertson,
*Mutual Evaluation and Supervision without Peers* (`arXiv:2609.20789v1`).

## Main declarations

* `Papers.arxiv_2609_20789.crossOutcomeLaw`, `Papers.arxiv_2609_20789.crossProdOutcomeLaw`:
  cross-worker pair marginal `\mu_\rho = \mathrm{cross}(\rho)` and its independent product
  `\pi_\rho(a, b) = (\mu_\rho)_1(a)(\mu_\rho)_2(b)`.
* `Papers.arxiv_2609_20789.tvDistance`, `Papers.arxiv_2609_20789.tvObjective`: total-variation
  divergence `T(\rho)` and binary critic objective
  `J(c, \rho) = \mathbb{E}_{\mu_\rho}[c] - \mathbb{E}_{\pi_\rho}[c]`.
* `Papers.arxiv_2609_20789.tvObjective_le_tvDistance`,
  `Papers.arxiv_2609_20789.exists_critic_tvObjective_eq_tvDistance`,
  `Papers.arxiv_2609_20789.iSup_tvObjective_eq_tvDistance`: proof that
  `\max_{c : R \times R \to \mathrm{Bool}} J(c, \rho) = T(\rho)`.
* `Papers.arxiv_2609_20789.tvDistance_garbleLawOne_le`,
  `Papers.arxiv_2609_20789.tvDistance_garbleLawTwo_le`: total-variation data processing
  inequalities under worker 1 and worker 2 garblings.
* `Papers.arxiv_2609_20789.tvBooleanGame`,
  `Papers.arxiv_2609_20789.criticEnvelope_tvBooleanGame`,
  `Papers.arxiv_2609_20789.criticRegret_tvBooleanGame`,
  `Papers.arxiv_2609_20789.isWeaklyRobustOne_tvBooleanGame`,
  `Papers.arxiv_2609_20789.isWeaklyRobustTwo_tvBooleanGame`,
  `Papers.arxiv_2609_20789.isWeaklyRobust_tvBooleanGame`,
  `Papers.arxiv_2609_20789.isTruthfulMaximal_tvBooleanGame`,
  `Papers.arxiv_2609_20789.equilibrium_transfer_tvBooleanGame`: instantiation of
  `MutualEvalGame` on `Bool`, weak robustness, truthful maximality, and equilibrium transfer.
* `Papers.arxiv_2609_20789.flipBitKernel`, `Papers.arxiv_2609_20789.tvUniformFlipGame`,
  `Papers.arxiv_2609_20789.tvUniformFlipTruthLaw`,
  `Papers.arxiv_2609_20789.tvUniformFlipDeviateLaw`: worked uniform-bit flip example
  establishing `U_{\mathrm{CA}}(\rho_*) = 5/4`, `U_{\mathrm{CA}}(\nu) = 3/4`,
  `U_{\mathrm{VPP}}(\rho_*) = 5/4`, `U_{\mathrm{VPP}}(\nu) = 5/4`, `r(c_=, \rho_*) = 0`,
  and `r(c_=, \nu) = 1/2`.

## Source correspondence

* Section 7 (`\label{sec:peer-prediction}`, `sections/peer-prediction.tex` lines 53–108):
  `crossOutcomeLaw`, `crossProdOutcomeLaw`, `tvDistance`, `tvObjective`,
  `iSup_tvObjective_eq_tvDistance`, `tvBooleanGame`, `criticEnvelope_tvBooleanGame`,
  `criticRegret_tvBooleanGame`, `isWeaklyRobustOne_tvBooleanGame`,
  `isTruthfulMaximal_tvBooleanGame`, and the uniform-bit flip table.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_20789

open scoped BigOperators ENNReal

private lemma pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext b
  simp only [PMF.map_apply, PMF.pure_apply]
  rw [tsum_eq_single a]
  · simp
  · intro x hx
    simp [hx]

section CrossTotalVariation

variable {R : Type*}

/-- Cross-worker pair distribution `\mu_\rho := \mathrm{cross}(\rho)` sampling
`((r₁¹, r₁²), (r₂¹, r₂²)) ~ \rho` and returning `(r₁¹, r₂²)`. -/
noncomputable def crossOutcomeLaw (ρ : PMF ((R × R) × (R × R))) : PMF (R × R) :=
  ρ.map fun q ↦ (q.1.1, q.2.2)

/-- Definitional unfolding of `crossOutcomeLaw`. -/
theorem crossOutcomeLaw_def (ρ : PMF ((R × R) × (R × R))) :
    crossOutcomeLaw ρ = ρ.map fun q ↦ (q.1.1, q.2.2) :=
  rfl

/-- Independent product of the marginals of `crossOutcomeLaw ρ`:
`\pi_\rho(a, b) := (\mu_\rho)_1(a) (\mu_\rho)_2(b)`. -/
noncomputable def crossProdOutcomeLaw (ρ : PMF ((R × R) × (R × R))) : PMF (R × R) :=
  PMF.bind ((crossOutcomeLaw ρ).map Prod.fst) fun a ↦
    ((crossOutcomeLaw ρ).map Prod.snd).map fun b ↦ (a, b)

/-- Definitional unfolding of `crossProdOutcomeLaw`. -/
theorem crossProdOutcomeLaw_def (ρ : PMF ((R × R) × (R × R))) :
    crossProdOutcomeLaw ρ =
      PMF.bind ((crossOutcomeLaw ρ).map Prod.fst) fun a ↦
        ((crossOutcomeLaw ρ).map Prod.snd).map fun b ↦ (a, b) :=
  rfl

/-- Pointwise evaluation of `crossProdOutcomeLaw`. -/
@[simp, grind =]
theorem crossProdOutcomeLaw_apply (ρ : PMF ((R × R) × (R × R))) (a b : R) :
    crossProdOutcomeLaw ρ (a, b) =
      (crossOutcomeLaw ρ).map Prod.fst a * (crossOutcomeLaw ρ).map Prod.snd b := by
  classical
  rw [crossProdOutcomeLaw_def, PMF.bind_apply, tsum_eq_single a]
  · simp only [PMF.map_apply, Prod.mk.injEq, true_and]
    congr 1
    rw [tsum_eq_single b]
    · simp
    · intro y hy
      split_ifs with h
      · exact absurd h.symm hy
      · rfl
  · intro x hx
    simp only [PMF.map_apply, Prod.mk.injEq, hx.symm, false_and, ite_false, tsum_zero, mul_zero]

/-- Total-variation divergence between `\mu_\rho` and `\pi_\rho`:
`T(\rho) := \frac{1}{2} \sum_{a, b} |\mu_\rho(a, b) - \pi_\rho(a, b)|`. -/
noncomputable def tvDistance [Fintype R] (ρ : PMF ((R × R) × (R × R))) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : R, ∑ b : R,
    |(crossOutcomeLaw ρ (a, b)).toReal - (crossProdOutcomeLaw ρ (a, b)).toReal|

/-- Definitional unfolding of `tvDistance`. -/
theorem tvDistance_def [Fintype R] (ρ : PMF ((R × R) × (R × R))) :
    tvDistance ρ =
      (1 / 2 : ℝ) * ∑ a : R, ∑ b : R,
        |(crossOutcomeLaw ρ (a, b)).toReal - (crossProdOutcomeLaw ρ (a, b)).toReal| :=
  rfl

/-- Binary critic total-variation objective:
`J(c, \rho) := \mathbb{E}_{\mu_\rho}[c] - \mathbb{E}_{\pi_\rho}[c]`. -/
noncomputable def tvObjective [Fintype R] (c : R × R → Bool)
    (ρ : PMF ((R × R) × (R × R))) : ℝ :=
  (∑ a : R, ∑ b : R, if c (a, b) then (crossOutcomeLaw ρ (a, b)).toReal else 0) -
    (∑ a : R, ∑ b : R, if c (a, b) then (crossProdOutcomeLaw ρ (a, b)).toReal else 0)

/-- Definitional unfolding of `tvObjective`. -/
theorem tvObjective_def [Fintype R] (c : R × R → Bool) (ρ : PMF ((R × R) × (R × R))) :
    tvObjective c ρ =
      (∑ a : R, ∑ b : R, if c (a, b) then (crossOutcomeLaw ρ (a, b)).toReal else 0) -
        (∑ a : R, ∑ b : R, if c (a, b) then (crossProdOutcomeLaw ρ (a, b)).toReal else 0) :=
  rfl

/-- Single-sum signed-difference representation of `tvObjective`. -/
theorem tvObjective_eq_sum_sub [Fintype R] (c : R × R → Bool)
    (ρ : PMF ((R × R) × (R × R))) :
    tvObjective c ρ =
      ∑ a : R, ∑ b : R,
        if c (a, b) then
          (crossOutcomeLaw ρ (a, b)).toReal - (crossProdOutcomeLaw ρ (a, b)).toReal
        else 0 := by
  rw [tvObjective_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> ring

private lemma sum_diff_cross_eq_zero [Fintype R] (ρ : PMF ((R × R) × (R × R))) :
    (∑ a : R, ∑ b : R,
      ((crossOutcomeLaw ρ (a, b)).toReal - (crossProdOutcomeLaw ρ (a, b)).toReal)) = 0 := by
  simp only [Finset.sum_sub_distrib]
  have h1 : (∑ a : R, ∑ b : R, (crossOutcomeLaw ρ (a, b)).toReal) = 1 := by
    rw [← Fintype.sum_prod_type' (fun a b ↦ (crossOutcomeLaw ρ (a, b)).toReal),
      ← ENNReal.toReal_sum (fun q _ ↦ (crossOutcomeLaw ρ).apply_ne_top q),
      ← tsum_fintype (L := SummationFilter.unconditional _),
      (crossOutcomeLaw ρ).tsum_coe, ENNReal.toReal_one]
  have h2 : (∑ a : R, ∑ b : R, (crossProdOutcomeLaw ρ (a, b)).toReal) = 1 := by
    rw [← Fintype.sum_prod_type' (fun a b ↦ (crossProdOutcomeLaw ρ (a, b)).toReal),
      ← ENNReal.toReal_sum (fun q _ ↦ (crossProdOutcomeLaw ρ).apply_ne_top q),
      ← tsum_fintype (L := SummationFilter.unconditional _),
      (crossProdOutcomeLaw ρ).tsum_coe, ENNReal.toReal_one]
  rw [h1, h2, sub_self]

/-- For every binary critic `c`, `J(c, \rho) \le T(\rho)`. -/
theorem tvObjective_le_tvDistance [Fintype R] (c : R × R → Bool)
    (ρ : PMF ((R × R) × (R × R))) :
    tvObjective c ρ ≤ tvDistance ρ := by
  rw [tvObjective_eq_sum_sub, tvDistance_def]
  have hzero := sum_diff_cross_eq_zero ρ
  have hhalf : (1 / 2 : ℝ) * ∑ a : R, ∑ b : R,
      |(crossOutcomeLaw ρ (a, b)).toReal - (crossProdOutcomeLaw ρ (a, b)).toReal| =
      ∑ a : R, ∑ b : R,
        max ((crossOutcomeLaw ρ (a, b)).toReal - (crossProdOutcomeLaw ρ (a, b)).toReal) 0 := by
    have hmax : ∀ t : ℝ, max t 0 = (1 / 2 : ℝ) * (t + |t|) := fun t ↦ by
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht, abs_of_nonpos ht]; ring
      · rw [max_eq_left ht, abs_of_nonneg ht]; ring
    simp_rw [hmax, ← Finset.mul_sum, Finset.sum_add_distrib, hzero, zero_add]
  rw [hhalf]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The likelihood-comparison critic `c(a, b) = 1{\pi_\rho(a, b) \le \mu_\rho(a, b)}` attains
`J(c, \rho) = T(\rho)`. -/
theorem exists_critic_tvObjective_eq_tvDistance [Fintype R]
    (ρ : PMF ((R × R) × (R × R))) :
    ∃ c : R × R → Bool, tvObjective c ρ = tvDistance ρ := by
  classical
  let c : R × R → Bool := fun p ↦
    decide ((crossProdOutcomeLaw ρ p).toReal ≤ (crossOutcomeLaw ρ p).toReal)
  refine ⟨c, ?_⟩
  rw [tvObjective_eq_sum_sub, tvDistance_def]
  have hzero := sum_diff_cross_eq_zero ρ
  have hhalf : (1 / 2 : ℝ) * ∑ a : R, ∑ b : R,
      |(crossOutcomeLaw ρ (a, b)).toReal - (crossProdOutcomeLaw ρ (a, b)).toReal| =
      ∑ a : R, ∑ b : R,
        max ((crossOutcomeLaw ρ (a, b)).toReal - (crossProdOutcomeLaw ρ (a, b)).toReal) 0 := by
    have hmax : ∀ t : ℝ, max t 0 = (1 / 2 : ℝ) * (t + |t|) := fun t ↦ by
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht, abs_of_nonpos ht]; ring
      · rw [max_eq_left ht, abs_of_nonneg ht]; ring
    simp_rw [hmax, ← Finset.mul_sum, Finset.sum_add_distrib, hzero, zero_add]
  rw [hhalf]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only [c]
  split_ifs with h
  · rw [decide_eq_true_iff] at h
    exact (max_eq_left (sub_nonneg.mpr h)).symm
  · have hle : (crossOutcomeLaw ρ (a, b)).toReal ≤ (crossProdOutcomeLaw ρ (a, b)).toReal := by
      by_contra hlt
      exact h (decide_eq_true (not_le.mp hlt).le)
    exact (max_eq_right (sub_nonpos.mpr hle)).symm

/-- Supremal binary critic objective identity (`Section 7.2`):
`\sup_{c : R \times R \to \mathrm{Bool}} J(c, \rho) = T(\rho)`. -/
theorem iSup_tvObjective_eq_tvDistance [Fintype R] (ρ : PMF ((R × R) × (R × R))) :
    (⨆ c : R × R → Bool, tvObjective c ρ) = tvDistance ρ := by
  obtain ⟨cStar, hcStar⟩ := exists_critic_tvObjective_eq_tvDistance ρ
  exact le_antisymm (ciSup_le fun c ↦ tvObjective_le_tvDistance c ρ)
    (hcStar ▸ le_ciSup (f := fun c ↦ tvObjective c ρ)
      (Set.Finite.bddAbove (Set.finite_range _)) cStar)

private noncomputable def tvIndependence {A B : Type*} [Fintype A] [Fintype B]
    (μ : PMF (A × B)) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : A, ∑ b : B,
    |(μ (a, b)).toReal - (μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal|

private lemma tvDistance_eq_tvIndependence [Fintype R] (ρ : PMF ((R × R) × (R × R))) :
    tvDistance ρ = tvIndependence (crossOutcomeLaw ρ) := by
  rw [tvDistance_def, tvIndependence]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [crossProdOutcomeLaw_apply, ENNReal.toReal_mul]

private lemma tvIndependence_swap {A B : Type*} [Fintype A] [Fintype B] (μ : PMF (A × B)) :
    tvIndependence (μ.map Prod.swap) = tvIndependence μ := by
  classical
  rw [tvIndependence, tvIndependence]
  congr 1
  rw [Finset.sum_comm]
  have hfst : (μ.map Prod.swap).map Prod.fst = μ.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hsnd : (μ.map Prod.swap).map Prod.snd = μ.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [hfst, hsnd]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hswap : μ.map Prod.swap (b, a) = μ (a, b) := by
    rw [PMF.map_apply, tsum_eq_single (a, b)]
    · simp
    · rintro ⟨x, y⟩ hxy
      split_ifs with h
      · exact absurd (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm) hxy
      · rfl
  rw [hswap, mul_comm ((μ.map Prod.snd b).toReal)]

private lemma tvIndependence_postProcessSnd_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ : PMF (A × B)) (κ : B → PMF C) :
    tvIndependence (postProcessSnd μ κ) ≤ tvIndependence μ := by
  have hfst : ∀ a : A,
      ((postProcessSnd μ κ).map Prod.fst a).toReal = (μ.map Prod.fst a).toReal := by
    intro a
    rw [postProcessSnd_def, PMF.map_bind]
    congr 2
    ext x
    simp only [PMF.map_comp, Function.comp_def, PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun q ↦ ?_
    by_cases hxq : x = q.1
    · subst hxq
      simp only [ite_true, (κ q.2).tsum_coe, mul_one]
    · simp [hxq]
  have happly : ∀ (a : A) (c : C),
      (postProcessSnd μ κ (a, c)).toReal = ∑ b : B, (μ (a, b)).toReal * (κ b c).toReal := by
    classical
    intro a c
    rw [postProcessSnd_def, PMF.bind_apply, tsum_fintype (L := SummationFilter.unconditional _),
      ENNReal.toReal_sum, Fintype.sum_prod_type]
    · have hrow : ∀ x : A,
          (∑ b : B, (μ (x, b) * PMF.map (fun w ↦ (x, w)) (κ b) (a, c)).toReal) =
            if x = a then ∑ b : B, (μ (a, b)).toReal * (κ b c).toReal else 0 := by
        intro x
        split_ifs with hxa
        · subst hxa
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [ENNReal.toReal_mul, PMF.map_apply, tsum_eq_single c]
          · simp
          · intro w hw
            split_ifs with h
            · exact absurd (Prod.mk.inj h).2.symm hw
            · rfl
        · refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hne : ¬ a = x := fun h ↦ hxa h.symm
          simp only [PMF.map_apply, Prod.mk.injEq, hne, false_and, ite_false, tsum_zero,
            mul_zero, ENNReal.toReal_zero]
      simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ]
      rfl
    · intro q _
      exact ENNReal.mul_ne_top (μ.apply_ne_top q) ((PMF.map _ (κ q.2)).apply_ne_top _)
  have hsnd : ∀ c : C,
      ((postProcessSnd μ κ).map Prod.snd c).toReal =
        ∑ b : B, (μ.map Prod.snd b).toReal * (κ b c).toReal := by
    intro c
    rw [snd_toReal_eq_sum]
    simp_rw [happly, snd_toReal_eq_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [tvIndependence, tvIndependence]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc (∑ a : A, ∑ c : C,
        |(postProcessSnd μ κ (a, c)).toReal -
          ((postProcessSnd μ κ).map Prod.fst a).toReal *
            ((postProcessSnd μ κ).map Prod.snd c).toReal|)
      = ∑ a : A, ∑ c : C,
          |∑ b : B, ((μ (a, b)).toReal - (μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal) *
            (κ b c).toReal| := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        rw [happly a c, hfst a, hsnd c, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
    _ ≤ ∑ a : A, ∑ c : C, ∑ b : B,
          |(μ (a, b)).toReal - (μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal| *
            (κ b c).toReal := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = ∑ a : A, ∑ b : B,
          |(μ (a, b)).toReal - (μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal| *
            ∑ c : C, (κ b c).toReal := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = ∑ a : A, ∑ b : B,
          |(μ (a, b)).toReal - (μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal| := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [pmf_toReal_sum_univ (κ b), mul_one]

private lemma crossOutcomeLaw_garbleLawTwo (ρ : PMF ((R × R) × (R × R))) (τ : R → PMF R) :
    crossOutcomeLaw (garbleLawTwo ρ τ) = postProcessSnd (crossOutcomeLaw ρ) τ := by
  simp only [crossOutcomeLaw_def, garbleLawTwo_def, postProcessSnd_def, PMF.map_bind]
  rw [PMF.bind_map]
  congr 1
  funext q
  simp only [pmf_map_pure, PMF.bind_const]
  rfl

private lemma crossOutcomeLaw_garbleLawOne (ρ : PMF ((R × R) × (R × R))) (τ : R → PMF R) :
    crossOutcomeLaw (garbleLawOne ρ τ) =
      (postProcessSnd ((crossOutcomeLaw ρ).map Prod.swap) τ).map Prod.swap := by
  simp only [crossOutcomeLaw_def, garbleLawOne_def, postProcessSnd_def, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  rw [PMF.bind_map]
  congr 1
  funext q
  simp only [pmf_map_pure, PMF.bind_const, Prod.swap_prod_mk]
  rfl

/-- Data processing inequality for `tvDistance` under worker 1 garbling. -/
theorem tvDistance_garbleLawOne_le [Fintype R] (ρ : PMF ((R × R) × (R × R))) (τ : R → PMF R) :
    tvDistance (garbleLawOne ρ τ) ≤ tvDistance ρ := by
  rw [tvDistance_eq_tvIndependence, tvDistance_eq_tvIndependence, crossOutcomeLaw_garbleLawOne,
    tvIndependence_swap]
  exact (tvIndependence_postProcessSnd_le _ τ).trans_eq (tvIndependence_swap _)

/-- Data processing inequality for `tvDistance` under worker 2 garbling. -/
theorem tvDistance_garbleLawTwo_le [Fintype R] (ρ : PMF ((R × R) × (R × R))) (τ : R → PMF R) :
    tvDistance (garbleLawTwo ρ τ) ≤ tvDistance ρ := by
  rw [tvDistance_eq_tvIndependence, tvDistance_eq_tvIndependence, crossOutcomeLaw_garbleLawTwo]
  exact tvIndependence_postProcessSnd_le _ τ

end CrossTotalVariation

section BooleanTVGame

variable {X : Type*}

/-- The total-variation Boolean mutual evaluation game (`Section 7.3`) over task type `X` with
prior `P` and raw worker channels `wOne, wTwo : X → PMF Bool`, with common payoff
`u(c, \rho) := 1 + \frac{1}{2} J(c, \rho)`. -/
noncomputable def tvBooleanGame (P : PMF X) (wOne wTwo : X → PMF Bool) :
    MutualEvalGame X Bool Bool where
  prior := P
  workerOne := wOne
  workerTwo := wTwo
  payoff c ρ := 1 + (1 / 2 : ℝ) * tvObjective c ρ

/-- Payoff evaluation of `tvBooleanGame`. -/
@[simp, grind =]
theorem tvBooleanGame_payoff (P : PMF X) (wOne wTwo : X → PMF Bool)
    (c : Bool × Bool → Bool) (ρ : PMF ((Bool × Bool) × (Bool × Bool))) :
    (tvBooleanGame P wOne wTwo).payoff c ρ = 1 + (1 / 2 : ℝ) * tvObjective c ρ :=
  rfl

/-- Exact critic envelope of `tvBooleanGame`: `V(\rho) = 1 + \frac{1}{2} T(\rho)`. -/
theorem criticEnvelope_tvBooleanGame (P : PMF X) (wOne wTwo : X → PMF Bool)
    (ρ : PMF ((Bool × Bool) × (Bool × Bool))) :
    criticEnvelope (tvBooleanGame P wOne wTwo) ρ = 1 + (1 / 2 : ℝ) * tvDistance ρ := by
  obtain ⟨cStar, hcStar⟩ := exists_critic_tvObjective_eq_tvDistance ρ
  refine le_antisymm (criticEnvelope_le _ ρ fun c ↦ ?_) ?_
  · rw [tvBooleanGame_payoff]
    linarith [tvObjective_le_tvDistance c ρ]
  · calc 1 + (1 / 2 : ℝ) * tvDistance ρ
        = (tvBooleanGame P wOne wTwo).payoff cStar ρ := by rw [tvBooleanGame_payoff, hcStar]
      _ ≤ criticEnvelope (tvBooleanGame P wOne wTwo) ρ := payoff_le_criticEnvelope _ cStar ρ

/-- Exact critic regret of `tvBooleanGame`:
`r(c, \rho) = \frac{1}{2} (T(\rho) - J(c, \rho))`. -/
theorem criticRegret_tvBooleanGame (P : PMF X) (wOne wTwo : X → PMF Bool)
    (c : Bool × Bool → Bool) (ρ : PMF ((Bool × Bool) × (Bool × Bool))) :
    criticRegret (tvBooleanGame P wOne wTwo) c ρ =
      (1 / 2 : ℝ) * (tvDistance ρ - tvObjective c ρ) := by
  rw [criticRegret_def, criticEnvelope_tvBooleanGame, tvBooleanGame_payoff]
  ring

/-- `tvBooleanGame` satisfies weak robustness for the first worker (`IsWeaklyRobustOne`). -/
theorem isWeaklyRobustOne_tvBooleanGame (P : PMF X) (wOne wTwo : X → PMF Bool) :
    IsWeaklyRobustOne (tvBooleanGame P wOne wTwo) := by
  intro ρ τ
  rw [criticEnvelope_tvBooleanGame, criticEnvelope_tvBooleanGame]
  linarith [tvDistance_garbleLawOne_le ρ τ]

/-- `tvBooleanGame` satisfies weak robustness for the second worker (`IsWeaklyRobustTwo`). -/
theorem isWeaklyRobustTwo_tvBooleanGame (P : PMF X) (wOne wTwo : X → PMF Bool) :
    IsWeaklyRobustTwo (tvBooleanGame P wOne wTwo) := by
  intro ρ τ
  rw [criticEnvelope_tvBooleanGame, criticEnvelope_tvBooleanGame]
  linarith [tvDistance_garbleLawTwo_le ρ τ]

/-- `tvBooleanGame` satisfies weak robustness (`IsWeaklyRobust`). -/
theorem isWeaklyRobust_tvBooleanGame (P : PMF X) (wOne wTwo : X → PMF Bool) :
    IsWeaklyRobust (tvBooleanGame P wOne wTwo) :=
  ⟨isWeaklyRobustOne_tvBooleanGame P wOne wTwo, isWeaklyRobustTwo_tvBooleanGame P wOne wTwo⟩

/-- `tvBooleanGame` satisfies truthful maximality (`IsTruthfulMaximal`) for all priors and raw
worker channels. -/
theorem isTruthfulMaximal_tvBooleanGame (P : PMF X) (wOne wTwo : X → PMF Bool) :
    IsTruthfulMaximal (tvBooleanGame P wOne wTwo) :=
  truthful_maximal_of_isWeaklyRobust _ (isWeaklyRobust_tvBooleanGame P wOne wTwo)

/-- Equilibrium transfer (`Section 7.3`): in `tvBooleanGame`, any critic `c_*` optimal at the
truthful outcome law together with truthful worker reporting jointly maximizes common payoff and
forms a Nash equilibrium. -/
theorem equilibrium_transfer_tvBooleanGame (P : PMF X) (wOne wTwo : X → PMF Bool)
    {cStar : Bool × Bool → Bool}
    (hcStar : (tvBooleanGame P wOne wTwo).payoff cStar
        (outcomeLaw (tvBooleanGame P wOne wTwo) (truthKernel Bool) (truthKernel Bool)) =
      criticEnvelope (tvBooleanGame P wOne wTwo)
        (outcomeLaw (tvBooleanGame P wOne wTwo) (truthKernel Bool) (truthKernel Bool)))
    (d : Bool × Bool → Bool) (σOne σTwo : Bool → PMF Bool) :
    (tvBooleanGame P wOne wTwo).payoff d
        (outcomeLaw (tvBooleanGame P wOne wTwo) σOne σTwo) ≤
      (tvBooleanGame P wOne wTwo).payoff cStar
        (outcomeLaw (tvBooleanGame P wOne wTwo) (truthKernel Bool) (truthKernel Bool)) :=
  equilibrium_transfer_global (tvBooleanGame P wOne wTwo)
    (isTruthfulMaximal_tvBooleanGame P wOne wTwo) hcStar d σOne σTwo

end BooleanTVGame

section WorkedUniformBitExample

/-- Deterministic bit-flip reporting kernel `b ↦ δ_{!b}`. -/
noncomputable def flipBitKernel : Bool → PMF Bool :=
  fun b ↦ PMF.pure (!b)

/-- Worked Boolean game (`Section 7.3`): uniform bit prior `P` and truthful identity raw worker
channels `w₁ = w₂ = δ`. -/
noncomputable def tvUniformFlipGame : MutualEvalGame Bool Bool Bool :=
  tvBooleanGame (PMF.uniformFintype Bool) PMF.pure PMF.pure

/-- Truthful outcome law `\rho_* := \mathrm{law}_G(\mathrm{truth})` of `tvUniformFlipGame`. -/
noncomputable def tvUniformFlipTruthLaw : PMF ((Bool × Bool) × (Bool × Bool)) :=
  outcomeLaw tvUniformFlipGame (truthKernel Bool) (truthKernel Bool)

/-- Deviating outcome law `\nu := \mathrm{law}_G(\mathrm{flip}, \mathrm{truth})` where worker 1
flips its bit. -/
noncomputable def tvUniformFlipDeviateLaw : PMF ((Bool × Bool) × (Bool × Bool)) :=
  outcomeLaw tvUniformFlipGame flipBitKernel (truthKernel Bool)

private lemma crossOutcomeLaw_tvUniformFlipTruthLaw (a b : Bool) :
    (crossOutcomeLaw tvUniformFlipTruthLaw (a, b)).toReal =
      if a = b then (1 / 2 : ℝ) else 0 := by
  classical
  rw [crossOutcomeLaw_def, PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _)]
  simp only [tvUniformFlipTruthLaw, Fintype.sum_prod_type, outcomeLaw_apply, tvUniformFlipGame,
    tvBooleanGame, reportedChannel_truth, Fintype.sum_bool, PMF.uniformFintype_apply,
    Fintype.card_bool, PMF.pure_apply]
  cases a <;> cases b <;> simp

private lemma crossOutcomeLaw_tvUniformFlipDeviateLaw (a b : Bool) :
    (crossOutcomeLaw tvUniformFlipDeviateLaw (a, b)).toReal =
      if a = !b then (1 / 2 : ℝ) else 0 := by
  classical
  rw [crossOutcomeLaw_def, PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _)]
  simp only [tvUniformFlipDeviateLaw, Fintype.sum_prod_type, outcomeLaw_apply, tvUniformFlipGame,
    tvBooleanGame, reportedChannel_def, flipBitKernel, PMF.pure_bind,
    Fintype.sum_bool, PMF.uniformFintype_apply, Fintype.card_bool, PMF.pure_apply]
  cases a <;> cases b <;> simp

private lemma crossProdOutcomeLaw_tvUniformFlipTruthLaw (a b : Bool) :
    (crossProdOutcomeLaw tvUniformFlipTruthLaw (a, b)).toReal = (1 / 4 : ℝ) := by
  rw [crossProdOutcomeLaw_apply, ENNReal.toReal_mul,
    fst_toReal_eq_sum (crossOutcomeLaw tvUniformFlipTruthLaw),
    snd_toReal_eq_sum (crossOutcomeLaw tvUniformFlipTruthLaw),
    Fintype.sum_bool, Fintype.sum_bool,
    crossOutcomeLaw_tvUniformFlipTruthLaw, crossOutcomeLaw_tvUniformFlipTruthLaw,
    crossOutcomeLaw_tvUniformFlipTruthLaw, crossOutcomeLaw_tvUniformFlipTruthLaw]
  cases a <;> cases b <;> norm_num

private lemma crossProdOutcomeLaw_tvUniformFlipDeviateLaw (a b : Bool) :
    (crossProdOutcomeLaw tvUniformFlipDeviateLaw (a, b)).toReal = (1 / 4 : ℝ) := by
  rw [crossProdOutcomeLaw_apply, ENNReal.toReal_mul,
    fst_toReal_eq_sum (crossOutcomeLaw tvUniformFlipDeviateLaw),
    snd_toReal_eq_sum (crossOutcomeLaw tvUniformFlipDeviateLaw),
    Fintype.sum_bool, Fintype.sum_bool,
    crossOutcomeLaw_tvUniformFlipDeviateLaw, crossOutcomeLaw_tvUniformFlipDeviateLaw,
    crossOutcomeLaw_tvUniformFlipDeviateLaw, crossOutcomeLaw_tvUniformFlipDeviateLaw]
  cases a <;> cases b <;> norm_num

/-- Total-variation divergence at the truthful law `\rho_*` in the worked example:
`T(\rho_*) = 1/2`. -/
theorem tvDistance_tvUniformFlipTruthLaw :
    tvDistance tvUniformFlipTruthLaw = 1 / 2 := by
  rw [tvDistance_def, Fintype.sum_bool]
  simp_rw [Fintype.sum_bool, crossOutcomeLaw_tvUniformFlipTruthLaw,
    crossProdOutcomeLaw_tvUniformFlipTruthLaw]
  norm_num

/-- Total-variation divergence at the bit-flipped law `\nu` in the worked example:
`T(\nu) = 1/2`. -/
theorem tvDistance_tvUniformFlipDeviateLaw :
    tvDistance tvUniformFlipDeviateLaw = 1 / 2 := by
  rw [tvDistance_def, Fintype.sum_bool]
  simp_rw [Fintype.sum_bool, crossOutcomeLaw_tvUniformFlipDeviateLaw,
    crossProdOutcomeLaw_tvUniformFlipDeviateLaw]
  norm_num

/-- Agreement critic objective at the truthful law `\rho_*`: `J(c_=, \rho_*) = 1/2`. -/
theorem tvObjective_literalCritic_truth :
    tvObjective (literalCritic Bool) tvUniformFlipTruthLaw = 1 / 2 := by
  rw [tvObjective_def, Fintype.sum_bool, Fintype.sum_bool]
  simp_rw [Fintype.sum_bool, literalCritic_apply, crossOutcomeLaw_tvUniformFlipTruthLaw,
    crossProdOutcomeLaw_tvUniformFlipTruthLaw]
  norm_num

/-- Agreement critic objective at the bit-flipped law `\nu`: `J(c_=, \nu) = -1/2`. -/
theorem tvObjective_literalCritic_deviate :
    tvObjective (literalCritic Bool) tvUniformFlipDeviateLaw = -1 / 2 := by
  rw [tvObjective_def, Fintype.sum_bool, Fintype.sum_bool]
  simp_rw [Fintype.sum_bool, literalCritic_apply, crossOutcomeLaw_tvUniformFlipDeviateLaw,
    crossProdOutcomeLaw_tvUniformFlipDeviateLaw]
  norm_num

/-- Committed-critic (CA) score at the truthful law `\rho_*` (`Section 7.3`):
`U_{\mathrm{CA}}(\rho_*) = 5/4`. -/
theorem caScore_tvUniformFlip_truth :
    caScore tvUniformFlipGame (literalCritic Bool) tvUniformFlipTruthLaw = 5 / 4 := by
  rw [tvUniformFlipTruthLaw, caScore_def, tvUniformFlipGame, tvBooleanGame_payoff,
    ← tvUniformFlipGame, ← tvUniformFlipTruthLaw, tvObjective_literalCritic_truth]
  norm_num

/-- Committed-critic (CA) score at the bit-flipped law `\nu` (`Section 7.3`):
`U_{\mathrm{CA}}(\nu) = 3/4`. -/
theorem caScore_tvUniformFlip_deviate :
    caScore tvUniformFlipGame (literalCritic Bool) tvUniformFlipDeviateLaw = 3 / 4 := by
  rw [tvUniformFlipDeviateLaw, caScore_def, tvUniformFlipGame, tvBooleanGame_payoff,
    ← tvUniformFlipGame, ← tvUniformFlipDeviateLaw, tvObjective_literalCritic_deviate]
  norm_num

/-- Reoptimized (VPP) score at the truthful law `\rho_*` (`Section 7.3`):
`U_{\mathrm{VPP}}(\rho_*) = 5/4`. -/
theorem vppScore_tvUniformFlip_truth :
    vppScore tvUniformFlipGame tvUniformFlipTruthLaw = 5 / 4 := by
  rw [tvUniformFlipTruthLaw, vppScore_def, tvUniformFlipGame, criticEnvelope_tvBooleanGame,
    ← tvUniformFlipGame, ← tvUniformFlipTruthLaw, tvDistance_tvUniformFlipTruthLaw]
  norm_num

/-- Reoptimized (VPP) score at the bit-flipped law `\nu` (`Section 7.3`):
`U_{\mathrm{VPP}}(\nu) = 5/4`. -/
theorem vppScore_tvUniformFlip_deviate :
    vppScore tvUniformFlipGame tvUniformFlipDeviateLaw = 5 / 4 := by
  rw [tvUniformFlipDeviateLaw, vppScore_def, tvUniformFlipGame, criticEnvelope_tvBooleanGame,
    ← tvUniformFlipGame, ← tvUniformFlipDeviateLaw, tvDistance_tvUniformFlipDeviateLaw]
  norm_num

/-- Committed agreement critic regret at truth (`Section 7.3`): `r(c_=, \rho_*) = 0`. -/
theorem criticRegret_tvUniformFlip_truth :
    criticRegret tvUniformFlipGame (literalCritic Bool) tvUniformFlipTruthLaw = 0 := by
  rw [tvUniformFlipTruthLaw, tvUniformFlipGame, criticRegret_tvBooleanGame,
    ← tvUniformFlipGame, ← tvUniformFlipTruthLaw,
    tvDistance_tvUniformFlipTruthLaw, tvObjective_literalCritic_truth]
  norm_num

/-- Committed agreement critic regret under bit flip (`Section 7.3`): `r(c_=, \nu) = 1/2`. -/
theorem criticRegret_tvUniformFlip_deviate :
    criticRegret tvUniformFlipGame (literalCritic Bool) tvUniformFlipDeviateLaw = 1 / 2 := by
  rw [tvUniformFlipDeviateLaw, tvUniformFlipGame, criticRegret_tvBooleanGame,
    ← tvUniformFlipGame, ← tvUniformFlipDeviateLaw,
    tvDistance_tvUniformFlipDeviateLaw, tvObjective_literalCritic_deviate]
  norm_num

end WorkedUniformBitExample

end Papers.arxiv_2609_20789
