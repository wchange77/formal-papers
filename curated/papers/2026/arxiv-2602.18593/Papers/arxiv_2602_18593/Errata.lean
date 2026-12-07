module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Aidan Mason-Mackay, Daniela Calvetti, Erkki Somersalo,
Antti Aarnio, Mikko Kettunen, Ekaterina Paasonen, Olli Gröhn, and Ville
Kolehmainen, "Sparse Dictionary-Based Solution of Dynamic Inverse Problems",
arXiv:2602.18593 (v1, 2026-02-20), https://arxiv.org/abs/2602.18593v1. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2602_18593.CompressedSensingADMM
public import Papers.arxiv_2602_18593.ForwardDictionary
public import Papers.arxiv_2602_18593.HierarchicalBayesian

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statement Discrepancies, Counterexamples, and Repaired Identities (`arXiv:2602.18593v1`)

Formalization under standard Lean axioms of four sign, scaling, and transpose discrepancies in
Aidan Mason-Mackay, Daniela Calvetti, Erkki Somersalo, Antti Aarnio, Mikko Kettunen, Ekaterina
Paasonen, Olli Gröhn, and Ville Kolehmainen, *Sparse Dictionary-Based Solution of Dynamic Inverse
Problems* (`arXiv:2602.18593v1`). Each discrepancy is documented with a counterexample on concrete
carriers satisfying all standing positivity and invertibility assumptions, paired with its exact
repaired statement.

## Main declarations

- `Papers.arxiv_2602_18593.tendsto_iasStage2_neg_term_atBot`,
  `Papers.arxiv_2602_18593.not_exists_isMinOn_iasStage2_neg_term`,
  `Papers.arxiv_2602_18593.isMinOn_iasStage2_iff_eq_closedForm`,
  `Papers.arxiv_2602_18593.not_isMinOn_iasStage2_flipped_eta_gt_three_halves`,
  `Papers.arxiv_2602_18593.not_isMinOn_iasStage2_flipped_eta_lt_three_halves`: right-hand boundary
  divergence to `-∞` and absence of positive minimizers when the inverse-variance term carries a
  minus sign, non-optimality under the negated hyperparameter shorthand `η = 3 / 2 - β` in both
  regimes `3 / 2 < β` and `0 < β < 3 / 2`, and unique global optimality on `Set.Ioi 0` under the
  positive sparsity convention `η = β - 3 / 2 > 0`.
- `Papers.arxiv_2602_18593.isMinOn_iasGibbsEnergy_snd_iff`,
  `Papers.arxiv_2602_18593.not_isMinOn_iasGibbsEnergy_unscaled_step2`,
  `Papers.arxiv_2602_18593.variance_weighted_step2_eq_stage2_closedForm`,
  `Papers.arxiv_2602_18593.isMinOn_iasGibbsEnergy_variance_weighted_step2`: unique coordinatewise
  variance update for `Papers.arxiv_2602_18593.iasGibbsEnergy`, concrete complex 1D counterexample
  showing that the unscaled `ζ`-formula does not minimize the Stage 2 Gibbs objective, and exact
  variance-weighted reconciliation under `z_i = √θ_i ζ_i`.
- `Papers.arxiv_2602_18593.IsCsPaperRawAdmmTrajectory`, `Papers.arxiv_2602_18593.csRawIterPair`,
  `Papers.arxiv_2602_18593.csRawIterX`, `Papers.arxiv_2602_18593.csRawIterQ`,
  `Papers.arxiv_2602_18593.csRawIterU`,
  `Papers.arxiv_2602_18593.isCsPaperRawAdmmTrajectory_csRawIter`,
  `Papers.arxiv_2602_18593.not_tendsto_of_isCsPaperRawAdmmTrajectory`,
  `Papers.arxiv_2602_18593.csPaperRawDualUpdate_divergence_counterexample`,
  `Papers.arxiv_2602_18593.csPaperRawDualUpdate_repaired_convergence`: compressed sensing
  trajectory predicate and explicit iterate sequence for the extra-`ρ` scaled-dual step, proof of
  non-convergence on a positive-definite 1D instance with unique global minimizer `xStar = 8`, and
  global $O(1/N)$ ergodic convergence of the repaired unit-step scaled ADMM iteration on the
  identical problem.
- `Papers.arxiv_2602_18593.exists_invertible_spatiotemporal_transpose_counterexample`: concrete
  invertible `2 × 2` complex dictionaries `S, Z, E` for which `S * Z` is non-symmetric, setting
  `Ξ_raw := S * Z` violates both `Xᵀ = E * Ξ_raw` and `X = Ξ_rawᵀ * Eᵀ`, and `Ξ := (S * Z)ᵀ`
  reconciles all three spatiotemporal factorizations.

## Source correspondence

Anchored to `Spotlight_Arxiv.tex` (`arXiv:2602.18593v1`):

- Section 5.2 (`\label{eqn:IAS2}`, lines 439–455) and Section 5.3
  (line 504): `Papers.arxiv_2602_18593.tendsto_iasStage2_neg_term_atBot`,
  `Papers.arxiv_2602_18593.not_exists_isMinOn_iasStage2_neg_term`,
  `Papers.arxiv_2602_18593.isMinOn_iasStage2_iff_eq_closedForm`,
  `Papers.arxiv_2602_18593.not_isMinOn_iasStage2_flipped_eta_gt_three_halves`,
  `Papers.arxiv_2602_18593.not_isMinOn_iasStage2_flipped_eta_lt_three_halves`.
- Section 5.2, Algorithm 1 (`\label{alg:IAS}`, lines 467–468):
  `Papers.arxiv_2602_18593.isMinOn_iasGibbsEnergy_snd_iff`,
  `Papers.arxiv_2602_18593.not_isMinOn_iasGibbsEnergy_unscaled_step2`,
  `Papers.arxiv_2602_18593.variance_weighted_step2_eq_stage2_closedForm`,
  `Papers.arxiv_2602_18593.isMinOn_iasGibbsEnergy_variance_weighted_step2`.
- Appendix, Algorithm 4 (`\label{sec:ADMM}`, lines 649 & 656–658):
  `Papers.arxiv_2602_18593.IsCsPaperRawAdmmTrajectory`,
  `Papers.arxiv_2602_18593.isCsPaperRawAdmmTrajectory_def`,
  `Papers.arxiv_2602_18593.isCsPaperRawAdmmTrajectory_iff`,
  `Papers.arxiv_2602_18593.csRawIterPair`, `Papers.arxiv_2602_18593.csRawIterPair_def`,
  `Papers.arxiv_2602_18593.csRawIterX`, `Papers.arxiv_2602_18593.csRawIterX_def`,
  `Papers.arxiv_2602_18593.csRawIterQ`, `Papers.arxiv_2602_18593.csRawIterQ_def`,
  `Papers.arxiv_2602_18593.csRawIterQ_zero`, `Papers.arxiv_2602_18593.csRawIterU`,
  `Papers.arxiv_2602_18593.csRawIterU_def`, `Papers.arxiv_2602_18593.csRawIterU_zero`,
  `Papers.arxiv_2602_18593.isCsPaperRawAdmmTrajectory_csRawIter`,
  `Papers.arxiv_2602_18593.not_tendsto_of_isCsPaperRawAdmmTrajectory`,
  `Papers.arxiv_2602_18593.csPaperRawDualUpdate_divergence_counterexample`,
  `Papers.arxiv_2602_18593.csPaperRawDualUpdate_repaired_convergence`.
- Section 3 (`\label{subsec:dictionary}`, lines
  302–310): `Papers.arxiv_2602_18593.exists_invertible_spatiotemporal_transpose_counterexample`.

## Formalization Notes

Summary of the four statement discrepancies formalized in this module:

1. **IAS Stage 2 objective sign and `η` convention (`\label{eqn:IAS2}` vs.
   `\label{eqn:Stage2Analytic}`)**: Line 446 writes `-z_i^2 / (2 θ_i)` in place of
   `+z_i^2 / (2 θ_i)`, which diverges to `-∞` as `θ_i → 0+` whenever `z_i ≠ 0`; line 441 writes
   `η = 3 / 2 - β` with `+η ln θ_i` whereas the stationary equation (line 450), closed-form root
   (line 454), and hyperparameter section (line 504) use `η = β - 3 / 2 > 0` with `-η ln θ_i`.
2. **IAS pseudocode Step 2 variance scaling (`\label{alg:IAS}`, line 468)**: Step 2 writes
   `ζ^2 / (2 ϑ)` (with a shifted subscript `ζ_{(k+1)}`) in place of `z_{(k)}^2 / (2 ϑ) =
   θ_{(k)} ∘ |ζ_{(k)}|^2 / (2 ϑ)` where `z = L_θ^{1/2} ζ`.
3. **Scaled ADMM dual update step size (`\label{sec:ADMM}` line 649, `\label{alg:ADMM}` line 658)**:
   In scaled dual variables `u = ρ⁻¹ λ`, the dual update writes `u^{(k+1)} = u^{(k)} +
   ρ (H x^{(k+1)} - q^{(k+1)})` with an extra factor `ρ` instead of the unit-step scaled update
   `u^{(k+1)} = u^{(k)} + (H x^{(k+1)} - q^{(k+1)})`, causing geometric dual blow-up for `ρ = 3`.
4. **Spatiotemporal dictionary intermediate matrix transpose (`\label{subsec:dictionary}`,
   line 310)**: Reconciling `X = S Z Eᵀ` with `Xᵀ = E Ξ` (`X = Ξᵀ Eᵀ`) requires `Ξ = (S Z)ᵀ` rather
   than `S Z = Ξ`.
-/

@[expose] public section

namespace Papers.arxiv_2602_18593

open Filter Matrix Optimization Set
open scoped Topology InnerProductSpace


/-! ### 1. IAS Stage 2 Objective Sign and Hyperparameter Sign Discrepancies -/

/-- When the inverse-variance penalty carries a negative sign `-z₀ ^ 2 / (2 * θ₀)` with `0 < ϑ`
and `z₀ ≠ 0`, the componentwise objective `θ₀ ↦ θ₀ / ϑ + η * Real.log θ₀ - z₀ ^ 2 / (2 * θ₀)`
diverges to `-∞` as `θ₀ → 0+` for every `η : ℝ`. -/
theorem tendsto_iasStage2_neg_term_atBot {ϑ : ℝ} (hϑ : 0 < ϑ) (η : ℝ) {z₀ : ℝ} (hz₀ : z₀ ≠ 0) :
    Tendsto (fun θ₀ : ℝ ↦ θ₀ / ϑ + η * Real.log θ₀ - z₀ ^ 2 / (2 * θ₀)) (𝓝[>] 0) atBot := by
  rw [Filter.tendsto_atBot]
  intro B
  let c : ℝ := z₀ ^ 2 / 2
  have hc : 0 < c := div_pos (sq_pos_of_ne_zero hz₀) two_pos
  have hη1 : 0 < |η| + 1 := by positivity
  let α : ℝ := (c / 2) / (|η| + 1)
  have hα : 0 < α := div_pos (div_pos hc two_pos) hη1
  let K : ℝ := 1 / ϑ - (|η| + 1) * (1 + Real.log α)
  have hKB : 0 < |K - B| + 1 := by positivity
  let δ : ℝ := min 1 ((c / 2) / (|K - B| + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (div_pos hc two_pos) hKB)
  filter_upwards [Ioo_mem_nhdsGT hδ] with θ₀ ⟨hθ₀_pos, hθ₀_lt⟩
  have hθ₀_le_one : θ₀ ≤ 1 := hθ₀_lt.le.trans (min_le_left _ _)
  have hθ₀_lt_bound : θ₀ < (c / 2) / (|K - B| + 1) := hθ₀_lt.trans_le (min_le_right _ _)
  have hlin_term : θ₀ / ϑ ≤ 1 / ϑ := (div_le_div_iff_of_pos_right hϑ).mpr hθ₀_le_one
  have hlog_nonpos : Real.log θ₀ ≤ 0 := Real.log_nonpos hθ₀_pos.le hθ₀_le_one
  have hlog_div := Real.log_le_sub_one_of_pos (div_pos hα hθ₀_pos)
  rw [Real.log_div hα.ne' hθ₀_pos.ne'] at hlog_div
  have hneg_log_le : -Real.log θ₀ ≤ α / θ₀ - (1 + Real.log α) := by linarith
  have hη_log_le : η * Real.log θ₀ ≤ (|η| + 1) * (-Real.log θ₀) := by
    have hneg_nn : 0 ≤ -Real.log θ₀ := by linarith
    have hη_le : -η ≤ |η| + 1 := (neg_le_abs η).trans (by linarith)
    nlinarith
  have hmul_log : (|η| + 1) * (-Real.log θ₀) ≤ (c / 2) / θ₀ - (|η| + 1) * (1 + Real.log α) := by
    have hm := mul_le_mul_of_nonneg_left hneg_log_le hη1.le
    have hα_mul : (|η| + 1) * (α / θ₀) = (c / 2) / θ₀ := by
      dsimp only [α]; field_simp [hη1.ne', hθ₀_pos.ne']
    linarith
  have hc_div : z₀ ^ 2 / (2 * θ₀) = c / θ₀ := by dsimp only [c]; ring
  have hf_le_K : θ₀ / ϑ + η * Real.log θ₀ - z₀ ^ 2 / (2 * θ₀) ≤ K - (c / 2) / θ₀ := by
    dsimp only [K]; rw [hc_div]
    have hsub : (c / 2) / θ₀ - c / θ₀ = -((c / 2) / θ₀) := by ring
    linarith
  have htail : K - B ≤ (c / 2) / θ₀ := by
    have h1 : θ₀ * (|K - B| + 1) < c / 2 := (lt_div_iff₀ hKB).mp hθ₀_lt_bound
    have h2 : |K - B| + 1 < (c / 2) / θ₀ := by rw [lt_div_iff₀ hθ₀_pos]; linarith
    linarith [le_abs_self (K - B)]
  linarith

/-- Because the negative-sign objective `θ₀ ↦ θ₀ / ϑ + η * Real.log θ₀ - z₀ ^ 2 / (2 * θ₀)` tends
to `-∞` at `0+` when `0 < ϑ` and `z₀ ≠ 0`, it admits no global minimizer on `Set.Ioi 0`. -/
theorem not_exists_isMinOn_iasStage2_neg_term {ϑ : ℝ} (hϑ : 0 < ϑ) (η : ℝ) {z₀ : ℝ}
    (hz₀ : z₀ ≠ 0) :
    ¬ ∃ θStar ∈ Set.Ioi (0 : ℝ),
      IsMinOn (fun θ₀ : ℝ ↦ θ₀ / ϑ + η * Real.log θ₀ - z₀ ^ 2 / (2 * θ₀)) (Set.Ioi 0) θStar := by
  rintro ⟨θStar, -, hmin⟩
  rw [isMinOn_iff] at hmin
  let f : ℝ → ℝ := fun θ₀ ↦ θ₀ / ϑ + η * Real.log θ₀ - z₀ ^ 2 / (2 * θ₀)
  have htend := (Filter.tendsto_atBot.mp (tendsto_iasStage2_neg_term_atBot hϑ η hz₀))
    (f θStar - 1)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp htend
  have hball : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hlt : f (ε / 2) ≤ f θStar - 1 := hsub ⟨hball, half_pos hε⟩
  have hge : f θStar ≤ f (ε / 2) := hmin (ε / 2) (half_pos hε)
  linarith

private lemma stage2_closedForm_pos {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (z₀ : ℝ) :
    0 < (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * z₀ ^ 2 / ϑ)) := by
  have hsqrt : 0 ≤ Real.sqrt (η ^ 2 + 2 * z₀ ^ 2 / ϑ) := Real.sqrt_nonneg _
  exact mul_pos (half_pos hϑ) (by linarith)

private lemma stage2_closedForm_stationary {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (z₀ : ℝ) :
    let θStar : ℝ := (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * z₀ ^ 2 / ϑ))
    1 / ϑ = η / θStar + z₀ ^ 2 / (2 * θStar ^ 2) := by
  intro θStar
  have hθStar : 0 < θStar := stage2_closedForm_pos hϑ hη z₀
  have hrad : 0 ≤ η ^ 2 + 2 * z₀ ^ 2 / ϑ := by positivity
  have hsq : (2 * θStar / ϑ - η) ^ 2 = η ^ 2 + 2 * z₀ ^ 2 / ϑ := by
    have hrew : 2 * θStar / ϑ - η = Real.sqrt (η ^ 2 + 2 * z₀ ^ 2 / ϑ) := by
      dsimp only [θStar]; field_simp [hϑ.ne']; ring
    rw [hrew, Real.sq_sqrt hrad]
  have hquad : θStar ^ 2 / ϑ - η * θStar - z₀ ^ 2 / 2 = 0 := by
    have hmul : (ϑ / 4) * ((2 * θStar / ϑ - η) ^ 2 - (η ^ 2 + 2 * z₀ ^ 2 / ϑ)) =
        θStar ^ 2 / ϑ - η * θStar - z₀ ^ 2 / 2 := by field_simp [hϑ.ne']; ring
    rw [hsq, sub_self, mul_zero] at hmul
    exact hmul.symm
  field_simp [hϑ.ne', hθStar.ne'] at hquad ⊢
  linarith

private lemma stage2_bregman_gap {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (z₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    let θStar : ℝ := (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * z₀ ^ 2 / ϑ))
    (θ₀ / ϑ - η * Real.log θ₀ + z₀ ^ 2 / (2 * θ₀)) -
        (θStar / ϑ - η * Real.log θStar + z₀ ^ 2 / (2 * θStar)) =
      η * (θ₀ / θStar - 1 - Real.log (θ₀ / θStar)) +
        z₀ ^ 2 * (θ₀ - θStar) ^ 2 / (2 * θ₀ * θStar ^ 2) := by
  intro θStar
  have hθStar : 0 < θStar := stage2_closedForm_pos hϑ hη z₀
  have hstat : 1 / ϑ = η / θStar + z₀ ^ 2 / (2 * θStar ^ 2) :=
    stage2_closedForm_stationary hϑ hη z₀
  have hlog : Real.log (θ₀ / θStar) = Real.log θ₀ - Real.log θStar :=
    Real.log_div hθ₀.ne' hθStar.ne'
  have hdiv : (θ₀ - θStar) * (1 / ϑ) = θ₀ / ϑ - θStar / ϑ := by ring
  have halg : (θ₀ - θStar) * (η / θStar + z₀ ^ 2 / (2 * θStar ^ 2)) -
      η * (Real.log θ₀ - Real.log θStar) + (z₀ ^ 2 / (2 * θ₀) - z₀ ^ 2 / (2 * θStar)) =
      η * (θ₀ / θStar - 1 - (Real.log θ₀ - Real.log θStar)) +
        z₀ ^ 2 * (θ₀ - θStar) ^ 2 / (2 * θ₀ * θStar ^ 2) := by
    field_simp [hθ₀.ne', hθStar.ne']; ring
  rw [hlog, ← halg, ← hstat, hdiv]; ring

private lemma stage2_strict_min {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (z₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hne : θ₀ ≠ (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * z₀ ^ 2 / ϑ))) :
    let θStar : ℝ := (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * z₀ ^ 2 / ϑ))
    θStar / ϑ - η * Real.log θStar + z₀ ^ 2 / (2 * θStar) <
      θ₀ / ϑ - η * Real.log θ₀ + z₀ ^ 2 / (2 * θ₀) := by
  intro θStar
  have hθStar : 0 < θStar := stage2_closedForm_pos hϑ hη z₀
  have hgap := stage2_bregman_gap hϑ hη z₀ hθ₀
  dsimp only at hgap
  have hdiv_pos : 0 < θ₀ / θStar := div_pos hθ₀ hθStar
  have hdiv_ne : θ₀ / θStar ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hθStar.ne').mp h1)
  have hlog_lt : Real.log (θ₀ / θStar) < θ₀ / θStar - 1 :=
    Real.log_lt_sub_one_of_pos hdiv_pos hdiv_ne
  have hterm1 : 0 < η * (θ₀ / θStar - 1 - Real.log (θ₀ / θStar)) :=
    mul_pos hη (by linarith)
  have hterm2 : 0 ≤ z₀ ^ 2 * (θ₀ - θStar) ^ 2 / (2 * θ₀ * θStar ^ 2) := by positivity
  linarith

/-- Sharp closed-form Stage 2 optimality under the positive sparsity parameterization
`η = β - 3 / 2 > 0`: for every `0 < ϑ`, `3 / 2 < β`, and `z₀ : ℝ`,
`θStar := (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * z₀ ^ 2 / ϑ))` is strictly positive and is the
unique global minimizer of `θ₀ ↦ θ₀ / ϑ + (3 / 2 - β) * Real.log θ₀ + z₀ ^ 2 / (2 * θ₀)` on
`Set.Ioi 0`. -/
theorem isMinOn_iasStage2_iff_eq_closedForm {ϑ β : ℝ} (hϑ : 0 < ϑ) (hβ : 3 / 2 < β) (z₀ : ℝ) :
    let η : ℝ := β - 3 / 2
    let θStar : ℝ := (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * z₀ ^ 2 / ϑ))
    θStar ∈ Set.Ioi (0 : ℝ) ∧
      IsMinOn (fun θ₀ : ℝ ↦ θ₀ / ϑ + (3 / 2 - β) * Real.log θ₀ + z₀ ^ 2 / (2 * θ₀))
        (Set.Ioi 0) θStar ∧
      ∀ θ₀ ∈ Set.Ioi (0 : ℝ),
        IsMinOn (fun t : ℝ ↦ t / ϑ + (3 / 2 - β) * Real.log t + z₀ ^ 2 / (2 * t))
          (Set.Ioi 0) θ₀ ↔ θ₀ = θStar := by
  dsimp only
  set η : ℝ := β - 3 / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  set θStar : ℝ := (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * z₀ ^ 2 / ϑ))
  have hθStar : 0 < θStar := stage2_closedForm_pos hϑ hη z₀
  have hrew : (fun t : ℝ ↦ t / ϑ + (3 / 2 - β) * Real.log t + z₀ ^ 2 / (2 * t)) =
      fun t : ℝ ↦ t / ϑ - η * Real.log t + z₀ ^ 2 / (2 * t) := by
    ext t; dsimp only [η]; ring
  rw [hrew]
  have hmin : IsMinOn (fun t : ℝ ↦ t / ϑ - η * Real.log t + z₀ ^ 2 / (2 * t))
      (Set.Ioi 0) θStar := by
    intro θ₀ hθ₀
    rcases eq_or_ne θ₀ θStar with rfl | hne
    · exact le_rfl
    · exact (stage2_strict_min hϑ hη z₀ hθ₀ hne).le
  refine ⟨hθStar, hmin, fun θ₀ hθ₀ ↦ ⟨fun hmin₀ ↦ ?_, fun h ↦ h ▸ hmin⟩⟩
  by_contra hne
  have hlt := stage2_strict_min hϑ hη z₀ hθ₀ hne
  have hle : θ₀ / ϑ - η * Real.log θ₀ + z₀ ^ 2 / (2 * θ₀) ≤
      θStar / ϑ - η * Real.log θStar + z₀ ^ 2 / (2 * θStar) := hmin₀ hθStar
  linarith

private lemma two_lt_sqrt_five : 2 < Real.sqrt 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Counterexample in the sparsity-promoting regime `3 / 2 < β` (`(ϑ, β, z₀) = (1, 5 / 2, √2)`, so
`β - 3 / 2 = 1 > 0` while `η_raw := 3 / 2 - β = -1`): substituting `η_raw` into the quadratic root
`(ϑ / 2) * (η_raw + Real.sqrt (η_raw ^ 2 + 2 * z₀ ^ 2 / ϑ))` yields a positive value in `Set.Ioi 0`
that fails to minimize `θ₀ ↦ θ₀ / ϑ + (3 / 2 - β) * Real.log θ₀ + z₀ ^ 2 / (2 * θ₀)` on
`Set.Ioi 0`. -/
theorem not_isMinOn_iasStage2_flipped_eta_gt_three_halves :
    let ϑ : ℝ := 1; let β : ℝ := 5 / 2; let z₀ : ℝ := Real.sqrt 2; let η : ℝ := 3 / 2 - β
    let θRaw : ℝ := (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * z₀ ^ 2 / ϑ))
    0 < ϑ ∧ 3 / 2 < β ∧ z₀ ≠ 0 ∧ θRaw ∈ Set.Ioi (0 : ℝ) ∧
      ¬ IsMinOn (fun θ₀ : ℝ ↦ θ₀ / ϑ + (3 / 2 - β) * Real.log θ₀ + z₀ ^ 2 / (2 * θ₀))
        (Set.Ioi 0) θRaw := by
  dsimp only
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrad_raw : (3 / 2 - (5 / 2 : ℝ)) ^ 2 + 2 * (Real.sqrt 2) ^ 2 / 1 = 5 := by
    rw [hsq2]; norm_num
  have hrad_star : ((5 / 2 : ℝ) - 3 / 2) ^ 2 + 2 * (Real.sqrt 2) ^ 2 / 1 = 5 := by
    rw [hsq2]; norm_num
  have hθRaw_pos : 0 < ((1 : ℝ) / 2) * ((3 / 2 - 5 / 2) +
      Real.sqrt ((3 / 2 - 5 / 2) ^ 2 + 2 * (Real.sqrt 2) ^ 2 / 1)) := by
    rw [hrad_raw]; linarith [two_lt_sqrt_five]
  refine ⟨by norm_num, by norm_num, Real.sqrt_ne_zero'.mpr (by norm_num), hθRaw_pos, fun hmin ↦ ?_⟩
  have heq := ((isMinOn_iasStage2_iff_eq_closedForm (ϑ := 1) (β := 5 / 2)
    (by norm_num) (by norm_num) (Real.sqrt 2)).2.2 _ hθRaw_pos).mp hmin
  rw [hrad_raw, hrad_star] at heq; linarith

/-- Counterexample in the sub-threshold regime `0 < β < 3 / 2` (`(ϑ, β, z₀) = (1, 1 / 2, √2)`, so
`0 < β` and `η_raw := 3 / 2 - β = 1 > 0`): substituting `η_raw` into
`(ϑ / 2) * (η_raw + Real.sqrt (η_raw ^ 2 + 2 * z₀ ^ 2 / ϑ))` yields `(1 + √5) / 2 ∈ Set.Ioi 0`,
which strictly exceeds the objective value at `1 ∈ Set.Ioi 0` and hence does not minimize
`θ₀ ↦ θ₀ / ϑ + (3 / 2 - β) * Real.log θ₀ + z₀ ^ 2 / (2 * θ₀)` on `Set.Ioi 0`. -/
theorem not_isMinOn_iasStage2_flipped_eta_lt_three_halves :
    let ϑ : ℝ := 1; let β : ℝ := 1 / 2; let z₀ : ℝ := Real.sqrt 2; let η : ℝ := 3 / 2 - β
    let θRaw : ℝ := (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * z₀ ^ 2 / ϑ))
    0 < ϑ ∧ 0 < β ∧ 0 < η ∧ z₀ ≠ 0 ∧ θRaw ∈ Set.Ioi (0 : ℝ) ∧
      ¬ IsMinOn (fun θ₀ : ℝ ↦ θ₀ / ϑ + (3 / 2 - β) * Real.log θ₀ + z₀ ^ 2 / (2 * θ₀))
        (Set.Ioi 0) θRaw := by
  dsimp only
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrad : (3 / 2 - (1 / 2 : ℝ)) ^ 2 + 2 * (Real.sqrt 2) ^ 2 / 1 = 5 := by rw [hsq2]; norm_num
  set θRaw : ℝ := ((1 : ℝ) / 2) * ((3 / 2 - 1 / 2) +
    Real.sqrt ((3 / 2 - 1 / 2) ^ 2 + 2 * (Real.sqrt 2) ^ 2 / 1))
  have hθRaw_eq : θRaw = (1 + Real.sqrt 5) / 2 := by dsimp only [θRaw]; rw [hrad]; ring
  have hθRaw_gt_one : 1 < θRaw := by linarith [two_lt_sqrt_five]
  have hθRaw_pos : 0 < θRaw := by linarith
  refine ⟨by norm_num, by norm_num, by norm_num, Real.sqrt_ne_zero'.mpr (by norm_num),
    hθRaw_pos, fun hmin ↦ ?_⟩
  rw [isMinOn_iff] at hmin
  have hle := hmin 1 (by norm_num)
  rw [hsq2, Real.log_one] at hle
  have hlog_pos : 0 < Real.log θRaw := Real.log_pos hθRaw_gt_one
  have hamgm : 2 < θRaw + 2 / (2 * θRaw) := by
    have hdiff : θRaw + 2 / (2 * θRaw) - 2 = (θRaw - 1) ^ 2 / θRaw := by
      field_simp [hθRaw_pos.ne']; ring
    linarith [div_pos (sq_pos_of_pos (by linarith : 0 < θRaw - 1)) hθRaw_pos]
  linarith

/-! ### 2. IAS Algorithm Step 2 Variance-Scaling Discrepancy and Repair -/

/-- Exact Stage 2 block minimization of `iasGibbsEnergy`: for `0 < ϑ`, `0 < η`,
and fixed complex dictionary coefficients `z : P → ℂ`, the unique minimizer of
`θ' ↦ iasGibbsEnergy b A ϑ η z θ'` on `{θ' : P → ℝ | ∀ i, 0 < θ' i}` is
`fun i ↦ (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * ‖z i‖ ^ 2 / ϑ))`. -/
theorem isMinOn_iasGibbsEnergy_snd_iff {M P : Type*} [Fintype M] [Fintype P]
    (b : M → ℂ) (A : Matrix M P ℂ) {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (z : P → ℂ) :
    let θStar : P → ℝ := fun i ↦ (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * ‖z i‖ ^ 2 / ϑ))
    (∀ i, 0 < θStar i) ∧
      IsMinOn (fun θ' : P → ℝ ↦ iasGibbsEnergy b A ϑ η z θ')
        {θ' | ∀ i, 0 < θ' i} θStar ∧
      ∀ θ' ∈ ({θ' : P → ℝ | ∀ i, 0 < θ' i}),
        IsMinOn (fun θ'' : P → ℝ ↦ iasGibbsEnergy b A ϑ η z θ'')
          {θ'' | ∀ i, 0 < θ'' i} θ' ↔ θ' = θStar := by
  dsimp only
  set θStar : P → ℝ := fun i ↦ (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * ‖z i‖ ^ 2 / ϑ))
  have hθStar_pos : ∀ i, 0 < θStar i := fun i ↦ stage2_closedForm_pos hϑ hη ‖z i‖
  have hsplit : ∀ θ' : P → ℝ, iasGibbsEnergy b A ϑ η z θ' =
      (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 +
        ∑ i : P, (θ' i / ϑ - η * Real.log (θ' i) + ‖z i‖ ^ 2 / (2 * θ' i)) := by
    intro θ'
    rw [iasGibbsEnergy_def, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hcoord_le : ∀ (i : P) {t : ℝ}, 0 < t →
      θStar i / ϑ - η * Real.log (θStar i) + ‖z i‖ ^ 2 / (2 * θStar i) ≤
        t / ϑ - η * Real.log t + ‖z i‖ ^ 2 / (2 * t) := by
    intro i t ht
    rcases eq_or_ne t (θStar i) with rfl | hne
    · exact le_rfl
    · exact (stage2_strict_min hϑ hη ‖z i‖ ht hne).le
  have hmin : IsMinOn (fun θ' : P → ℝ ↦ iasGibbsEnergy b A ϑ η z θ')
      {θ' | ∀ i, 0 < θ' i} θStar := by
    rw [isMinOn_iff]
    intro θ' hθ'
    rw [hsplit θStar, hsplit θ']
    exact add_le_add_right (Finset.sum_le_sum fun i _ ↦ hcoord_le i (hθ' i)) _
  refine ⟨hθStar_pos, hmin, fun θ' hθ' ↦ ⟨fun hmin' ↦ ?_, fun h ↦ h ▸ hmin⟩⟩
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hstrict_i₀ := stage2_strict_min hϑ hη ‖z i₀‖ (hθ' i₀) hi₀
  have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hcoord_le i (hθ' i))
    ⟨i₀, Finset.mem_univ i₀, hstrict_i₀⟩
  rw [isMinOn_iff] at hmin'
  have hle : iasGibbsEnergy b A ϑ η z θ' ≤
      iasGibbsEnergy b A ϑ η z θStar := hmin' θStar hθStar_pos
  rw [hsplit θ', hsplit θStar] at hle
  linarith

/-- Concrete 1D complex inverse-problem counterexample (`M = Fin 1`, `P = Fin 1`, invertible
`A = 1`, `ϑ = 2`, `η = 1`, `θ = fun _ ↦ 4`, `b = fun _ ↦ 5`): the unique Step 1 normal-equation
solution is `ζ = fun _ ↦ 2` with reconstructed coefficient `z = √θ • ζ = fun _ ↦ 4`, so the
unscaled Step 2 update evaluates to `1 + √5` whereas the unique Stage 2 minimizer of
`iasGibbsEnergy` is `1 + √17 ≠ 1 + √5`. -/
theorem not_isMinOn_iasGibbsEnergy_unscaled_step2 :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let ϑ : ℝ := 2
    let η : ℝ := 1
    let θ : Fin 1 → ℝ := fun _ ↦ 4
    let b : Fin 1 → ℂ := fun _ ↦ 5
    let Aθ : Matrix (Fin 1) (Fin 1) ℂ :=
      A * Matrix.diagonal (fun i ↦ (Real.sqrt (θ i) : ℂ))
    let ζ : Fin 1 → ℂ := fun _ ↦ 2
    let z : Fin 1 → ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (θ i) : ℂ)) *ᵥ ζ
    let θAlg : Fin 1 → ℝ :=
      fun i ↦ ϑ * (η / 2 + Real.sqrt (η ^ 2 / 4 + ‖ζ i‖ ^ 2 / (2 * ϑ)))
    let θStar : Fin 1 → ℝ := fun _ ↦ 1 + Real.sqrt 17
    IsUnit A ∧ 0 < ϑ ∧ 0 < η ∧ (∀ i, 0 < θ i) ∧ b ≠ 0 ∧
      (∀ ζ' : Fin 1 → ℂ, (Aθᴴ * Aθ + 1) *ᵥ ζ' = Aθᴴ *ᵥ b ↔ ζ' = ζ) ∧
      z = (fun _ ↦ (4 : ℂ)) ∧
      θAlg = (fun _ ↦ 1 + Real.sqrt 5) ∧
      (∀ i, 0 < θAlg i) ∧
      θStar ≠ θAlg ∧
      IsMinOn (fun θ' : Fin 1 → ℝ ↦ iasGibbsEnergy b A ϑ η z θ')
        {θ' | ∀ i, 0 < θ' i} θStar ∧
      ¬ IsMinOn (fun θ' : Fin 1 → ℝ ↦ iasGibbsEnergy b A ϑ η z θ')
        {θ' | ∀ i, 0 < θ' i} θAlg := by
  dsimp only
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb_ne : (fun _ : Fin 1 ↦ (5 : ℂ)) ≠ 0 := fun h0 ↦ by
    have h5 := congr_fun h0 0; norm_num at h5
  have hnormal : ∀ ζ' : Fin 1 → ℂ,
      (((1 * Matrix.diagonal fun _ : Fin 1 ↦ (Real.sqrt 4 : ℂ))ᴴ *
          (1 * Matrix.diagonal fun _ : Fin 1 ↦ (Real.sqrt 4 : ℂ)) + 1) *ᵥ ζ' =
        (1 * Matrix.diagonal fun _ : Fin 1 ↦ (Real.sqrt 4 : ℂ))ᴴ *ᵥ fun _ ↦ (5 : ℂ)) ↔
      ζ' = fun _ ↦ (2 : ℂ) := by
    intro ζ'
    rw [funext_iff, funext_iff, Fin.forall_fin_one, Fin.forall_fin_one]
    simp only [Matrix.one_mul, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.add_mulVec, Matrix.mulVec_diagonal, Matrix.one_mulVec, Pi.add_apply, Pi.star_apply,
      hsqrt4, Complex.ofReal_ofNat, star_ofNat]
    constructor
    · intro h
      have h5 : (5 : ℂ) * ζ' 0 = 10 := by linear_combination h
      have hsub : (5 : ℂ) * (ζ' 0 - 2) = 0 := by linear_combination h5
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (by norm_num))
    · intro h; rw [h]; norm_num
  have hz_eq : (Matrix.diagonal (fun _ : Fin 1 ↦ (Real.sqrt 4 : ℂ)) *ᵥ fun _ ↦ (2 : ℂ)) =
      fun _ ↦ (4 : ℂ) := by
    ext i; fin_cases i; simp [Matrix.mulVec_diagonal, hsqrt4]; norm_num
  have hnorm2 : ‖(2 : ℂ)‖ ^ 2 = 4 := by norm_num
  have hnorm4 : ‖(4 : ℂ)‖ ^ 2 = 16 := by norm_num
  have hθAlg_eq : (fun _ : Fin 1 ↦ (2 : ℝ) * ((1 : ℝ) / 2 +
      Real.sqrt ((1 : ℝ) ^ 2 / 4 + ‖(2 : ℂ)‖ ^ 2 / (2 * 2)))) = fun _ ↦ 1 + Real.sqrt 5 := by
    ext i
    rw [hnorm2, show (1 : ℝ) ^ 2 / 4 + 4 / (2 * 2) = (1 / 4) * 5 by norm_num,
      Real.sqrt_mul (by norm_num),
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hθAlg_pos : ∀ i : Fin 1, 0 < ((fun _ : Fin 1 ↦ 1 + Real.sqrt 5) i) := fun _ ↦ by positivity
  have hθStar_eq : (fun i : Fin 1 ↦ ((2 : ℝ) / 2) * (1 +
      Real.sqrt ((1 : ℝ) ^ 2 + 2 * ‖(fun _ : Fin 1 ↦ (4 : ℂ)) i‖ ^ 2 / 2))) =
      fun _ ↦ 1 + Real.sqrt 17 := by ext i; simp only [hnorm4]; norm_num
  have hstage2 := isMinOn_iasGibbsEnergy_snd_iff (fun _ : Fin 1 ↦ (5 : ℂ))
    (1 : Matrix (Fin 1) (Fin 1) ℂ) (ϑ := 2) (η := 1) (by norm_num) (by norm_num)
    (fun _ : Fin 1 ↦ (4 : ℂ))
  dsimp only at hstage2; rw [hθStar_eq] at hstage2
  have hne : (fun _ : Fin 1 ↦ 1 + Real.sqrt 17) ≠ (fun _ : Fin 1 ↦ 1 + Real.sqrt 5) := fun heq ↦ by
    have h0 := congr_fun heq 0
    linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (5 : ℝ) < 17)]
  refine ⟨isUnit_one, by norm_num, by norm_num, fun _ ↦ by norm_num, hb_ne, hnormal, hz_eq,
    hθAlg_eq, fun _ ↦ by positivity, by rw [hθAlg_eq]; exact hne, by rw [hz_eq]; exact hstage2.2.1,
    ?_⟩
  rw [hz_eq, hθAlg_eq]
  exact fun hmin ↦ hne ((hstage2.2.2 _ hθAlg_pos).mp hmin).symm

/-- Repaired variance-weighted Step 2 formula: for any nonnegative variances `∀ i, 0 ≤ θ i` and
dictionary coefficients `z i = √(θ i) * ζ i`, weighting `‖ζ i‖ ^ 2` by `θ i` reproduces the exact
Stage 2 closed-form formula `(ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * ‖z i‖ ^ 2 / ϑ))`. -/
theorem variance_weighted_step2_eq_stage2_closedForm {P : Type*} (ϑ η : ℝ)
    {θ : P → ℝ} (hθ : ∀ i, 0 ≤ θ i) {ζ z : P → ℂ}
    (hz : ∀ i, z i = (Real.sqrt (θ i) : ℂ) * ζ i) :
    (fun i ↦ ϑ * (η / 2 + Real.sqrt (η ^ 2 / 4 + θ i * ‖ζ i‖ ^ 2 / (2 * ϑ)))) =
      fun i ↦ (ϑ / 2) * (η + Real.sqrt (η ^ 2 + 2 * ‖z i‖ ^ 2 / ϑ)) := by
  ext i
  have hnorm_z : ‖z i‖ ^ 2 = θ i * ‖ζ i‖ ^ 2 := by
    rw [hz i, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg (θ i)),
      mul_pow, Real.sq_sqrt (hθ i)]
  have hrad : η ^ 2 / 4 + θ i * ‖ζ i‖ ^ 2 / (2 * ϑ) =
      (1 / 4) * (η ^ 2 + 2 * ‖z i‖ ^ 2 / ϑ) := by
    rw [hnorm_z, div_eq_mul_inv (θ i * ‖ζ i‖ ^ 2), mul_inv, div_eq_mul_inv (2 * _)]
    ring
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrad, Real.sqrt_mul (by norm_num), hsqrt_quarter]
  ring

/-- For `0 < ϑ`, `0 < η`, `∀ i, 0 ≤ θ i`, and `z i = √(θ i) * ζ i`, the repaired variance-weighted
Step 2 update is strictly positive and globally minimizes
`θ' ↦ iasGibbsEnergy b A ϑ η z θ'` on `{θ' | ∀ i, 0 < θ' i}`. -/
theorem isMinOn_iasGibbsEnergy_variance_weighted_step2 {M P : Type*} [Fintype M] [Fintype P]
    (b : M → ℂ) (A : Matrix M P ℂ) {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η)
    {θ : P → ℝ} (hθ : ∀ i, 0 ≤ θ i) {ζ z : P → ℂ}
    (hz : ∀ i, z i = (Real.sqrt (θ i) : ℂ) * ζ i) :
    let θNext : P → ℝ :=
      fun i ↦ ϑ * (η / 2 + Real.sqrt (η ^ 2 / 4 + θ i * ‖ζ i‖ ^ 2 / (2 * ϑ)))
    (∀ i, 0 < θNext i) ∧
      IsMinOn (fun θ' : P → ℝ ↦ iasGibbsEnergy b A ϑ η z θ')
        {θ' | ∀ i, 0 < θ' i} θNext := by
  dsimp only
  have heq := variance_weighted_step2_eq_stage2_closedForm ϑ η hθ hz
  have h := isMinOn_iasGibbsEnergy_snd_iff b A hϑ hη z
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [congr_fun heq i]
    exact h.1 i
  · rw [heq]
    exact h.2.1

/-! ### 3. Compressed Sensing ADMM Dual-Update Discrepancy and Ergodic Convergence Repair -/

section RawAdmmTrajectory

variable {nX nD mQ : Type*} [Fintype nX] [Fintype nD] [Fintype mQ]

/-- Trajectory predicate for the compressed sensing ADMM iteration using the literal extra-`ρ`
scaled dual update `u (k + 1) = csPaperRawDualUpdate H ρ (x (k + 1)) (q (k + 1)) (u k)`. -/
def IsCsPaperRawAdmmTrajectory (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    (H : Matrix mQ nX ℝ) (ρ : ℝ) (x : ℕ → EuclideanSpace ℝ nX)
    (q u : ℕ → EuclideanSpace ℝ mQ) : Prop :=
  ∀ k : ℕ,
    (Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ (x (k + 1)).ofLp =
        Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (q k - u k).ofLp) ∧
      q (k + 1) =
        EuclideanSpace.softThreshold (1 / ρ) (WithLp.toLp 2 (H *ᵥ (x (k + 1)).ofLp) + u k) ∧
      u (k + 1) = csPaperRawDualUpdate H ρ (x (k + 1)) (q (k + 1)) (u k)

/-- Definitional formula for `IsCsPaperRawAdmmTrajectory`. -/
theorem isCsPaperRawAdmmTrajectory_def (b : EuclideanSpace ℝ nD) (F : Matrix nD nX ℝ)
    (H : Matrix mQ nX ℝ) (ρ : ℝ) (x : ℕ → EuclideanSpace ℝ nX)
    (q u : ℕ → EuclideanSpace ℝ mQ) :
    IsCsPaperRawAdmmTrajectory b F H ρ x q u ↔
      ∀ k : ℕ,
        (Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ (x (k + 1)).ofLp =
            Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (q k - u k).ofLp) ∧
          q (k + 1) =
            EuclideanSpace.softThreshold (1 / ρ) (WithLp.toLp 2 (H *ᵥ (x (k + 1)).ofLp) + u k) ∧
          u (k + 1) = csPaperRawDualUpdate H ρ (x (k + 1)) (q (k + 1)) (u k) :=
  Iff.rfl

@[simp, grind =]
theorem isCsPaperRawAdmmTrajectory_iff {b : EuclideanSpace ℝ nD} {F : Matrix nD nX ℝ}
    {H : Matrix mQ nX ℝ} {ρ : ℝ} {x : ℕ → EuclideanSpace ℝ nX}
    {q u : ℕ → EuclideanSpace ℝ mQ} :
    IsCsPaperRawAdmmTrajectory b F H ρ x q u ↔
      ∀ k : ℕ,
        (Fᵀ * F + ρ • (Hᵀ * H)) *ᵥ (x (k + 1)).ofLp =
            Fᵀ *ᵥ b.ofLp + ρ • (Hᵀ *ᵥ (q k - u k).ofLp) ∧
          q (k + 1) =
            EuclideanSpace.softThreshold (1 / ρ) (WithLp.toLp 2 (H *ᵥ (x (k + 1)).ofLp) + u k) ∧
          u (k + 1) = csPaperRawDualUpdate H ρ (x (k + 1)) (q (k + 1)) (u k) :=
  Iff.rfl

end RawAdmmTrajectory

/-- Coupled split and scaled-dual `(q, u)` iterate sequence generated from `(0, 0)` on
`EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` for `(b, F, μ₁, μ₂, H₁, H₂, ρ) = (10, 1, 1, 1, 1, 1, 3)` under
`csPaperRawDualUpdate`. -/
noncomputable def csRawIterPair :
    ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) × EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)
  | 0 => (0, 0)
  | k + 1 =>
    let qu := csRawIterPair k
    let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
      csStackedMatrix 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let xNext : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦
      (10 + 3 * ((qu.1 (Sum.inl 0) - qu.2 (Sum.inl 0)) +
        (qu.1 (Sum.inr 0) - qu.2 (Sum.inr 0)))) / 7
    let qNext := EuclideanSpace.softThreshold (1 / 3) (WithLp.toLp 2 (H *ᵥ xNext.ofLp) + qu.2)
    let uNext := csPaperRawDualUpdate H 3 xNext qNext qu.2
    (qNext, uNext)

/-- Definitional formula for `csRawIterPair`. -/
theorem csRawIterPair_def (n : ℕ) :
    csRawIterPair n = match n with
      | 0 => (0, 0)
      | k + 1 =>
        let qu := csRawIterPair k
        let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
          csStackedMatrix 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        let xNext : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦
          (10 + 3 * ((qu.1 (Sum.inl 0) - qu.2 (Sum.inl 0)) +
            (qu.1 (Sum.inr 0) - qu.2 (Sum.inr 0)))) / 7
        let qNext := EuclideanSpace.softThreshold (1 / 3) (WithLp.toLp 2 (H *ᵥ xNext.ofLp) + qu.2)
        let uNext := csPaperRawDualUpdate H 3 xNext qNext qu.2
        (qNext, uNext) := by
  cases n <;> rfl

/-- Explicit split `q`-iterate sequence on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` generated from
`(q₀, u₀) = (0, 0)` for `(b, F, μ₁, μ₂, H₁, H₂, ρ) = (10, 1, 1, 1, 1, 1, 3)` under
`csPaperRawDualUpdate`. -/
noncomputable def csRawIterQ (k : ℕ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  (csRawIterPair k).1

/-- Definitional formula for `csRawIterQ`. -/
theorem csRawIterQ_def (k : ℕ) :
    csRawIterQ k = (csRawIterPair k).1 := rfl

/-- Explicit scaled-dual `u`-iterate sequence on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` generated from
`(q₀, u₀) = (0, 0)` for `(b, F, μ₁, μ₂, H₁, H₂, ρ) = (10, 1, 1, 1, 1, 1, 3)` under
`csPaperRawDualUpdate`. -/
noncomputable def csRawIterU (k : ℕ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  (csRawIterPair k).2

/-- Definitional formula for `csRawIterU`. -/
theorem csRawIterU_def (k : ℕ) :
    csRawIterU k = (csRawIterPair k).2 := rfl

/-- Explicit primal `x`-iterate sequence on `EuclideanSpace ℝ (Fin 1)` generated from `(q₀, u₀) =
(0, 0)` for `(b, F, μ₁, μ₂, H₁, H₂, ρ) = (10, 1, 1, 1, 1, 1, 3)` under `csPaperRawDualUpdate`. -/
noncomputable def csRawIterX : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => 0
  | k + 1 =>
    WithLp.toLp 2 fun _ ↦
      (10 + 3 * ((csRawIterQ k (Sum.inl 0) - csRawIterU k (Sum.inl 0)) +
        (csRawIterQ k (Sum.inr 0) - csRawIterU k (Sum.inr 0)))) / 7

/-- Definitional formula for `csRawIterX`. -/
theorem csRawIterX_def (n : ℕ) :
    csRawIterX n = match n with
      | 0 => 0
      | k + 1 =>
        WithLp.toLp 2 fun _ ↦
          (10 + 3 * ((csRawIterQ k (Sum.inl 0) - csRawIterU k (Sum.inl 0)) +
            (csRawIterQ k (Sum.inr 0) - csRawIterU k (Sum.inr 0)))) / 7 := by
  cases n <;> rfl

@[simp, grind =]
theorem csRawIterQ_zero : csRawIterQ 0 = 0 := rfl

@[simp, grind =]
theorem csRawIterU_zero : csRawIterU 0 = 0 := rfl

private lemma csStackedMatrix_fin1_mulVec (v : Fin 1 → ℝ) (s : Fin 1 ⊕ Fin 1) :
    (csStackedMatrix 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v) s =
      v 0 := by
  rcases s with i | i <;> fin_cases i
  · rw [csStackedMatrix_mulVec_inl, one_mul, Matrix.one_mulVec]; rfl
  · rw [csStackedMatrix_mulVec_inr, one_mul, Matrix.one_mulVec]; rfl

/-- The explicit iterate triple `(csRawIterX, csRawIterQ, csRawIterU)` starts at `(0, 0)` and
executes the normal-equation, soft-thresholding, and `csPaperRawDualUpdate` steps for
`(b, F, μ₁, μ₂, H₁, H₂, ρ) = (10, 1, 1, 1, 1, 1, 3)`. -/
theorem isCsPaperRawAdmmTrajectory_csRawIter :
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (10 : ℝ)
    let F : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; let H₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := csStackedMatrix 1 1 H₁ H₂
    csRawIterQ 0 = 0 ∧ csRawIterU 0 = 0 ∧
      IsCsPaperRawAdmmTrajectory b F H 3 csRawIterX csRawIterQ csRawIterU := by
  refine ⟨rfl, rfl, fun k ↦ ⟨?_, rfl, rfl⟩⟩
  ext i; rw [Fin.eq_zero i]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Matrix.transpose_apply, csStackedMatrix_inl,
    csStackedMatrix_inr, Matrix.one_apply_eq, mul_one, WithLp.ofLp_sub, Pi.sub_apply]
  rw [csRawIterX_def (k + 1)]; dsimp only; ring

private lemma rawAdmm_qu_symm
    {xRaw : ℕ → EuclideanSpace ℝ (Fin 1)} {qRaw uRaw : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    (hq0 : qRaw 0 = 0) (hu0 : uRaw 0 = 0)
    (htraj : IsCsPaperRawAdmmTrajectory (WithLp.toLp 2 fun _ ↦ (10 : ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (csStackedMatrix 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))
      3 xRaw qRaw uRaw) :
    ∀ (k : ℕ) (s : Fin 1 ⊕ Fin 1),
      qRaw k s = qRaw k (Sum.inl 0) ∧ uRaw k s = uRaw k (Sum.inl 0) := by
  intro k
  induction k with
  | zero => intro s; simp [hq0, hu0]
  | succ k ih =>
    obtain ⟨-, hq_step, hu_step⟩ := htraj k
    have hq_eq : ∀ s : Fin 1 ⊕ Fin 1, qRaw (k + 1) s =
        Real.softThreshold (1 / 3) ((xRaw (k + 1)) 0 + uRaw k (Sum.inl 0)) := fun s ↦ by
      rw [hq_step, EuclideanSpace.softThreshold_apply]
      simp only [WithLp.ofLp_add, Pi.add_apply, csStackedMatrix_fin1_mulVec, (ih s).2]
    intro s
    refine ⟨by rw [hq_eq s, hq_eq (Sum.inl 0)], ?_⟩
    rw [hu_step, csPaperRawDualUpdate_def]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, csStackedMatrix_fin1_mulVec, (ih s).2, hq_eq s, hq_eq (Sum.inl 0)]

private lemma rawAdmm_scalar_eqns
    {xRaw : ℕ → EuclideanSpace ℝ (Fin 1)} {qRaw uRaw : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    (hq0 : qRaw 0 = 0) (hu0 : uRaw 0 = 0)
    (htraj : IsCsPaperRawAdmmTrajectory (WithLp.toLp 2 fun _ : Fin 1 ↦ (10 : ℝ)) 1
      (csStackedMatrix 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))
      3 xRaw qRaw uRaw) (k : ℕ) :
    7 * (xRaw (k + 1)) 0 = 10 + 6 * (qRaw k (Sum.inl 0) - uRaw k (Sum.inl 0)) ∧
      qRaw (k + 1) (Sum.inl 0) =
        Real.softThreshold (1 / 3) ((xRaw (k + 1)) 0 + uRaw k (Sum.inl 0)) ∧
      uRaw (k + 1) (Sum.inl 0) =
        uRaw k (Sum.inl 0) + 3 * ((xRaw (k + 1)) 0 - qRaw (k + 1) (Sum.inl 0)) := by
  have hsymm := rawAdmm_qu_symm hq0 hu0 htraj k
  obtain ⟨hx_step, hq_step, hu_step⟩ := htraj k
  refine ⟨?_, ?_, ?_⟩
  · have hx0 := congr_fun hx_step 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Matrix.transpose_apply, csStackedMatrix_inl,
      csStackedMatrix_inr, Matrix.one_apply_eq, mul_one, WithLp.ofLp_sub, Pi.sub_apply] at hx0
    rw [(hsymm (Sum.inr 0)).1, (hsymm (Sum.inr 0)).2] at hx0; linarith
  · rw [hq_step, EuclideanSpace.softThreshold_apply]
    simp only [WithLp.ofLp_add, Pi.add_apply, csStackedMatrix_fin1_mulVec]
  · rw [hu_step, csPaperRawDualUpdate_def]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, csStackedMatrix_fin1_mulVec]

private lemma rawAdmm_u_growth
    {xRaw : ℕ → EuclideanSpace ℝ (Fin 1)} {qRaw uRaw : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    (hq0 : qRaw 0 = 0) (hu0 : uRaw 0 = 0)
    (htraj : IsCsPaperRawAdmmTrajectory (WithLp.toLp 2 fun _ : Fin 1 ↦ (10 : ℝ)) 1
      (csStackedMatrix 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))
      3 xRaw qRaw uRaw) :
    ∀ m : ℕ, (m : ℝ) + 3 ≤ |uRaw (m + 3) (Sum.inl 0)| := by
  have hstep_abs : ∀ k : ℕ, 2 * |uRaw k (Sum.inl 0)| - 1 ≤ |uRaw (k + 1) (Sum.inl 0)| := fun k ↦ by
    obtain ⟨-, hqk, huk⟩ := rawAdmm_scalar_eqns hq0 hu0 htraj k
    set y : ℝ := (xRaw (k + 1)) 0 + uRaw k (Sum.inl 0)
    have hbd := Real.abs_softThreshold_sub_self_le (by norm_num : (0 : ℝ) ≤ 1 / 3) y
    rw [← hqk, abs_sub_comm] at hbd
    obtain ⟨hlo, hhi⟩ := abs_le.mp hbd
    have hu_rew : uRaw (k + 1) (Sum.inl 0) =
        -2 * uRaw k (Sum.inl 0) + 3 * (y - qRaw (k + 1) (Sum.inl 0)) := by
      dsimp only [y] at huk ⊢; linarith
    rw [hu_rew]
    rcases le_total 0 (uRaw k (Sum.inl 0)) with hu_nn | hu_np
    · rw [abs_of_nonneg hu_nn]
      linarith [neg_le_abs (-2 * uRaw k (Sum.inl 0) + 3 * (y - qRaw (k + 1) (Sum.inl 0)))]
    · rw [abs_of_nonpos hu_np]
      linarith [le_abs_self (-2 * uRaw k (Sum.inl 0) + 3 * (y - qRaw (k + 1) (Sum.inl 0)))]
  have hu3 : uRaw 3 (Sum.inl 0) = 3 := by
    obtain ⟨hx0, hq0', hu0'⟩ := rawAdmm_scalar_eqns hq0 hu0 htraj 0
    obtain ⟨hx1, hq1', hu1'⟩ := rawAdmm_scalar_eqns hq0 hu0 htraj 1
    obtain ⟨hx2, hq2', hu2'⟩ := rawAdmm_scalar_eqns hq0 hu0 htraj 2
    have hq_z : qRaw 0 (Sum.inl 0) = 0 := by simp [hq0]
    have hu_z : uRaw 0 (Sum.inl 0) = 0 := by simp [hu0]
    rw [hq_z, hu_z] at hx0; rw [hu_z] at hq0' hu0'
    have hx1_val : (xRaw 1) 0 = 10 / 7 := by linarith
    rw [hx1_val, Real.softThreshold_of_ge (by norm_num) (by norm_num)] at hq0'
    have hq1_val : qRaw 1 (Sum.inl 0) = 23 / 21 := by linarith
    have hu1_val : uRaw 1 (Sum.inl 0) = 1 := by linarith
    rw [hq1_val, hu1_val] at hx1; rw [hu1_val] at hq1' hu1'
    have hx2_val : (xRaw 2) 0 = 74 / 49 := by linarith
    rw [hx2_val, Real.softThreshold_of_ge (by norm_num) (by norm_num)] at hq1'
    have hq2_val : qRaw 2 (Sum.inl 0) = 320 / 147 := by linarith
    have hu2_val : uRaw 2 (Sum.inl 0) = -1 := by linarith
    rw [hq2_val, hu2_val] at hx2; rw [hu2_val] at hq2' hu2'
    have hx3_val : (xRaw 3) 0 = 1424 / 343 := by linarith
    rw [hx3_val, Real.softThreshold_of_ge (by norm_num) (by norm_num)] at hq2'
    linarith
  intro m
  induction m with
  | zero => rw [hu3]; norm_num
  | succ m ih => have h := hstep_abs (m + 3); push_cast; linarith

/-- Any trajectory `(xRaw, qRaw, uRaw)` executing `IsCsPaperRawAdmmTrajectory` from `(q₀, u₀) =
(0, 0)` on `(b, F, μ₁, μ₂, H₁, H₂, ρ) = (10, 1, 1, 1, 1, 1, 3)` diverges and converges to no
point `xLim : EuclideanSpace ℝ (Fin 1)`. -/
theorem not_tendsto_of_isCsPaperRawAdmmTrajectory
    {xRaw : ℕ → EuclideanSpace ℝ (Fin 1)} {qRaw uRaw : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    (hq0 : qRaw 0 = 0) (hu0 : uRaw 0 = 0)
    (htraj : IsCsPaperRawAdmmTrajectory (WithLp.toLp 2 fun _ ↦ (10 : ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (csStackedMatrix 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))
      3 xRaw qRaw uRaw)
    (xLim : EuclideanSpace ℝ (Fin 1)) :
    ¬ Tendsto xRaw atTop (𝓝 xLim) := by
  intro htend
  have hcoord : Tendsto (fun k ↦ (xRaw k) 0) atTop (𝓝 (xLim 0)) :=
    ((continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp htend
  have hcomb : Tendsto (fun k ↦ 7 * (xRaw (k + 2)) 0 - 6 * (xRaw (k + 1)) 0) atTop
      (𝓝 (7 * xLim 0 - 6 * xLim 0)) :=
    ((hcoord.comp (tendsto_add_atTop_nat 2)).const_mul 7).sub
      ((hcoord.comp (tendsto_add_atTop_nat 1)).const_mul 6)
  rw [show 7 * xLim 0 - 6 * xLim 0 = xLim 0 by ring] at hcomb
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp <| hcomb.eventually
    (Ioo_mem_nhds (by linarith : xLim 0 - 1 < xLim 0) (by linarith : xLim 0 < xLim 0 + 1))
  let m : ℕ := max K (Nat.ceil |xLim 0| + 1)
  have hm_real : |xLim 0| + 1 ≤ (m : ℝ) := by
    have h2 : ((Nat.ceil |xLim 0| + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h2; linarith [Nat.le_ceil |xLim 0|]
  obtain ⟨hlo, hhi⟩ := hK (m + 3) (le_trans (le_max_left _ _) (Nat.le_add_right m 3))
  dsimp only at hlo hhi
  have habs_upper : |7 * (xRaw (m + 3 + 2)) 0 - 6 * (xRaw (m + 3 + 1)) 0| ≤ |xLim 0| + 1 :=
    abs_le.mpr ⟨by linarith [neg_le_abs (xLim 0)], by linarith [le_abs_self (xLim 0)]⟩
  obtain ⟨-, hqk, huk⟩ := rawAdmm_scalar_eqns hq0 hu0 htraj (m + 3)
  obtain ⟨hx_next, -, -⟩ := rawAdmm_scalar_eqns hq0 hu0 htraj (m + 3 + 1)
  set y : ℝ := (xRaw (m + 3 + 1)) 0 + uRaw (m + 3) (Sum.inl 0)
  set r : ℝ := y - qRaw (m + 3 + 1) (Sum.inl 0)
  have hr_bd : |r| ≤ 1 / 3 := by
    dsimp only [r]; rw [hqk, abs_sub_comm]; exact Real.abs_softThreshold_sub_self_le (by norm_num) y
  obtain ⟨hr_lo, hr_hi⟩ := abs_le.mp hr_bd
  have hrel : 7 * (xRaw (m + 3 + 2)) 0 - 6 * (xRaw (m + 3 + 1)) 0 =
      18 * uRaw (m + 3) (Sum.inl 0) + 10 - 24 * r := by dsimp only [r, y] at huk ⊢; linarith
  have hu_ge : (m : ℝ) + 3 ≤ |uRaw (m + 3) (Sum.inl 0)| := rawAdmm_u_growth hq0 hu0 htraj m
  have habs_lower : 18 * |uRaw (m + 3) (Sum.inl 0)| - 18 ≤
      |7 * (xRaw (m + 3 + 2)) 0 - 6 * (xRaw (m + 3 + 1)) 0| := by
    rw [hrel]
    rcases le_total 0 (uRaw (m + 3) (Sum.inl 0)) with hu_nn | hu_np
    · rw [abs_of_nonneg hu_nn]
      linarith [le_abs_self (18 * uRaw (m + 3) (Sum.inl 0) + 10 - 24 * r)]
    · rw [abs_of_nonpos hu_np]
      linarith [neg_le_abs (18 * uRaw (m + 3) (Sum.inl 0) + 10 - 24 * r)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma cs_fin1_normal_posDef :
    ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 +
      (3 : ℝ) • ((csStackedMatrix 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *
        csStackedMatrix 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosDef := by
  refine posDef_csNormalMatrix_of_mulVec_injective 1 (by norm_num) fun v₁ v₂ hv ↦ ?_
  ext i; fin_cases i
  have h0 := congr_fun hv (Sum.inl 0)
  rwa [csStackedMatrix_fin1_mulVec, csStackedMatrix_fin1_mulVec] at h0

private lemma cs_fin1_unique_minimizer :
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (10 : ℝ)
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (8 : ℝ)
    let M₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsMinOn (csObjective b M₁ 1 1 M₁ M₁) Set.univ xStar ∧
      ∀ x : EuclideanSpace ℝ (Fin 1),
        IsMinOn (csObjective b M₁ 1 1 M₁ M₁) Set.univ x ↔ x = xStar := by
  dsimp only
  set b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (10 : ℝ)
  set xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (8 : ℝ)
  set M₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have heval : ∀ x : EuclideanSpace ℝ (Fin 1),
      csObjective b M₁ 1 1 M₁ M₁ x = 18 + (1 / 2) * (x 0 - 8) ^ 2 + 2 * (|x 0| - x 0) := fun x ↦ by
    rw [csObjective_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, weightedL1_def,
      Fin.sum_univ_one]
    simp only [b, M₁, Matrix.one_mulVec, WithLp.ofLp_sub, Pi.sub_apply, one_mul]; ring
  have hxStar_val : csObjective b M₁ 1 1 M₁ M₁ xStar = 18 := by
    rw [heval xStar]; change 18 + (1 / 2) * ((8 : ℝ) - 8) ^ 2 + 2 * (|(8 : ℝ)| - 8) = 18
    rw [abs_of_nonneg (by norm_num)]; ring
  have hmin : IsMinOn (csObjective b M₁ 1 1 M₁ M₁) Set.univ xStar := by
    rw [isMinOn_univ_iff]; intro x; rw [hxStar_val, heval x]
    linarith [sq_nonneg (x 0 - 8), le_abs_self (x 0)]
  refine ⟨hmin, fun x ↦ ⟨fun hx_min ↦ ?_, fun h ↦ h ▸ hmin⟩⟩
  have hle := isMinOn_univ_iff.mp hx_min xStar
  rw [hxStar_val, heval x] at hle
  have hsq : (x 0 - 8) ^ 2 ≤ 0 := by linarith [le_abs_self (x 0)]
  have hx0 : x 0 = 8 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  ext i; fin_cases i; exact hx0

/-- Full compressed sensing ADMM divergence counterexample on `Fin 1`: with invertible `F = 1`,
nonzero data `b = 10`, positive weights `μ₁ = μ₂ = 1`, invertible transforms `H₁ = H₂ = 1`, and
`ρ = 3 > 0`, the normal-equations matrix is positive definite and `xStar = 8` is the unique global
minimizer of `csObjective`, yet the zero-initialized `csPaperRawDualUpdate` iterate sequence
`(csRawIterX, csRawIterQ, csRawIterU)` fails to converge to `xStar`. -/
theorem csPaperRawDualUpdate_divergence_counterexample :
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (10 : ℝ)
    let F : Matrix (Fin 1) (Fin 1) ℝ := 1; let μ₁ : ℝ := 1; let μ₂ : ℝ := 1
    let H₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; let H₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := csStackedMatrix μ₁ μ₂ H₁ H₂; let ρ : ℝ := 3
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (8 : ℝ)
    IsUnit F ∧ IsUnit H₁ ∧ IsUnit H₂ ∧ b ≠ 0 ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ 0 < ρ ∧
      (Fᵀ * F + ρ • (Hᵀ * H)).PosDef ∧
      IsMinOn (csObjective b F μ₁ μ₂ H₁ H₂) Set.univ xStar ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        IsMinOn (csObjective b F μ₁ μ₂ H₁ H₂) Set.univ x ↔ x = xStar) ∧
      csRawIterQ 0 = 0 ∧ csRawIterU 0 = 0 ∧
      IsCsPaperRawAdmmTrajectory b F H ρ csRawIterX csRawIterQ csRawIterU ∧
      ¬ Tendsto csRawIterX atTop (𝓝 xStar) := by
  dsimp only
  have hb_ne : (WithLp.toLp 2 fun _ : Fin 1 ↦ (10 : ℝ)) ≠ 0 := fun h0 ↦ by
    have hc : (WithLp.toLp 2 fun _ : Fin 1 ↦ (10 : ℝ)).ofLp 0 = 0 :=
      congr_fun (congr_arg WithLp.ofLp h0) 0
    norm_num at hc
  obtain ⟨hq0, hu0, htraj⟩ := isCsPaperRawAdmmTrajectory_csRawIter
  obtain ⟨hmin, huniq⟩ := cs_fin1_unique_minimizer
  exact ⟨isUnit_one, isUnit_one, isUnit_one, hb_ne, one_pos, one_pos, by norm_num,
    cs_fin1_normal_posDef, hmin, huniq, hq0, hu0, htraj,
    not_tendsto_of_isCsPaperRawAdmmTrajectory hq0 hu0 htraj _⟩

/-- Sharp repaired convergence on the identical compressed sensing problem
`(b, F, μ₁, μ₂, H₁, H₂, ρ) = (10, 1, 1, 1, 1, 1, 3)`: `(xStar, qStar, lamStar) = (8, [8; 8],
[1; 1])` is an `ADMM.IsAdmmSaddlePoint`, a zero-initialized `IsCsAdmmTrajectory` exists, and every
repaired unit-step scaled trajectory `IsCsAdmmTrajectory b F H ρ x q u` satisfies the global
$O(1/N)$ ergodic convergence rate on `csObjective`. -/
theorem csPaperRawDualUpdate_repaired_convergence :
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (10 : ℝ)
    let F : Matrix (Fin 1) (Fin 1) ℝ := 1; let μ₁ : ℝ := 1; let μ₂ : ℝ := 1
    let H₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; let H₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := csStackedMatrix μ₁ μ₂ H₁ H₂; let ρ : ℝ := 3
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (8 : ℝ)
    let qStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 fun _ ↦ (8 : ℝ)
    let lamStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    ADMM.IsAdmmSaddlePoint
        (fun y ↦ (((1 / 2) * ‖b - WithLp.toLp 2 (F *ᵥ y.ofLp)‖ ^ 2 : ℝ) : EReal))
        (fun w ↦ (weightedL1 1 w : EReal))
        (Matrix.toEuclideanLin H).toContinuousLinearMap
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
        0 xStar qStar lamStar ∧
      (∃ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (q u : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
        x 0 = 0 ∧ q 0 = 0 ∧ u 0 = 0 ∧ IsCsAdmmTrajectory b F H ρ x q u) ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (q u : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
        IsCsAdmmTrajectory b F H ρ x q u →
        ∀ {N : ℕ}, 0 < N →
          let D₀ : ℝ := (1 / (2 * ρ)) * ‖ρ • u 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖q 0 - qStar‖ ^ 2
          let D₀Plus : ℝ :=
            (1 / (2 * ρ)) * (‖ρ • u 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖q 0 - qStar‖ ^ 2
          let xBar : EuclideanSpace ℝ (Fin 1) := ADMM.ergodicAvg x N
          0 ≤ csObjective b F μ₁ μ₂ H₁ H₂ xBar - csObjective b F μ₁ μ₂ H₁ H₂ xStar ∧
            csObjective b F μ₁ μ₂ H₁ H₂ xBar - csObjective b F μ₁ μ₂ H₁ H₂ xStar ≤
              (D₀ + (‖lamStar‖ + Real.sqrt (Fintype.card (Fin 1 ⊕ Fin 1) : ℝ)) * D₀Plus) /
                (N : ℝ) := by
  dsimp only
  set b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (10 : ℝ)
  set H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    csStackedMatrix 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  set xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (8 : ℝ)
  set qStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 fun _ ↦ (8 : ℝ)
  set lamStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hfeas : (Matrix.toEuclideanLin H).toContinuousLinearMap xStar +
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) qStar = 0 := by
    ext s; simp [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, H,
      csStackedMatrix_fin1_mulVec, xStar, qStar]
  have hsad : ADMM.IsAdmmSaddlePoint
      (fun y ↦ (((1 / 2) * ‖b - WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y.ofLp)‖ ^ 2 : ℝ) :
        EReal))
      (fun w ↦ (weightedL1 1 w : EReal))
      (Matrix.toEuclideanLin H).toContinuousLinearMap
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
      0 xStar qStar lamStar := by
    refine ⟨fun lam ↦ by simp [ADMM.admmLagrangian_of_feasible _ _ hfeas], fun y w ↦ ?_⟩
    rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_def]
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, neg_apply, ContinuousLinearMap.id_apply, sub_zero]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, weightedL1_def,
      weightedL1_def, one_mul, one_mul, Fintype.sum_sum_type, Fintype.sum_sum_type,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]
    simp only [Fin.sum_univ_one, Matrix.one_mulVec, b, xStar, qStar, lamStar, H, WithLp.ofLp_sub,
      WithLp.ofLp_add, WithLp.ofLp_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      csStackedMatrix_fin1_mulVec, star_trivial]
    rw [show |(8 : ℝ)| = 8 by norm_num]
    nlinarith [le_abs_self (w.ofLp (Sum.inl 0)), le_abs_self (w.ofLp (Sum.inr 0)),
      sq_nonneg (y.ofLp 0 - 8)]
  refine ⟨hsad, exists_isCsAdmmTrajectory b cs_fin1_normal_posDef 0 0 0,
    fun x q u htraj N hN ↦ ?_⟩
  have hrate := csAdmm_stacked_csObjective_ergodic_rate zero_le_one zero_le_one
    (by norm_num : (0 : ℝ) < 3) htraj hsad hN
  exact ⟨hrate.2.1, hrate.2.2⟩


/-! ### 4. Spatiotemporal Dictionary Intermediate Matrix Transpose Discrepancy and Repair -/


/-- Concrete invertible `2 × 2` complex spatiotemporal dictionaries `S, Z, E : Matrix (Fin 2)
(Fin 2) ℂ` for which `S * Z` is non-symmetric: under the ansatz `X = S * Z * Eᵀ`, setting
`ΞRaw := S * Z` violates both `Xᵀ = E * ΞRaw` and `X = ΞRawᵀ * Eᵀ`, whereas the transposed
intermediate coefficient matrix `Ξ := (S * Z)ᵀ` reconciles `X = S * (Z * Eᵀ)`, `Xᵀ = E * Ξ`, and
`X = Ξᵀ * Eᵀ`. -/
theorem exists_invertible_spatiotemporal_transpose_counterexample :
    ∃ S Z E : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit S ∧ IsUnit Z ∧ IsUnit E ∧ (S * Z)ᵀ ≠ S * Z ∧
        let X : Matrix (Fin 2) (Fin 2) ℂ := S * Z * Eᵀ
        let Ω : Matrix (Fin 2) (Fin 2) ℂ := Z * Eᵀ
        let ΞRaw : Matrix (Fin 2) (Fin 2) ℂ := S * Z
        let Ξ : Matrix (Fin 2) (Fin 2) ℂ := (S * Z)ᵀ
        Xᵀ ≠ E * ΞRaw ∧ X ≠ ΞRawᵀ * Eᵀ ∧
          X = S * Ω ∧ Xᵀ = E * Ξ ∧ X = Ξᵀ * Eᵀ := by
  let S : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  let SInv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
  let Z : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  let ZInv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 / 2 : ℂ) else if i = 1 ∧ j = 1 then 1 else 0
  let E : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if j ≤ i then 1 else 0
  let EInv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hS : IsUnit S := ⟨⟨S, SInv,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [S, SInv, Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [S, SInv, Matrix.mul_apply]⟩, rfl⟩
  have hZ : IsUnit Z := ⟨⟨Z, ZInv,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Z, ZInv, Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Z, ZInv, Matrix.mul_apply]⟩, rfl⟩
  have hE : IsUnit E := ⟨⟨E, EInv,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [E, EInv, Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [E, EInv, Matrix.mul_apply]⟩, rfl⟩
  have hSZ_nonsymm : (S * Z)ᵀ ≠ S * Z := fun hsymm ↦ by
    have h01 := congr_fun (congr_fun hsymm 0) 1; simp [S, Z, Matrix.mul_apply] at h01
  have hXT_ne : (S * Z * Eᵀ)ᵀ ≠ E * (S * Z) := fun heq ↦ by
    have h01 := congr_fun (congr_fun heq 0) 1; simp [S, Z, E, Matrix.mul_apply] at h01
  have hX_ne : S * Z * Eᵀ ≠ (S * Z)ᵀ * Eᵀ := fun heq ↦
    hXT_ne ((transpose_eq_mul_iff_eq_transpose_mul_transpose (S * Z * Eᵀ) E (S * Z)).mpr heq)
  obtain ⟨hΩ, hΞ1, hΞ2⟩ := spatiotemporal_ansatz_reconcile S E Z rfl
  exact ⟨S, Z, E, hS, hZ, hE, hSZ_nonsymm, hXT_ne, hX_ne, hΩ, hΞ1, hΞ2⟩

end Papers.arxiv_2602_18593
