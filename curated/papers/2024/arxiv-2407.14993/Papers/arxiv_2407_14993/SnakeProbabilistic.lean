module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14993.SnakeDeterministic
public import Papers.arxiv_2407_14993.SnakeSchedule

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Probabilistic Lower Bounds in the Snake Model

This module formalizes under standard Lean axioms the detailed and consolidated probabilistic
minimax lower bounds in the snake model (`arXiv:2407.14993v1`, Section 4.2 and Appendix D.2):

1. **Deterministic fallback and scale-rate helpers**: when the master-theorem radius would fall
   below `δ`, `snake_det_fallback_{pt, sup, lp}` combines `snake_deterministic_details_uniform` at
   `δ / 4` with `trajectoryTube_mono_time` and `MasterTheorem` deterministic reductions, cleanly
   closing the `r < δ` regime.
2. **Detailed probabilistic lower bounds (`snake_probabilistic_details_{pointwise, sup, lp}`)**:
   repaired Theorem D.3 for pointwise, supremum (with `max 1 (Cnoise⁻¹ ^ 4)`, explicit `M / log M`
   upper condition, and `max C₀ (C₀⁻¹ ^ 2)` log-equivalence bound), and $L^p([0, 1]^d)$ (with
   leading `Lβ` factor) losses.
3. **Consolidated probabilistic snake lower bound (`snake_probabilistic`)**: Theorem 4.7 with a
   single constant `C > 0` covering all three losses simultaneously.

## Source correspondence

* Theorem D.3 (`\label{thm:snake:probabilistic:details}`, `sec_app_snake.tex`, lines 162–230) —
  `snake_probabilistic_details_pointwise`, `snake_probabilistic_details_sup`,
  `snake_probabilistic_details_lp`.
* Theorem 4.7 (`\label{thm:snake:probabilistic}`, `sec_snake.tex`, lines 128–153) —
  `snake_probabilistic`.

## Formalization Notes

1. In `sec_app_snake.tex` (line 361), the proof of Theorem D.3 bounds the number of projected grid
   trajectories meeting a ball of radius `r` by `m * r^d`, which fails when `r < δ`. Splitting on
   `B_eff ≤ δ^(-γ)` vs. `δ^(-γ) < B_eff` and invoking `snake_deterministic_details_uniform` at
   `δ / 4` in the latter branch proves the full theorem (`snake_probabilistic_details_*`).
2. In Theorem D.3(ii) (`sec_app_snake.tex`, line 209), the text inherits `max(1, C_noise^4)` for
   `max(1, C_noise^{-4})`, omits the `(log M_rate)⁻¹` denominator in the upper radius bound, and
   uses `C₀⁻¹` instead of `C₀⁻¹ ^ 2`. Refuted in `SnakeProbabilisticErrata.lean`.
3. In Theorem D.3(iii) (`sec_app_snake.tex`, line 221), the factor `L_β` is omitted from `C_1`.
   Refuted in `SnakeProbabilisticErrata.lean`.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal BigOperators Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev VF (d : ℕ) := Euc d → Euc d

/-! ### 1. Algebraic rate and deterministic-fallback helpers -/

private lemma snake_master_cond_lo {d n : ℕ} {β A K_a Cnoise C₀ Ccvrtm L0 δ Tsum : ℝ}
    (hA : 0 < A) (hCnoise : 0 < Cnoise) (hC₀ : 0 < C₀) (hCcvrtm : 0 < Ccvrtm)
    (hL0 : 0 < L0) (hδ : 0 < δ) (hTsum : 0 < Tsum) (hn : 0 < n)
    (hcond : (A * K_a / (2 : ℝ) ^ (2 * (β + 1) + (d : ℝ))) * Cnoise * C₀ *
        δ ^ (-((d - 1 : ℕ) : ℝ)) ≤
      (Ccvrtm / L0) ^ (2 * (β + 1) + (d : ℝ)) * ((n : ℝ) / Tsum) ^ (2 * β + (d : ℝ) + 1)) :
    A * Cnoise * (K_a * C₀ * Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ)) ≤
      ((1 / 2 : ℝ) * Ccvrtm⁻¹ * L0 * Tsum / (n : ℝ)) ^ (-(2 * (β + 1) + (d : ℝ))) := by
  let γ : ℝ := 2 * (β + 1) + (d : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2γ_pos : (0 : ℝ) < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos two_pos γ
  have hrhs_eq : ((1 / 2 : ℝ) * Ccvrtm⁻¹ * L0 * Tsum / (n : ℝ)) ^ (-γ) =
      (2 : ℝ) ^ γ * (Ccvrtm / L0) ^ γ * ((n : ℝ) / Tsum) ^ (2 * β + (d : ℝ) + 1) *
        ((n : ℝ) / Tsum) := by
    have hbase : (1 / 2 : ℝ) * Ccvrtm⁻¹ * L0 * Tsum / (n : ℝ) =
        (2 * (Ccvrtm / L0) * ((n : ℝ) / Tsum))⁻¹ := by
      field_simp [hCcvrtm.ne', hL0.ne', hTsum.ne', hn_pos.ne']
    rw [hbase, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
      Real.mul_rpow (mul_nonneg zero_le_two (div_pos hCcvrtm hL0).le) (by positivity),
      Real.mul_rpow zero_le_two (div_pos hCcvrtm hL0).le,
      show γ = (2 * β + (d : ℝ) + 1) + 1 by dsimp [γ]; ring,
      Real.rpow_add (div_pos hn_pos hTsum), Real.rpow_one]
    ring
  change _ ≤ ((1 / 2 : ℝ) * Ccvrtm⁻¹ * L0 * Tsum / (n : ℝ)) ^ (-γ)
  rw [hrhs_eq]
  have hcond' : (A * K_a / (2 : ℝ) ^ γ) * Cnoise * C₀ * δ ^ (-((d - 1 : ℕ) : ℝ)) ≤
      (Ccvrtm / L0) ^ γ * ((n : ℝ) / Tsum) ^ (2 * β + (d : ℝ) + 1) := hcond
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcond' h2γ_pos.le) (div_pos hn_pos hTsum).le
  refine le_trans (le_of_eq ?_) (hmul.trans_eq (by ring))
  field_simp [hTsum.ne', h2γ_pos.ne']

private lemma snake_master_cond_hi {B A K_a Cnoise C₀ M_rate : ℝ} (hA : 0 < A) (hK_a : 0 < K_a)
    (hCnoise : 0 < Cnoise) (hC₀ : 0 < C₀) (hcond : (B / (A * K_a)) * Cnoise⁻¹ * C₀⁻¹ ≤ M_rate) :
    B ≤ A * Cnoise * (K_a * C₀ * M_rate) := by
  have hmul := mul_le_mul_of_nonneg_left hcond (by positivity : 0 ≤ A * K_a * Cnoise * C₀)
  have hlhs : (A * K_a * Cnoise * C₀) * ((B / (A * K_a)) * Cnoise⁻¹ * C₀⁻¹) = B := by
    field_simp [hA.ne', hK_a.ne', hCnoise.ne', hC₀.ne']
  linarith [show (A * K_a * Cnoise * C₀) * M_rate = A * Cnoise * (K_a * C₀ * M_rate) by ring]

private lemma snake_det_fallback_pair {d n : ℕ} (hd : 2 ≤ d) {β : ℝ}
    {c₁ : ℝ} {c₂ : ℝ → ℝ}
    (hdet : ∀ {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ}, 0 < Lβ →
      (∀ k, (3 : ℝ) ^ (strictFloorNat β + 1) * Lβ ≤ L k) →
      ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 (Real.sqrt d / 4) → ∀ x₀ : Euc d,
        let m : ℕ := (1 + ⌈Real.sqrt d / (2 * δ)⌉₊) ^ (d - 1)
        let T : Fin m → ℝ := fun _ ↦ (L 0)⁻¹
        let Tsum : ℝ := (m : ℝ) / L 0
        ∃ (xInit : Fin m → Euc d), ∃ f₀ ∈ odeSmoothClass d β L Lβ, ∃ f₁ ∈ odeSmoothClass d β L Lβ,
          (⟨m, f₀, xInit, T⟩ : TrajectoryFamily d) ∈ snakeParamClass d β L Lβ δ Tsum ∧
          (⟨m, f₁, xInit, T⟩ : TrajectoryFamily d) ∈ snakeParamClass d β L Lβ δ Tsum ∧
          (∀ (j : Fin m) (t : ℝ), odeFlow f₀ (xInit j) t = odeFlow f₁ (xInit j) t) ∧
          c₁ * Lβ * δ ^ β ≤ ‖f₀ x₀ - f₁ x₀‖ ∧
          ∀ {p : ℝ}, 1 ≤ p →
            ENNReal.ofReal (c₂ p * Lβ * δ ^ β) ≤ euclideanLpLoss (unitCube d) p f₀ f₁)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ δ Tsum : ℝ} (hLβ : 0 < Lβ)
    (hL_ge : ∀ k, snakeC_rmax β * Lβ ≤ L k) (hδ : 0 < δ) (hδ_sq : δ ≤ Real.sqrt d)
    (hTsum_ge : (4 * Real.sqrt d) ^ (d - 1) * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum)
    {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
    {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
    (x₀ : Euc d) :
    ∃ (m : ℕ) (xInit : Fin m → Euc d) (T : Fin m → ℝ) (f₀ f₁ : VF d),
      (⟨m, f₀, xInit, T⟩ : TrajectoryFamily d) ∈ snakeParamClass d β L Lβ δ Tsum ∧
      (⟨m, f₁, xInit, T⟩ : TrajectoryFamily d) ∈ snakeParamClass d β L Lβ δ Tsum ∧
      (∀ k : Fin n, snakeObs n nObs t ⟨m, f₀, xInit, T⟩ k =
        snakeObs n nObs t ⟨m, f₁, xInit, T⟩ k) ∧
      (c₁ / (4 : ℝ) ^ β) * Lβ * δ ^ β ≤ ‖f₀ x₀ - f₁ x₀‖ ∧
      ∀ {p : ℝ}, 1 ≤ p →
        ENNReal.ofReal ((c₂ p / (4 : ℝ) ^ β) * Lβ * δ ^ β) ≤
          euclideanLpLoss (unitCube d) p f₀ f₁ := by
  have hL_ge3 : ∀ k, (3 : ℝ) ^ (strictFloorNat β + 1) * Lβ ≤ L k := fun k ↦ by
    have h1 := hL_ge k; rw [snakeC_rmax_def] at h1
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (strictFloorNat β + 1)]
  have hL0 : 0 < L 0 := lt_of_lt_of_le (mul_pos (snakeC_rmax_pos β) hLβ) (hL_ge 0)
  have hδ4_pos : 0 < δ / 4 := by linarith
  have hδ4_le : δ / 4 ≤ Real.sqrt d / 4 := div_le_div_of_nonneg_right hδ_sq (by norm_num)
  obtain ⟨xInit, f₀, hf₀, f₁, hf₁, hθ₀, hθ₁, hflow, hpt, hlp⟩ :=
    hdet hLβ hL_ge3 ⟨hδ4_pos, hδ4_le⟩ x₀
  let m : ℕ := (1 + ⌈Real.sqrt d / (2 * (δ / 4))⌉₊) ^ (d - 1)
  have hm_pos : 0 < m := pow_pos (Nat.add_pos_left zero_lt_one _) (d - 1)
  have hm_div_le : (m : ℝ) / L 0 ≤ Tsum := by
    have h1_le : 1 ≤ Real.sqrt d * δ⁻¹ := by
      rw [← div_eq_mul_inv]; exact (one_le_div hδ).mpr hδ_sq
    have hceil_base : ((1 + ⌈Real.sqrt d / (2 * (δ / 4))⌉₊ : ℕ) : ℝ) ≤ 4 * Real.sqrt d * δ⁻¹ := by
      have hdiv_eq : Real.sqrt d / (2 * (δ / 4)) = 2 * Real.sqrt d * δ⁻¹ := by ring
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt d / (2 * (δ / 4)))).le
      rw [hdiv_eq] at hceil ⊢
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hm_le : (m : ℝ) ≤ (4 * Real.sqrt d) ^ (d - 1) * δ ^ (-((d - 1 : ℕ) : ℝ)) := by
      calc (m : ℝ) = ((1 + ⌈Real.sqrt d / (2 * (δ / 4))⌉₊ : ℕ) : ℝ) ^ (d - 1) := by
            push_cast [m]; rfl
        _ ≤ (4 * Real.sqrt d * δ⁻¹) ^ (d - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_base _
        _ = (4 * Real.sqrt d) ^ (d - 1) * δ ^ (-((d - 1 : ℕ) : ℝ)) := by
            rw [mul_pow, inv_pow, ← Real.rpow_natCast δ (d - 1), ← Real.rpow_neg hδ.le]
    calc (m : ℝ) / L 0 = (m : ℝ) * (L 0)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((4 * Real.sqrt d) ^ (d - 1) * δ ^ (-((d - 1 : ℕ) : ℝ))) * (L 0)⁻¹ :=
          mul_le_mul_of_nonneg_right hm_le (inv_pos.mpr hL0).le
      _ ≤ Tsum := hTsum_ge
  let j₀ : Fin m := ⟨0, hm_pos⟩
  let T_ext : Fin m → ℝ := fun j ↦
    if j = j₀ then Tsum - ((m - 1 : ℕ) : ℝ) * (L 0)⁻¹ else (L 0)⁻¹
  have hT_ge : ∀ j : Fin m, (L 0)⁻¹ ≤ T_ext j := fun j ↦ by
    dsimp only [T_ext]; split_ifs
    · have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_pos
      linarith [show ((m - 1 : ℕ) : ℝ) * (L 0)⁻¹ + (L 0)⁻¹ = (m : ℝ) / L 0 by
        rw [div_eq_mul_inv, ← hm1]; ring]
    · exact le_rfl
  have hT_pos : ∀ j : Fin m, 0 < T_ext j := fun j ↦ (inv_pos.mpr hL0).trans_le (hT_ge j)
  have hT_sum : ∑ j : Fin m, T_ext j = Tsum := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have herase : ∑ j ∈ Finset.univ.erase j₀, T_ext j = ((m - 1 : ℕ) : ℝ) * (L 0)⁻¹ := by
      have hcongr : ∑ j ∈ Finset.univ.erase j₀, T_ext j = ∑ _ ∈ Finset.univ.erase j₀, (L 0)⁻¹ :=
        Finset.sum_congr rfl fun j hj ↦ by simp [T_ext, Finset.ne_of_mem_erase hj]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        nsmul_eq_mul]
    have hj₀_val : T_ext j₀ = Tsum - ((m - 1 : ℕ) : ℝ) * (L 0)⁻¹ := by simp [T_ext]
    rw [hj₀_val, herase]; ring
  have htube_lift : ∀ {f : VF d},
      tubeDist (unitCube d) f xInit (fun _ ↦ (L 0)⁻¹) ≤ ENNReal.ofReal (δ / 4) →
      tubeDist (unitCube d) f xInit T_ext ≤ ENNReal.ofReal δ := fun {f} hle ↦ by
    rw [tubeDist_le_ofReal_iff hδ4_pos.le] at hle
    rw [tubeDist_le_ofReal_iff hδ.le]
    intro δ' hδ'
    exact (hle δ' (by linarith)).trans
      (Set.iUnion_mono fun j ↦ trajectoryTube_mono_time (hT_ge j))
  rcases mem_snakeParamClass_iff.mp hθ₀ with ⟨_, _, _, _, htube₀⟩
  rcases mem_snakeParamClass_iff.mp hθ₁ with ⟨_, _, _, _, htube₁⟩
  have hdiv_pow : (δ / 4) ^ β = δ ^ β / (4 : ℝ) ^ β := Real.div_rpow hδ.le (by norm_num) β
  refine ⟨m, xInit, T_ext, f₀, f₁,
    mem_snakeParamClass_iff.mpr ⟨hm_pos, hf₀, hT_pos, hT_sum, htube_lift htube₀⟩,
    mem_snakeParamClass_iff.mpr ⟨hm_pos, hf₁, hT_pos, hT_sum, htube_lift htube₁⟩,
    fun k ↦ snakeObs_congr_of_flow (t := t) hflow k, ?_, fun {p} hp ↦ ?_⟩
  · refine le_trans (le_of_eq ?_) hpt; rw [hdiv_pow]; ring
  · refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (hlp hp); rw [hdiv_pow]; ring

private lemma snake_rpow_le_delta_pow {B δ β γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hB : δ ^ (-γ) < B) : B ^ (-(β / γ)) ≤ δ ^ β := by
  have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hδ (-γ)) hB.le
    (neg_nonpos.mpr (div_nonneg hβ hγ.le))
  rwa [← Real.rpow_mul hδ.le, show -γ * -(β / γ) = β by field_simp [hγ.ne']] at h

private lemma le_rhoMinus_rpow_neg {δ ρTime γ : ℝ}
    {B : ℝ} (h1 : B ≤ δ ^ (-γ)) (h2 : B ≤ ρTime ^ (-γ)) :
    B ≤ (max δ ρTime) ^ (-γ) := by
  rcases le_total δ ρTime with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private lemma minimax_target_mono_gen {Obs Est Param : Type*} [MeasurableSpace Obs]
    [Nonempty Est] {Θ₁ Θ₂ : Set Param} (hΘ₁ : Θ₁.Nonempty) (hsub : Θ₁ ⊆ Θ₂)
    (P : Param → Measure Obs) (hP : ∀ θ ∈ Θ₂, IsProbabilityMeasure (P θ))
    (fTarget : Param → Est) (loss : Est → Est → ℝ≥0∞)
    {c₀ c₁ c₂ r₁ r₂ : ℝ} (hc₁ : 0 < c₁) (hc_le : c₁ * c₀ ≤ c₂) (hr : r₂ ≤ c₁ * r₁) :
    (⨅ fHat : Obs → Est, ⨆ θ : Θ₁,
        (P θ.1).real {y | ENNReal.ofReal r₁ ≤ ENNReal.ofReal c₀ * loss (fHat y) (fTarget θ.1)}) ≤
      ⨅ fHat : Obs → Est, ⨆ θ : Θ₂,
        (P θ.1).real {y | ENNReal.ofReal r₂ ≤ ENNReal.ofReal c₂ * loss (fHat y) (fTarget θ.1)} := by
  have : Nonempty Θ₁ := hΘ₁.to_subtype
  have hb1 : BddBelow (Set.range fun g : Obs → Est ↦
      ⨆ θ : Θ₁, (P θ.1).real
        {y | ENNReal.ofReal r₁ ≤ ENNReal.ofReal c₀ * loss (g y) (fTarget θ.1)}) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
  refine le_ciInf fun fHat ↦ (ciInf_le hb1 fHat).trans (ciSup_le fun θ ↦ ?_)
  have hb2 : BddAbove (Set.range fun θ' : Θ₂ ↦
      (P θ'.1).real {y | ENNReal.ofReal r₂ ≤ ENNReal.ofReal c₂ * loss (fHat y) (fTarget θ'.1)}) :=
    ⟨1, by rintro _ ⟨θ', rfl⟩; have := hP θ'.1 θ'.2
           exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have := hP θ.1 (hsub θ.2)
  refine (measureReal_mono fun y hy ↦ ?_).trans (le_ciSup hb2 ⟨θ.1, hsub θ.2⟩)
  exact (ENNReal.ofReal_le_ofReal hr).trans ((ENNReal.ofReal_mul hc₁.le).le.trans
    ((mul_le_mul_right hy (ENNReal.ofReal c₁)).trans ((by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc₁.le] : _ =
        ENNReal.ofReal (c₁ * c₀) * loss (fHat y) (fTarget θ.1)).trans_le
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc_le) _))))

private lemma minimax_target_mono {Obs Est Param : Type*} [MeasurableSpace Obs]
    [Nonempty Est] {Θ₁ Θ₂ : Set Param} (hΘ₁ : Θ₁.Nonempty) (hsub : Θ₁ ⊆ Θ₂)
    (P : Param → Measure Obs) (hP : ∀ θ ∈ Θ₂, IsProbabilityMeasure (P θ))
    (fTarget : Param → Est) (loss : Est → Est → ℝ≥0∞)
    {c₁ c₂ r₁ r₂ : ℝ} (hc : 0 < c₁) (hc_le : c₁ ≤ c₂) (hr : r₂ ≤ c₁ * r₁) :
    (⨅ fHat : Obs → Est, ⨆ θ : Θ₁,
        (P θ.1).real {y | ENNReal.ofReal r₁ ≤ loss (fHat y) (fTarget θ.1)}) ≤
      ⨅ fHat : Obs → Est, ⨆ θ : Θ₂,
        (P θ.1).real {y | ENNReal.ofReal r₂ ≤ ENNReal.ofReal c₂ * loss (fHat y) (fTarget θ.1)} := by
  have h := minimax_target_mono_gen hΘ₁ hsub P hP fTarget loss (c₀ := 1) (c₂ := c₂) hc
    ((mul_one c₁).trans_le hc_le) hr
  simpa only [ENNReal.ofReal_one, one_mul] using h

private lemma minimax_target_mono_one {Obs Est Param : Type*} [MeasurableSpace Obs]
    [Nonempty Est] {Θ : Set Param} (hΘ : Θ.Nonempty) (P : Param → Measure Obs)
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (fTarget : Param → Est) (loss : Est → Est → ℝ≥0∞)
    {r₁ r₂ : ℝ} (hr : r₂ ≤ r₁) :
    (⨅ fHat : Obs → Est, ⨆ θ : Θ,
        (P θ.1).real {y | ENNReal.ofReal r₁ ≤ loss (fHat y) (fTarget θ.1)}) ≤
      ⨅ fHat : Obs → Est, ⨆ θ : Θ,
        (P θ.1).real {y | ENNReal.ofReal r₂ ≤ loss (fHat y) (fTarget θ.1)} := by
  have h := minimax_target_mono_gen hΘ Subset.rfl P hP fTarget loss (c₀ := 1) (c₁ := 1) (c₂ := 1)
    one_pos (mul_one (1 : ℝ)).le (by simpa using hr)
  simpa only [ENNReal.ofReal_one, one_mul] using h

private def snakeC_Tsum_det {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : ℝ :=
  max (snakeC_Tsum hd hβ) ((4 * Real.sqrt d) ^ (d - 1))

private lemma snakeC_Tsum_det_pos {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    0 < snakeC_Tsum_det hd hβ :=
  lt_of_lt_of_le (snakeC_Tsum_pos hd hβ) (le_max_left _ _)

private lemma snake_details_setup {d n : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) (hn : 0 < n)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Cnoise Ccvrtm δ Tsum : ℝ}
    {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
    {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hLβ : 0 < Lβ) (hL_ge : ∀ k, snakeC_rmax β * Lβ ≤ L k) (hδ : 0 < δ)
    (hTsum_ge : snakeC_Tsum_det hd hβ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum)
    (hNoise : HasNoiseKLBound P Cnoise) (hSched : HasSnakeSchedule n Tsum Ccvrtm nObs t)
    (C₀ M_rate : ℝ) (hC₀_def : C₀ = Ccvrtm * Lβ ^ 2 * (L 0)⁻¹ ^ 3)
    (hM_def : M_rate = Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ)) :
    0 < Cnoise ∧ 0 < Ccvrtm ∧ 0 < L 0 ∧
      snakeC_Tsum hd hβ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum ∧
      (4 * Real.sqrt d) ^ (d - 1) * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum ∧
      0 < Tsum ∧ 0 < C₀ ∧ 0 < M_rate ∧ 0 < snakeK_a hd hβ * C₀ * M_rate := by
  subst hC₀_def hM_def
  have hCnoise : 0 < Cnoise := hNoise.pos
  have hCcvrtm : 0 < Ccvrtm := hSched.pos
  have hL0 : 0 < L 0 := lt_of_lt_of_le (mul_pos (snakeC_rmax_pos β) hLβ) (hL_ge 0)
  have hTsum_cov : snakeC_Tsum hd hβ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hδ.le _)) (inv_pos.mpr hL0).le).trans hTsum_ge
  have hTsum_det : (4 * Real.sqrt d) ^ (d - 1) * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hδ.le _)) (inv_pos.mpr hL0).le).trans hTsum_ge
  have hTsum_pos : 0 < Tsum := lt_of_lt_of_le (by
    have := snakeC_Tsum_pos hd hβ; positivity) hTsum_cov
  have hC₀_pos : 0 < Ccvrtm * Lβ ^ 2 * (L 0)⁻¹ ^ 3 := by positivity
  have hM_pos : 0 < Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) := by
    have := Nat.cast_pos (α := ℝ).mpr hn; positivity
  have ha_n : 0 < snakeK_a hd hβ * (Ccvrtm * Lβ ^ 2 * (L 0)⁻¹ ^ 3) *
      (Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ)) := by
    have := snakeK_a_pos hd hβ; positivity
  exact ⟨hCnoise, hCcvrtm, hL0, hTsum_cov, hTsum_det, hTsum_pos, hC₀_pos, hM_pos, ha_n⟩

private lemma snake_pulse_branch_hyps {d n : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) (hn : 0 < n)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Ccvrtm δ Tsum B : ℝ}
    (hLβ : 0 < Lβ) (hL_ge : ∀ k, snakeC_rmax β * Lβ ≤ L k) (hδ : 0 < δ) (hδ_sq : δ ≤ Real.sqrt d)
    (hTsum_cov : snakeC_Tsum hd hβ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum)
    {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
    {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
    (hSched : HasSnakeSchedule n Tsum Ccvrtm nObs t)
    (hB_δ : B ≤ δ ^ (-(2 * (β + 1) + (d : ℝ))))
    (hB_time : B ≤ ((1 / 2 : ℝ) * Ccvrtm⁻¹ * L 0 * Tsum / (n : ℝ)) ^ (-(2 * (β + 1) + (d : ℝ)))) :
    let C_cov := snakeCovConst hd hβ
    let N := ⌈C_cov * δ⁻¹⌉₊
    let m := (N + 1) ^ (d - 1)
    let hm_pos : 0 < m := pow_pos (Nat.add_pos_right N zero_lt_one) (d - 1)
    let xInit := pulseCoveringGrid d N
    let T : Fin m → ℝ := fun j ↦
      if j = ⟨0, hm_pos⟩ then Tsum - ((m - 1 : ℕ) : ℝ) * (C_cov / L 0) else C_cov / L 0
    let f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun _ ↦ L 0 • basisVec ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
    let θ₀ : TrajectoryFamily d := ⟨m, f₀, xInit, T⟩
    let θAlt : EuclideanSpace ℝ (Fin d) → ℝ → TrajectoryFamily d :=
      fun z r ↦ ⟨m, pulseField hd β Lβ r (L 0) z, xInit, T⟩
    let ρMinus : ℝ := max δ ((1 / 2 : ℝ) * Ccvrtm⁻¹ * L 0 * Tsum / (n : ℝ))
    let ρPlus : ℝ := snakeRhoPlus hd hβ
    let a_n : ℝ :=
      snakeK_a hd hβ * (Ccvrtm * Lβ ^ 2 * (L 0)⁻¹ ^ 3) *
        (Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ))
    0 < ρMinus ∧ 0 < ρPlus ∧ ρPlus ≤ 1 / 2 ∧
      B ≤ ρMinus ^ (-(2 * (β + 1) + (d : ℝ))) ∧
      θ₀ ∈ snakeParamClass d β L Lβ δ Tsum ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ unitCube d).Nonempty →
        θAlt z r ∈ snakeParamClass d β L Lβ δ Tsum) ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ unitCube d).Nonempty →
        ∀ x ∈ unitCube d, (θAlt z r).f x =
          r ^ β • snakePulseRefVec hd β Lβ (r⁻¹ • (x - z)) + f₀ x) ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ unitCube d).Nonempty →
        ∀ k : Fin n, snakeObs n nObs t θ₀ k ∉ Metric.ball z r →
          snakeObs n nObs t (θAlt z r) k = snakeObs n nObs t θ₀ k) ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus,
        psiMaxOn (unitCube d) (snakeObs n nObs t) θ₀ θAlt r ^ 2 *
          chiCountOn (unitCube d) (snakeObs n nObs t) θ₀ r ≤
          ENNReal.ofReal (a_n * r ^ (2 * (β + 1) + (d : ℝ)))) ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ (J : ℕ) (z : Fin J → EuclideanSpace ℝ (Fin d)),
        (∀ j, Metric.ball (z j) r ⊆ unitCube d) → (Pairwise fun i j ↦ 2 * r ≤ ‖z i - z j‖) →
        ∃ θ ∈ snakeParamClass d β L Lβ δ Tsum,
          (∀ x ∈ unitCube d, θ.f x - θ₀.f x =
            ∑ j : Fin J, ((θAlt (z j) r).f x - θ₀.f x)) ∧
          (∀ k : Fin n, snakeObs n nObs t θ k - snakeObs n nObs t θ₀ k =
            ∑ j : Fin J, (snakeObs n nObs t (θAlt (z j) r) k - snakeObs n nObs t θ₀ k))) := by
  obtain ⟨h1, h2, h3, _, h5, h6, h7, h8, hobs, h10⟩ :=
    snake_pulse_master_hyps hd hβ hn hLβ hL_ge hδ hδ_sq hTsum_cov hSched
  refine ⟨h1, h2, h3, le_rhoMinus_rpow_neg hB_δ hB_time, h5, h6, h7, h8, fun r hr ↦ ?_, h10⟩
  exact (hobs r hr).trans_eq (by ring_nf)

private lemma snake_rate_const_le {c bound A K_a Lβ Cnoise C₀ M β γ : ℝ}
    (hc : c ≤ bound * (A * K_a) ^ (-(β / γ)))
    (hA : 0 ≤ A) (hK_a : 0 ≤ K_a) (hLβ : 0 ≤ Lβ) (hCnoise : 0 ≤ Cnoise) (hC₀ : 0 ≤ C₀)
    (hM : 0 ≤ M) :
    (c * Lβ * (Cnoise * C₀) ^ (-(β / γ))) * M ^ (-(β / γ)) ≤
      bound * Lβ * (A * Cnoise * (K_a * C₀ * M)) ^ (-(β / γ)) := by
  have hpow_nn : 0 ≤ Lβ * (Cnoise * C₀) ^ (-(β / γ)) * M ^ (-(β / γ)) := by positivity
  calc (c * Lβ * (Cnoise * C₀) ^ (-(β / γ))) * M ^ (-(β / γ))
      = c * (Lβ * (Cnoise * C₀) ^ (-(β / γ)) * M ^ (-(β / γ))) := by ring
    _ ≤ (bound * (A * K_a) ^ (-(β / γ))) *
          (Lβ * (Cnoise * C₀) ^ (-(β / γ)) * M ^ (-(β / γ))) :=
        mul_le_mul_of_nonneg_right hc hpow_nn
    _ = (bound * Lβ) * ((A * K_a) ^ (-(β / γ)) * (Cnoise * C₀) ^ (-(β / γ)) *
          M ^ (-(β / γ))) := by ring
    _ = bound * Lβ * (A * Cnoise * (K_a * C₀ * M)) ^ (-(β / γ)) := by
        rw [← Real.mul_rpow (mul_nonneg hA hK_a) (mul_nonneg hCnoise hC₀),
          ← Real.mul_rpow (mul_nonneg (mul_nonneg hA hK_a) (mul_nonneg hCnoise hC₀)) hM]
        congr 2; ring

/-! ### 2. Detailed probabilistic lower bounds in the snake model (Theorem D.3) -/

/-- **Theorem D.3(i)**: detailed pointwise
probabilistic minimax lower bound in the snake model (covering both `B_eff ≤ δ^(-γ)` via
multi-pulse regression and `δ^(-γ) < B_eff` via deterministic grid separation). -/
theorem snake_probabilistic_details_pointwise {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    ∃ c_rmax > (0 : ℝ), ∃ c_Tsum > (0 : ℝ), ∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ),
      ∃ c_pt > (0 : ℝ),
        ∀ {n : ℕ}, 0 < n → ∀ {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Cnoise Ccvrtm δ Tsum : ℝ},
          0 < Lβ → (∀ k, c_rmax * Lβ ≤ L k) → 0 < δ → δ ≤ Real.sqrt d →
          c_Tsum * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum →
          ∀ {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
            {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
            {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
            HasNoiseKLBound P Cnoise → HasSnakeSchedule n Tsum Ccvrtm nObs t →
            let C₀ : ℝ := Ccvrtm * Lβ ^ 2 * (L 0)⁻¹ ^ 3
            let M_rate : ℝ := Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ)
            let γ : ℝ := 2 * (β + 1) + (d : ℝ)
            c_lo * Cnoise * C₀ * δ ^ (-((d - 1 : ℕ) : ℝ)) ≤
              (Ccvrtm / L 0) ^ γ * ((n : ℝ) / Tsum) ^ (2 * β + (d : ℝ) + 1) →
            c_hi * Cnoise⁻¹ * C₀⁻¹ ≤ M_rate →
            ∀ x₀ ∈ unitCube d,
              let C₁ : ℝ := c_pt * Lβ * (Cnoise * C₀) ^ (-(β / γ))
              (1 / 4 : ℝ) ≤ ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin d)) →
                  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
                ⨆ θ : snakeParamClass d β L Lβ δ Tsum, (obsLaw (snakeObs n nObs t θ.1) P).real
                  {y | ENNReal.ofReal (C₁ * M_rate ^ (-(β / γ))) ≤
                    pointwiseLoss x₀ (fHat y) θ.1.f} := by
  have hd0 : 0 < d := by omega
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  let γ : ℝ := 2 * (β + 1) + (d : ℝ); have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  let K_a := snakeK_a hd hβ; have hK_a : 0 < K_a := snakeK_a_pos hd hβ
  let ρPlus := snakeRhoPlus hd hβ; have hρPlus : 0 < ρPlus := snakeRhoPlus_pos hd hβ
  obtain ⟨c₁_det, hc₁_det, c₂_det, hc₂_fn, hdet_u⟩ := snake_deterministic_details_uniform hd hβ
  let c_lo : ℝ := 2 * K_a / (2 : ℝ) ^ γ
  let c_hi : ℝ := ρPlus ^ (-γ) / (2 * K_a)
  let c_pt : ℝ := min
    ((1 / 2 : ℝ) * supNorm (pulseProto d β) * (2 * K_a) ^ (-(β / γ)))
    ((c₁_det / (2 * (4 : ℝ) ^ β)) * (2 * K_a) ^ (-(β / γ)))
  have hsp_pos : 0 < supNorm (pulseProto d β) := supNorm_pulseProto_pos hd0 β
  refine ⟨snakeC_rmax β, snakeC_rmax_pos β, snakeC_Tsum_det hd hβ, snakeC_Tsum_det_pos hd hβ,
    c_lo, by positivity, c_hi, by positivity, c_pt, by positivity, ?_⟩
  intro n hn L Lβ Cnoise Ccvrtm δ Tsum hLβ hL_ge hδ hδ_sq hTsum_ge nObs t P _ hNoise
    hSched C₀ M_rate _ hcond_lo hcond_hi x₀ hx₀ C₁
  let a_n : ℝ := K_a * C₀ * M_rate
  obtain ⟨hCnoise, hCcvrtm, hL0, hTsum_cov, hTsum_det, hTsum_pos, hC₀_pos, hM_pos, ha_n⟩ :=
    snake_details_setup hd hβ hn hLβ hL_ge hδ hTsum_ge hNoise hSched C₀ M_rate rfl rfl
  have hr_hi_prob : ρPlus ^ (-γ) ≤ 2 * Cnoise * a_n :=
    snake_master_cond_hi two_pos hK_a hCnoise hC₀_pos (by simpa [c_hi] using hcond_hi)
  have hr_lo_time : 2 * Cnoise * a_n ≤ ((1 / 2 : ℝ) * Ccvrtm⁻¹ * L 0 * Tsum / (n : ℝ)) ^ (-γ) := by
    dsimp only [a_n, M_rate, γ]
    refine (le_of_eq (by ring)).trans (snake_master_cond_lo (A := 2) (K_a := K_a)
      two_pos hCnoise hC₀_pos hCcvrtm hL0 hδ hTsum_pos hn ?_)
    dsimp only [c_lo, γ] at hcond_lo
    exact hcond_lo
  by_cases hδ_branch : 2 * Cnoise * a_n ≤ δ ^ (-γ)
  · obtain ⟨hρMinus_pos, hρPlus_pos, _, hr_lo, hθ₀, hθAlt_mem, hθAlt_eq, hu_loc, hobs', _⟩ :=
      snake_pulse_branch_hyps hd hβ hn hLβ hL_ge hδ hδ_sq hTsum_cov hSched hδ_branch hr_lo_time
    have hmaster := master_pointwise_lower_bound (X := unitCube d)
      (Θ := snakeParamClass d β L Lβ δ Tsum)
      (q := snakeObs n nObs t) (u := snakeObs n nObs t)
      (fTarget := fun θ x ↦ θ.f x) (ζ := β) hNoise (continuous_snakePulseRefVec hd β Lβ)
      (support_snakePulseRefVec_subset hd β Lβ) hθ₀ (fun _ _ ↦ rfl) hρMinus_pos hρPlus_pos
      hθAlt_mem hθAlt_eq hu_loc ha_n hγ_pos hobs' hr_lo hr_hi_prob hx₀
    refine hmaster.trans (minimax_target_mono_one ⟨_, hθ₀⟩ _
      (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P) (fun θ ↦ θ.f) (pointwiseLoss x₀) ?_)
    rw [supNorm_snakePulseRefVec_eq hd β hLβ]
    exact (snake_rate_const_le (min_le_left _ _) zero_le_two hK_a.le hLβ.le hCnoise.le
      hC₀_pos.le hM_pos.le).trans_eq (by ring)
  · push Not at hδ_branch
    obtain ⟨m_d, xInit_d, T_d, f₀_d, f₁_d, hθ₀_d, hθ₁_d, hobs_d, hpt_d, _⟩ :=
      snake_det_fallback_pair (n := n) (nObs := nObs) (t := t) hd hdet_u hLβ hL_ge hδ hδ_sq
        hTsum_det x₀
    have hdet := master_deterministic_pointwise (fTarget := fun θ : TrajectoryFamily d ↦ θ.f)
      (P := P) hθ₀_d hθ₁_d hobs_d x₀
    refine ((by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hdet).trans
      (minimax_target_mono_one ⟨_, hθ₀_d⟩ _
        (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P) (fun θ ↦ θ.f) (pointwiseLoss x₀) ?_)
    have hpow := snake_rpow_le_delta_pow hδ hγ_pos hβ_pos.le hδ_branch
    have hmul : (c₁_det / (2 * (4 : ℝ) ^ β)) * Lβ * (2 * Cnoise * a_n) ^ (-(β / γ)) ≤
        ‖f₀_d x₀ - f₁_d x₀‖ / 2 := by
      have h1 : (c₁_det / (2 * (4 : ℝ) ^ β)) * Lβ * δ ^ β ≤ ‖f₀_d x₀ - f₁_d x₀‖ / 2 :=
        (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hpt_d zero_le_two)
      exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans h1
    exact (snake_rate_const_le (min_le_right _ _) zero_le_two hK_a.le hLβ.le hCnoise.le
      hC₀_pos.le hM_pos.le).trans hmul

/-- **Theorem D.3(ii)** (`\label{thm:snake:probabilistic:details}`, repaired): detailed supremum
probabilistic minimax lower bound in the snake model. -/
theorem snake_probabilistic_details_sup {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    ∃ c_rmax > (0 : ℝ), ∃ c_Tsum > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∃ c₃ > (0 : ℝ), ∃ c₄ > (0 : ℝ), ∃ c_sup > (0 : ℝ),
        ∀ {n : ℕ}, 0 < n → ∀ {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Cnoise Ccvrtm δ Tsum : ℝ},
          0 < Lβ → (∀ k, c_rmax * Lβ ≤ L k) → 0 < δ → δ ≤ Real.sqrt d →
          c_Tsum * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum →
          ∀ {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
            {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
            {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
            HasNoiseKLBound P Cnoise → HasSnakeSchedule n Tsum Ccvrtm nObs t →
            let C₀ : ℝ := Ccvrtm * Lβ ^ 2 * (L 0)⁻¹ ^ 3
            let M_rate : ℝ := Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ)
            let γ : ℝ := 2 * (β + 1) + (d : ℝ)
            c₁ * max 1 (Cnoise⁻¹ ^ 4) * C₀⁻¹ ≤ M_rate →
            c₂ * Cnoise * C₀ * δ ^ (-((d - 1 : ℕ) : ℝ)) ≤
              (Ccvrtm / L 0) ^ γ * ((n : ℝ) / Tsum) ^ (2 * β + (d : ℝ) + 1) →
            c₃ * Cnoise⁻¹ * C₀⁻¹ ≤ M_rate / Real.log M_rate →
            c₄ * max C₀ (C₀⁻¹ ^ 2) ≤ M_rate →
            let C₁ : ℝ := c_sup * Lβ * (Cnoise * C₀) ^ (-(β / γ))
            (1 / 4 : ℝ) ≤ ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin d)) →
                EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
              ⨆ θ : snakeParamClass d β L Lβ δ Tsum, (obsLaw (snakeObs n nObs t θ.1) P).real
                {y | ENNReal.ofReal (C₁ * (M_rate / Real.log M_rate) ^ (-(β / γ))) ≤
                  supLoss (unitCube d) (fHat y) θ.1.f} := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  let γ : ℝ := 2 * (β + 1) + (d : ℝ); have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  let K_a := snakeK_a hd hβ; have hK_a : 0 < K_a := snakeK_a_pos hd hβ
  let ρPlus := snakeRhoPlus hd hβ; have hρPlus : 0 < ρPlus := snakeRhoPlus_pos hd hβ
  let Cpack : ℝ := (1 / 4 : ℝ) ^ d; have hCpack_pos : 0 < Cpack := by positivity
  obtain ⟨c₁_det, hc₁_det, _, _, hdet_u⟩ := snake_deterministic_details_uniform hd hβ
  let c₁ : ℝ := max (Real.exp 1) (((d : ℝ) / (12 * γ * Cpack ^ (γ / (d : ℝ)))) ^ 4) / K_a
  let c₂ : ℝ := (12 * γ / (d : ℝ)) * K_a / (2 : ℝ) ^ γ
  let c₃ : ℝ := ρPlus ^ (-γ) * (d : ℝ) / (6 * γ * K_a)
  let c₄ : ℝ := max (Real.exp 1) (max K_a (K_a⁻¹ ^ 2))
  let c_sup : ℝ := min
    ((1 / 2 : ℝ) * supNorm (pulseProto d β) * (24 * γ * K_a / (d : ℝ)) ^ (-(β / γ)))
    ((c₁_det / (2 * (4 : ℝ) ^ β)) * (24 * γ * K_a / (d : ℝ)) ^ (-(β / γ)))
  have hsp_pos : 0 < supNorm (pulseProto d β) := supNorm_pulseProto_pos hd0 β
  refine ⟨snakeC_rmax β, snakeC_rmax_pos β, snakeC_Tsum_det hd hβ, snakeC_Tsum_det_pos hd hβ,
    c₁, by positivity, c₂, by positivity, c₃, by positivity, c₄, by positivity, c_sup,
    by positivity, ?_⟩
  intro n hn L Lβ Cnoise Ccvrtm δ Tsum hLβ hL_ge hδ hδ_sq hTsum_ge nObs t P _ hNoise hSched
    C₀ M_rate _ hcond1 hcond2 hcond3 hcond4 C₁
  let a_n : ℝ := K_a * C₀ * M_rate
  obtain ⟨hCnoise, hCcvrtm, hL0, hTsum_cov, hTsum_det, hTsum_pos, hC₀_pos, hM_pos, ha_n⟩ :=
    snake_details_setup hd hβ hn hLβ hL_ge hδ hTsum_ge hNoise hSched C₀ M_rate rfl rfl
  have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmax_one : 1 ≤ max C₀ (C₀⁻¹ ^ 2) := by
    by_cases hC₀_ge : 1 ≤ C₀
    · exact hC₀_ge.trans (le_max_left _ _)
    · have hinv : 1 ≤ C₀⁻¹ := (one_le_inv₀ hC₀_pos).mpr (not_le.mp hC₀_ge).le
      exact (by nlinarith : 1 ≤ C₀⁻¹ ^ 2).trans (le_max_right _ _)
  have hc4_pos : 0 < c₄ := lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _)
  have hM_ge_e : Real.exp 1 ≤ M_rate :=
    (by dsimp [c₄]; linarith [le_max_left (Real.exp 1) (max K_a (K_a⁻¹ ^ 2))] :
      Real.exp 1 ≤ c₄ * 1).trans
      ((mul_le_mul_of_nonneg_left hmax_one hc4_pos.le).trans hcond4)
  have hlogM_pos : 0 < Real.log M_rate := Real.log_pos (by linarith)
  have ha_max_e :
      max (Real.exp 1) (((d : ℝ) / (12 * γ * Cnoise * Cpack ^ (γ / (d : ℝ)))) ^ 4) ≤ a_n := by
    have hmul : (K_a * C₀) * (c₁ * max 1 (Cnoise⁻¹ ^ 4) * C₀⁻¹) ≤ a_n :=
      (mul_le_mul_of_nonneg_left hcond1 (by positivity : 0 ≤ K_a * C₀)).trans_eq
        (by dsimp [a_n])
    have hlhs : (K_a * C₀) * (c₁ * max 1 (Cnoise⁻¹ ^ 4) * C₀⁻¹) =
        max (Real.exp 1) (((d : ℝ) / (12 * γ * Cpack ^ (γ / (d : ℝ)))) ^ 4) *
          max 1 (Cnoise⁻¹ ^ 4) := by
      dsimp [c₁]; field_simp [hK_a.ne', hC₀_pos.ne']
    refine max_le ?_ ?_
    · have h1 : Real.exp 1 ≤
          max (Real.exp 1) (((d : ℝ) / (12 * γ * Cpack ^ (γ / (d : ℝ)))) ^ 4) := le_max_left _ _
      have h2 := mul_le_mul h1 (le_max_left (1 : ℝ) (Cnoise⁻¹ ^ 4)) zero_le_one (by positivity)
      calc Real.exp 1 = Real.exp 1 * 1 := (mul_one _).symm
        _ ≤ max (Real.exp 1) (((d : ℝ) / (12 * γ * Cpack ^ (γ / (d : ℝ)))) ^ 4) *
              max 1 (Cnoise⁻¹ ^ 4) := h2
        _ = (K_a * C₀) * (c₁ * max 1 (Cnoise⁻¹ ^ 4) * C₀⁻¹) := hlhs.symm
        _ ≤ a_n := hmul
    · have h2 : ((d : ℝ) / (12 * γ * Cnoise * Cpack ^ (γ / (d : ℝ)))) ^ 4 =
          (((d : ℝ) / (12 * γ * Cpack ^ (γ / (d : ℝ)))) ^ 4) * (Cnoise⁻¹ ^ 4) := by
        field_simp [hCnoise.ne']
      have h3 := mul_le_mul
        (le_max_right (Real.exp 1) (((d : ℝ) / (12 * γ * Cpack ^ (γ / (d : ℝ)))) ^ 4))
        (le_max_right (1 : ℝ) (Cnoise⁻¹ ^ 4)) (by positivity) (by positivity)
      calc ((d : ℝ) / (12 * γ * Cnoise * Cpack ^ (γ / (d : ℝ)))) ^ 4
          = (((d : ℝ) / (12 * γ * Cpack ^ (γ / (d : ℝ)))) ^ 4) * (Cnoise⁻¹ ^ 4) := h2
        _ ≤ max (Real.exp 1) (((d : ℝ) / (12 * γ * Cpack ^ (γ / (d : ℝ)))) ^ 4) *
              max 1 (Cnoise⁻¹ ^ 4) := h3
        _ = (K_a * C₀) * (c₁ * max 1 (Cnoise⁻¹ ^ 4) * C₀⁻¹) := hlhs.symm
        _ ≤ a_n := hmul
  have hloga_ge1 : 1 ≤ Real.log a_n := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ((le_max_left _ _).trans ha_max_e)
  have hloga_pos : 0 < Real.log a_n := zero_lt_one.trans_le hloga_ge1
  have hloga_upper : Real.log a_n ≤ 2 * Real.log M_rate := by
    have hKM : K_a * C₀ ≤ M_rate :=
      (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
        hC₀_pos.le hc4_pos.le).trans hcond4
    have ha_sq : a_n ≤ M_rate ^ 2 :=
      (mul_le_mul_of_nonneg_right hKM hM_pos.le).trans_eq (by ring)
    exact (Real.log_le_log (by positivity) ha_sq).trans_eq (by rw [Real.log_pow]; norm_num)
  have hloga_lower : (1 / 2 : ℝ) * Real.log M_rate ≤ Real.log a_n := by
    have hinvM : K_a⁻¹ ^ 2 * C₀⁻¹ ^ 2 ≤ M_rate :=
      (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _)
        (by positivity) hc4_pos.le).trans hcond4
    have h1 : 1 ≤ K_a ^ 2 * C₀ ^ 2 * M_rate := by
      have hC₀_ne : C₀ ≠ 0 := hC₀_pos.ne'
      have := mul_le_mul_of_nonneg_left hinvM (by positivity : 0 ≤ K_a ^ 2 * C₀ ^ 2)
      refine (le_of_eq ?_).trans this
      field_simp [hK_a.ne', hC₀_ne]
    have hM_le_sq : M_rate ≤ a_n ^ 2 :=
      (le_mul_of_one_le_left hM_pos.le h1).trans_eq (by dsimp [a_n]; ring)
    have hlog2 := Real.log_le_log hM_pos hM_le_sq
    rw [Real.log_pow] at hlog2; push_cast at hlog2; linarith
  let B_eff : ℝ := (12 * γ * Cnoise / (d : ℝ)) * a_n * (Real.log a_n)⁻¹
  have hB_pos : 0 < B_eff := by dsimp [B_eff]; positivity
  have hB_upper : B_eff ≤ (24 * γ / (d : ℝ)) * Cnoise * (K_a * C₀ * (M_rate / Real.log M_rate)) :=
    (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hloga_lower)
      (by positivity)).trans_eq (by
        dsimp [B_eff, a_n]; field_simp [hd_pos.ne', hlogM_pos.ne']; ring)
  have hr_hi : ρPlus ^ (-γ) ≤ B_eff := by
    have hbase := snake_master_cond_hi (A := 6 * γ / (d : ℝ)) (K_a := K_a) (B := ρPlus ^ (-γ))
      (by positivity) hK_a hCnoise hC₀_pos (by
        convert hcond3 using 2; dsimp [c₃]; field_simp [hd_pos.ne', hγ_pos.ne', hK_a.ne'])
    have hrhs : (6 * γ / (d : ℝ)) * Cnoise * (K_a * C₀ * (M_rate / Real.log M_rate)) =
        (12 * γ * Cnoise / (d : ℝ)) * a_n * (2 * Real.log M_rate)⁻¹ := by
      dsimp [a_n]; field_simp [hd_pos.ne', hlogM_pos.ne']; ring
    calc ρPlus ^ (-γ) ≤ (6 * γ / (d : ℝ)) * Cnoise * (K_a * C₀ * (M_rate / Real.log M_rate)) :=
          hbase
      _ = (12 * γ * Cnoise / (d : ℝ)) * a_n * (2 * Real.log M_rate)⁻¹ := hrhs
      _ ≤ (12 * γ * Cnoise / (d : ℝ)) * a_n * (Real.log a_n)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hloga_pos hloga_upper) (by positivity)
  have hr_lo_time : B_eff ≤ ((1 / 2 : ℝ) * Ccvrtm⁻¹ * L 0 * Tsum / (n : ℝ)) ^ (-γ) := by
    refine (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hloga_ge1)).trans ?_
    refine (le_of_eq (by ring : (12 * γ * Cnoise / (d : ℝ)) * a_n =
      (12 * γ / (d : ℝ)) * Cnoise * a_n)).trans ?_
    dsimp only [a_n, M_rate, γ]
    refine (le_of_eq (by ring)).trans (snake_master_cond_lo (A := 12 * γ / (d : ℝ))
      (K_a := K_a) (by positivity) hCnoise hC₀_pos hCcvrtm hL0 hδ hTsum_pos hn ?_)
    dsimp only [c₂, γ] at hcond2
    exact hcond2
  have hrpow := Real.rpow_le_rpow_of_nonpos hB_pos hB_upper
    (neg_nonpos.mpr (by positivity : 0 ≤ β / γ))
  by_cases hδ_branch : B_eff ≤ δ ^ (-γ)
  · obtain ⟨hρMinus_pos, hρPlus_pos, hρPlus_half, hr_lo, hθ₀, hθAlt_mem, hθAlt_eq, hu_loc, hobs',
      _⟩ := snake_pulse_branch_hyps hd hβ hn hLβ hL_ge hδ hδ_sq hTsum_cov hSched hδ_branch
      hr_lo_time
    have ha_max' : max 2 (((d : ℝ) / (12 * γ * Cnoise *
        ((1 / 4 : ℝ) ^ d) ^ (γ / (d : ℝ)))) ^ 4) ≤ a_n := by
      dsimp only [Cpack] at ha_max_e
      exact (max_le_max he_ge2 le_rfl).trans ha_max_e
    have hmaster := master_sup_lower_bound hd0 (X := unitCube d)
      (Θ := snakeParamClass d β L Lβ δ Tsum)
      (q := snakeObs n nObs t) (u := snakeObs n nObs t)
      (fTarget := fun θ x ↦ θ.f x) (ζ := β) hNoise (continuous_snakePulseRefVec hd β Lβ)
      (support_snakePulseRefVec_subset hd β Lβ) hθ₀ (fun _ _ ↦ rfl) hρMinus_pos hρPlus_pos
      hθAlt_mem hθAlt_eq hu_loc hγ_pos hobs'
      (hasInnerBallPacking_unitCube d hρMinus_pos hρPlus_half)
      ha_max' hr_lo hr_hi
    refine hmaster.trans (minimax_target_mono_one ⟨_, hθ₀⟩ _
      (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P) (fun θ ↦ θ.f) (supLoss (unitCube d)) ?_)
    rw [supNorm_snakePulseRefVec_eq hd β hLβ]
    have hcsup_le : c_sup ≤
        ((1 / 2 : ℝ) * supNorm (pulseProto d β)) * ((24 * γ / (d : ℝ)) * K_a) ^ (-(β / γ)) :=
      (min_le_left _ _).trans_eq (by congr 2; ring)
    exact (snake_rate_const_le hcsup_le (by positivity) hK_a.le hLβ.le hCnoise.le
      hC₀_pos.le (div_nonneg hM_pos.le hlogM_pos.le)).trans
      ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq (by ring))
  · push Not at hδ_branch
    obtain ⟨m_d, xInit_d, T_d, f₀_d, f₁_d, hθ₀_d, hθ₁_d, hobs_d, hpt_d, _⟩ :=
      snake_det_fallback_pair (n := n) (nObs := nObs) (t := t) hd hdet_u hLβ hL_ge hδ hδ_sq
        hTsum_det 0
    have ha_nn : 0 ≤ (c₁_det / (4 : ℝ) ^ β) * Lβ * δ ^ β := by positivity
    have hsep : ENNReal.ofReal ((c₁_det / (4 : ℝ) ^ β) * Lβ * δ ^ β) ≤
        supLoss (unitCube d) f₀_d f₁_d := by
      refine (ENNReal.ofReal_le_ofReal hpt_d).trans ?_
      rw [← dist_eq_norm, ← edist_dist, supLoss_def]
      exact le_biSup (fun x ↦ edist (f₀_d x) (f₁_d x))
        (mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    have hdet := master_deterministic_sup (fTarget := fun θ : TrajectoryFamily d ↦ θ.f) (P := P)
      hθ₀_d hθ₁_d hobs_d ha_nn hsep
    refine ((by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hdet).trans
      (minimax_target_mono_one ⟨_, hθ₀_d⟩ _
        (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P) (fun θ ↦ θ.f) (supLoss (unitCube d)) ?_)
    have hpow := hrpow.trans (snake_rpow_le_delta_pow hδ hγ_pos hβ_pos.le hδ_branch)
    have hcsup_le : c_sup ≤
        (c₁_det / (2 * (4 : ℝ) ^ β)) * ((24 * γ / (d : ℝ)) * K_a) ^ (-(β / γ)) :=
      (min_le_right _ _).trans_eq (by congr 2; ring)
    refine (snake_rate_const_le hcsup_le (by positivity) hK_a.le hLβ.le hCnoise.le
      hC₀_pos.le (div_nonneg hM_pos.le hlogM_pos.le)).trans ?_
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)

/-- **Theorem D.3(iii)** (`\label{thm:snake:probabilistic:details}`, repaired): detailed $L^p$
probabilistic minimax lower bound in the snake model (restoring the leading `Lβ` factor in `C₁`).
-/
theorem snake_probabilistic_details_lp {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    ∃ c_rmax > (0 : ℝ), ∃ c_Tsum > (0 : ℝ), ∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ),
      ∀ {p : ℝ}, 1 ≤ p → ∃ c_lp > (0 : ℝ),
        ∀ {n : ℕ}, 0 < n → ∀ {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Cnoise Ccvrtm δ Tsum : ℝ},
          0 < Lβ → (∀ k, c_rmax * Lβ ≤ L k) → 0 < δ → δ ≤ Real.sqrt d →
          c_Tsum * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum →
          ∀ {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
            {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
            {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
            HasNoiseKLBound P Cnoise → HasSnakeSchedule n Tsum Ccvrtm nObs t →
            let C₀ : ℝ := Ccvrtm * Lβ ^ 2 * (L 0)⁻¹ ^ 3
            let M_rate : ℝ := Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ)
            let γ : ℝ := 2 * (β + 1) + (d : ℝ)
            c_lo * Cnoise * C₀ * δ ^ (-((d - 1 : ℕ) : ℝ)) ≤
              (Ccvrtm / L 0) ^ γ * ((n : ℝ) / Tsum) ^ (2 * β + (d : ℝ) + 1) →
            c_hi * Cnoise⁻¹ * C₀⁻¹ ≤ M_rate →
            let C₁ : ℝ := c_lp * Lβ * (Cnoise * C₀) ^ (-(β / γ))
            (1 / 4 : ℝ) ≤ ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin d)) →
                EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
              ⨆ θ : snakeParamClass d β L Lβ δ Tsum, (obsLaw (snakeObs n nObs t θ.1) P).real
                {y | ENNReal.ofReal (C₁ * M_rate ^ (-(β / γ))) ≤
                  euclideanLpLoss (unitCube d) p (fHat y) θ.1.f} := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  let γ : ℝ := 2 * (β + 1) + (d : ℝ); have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  let K_a := snakeK_a hd hβ; have hK_a : 0 < K_a := snakeK_a_pos hd hβ
  let ρPlus := snakeRhoPlus hd hβ; have hρPlus : 0 < ρPlus := snakeRhoPlus_pos hd hβ
  let Cpack : ℝ := (1 / 4 : ℝ) ^ d; have hCpack_pos : 0 < Cpack := by positivity
  obtain ⟨_, _, c₂_det, hc₂_fn, hdet_u⟩ := snake_deterministic_details_uniform hd hβ
  let c_lo : ℝ := 36 * K_a / (2 : ℝ) ^ γ
  let c_hi : ℝ := max (ρPlus ^ (-γ)) (((1 / 8 : ℝ) * Cpack) ^ (-(γ / (d : ℝ)))) / (36 * K_a)
  refine ⟨snakeC_rmax β, snakeC_rmax_pos β, snakeC_Tsum_det hd hβ, snakeC_Tsum_det_pos hd hβ,
    c_lo, by positivity, c_hi, by positivity, fun {p} hp ↦ ?_⟩
  let g₀ := snakePulseRefVec hd β 1
  have hglp_pos : 0 < lpNorm g₀ (ENNReal.ofReal p) volume := lpNorm_snakeUnitRef_pos hd β hp
  let c_lp : ℝ := min
    ((2 : ℝ) ^ (-1 - 3 / p) * Cpack ^ (1 / p) * lpNorm g₀ (ENNReal.ofReal p) volume *
      (36 * K_a) ^ (-(β / γ)))
    ((c₂_det p / (2 * (4 : ℝ) ^ β)) * (36 * K_a) ^ (-(β / γ)))
  have hc₂ : 0 < c₂_det p := hc₂_fn hp
  refine ⟨c_lp, by positivity, ?_⟩
  intro n hn L Lβ Cnoise Ccvrtm δ Tsum hLβ hL_ge hδ hδ_sq hTsum_ge nObs t P _ hNoise
    hSched C₀ M_rate _ hcond_lo hcond_hi C₁
  let a_n : ℝ := K_a * C₀ * M_rate
  obtain ⟨hCnoise, hCcvrtm, hL0, hTsum_cov, hTsum_det, hTsum_pos, hC₀_pos, hM_pos, ha_n⟩ :=
    snake_details_setup hd hβ hn hLβ hL_ge hδ hTsum_ge hNoise hSched C₀ M_rate rfl rfl
  have hbase_hi : max (ρPlus ^ (-γ)) (((1 / 8 : ℝ) * Cpack) ^ (-(γ / (d : ℝ)))) ≤
      36 * Cnoise * a_n :=
    snake_master_cond_hi (by norm_num) hK_a hCnoise hC₀_pos (by simpa [c_hi] using hcond_hi)
  have hr_hi : ρPlus ^ (-γ) ≤ 36 * Cnoise * a_n := (le_max_left _ _).trans hbase_hi
  have hr_pack : ((1 / 8 : ℝ) * Cpack) ^ (-(γ / (d : ℝ))) ≤ 36 * Cnoise * a_n :=
    (le_max_right _ _).trans hbase_hi
  have hr_lo_time : 36 * Cnoise * a_n ≤ ((1 / 2 : ℝ) * Ccvrtm⁻¹ * L 0 * Tsum / (n : ℝ)) ^ (-γ) := by
    dsimp only [a_n, M_rate, γ]
    refine (le_of_eq (by ring)).trans (snake_master_cond_lo (A := 36) (K_a := K_a)
      (by norm_num) hCnoise hC₀_pos hCcvrtm hL0 hδ hTsum_pos hn ?_)
    dsimp only [c_lo, γ] at hcond_lo
    exact hcond_lo
  by_cases hδ_branch : 36 * Cnoise * a_n ≤ δ ^ (-γ)
  · obtain ⟨hρMinus_pos, hρPlus_pos, hρPlus_half, hr_lo, hθ₀, _, hθAlt_eq, hu_loc, hobs', hadd⟩ :=
      snake_pulse_branch_hyps hd hβ hn hLβ hL_ge hδ hδ_sq hTsum_cov hSched hδ_branch hr_lo_time
    have hmaster := master_lp_lower_bound (by omega : 0 < d) (X := unitCube d)
      (Θ := snakeParamClass d β L Lβ δ Tsum)
      (q := snakeObs n nObs t) (u := snakeObs n nObs t)
      (fTarget := fun θ x ↦ θ.f x) (ζ := β) hNoise (continuous_snakePulseRefVec hd β Lβ)
      (support_snakePulseRefVec_subset hd β Lβ) hθ₀ (fun _ _ ↦ rfl) hp hρMinus_pos hρPlus_pos
      hθAlt_eq hu_loc ha_n hγ_pos hobs'
      (hasInnerBallPacking_unitCube d hρMinus_pos hρPlus_half) hadd hr_lo hr_hi hr_pack
    refine hmaster.trans (minimax_target_mono_one ⟨_, hθ₀⟩ _
      (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P) (fun θ ↦ θ.f)
      (euclideanLpLoss (unitCube d) p) ?_)
    rw [lpNorm_snakePulseRefVec_eq hd β hLβ p]
    exact (snake_rate_const_le (min_le_left _ _) (by norm_num) hK_a.le hLβ.le hCnoise.le
      hC₀_pos.le hM_pos.le).trans_eq (by ring)
  · push Not at hδ_branch
    obtain ⟨m_d, xInit_d, T_d, f₀_d, f₁_d, hθ₀_d, hθ₁_d, hobs_d, _, hlp_d⟩ :=
      snake_det_fallback_pair (n := n) (nObs := nObs) (t := t) hd hdet_u hLβ hL_ge hδ hδ_sq
        hTsum_det 0
    have hdet := master_deterministic_lp (fTarget := fun θ : TrajectoryFamily d ↦ θ.f) (P := P)
      hθ₀_d hθ₁_d hobs_d hp (by positivity) (hlp_d hp)
    refine ((by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hdet).trans
      (minimax_target_mono_one ⟨_, hθ₀_d⟩ _
        (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P) (fun θ ↦ θ.f)
        (euclideanLpLoss (unitCube d) p) ?_)
    have hpow := snake_rpow_le_delta_pow hδ hγ_pos hβ_pos.le hδ_branch
    refine (snake_rate_const_le (min_le_right _ _) (by norm_num) hK_a.le hLβ.le hCnoise.le
      hC₀_pos.le hM_pos.le).trans ?_
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)

/-! ### 3. Consolidated probabilistic snake lower bound (Theorem 4.7) -/

/-- **Theorem 4.7**: consolidated probabilistic minimax lower
bounds in the snake model for pointwise, supremum, and $L^p$ losses. -/
theorem snake_probabilistic {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Cnoise Ccvrtm p : ℝ}
    (hL : ∀ k, 0 < L k) (hLβ : 0 < Lβ) (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ),
      ∀ {n : ℕ}, 0 < n → ∀ {δ Tsum : ℝ}, 0 < δ → 0 < Tsum →
        ∀ {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
          {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
          {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
          HasNoiseKLBound P Cnoise → HasSnakeSchedule n Tsum Ccvrtm nObs t →
          C * max ((Tsum / (n : ℝ)) ^ (2 * β + (d : ℝ) + 1)) Tsum⁻¹ ≤ δ ^ (d - 1) →
          δ ^ (d - 1) ≤ C⁻¹ * min 1 ((n : ℝ) / Tsum) →
          (∀ x₀ ∈ unitCube d, (1 / 4 : ℝ) ≤
            ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin d)) →
                (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
              ⨆ θ : snakeParamClass d β L Lβ δ Tsum,
                (obsLaw (snakeObs n nObs t θ.1) P).real
                  {y | ENNReal.ofReal ((δ ^ (-((d - 1 : ℕ) : ℝ)) * Tsum⁻¹ * (n : ℝ)) ^
                      (-(β / (2 * (β + 1) + (d : ℝ))))) ≤
                    ENNReal.ofReal C * pointwiseLoss x₀ (fHat y) θ.1.f}) ∧
          ((1 / 4 : ℝ) ≤
            ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin d)) →
                (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
              ⨆ θ : snakeParamClass d β L Lβ δ Tsum,
                (obsLaw (snakeObs n nObs t θ.1) P).real
                  {y | ENNReal.ofReal
                      (((δ ^ (-((d - 1 : ℕ) : ℝ)) * Tsum⁻¹ * (n : ℝ)) /
                        Real.log (δ ^ (-((d - 1 : ℕ) : ℝ)) * Tsum⁻¹ * (n : ℝ))) ^
                          (-(β / (2 * (β + 1) + (d : ℝ))))) ≤
                    ENNReal.ofReal C * supLoss (unitCube d) (fHat y) θ.1.f}) ∧
          ((1 / 4 : ℝ) ≤
            ⨅ fHat : (Fin n → EuclideanSpace ℝ (Fin d)) →
                (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
              ⨆ θ : snakeParamClass d β L Lβ δ Tsum,
                (obsLaw (snakeObs n nObs t θ.1) P).real
                  {y | ENNReal.ofReal ((δ ^ (-((d - 1 : ℕ) : ℝ)) * Tsum⁻¹ * (n : ℝ)) ^
                      (-(β / (2 * (β + 1) + (d : ℝ))))) ≤
                    ENNReal.ofReal C * euclideanLpLoss (unitCube d) p (fHat y) θ.1.f}) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  let γ : ℝ := 2 * (β + 1) + (d : ℝ); have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨crm_pt, hcrm_pt, cT_pt, hcT_pt, clo_pt, hclo_pt, chi_pt, hchi_pt, cpt, hcpt, hpt⟩ :=
    snake_probabilistic_details_pointwise hd hβ
  obtain ⟨crm_s, hcrm_s, cT_s, hcT_s, c1_s, hc1_s, c2_s, hc2_s, c3_s, hc3_s, c4_s, hc4_s, csup,
    hcsup, hsup⟩ := snake_probabilistic_details_sup hd hβ
  obtain ⟨crm_lp, hcrm_lp, cT_lp, hcT_lp, clo_lp, hclo_lp, chi_lp, hchi_lp, hlp_fn⟩ :=
    snake_probabilistic_details_lp hd hβ
  obtain ⟨clp, hclp, hlp⟩ := hlp_fn hp
  let Lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty L
  have hLmin_pos : 0 < Lmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hL k
  let crm : ℝ := max crm_pt (max crm_s crm_lp)
  have hcrm_pos : 0 < crm := lt_of_lt_of_le hcrm_pt (le_max_left _ _)
  let Lβ' : ℝ := min Lβ (Lmin / crm)
  have hLβ'_pos : 0 < Lβ' := lt_min hLβ (div_pos hLmin_pos hcrm_pos)
  have hcrm_L : ∀ k, crm * Lβ' ≤ L k := fun k ↦
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hcrm_pos.le).trans
      ((mul_div_cancel₀ Lmin hcrm_pos.ne').le.trans (Finset.inf'_le L (Finset.mem_univ k)))
  let cT_max : ℝ := max (snakeC_Tsum hd hβ) (max cT_pt (max cT_s cT_lp))
  have hcT_pos : 0 < cT_max := lt_of_lt_of_le (snakeC_Tsum_pos hd hβ) (le_max_left _ _)
  let c_lo_max : ℝ := max clo_pt (max c2_s clo_lp)
  let C₀' : ℝ := Ccvrtm * Lβ' ^ 2 * (L 0)⁻¹ ^ 3
  let B_lo : ℝ := c_lo_max * Cnoise * C₀' / (Ccvrtm / L 0) ^ γ
  let B3 : ℝ := c3_s * Cnoise⁻¹ * C₀'⁻¹
  let B_hi : ℝ := max (max chi_pt chi_lp * (Cnoise⁻¹ * C₀'⁻¹))
    (max (c1_s * max 1 (Cnoise⁻¹ ^ 4) * C₀'⁻¹)
      (max (c4_s * max C₀' (C₀'⁻¹ ^ 2)) (B3 ^ 2)))
  let C₁_pt : ℝ := cpt * Lβ' * (Cnoise * C₀') ^ (-(β / γ))
  let C₁_sup : ℝ := csup * Lβ' * (Cnoise * C₀') ^ (-(β / γ))
  let C₁_lp : ℝ := clp * Lβ' * (Cnoise * C₀') ^ (-(β / γ))
  let C : ℝ := max (Real.exp 1)
    (max (cT_max * (L 0)⁻¹) (max B_lo (max B_hi (max C₁_pt⁻¹ (max C₁_sup⁻¹ C₁_lp⁻¹)))))
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _)
  have hC_ge_one : 1 ≤ C :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans (le_max_left _ _)
  refine ⟨C, hC_pos, fun {n} hn {δ Tsum} hδ hTsum {nObs t P} _ hNoise hSched hcond1 hcond2 ↦ ?_⟩
  have hCnoise : 0 < Cnoise := hNoise.pos; have hCcvrtm : 0 < Ccvrtm := hSched.pos
  have hL0 : 0 < L 0 := hL 0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ_pow_pos : 0 < δ ^ (d - 1) := pow_pos hδ _
  have hδ_neg_eq : (δ ^ (d - 1))⁻¹ = δ ^ (-((d - 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast δ (d - 1), ← Real.rpow_neg hδ.le]
  have hδ_le1 : δ ≤ 1 := by
    have hpow1 : δ ^ (d - 1) ≤ 1 := (hcond2.trans (mul_le_of_le_one_right
      (inv_nonneg.mpr hC_pos.le) (min_le_left _ _))).trans (inv_le_one_of_one_le₀ hC_ge_one)
    by_contra hgt; push Not at hgt
    exact absurd (one_lt_pow₀ hgt (by omega : d - 1 ≠ 0)) (not_lt.mpr hpow1)
  have hδ_sq : δ ≤ Real.sqrt d :=
    hδ_le1.trans (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d)))
  have hTsum_C : C * δ ^ (-((d - 1 : ℕ) : ℝ)) ≤ Tsum := by
    have h1 : C * Tsum⁻¹ ≤ δ ^ (d - 1) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le).trans hcond1
    rw [← hδ_neg_eq, ← div_eq_mul_inv, div_le_iff₀ hδ_pow_pos]
    have h2 := mul_le_mul_of_nonneg_right h1 hTsum.le
    rw [mul_assoc, inv_mul_cancel₀ hTsum.ne', mul_one] at h2
    linarith
  have hTsum_c : ∀ {c : ℝ}, c ≤ cT_max → c * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum :=
    fun {c} hc ↦ by
      have hcL : c * (L 0)⁻¹ ≤ C :=
        (mul_le_mul_of_nonneg_right hc (inv_pos.mpr hL0).le).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      calc c * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ =
            (c * (L 0)⁻¹) * δ ^ (-((d - 1 : ℕ) : ℝ)) := by ring
        _ ≤ C * δ ^ (-((d - 1 : ℕ) : ℝ)) := by gcongr
        _ ≤ Tsum := hTsum_C
  let M_rate : ℝ := Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ)
  have hM_eq : δ ^ (-((d - 1 : ℕ) : ℝ)) * Tsum⁻¹ * (n : ℝ) = M_rate := by dsimp [M_rate]; ring
  have hM_ge_C : C ≤ M_rate := by
    have h1 : δ ^ (d - 1) ≤ C⁻¹ * ((n : ℝ) / Tsum) :=
      hcond2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hC_pos.le))
    have h2 := mul_le_mul_of_nonneg_left h1 hC_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (inv_pos.mpr hδ_pow_pos).le
    calc C = (C * δ ^ (d - 1)) * (δ ^ (d - 1))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hδ_pow_pos.ne', mul_one]
      _ ≤ ((n : ℝ) / Tsum) * (δ ^ (d - 1))⁻¹ := h3
      _ = M_rate := by dsimp [M_rate]; rw [hδ_neg_eq, div_eq_mul_inv]; ring
  have hC₀'_pos : 0 < C₀' := by dsimp [C₀']; positivity
  have hlo_all : ∀ {c : ℝ}, c ≤ c_lo_max →
      c * Cnoise * C₀' * δ ^ (-((d - 1 : ℕ) : ℝ)) ≤
        (Ccvrtm / L 0) ^ γ * ((n : ℝ) / Tsum) ^ (2 * β + (d : ℝ) + 1) := fun {c} hc ↦ by
    have h1 : C * (Tsum / (n : ℝ)) ^ (2 * β + (d : ℝ) + 1) ≤ δ ^ (d - 1) :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le).trans hcond1
    have hC_nT : C * δ ^ (-((d - 1 : ℕ) : ℝ)) ≤ ((n : ℝ) / Tsum) ^ (2 * β + (d : ℝ) + 1) := by
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hδ_pow_pos).le)
        (Real.rpow_nonneg (div_pos hn_pos hTsum).le (2 * β + (d : ℝ) + 1))
      rw [mul_inv_cancel₀ hδ_pow_pos.ne', one_mul] at h2
      have hinv_pow : (Tsum / (n : ℝ)) ^ (2 * β + (d : ℝ) + 1) *
          ((n : ℝ) / Tsum) ^ (2 * β + (d : ℝ) + 1) = 1 := by
        rw [← Real.mul_rpow (div_pos hTsum hn_pos).le (div_pos hn_pos hTsum).le,
          show (Tsum / (n : ℝ)) * ((n : ℝ) / Tsum) = 1 by field_simp [hTsum.ne', hn_pos.ne'],
          Real.one_rpow]
      calc C * δ ^ (-((d - 1 : ℕ) : ℝ))
          = C * ((Tsum / (n : ℝ)) ^ (2 * β + (d : ℝ) + 1) *
              ((n : ℝ) / Tsum) ^ (2 * β + (d : ℝ) + 1)) * (δ ^ (d - 1))⁻¹ := by
            rw [hinv_pow, mul_one, hδ_neg_eq]
        _ = C * (Tsum / (n : ℝ)) ^ (2 * β + (d : ℝ) + 1) * (δ ^ (d - 1))⁻¹ *
              ((n : ℝ) / Tsum) ^ (2 * β + (d : ℝ) + 1) := by ring
        _ ≤ ((n : ℝ) / Tsum) ^ (2 * β + (d : ℝ) + 1) := h2
    have hBlo_le : B_lo ≤ C :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hpow_pos : 0 < (Ccvrtm / L 0) ^ γ := Real.rpow_pos_of_pos (div_pos hCcvrtm hL0) γ
    have hc_mul : c * Cnoise * C₀' ≤ B_lo * (Ccvrtm / L 0) ^ γ := by
      have h3 : B_lo * (Ccvrtm / L 0) ^ γ = c_lo_max * Cnoise * C₀' := by
        dsimp [B_lo]; field_simp [hpow_pos.ne']
      rw [h3]; gcongr
    calc c * Cnoise * C₀' * δ ^ (-((d - 1 : ℕ) : ℝ))
        ≤ (B_lo * (Ccvrtm / L 0) ^ γ) * δ ^ (-((d - 1 : ℕ) : ℝ)) := by gcongr
      _ = (Ccvrtm / L 0) ^ γ * (B_lo * δ ^ (-((d - 1 : ℕ) : ℝ))) := by ring
      _ ≤ (Ccvrtm / L 0) ^ γ * (C * δ ^ (-((d - 1 : ℕ) : ℝ))) := by gcongr
      _ ≤ (Ccvrtm / L 0) ^ γ * ((n : ℝ) / Tsum) ^ (2 * β + (d : ℝ) + 1) := by gcongr
  have hBhi_le : B_hi ≤ M_rate :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hM_ge_C
  have hM_ge_e : Real.exp 1 ≤ M_rate := (le_max_left _ _).trans hM_ge_C
  have hM_pos : 0 < M_rate := (Real.exp_pos 1).trans_le hM_ge_e
  have hlogM_pos : 0 < Real.log M_rate :=
    Real.log_pos (lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hM_ge_e)
  have hB3_le : B3 ≤ M_rate / Real.log M_rate := by
    have hB3_pos : 0 < B3 := by dsimp [B3]; positivity
    have hB3_sq : B3 ^ 2 ≤ M_rate :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hBhi_le
    calc B3 = Real.sqrt (B3 ^ 2) := (Real.sqrt_sq hB3_pos.le).symm
      _ ≤ Real.sqrt M_rate := Real.sqrt_le_sqrt hB3_sq
      _ = M_rate / Real.sqrt M_rate :=
          (eq_div_iff (Real.sqrt_pos.mpr hM_pos).ne').mpr (Real.mul_self_sqrt hM_pos.le)
      _ ≤ M_rate / Real.log M_rate :=
          div_le_div_of_nonneg_left hM_pos.le hlogM_pos (log_le_sqrt_of_pos hM_pos)
  have hC₁_pt : 0 < C₁_pt := by dsimp [C₁_pt]; positivity
  have hC₁_sup : 0 < C₁_sup := by dsimp [C₁_sup]; positivity
  have hC₁_lp : 0 < C₁_lp := by dsimp [C₁_lp]; positivity
  have hinv_le : max C₁_pt⁻¹ (max C₁_sup⁻¹ C₁_lp⁻¹) ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  have hsub : snakeParamClass d β L Lβ' δ Tsum ⊆ snakeParamClass d β L Lβ δ Tsum :=
    snakeParamClass_mono_Lbeta (min_le_left _ _)
  have hΘ_ne : (snakeParamClass d β L Lβ' δ Tsum).Nonempty :=
    exists_snakeParamClass_null hd hβ hL hLβ'_pos hδ hδ_sq (hTsum_c (le_max_left _ _))
  refine ⟨fun x₀ hx₀ ↦ ?_, ?_, ?_⟩
  · rw [hM_eq]
    exact (hpt hn hLβ'_pos (fun k ↦ (mul_le_mul_of_nonneg_right (le_max_left _ _)
        hLβ'_pos.le).trans (hcrm_L k)) hδ hδ_sq
      (hTsum_c ((le_max_left _ _).trans (le_max_right _ _))) hNoise hSched
      (hlo_all (le_max_left _ _))
      ((le_of_eq (by ring : chi_pt * Cnoise⁻¹ * C₀'⁻¹ = chi_pt * (Cnoise⁻¹ * C₀'⁻¹))).trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          ((le_max_left _ _).trans hBhi_le))) x₀ hx₀).trans
      (minimax_target_mono hΘ_ne hsub _ (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P)
        (fun θ ↦ θ.f) (pointwiseLoss x₀) (inv_pos.mpr hC₁_pt) ((le_max_left _ _).trans hinv_le)
        (inv_mul_cancel_left₀ hC₁_pt.ne' _).ge)
  · rw [hM_eq]
    exact (hsup hn hLβ'_pos (fun k ↦ (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hLβ'_pos.le).trans (hcrm_L k))
      hδ hδ_sq (hTsum_c ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      hNoise hSched (((le_max_left _ _).trans (le_max_right _ _)).trans hBhi_le)
      (hlo_all ((le_max_left _ _).trans (le_max_right _ _))) hB3_le
      (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        hBhi_le)).trans
      (minimax_target_mono hΘ_ne hsub _ (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P)
        (fun θ ↦ θ.f) (supLoss (unitCube d)) (inv_pos.mpr hC₁_sup)
        (((le_max_left _ _).trans (le_max_right _ _)).trans hinv_le)
        (inv_mul_cancel_left₀ hC₁_sup.ne' _).ge)
  · rw [hM_eq]
    exact (hlp hn hLβ'_pos (fun k ↦ (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hLβ'_pos.le).trans (hcrm_L k))
      hδ hδ_sq (hTsum_c ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      hNoise hSched (hlo_all ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_of_eq (by ring : chi_lp * Cnoise⁻¹ * C₀'⁻¹ = chi_lp * (Cnoise⁻¹ * C₀'⁻¹))).trans
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
          ((le_max_left _ _).trans hBhi_le)))).trans
      (minimax_target_mono hΘ_ne hsub _ (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P)
        (fun θ ↦ θ.f) (euclideanLpLoss (unitCube d) p) (inv_pos.mpr hC₁_lp)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hinv_le)
        (inv_mul_cancel_left₀ hC₁_lp.ne' _).ge)

end

end Papers.arxiv_2407_14993

end
