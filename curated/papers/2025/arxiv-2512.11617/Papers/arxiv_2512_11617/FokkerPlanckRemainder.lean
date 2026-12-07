module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sasha Glendinning, Susana N. Gomes,
   Marie-Therese Wolfram, "What is the optimal way to lie? From microscopic to kinetic
   descriptions of consensus control", arXiv:2512.11617v1, https://arxiv.org/abs/2512.11617v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11617.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Invariant Increments and Remainder Decay (`prop:R2tozero`)

Formalizes the quasi-invariant rescaled binary increments (`eq:rescalebin`, `eq:rescaleliar`),
the second-order `C^{2, δ}` Hölder Taylor remainder bound on `[-1, 1]`, and Proposition 4.3
(`prop:R2tozero`, `main.tex:711–775`) establishing `O(ε^{δ/2})` decay of both Boltzmann collision
remainders `R₁(ε)` and `R₂(ε)` (including the exact Dirac liar density `f_L(x) = ρ δ(x - x_d)` of
`main.tex:525`) of Glendinning, Gomes, and Wolfram (`arXiv:2512.11617v1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_11617

open Filter MeasureTheory Topology

/-! ### 1. Quasi-Invariant Rescaled Binary Increments (`eq:rescalebin`, `eq:rescaleliar`) -/

/-- Rescaled truth-teller binary increment `x_* - x` (`eq:rescalebin`, line 703). -/
def truthQuasiIncrement (P D : ℝ → ℝ) (ε x x' θ : ℝ) : ℝ :=
  ε * P x * (x' - x) + θ * D x

lemma truthQuasiIncrement_def (P D : ℝ → ℝ) (ε x x' θ : ℝ) :
    truthQuasiIncrement P D ε x x' θ = ε * P x * (x' - x) + θ * D x := rfl

lemma binaryTruthUpdate_sub_self (P D : ℝ → ℝ) (ε x x' θ : ℝ) :
    binaryTruthUpdate P D ε x x' θ - x = truthQuasiIncrement P D ε x x' θ := by
  rw [binaryTruthUpdate_def, truthQuasiIncrement_def]; ring

/-- Rescaled liar binary increment `x''_* - x''` (`eq:rescaleliar`, line 707). -/
def liarQuasiIncrement (P D : ℝ → ℝ) (ε κ xd x'' θ' : ℝ) : ℝ :=
  ε * P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'') + θ' * D x''

lemma liarQuasiIncrement_def (P D : ℝ → ℝ) (ε κ xd x'' θ' : ℝ) :
    liarQuasiIncrement P D ε κ xd x'' θ' =
      ε * P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'') + θ' * D x'' := rfl

lemma binaryLiarUpdate_sub_self {P D : ℝ → ℝ} {ε κ xd x'' θ' : ℝ} (hε : 0 < ε) :
    binaryLiarUpdate P D ε (ε * κ) xd x'' θ' - x'' = liarQuasiIncrement P D ε κ xd x'' θ' := by
  have hε0 : ε ≠ 0 := hε.ne'
  rw [binaryLiarUpdate_def, liarQuasiIncrement_def]
  have hratio : (ε * κ + ε * P x'') / (ε * κ + ε ^ 2 * P x'' ^ 2) =
      (κ + P x'') / (κ + ε * P x'' ^ 2) := by
    by_cases hd : κ + ε * P x'' ^ 2 = 0
    · have hd' : ε * κ + ε ^ 2 * P x'' ^ 2 = 0 := by
        calc ε * κ + ε ^ 2 * P x'' ^ 2 = ε * (κ + ε * P x'' ^ 2) := by ring
          _ = 0 := by rw [hd, mul_zero]
      simp [hd, hd']
    · have hd' : ε * κ + ε ^ 2 * P x'' ^ 2 ≠ 0 := fun h0 ↦ hd (mul_left_cancel₀ hε0 (by
        linarith [show ε * (κ + ε * P x'' ^ 2) = ε * κ + ε ^ 2 * P x'' ^ 2 by ring]))
      field_simp [hε0, hd, hd']
  rw [hratio]; ring

/-! ### 2. Second-Order Hölder Taylor Bound (`eq:holder-continuity`) -/

private def taylorRem2 (φ φ' φ'' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  φ y - φ x - (y - x) * φ' x - (1 / 2) * (y - x) ^ 2 * φ'' x

/-- Second-order Taylor remainder bound for functions `φ` on `[-1, 1]` whose second derivative
`φ''` is `δ`-Hölder continuous on `[-1, 1]` (`eq:holder-continuity`, line 753). -/
theorem taylor_second_order_holder_bound {φ φ' φ'' : ℝ → ℝ} {K δ : NNReal} {x y : ℝ}
    (hδ : 0 < δ)
    (hφ : ∀ z ∈ opinionInterval, HasDerivAt φ (φ' z) z)
    (hφ' : ∀ z ∈ opinionInterval, HasDerivAt φ' (φ'' z) z)
    (hHolder : HolderOnWith K δ φ'' opinionInterval)
    (hx : x ∈ opinionInterval) (hy : y ∈ opinionInterval) :
    |φ y - φ x - (y - x) * φ' x - (1 / 2) * (y - x) ^ 2 * φ'' x| ≤
      (1 / 2) * (K : ℝ) * |y - x| ^ (2 + (δ : ℝ)) := by
  have hδR : (0 : ℝ) < (δ : ℝ) := hδ
  by_cases hxy : x = y
  · subst hxy; simp [Real.zero_rpow (by linarith : (2 : ℝ) + (δ : ℝ) ≠ 0)]
  · set d := y - x; have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    set C := φ y - φ x - d * φ' x
    let g : ℝ → ℝ := fun t ↦ φ y - φ t - (y - t) * φ' t - ((y - t) / d) ^ 2 * C
    let g' : ℝ → ℝ := fun t ↦ -(y - t) * φ'' t + 2 * ((y - t) / d ^ 2) * C
    have hgx : g x = 0 := by dsimp only [g, C, d]; rw [div_self hd]; ring
    have hgy : g y = 0 := by dsimp only [g]; ring
    have hg_deriv_on : ∀ t ∈ opinionInterval, HasDerivAt g (g' t) t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ ↦ (y - s) / d) (-1 / d) t := by
        simpa using ((hasDerivAt_id' t).const_sub y).div_const d
      refine (((hasDerivAt_const t (φ y)).sub (hφ t ht)).sub
        (((hasDerivAt_id' t).const_sub y).mul (hφ' t ht))).sub
        ((hlin.pow 2).mul_const C) |>.congr_deriv ?_
      dsimp only [g']; simp only [Nat.add_one_sub_one, pow_one]; field_simp [hd]; ring
    set a := min x y; set b := max x y; have hab : a < b := min_lt_max.mpr hxy
    have hsub_Icc : Set.Icc a b ⊆ opinionInterval := fun t ht ↦ by
      rw [mem_opinionInterval] at hx hy ⊢
      exact ⟨(le_min hx.1 hy.1).trans ht.1, ht.2.trans (max_le hx.2 hy.2)⟩
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' hab
      (fun t ht ↦ (hg_deriv_on t (hsub_Icc ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg_deriv_on t (hsub_Icc (Set.Ioo_subset_Icc_self ht)))
    have hξ_mem : ξ ∈ opinionInterval := hsub_Icc (Set.Ioo_subset_Icc_self hξ)
    have hga : g a = 0 := by
      rcases le_total x y with h | h
      · simp [a, min_eq_left h, hgx]
      · simp [a, min_eq_right h, hgy]
    have hgb : g b = 0 := by
      rcases le_total x y with h | h
      · simp [b, max_eq_right h, hgy]
      · simp [b, max_eq_left h, hgx]
    rw [hga, hgb, sub_zero, zero_div] at hξ_eq
    have hyξ : y - ξ ≠ 0 := by
      have ha_lt := hξ.1; have hb_lt := hξ.2; dsimp only [a, b] at ha_lt hb_lt
      rcases le_total x y with h | h
      · rw [max_eq_right h] at hb_lt; linarith
      · rw [min_eq_right h] at ha_lt; linarith
    have hC_eq : C = (1 / 2) * d ^ 2 * φ'' ξ := by
      dsimp only [g'] at hξ_eq
      have hmul : d ^ 2 * (-(y - ξ) * φ'' ξ + 2 * ((y - ξ) / d ^ 2) * C) = 0 := by
        rw [hξ_eq, mul_zero]
      have hsimpl : -(d ^ 2 * (y - ξ) * φ'' ξ) + 2 * (y - ξ) * C = 0 := by
        have : d ^ 2 * (2 * ((y - ξ) / d ^ 2) * C) = 2 * (y - ξ) * C := by field_simp [hd]
        linarith
      rcases mul_eq_zero.mp (show (y - ξ) * (2 * C - d ^ 2 * φ'' ξ) = 0 by linarith) with h | h
      · exact absurd h hyξ
      · linarith
    have hrem_eq : φ y - φ x - d * φ' x - (1 / 2) * d ^ 2 * φ'' x =
        (1 / 2) * d ^ 2 * (φ'' ξ - φ'' x) := by
      change C - (1 / 2) * d ^ 2 * φ'' x = (1 / 2) * d ^ 2 * (φ'' ξ - φ'' x); rw [hC_eq]; ring
    rw [hrem_eq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow]
    have hdist : |φ'' ξ - φ'' x| ≤ (K : ℝ) * |ξ - x| ^ (δ : ℝ) := by
      simpa only [Real.dist_eq] using hHolder.dist_le hξ_mem hx
    have hξ_le : |ξ - x| ≤ |d| := by
      have ha_lt := hξ.1; have hb_lt := hξ.2; dsimp only [a, b] at ha_lt hb_lt; rw [abs_le]
      rcases le_total x y with h | h
      · rw [min_eq_left h] at ha_lt; rw [max_eq_right h] at hb_lt
        rw [show |d| = y - x by dsimp only [d]; rw [abs_of_nonneg (by linarith)]]
        constructor <;> linarith
      · rw [min_eq_right h] at ha_lt; rw [max_eq_left h] at hb_lt
        rw [show |d| = x - y by dsimp only [d]; rw [abs_of_nonpos (by linarith)]; ring]
        constructor <;> linarith
    have hpow : |d| ^ 2 * |d| ^ (δ : ℝ) = |d| ^ (2 + (δ : ℝ)) := by
      rw [← Real.rpow_natCast |d| 2, ← Real.rpow_add (abs_pos.mpr hd)]; norm_num
    calc 1 / 2 * |d| ^ 2 * |φ'' ξ - φ'' x|
        ≤ 1 / 2 * |d| ^ 2 * ((K : ℝ) * |ξ - x| ^ (δ : ℝ)) := by gcongr
      _ ≤ 1 / 2 * |d| ^ 2 * ((K : ℝ) * |d| ^ (δ : ℝ)) := by gcongr
      _ = 1 / 2 * (K : ℝ) * |d| ^ (2 + (δ : ℝ)) := by rw [← hpow]; ring

/-- Global-Hölder specialization of `taylor_second_order_holder_bound`. -/
theorem taylor_second_order_holder_bound_global {φ φ' φ'' : ℝ → ℝ} {K δ : NNReal} {x y : ℝ}
    (hδ : 0 < δ)
    (hφ : ∀ z ∈ opinionInterval, HasDerivAt φ (φ' z) z)
    (hφ' : ∀ z ∈ opinionInterval, HasDerivAt φ' (φ'' z) z)
    (hHolder : HolderWith K δ φ'')
    (hx : x ∈ opinionInterval) (hy : y ∈ opinionInterval) :
    |φ y - φ x - (y - x) * φ' x - (1 / 2) * (y - x) ^ 2 * φ'' x| ≤
      (1 / 2) * (K : ℝ) * |y - x| ^ (2 + (δ : ℝ)) :=
  taylor_second_order_holder_bound hδ hφ hφ' (hHolder.holderOnWith opinionInterval) hx hy

/-! ### 3. Boltzmann Taylor Remainders and Proposition 4.3 (`prop:R2tozero`) -/

private lemma rpow_add_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hle : a + b ≤ 2 * max a b := by
    have := le_max_left a b; have := le_max_right a b; linarith
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (by positivity) hle hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        gcongr; rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]

private lemma truthQuasiIncrement_rpow_bound {P D : ℝ → ℝ} {ε x x' θ δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hx : x ∈ opinionInterval) (hx' : x' ∈ opinionInterval)
    (hPx0 : 0 ≤ P x) (hPx1 : P x ≤ 1) (hDx0 : 0 ≤ D x) (hDx1 : D x ≤ 1) :
    |truthQuasiIncrement P D ε x x' θ| ^ (2 + δ) ≤
      2 ^ (2 + δ) * ((2 * ε) ^ (2 + δ) + |θ| ^ (2 + δ)) := by
  rw [mem_opinionInterval] at hx hx'
  have habs_diff : |x' - x| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  have habs_inc : |truthQuasiIncrement P D ε x x' θ| ≤ 2 * ε + |θ| := by
    rw [truthQuasiIncrement_def]
    calc |ε * P x * (x' - x) + θ * D x|
        ≤ |ε * P x * (x' - x)| + |θ * D x| := abs_add_le _ _
      _ = ε * P x * |x' - x| + |θ| * D x := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hε.le, abs_of_nonneg hPx0,
            abs_of_nonneg hDx0]
      _ ≤ ε * 1 * 2 + |θ| * 1 := by
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hPx1 hε.le) habs_diff
            (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left hDx1 (abs_nonneg θ); linarith
      _ = 2 * ε + |θ| := by ring
  calc |truthQuasiIncrement P D ε x x' θ| ^ (2 + δ)
      ≤ (2 * ε + |θ|) ^ (2 + δ) := Real.rpow_le_rpow (abs_nonneg _) habs_inc (by linarith)
    _ ≤ 2 ^ (2 + δ) * ((2 * ε) ^ (2 + δ) + |θ| ^ (2 + δ)) :=
        rpow_add_le_two_rpow (by positivity) (abs_nonneg θ) (by linarith)

private lemma liarQuasiIncrement_rpow_bound {P D : ℝ → ℝ} {ε κ xd x'' θ' δ : ℝ}
    (hε : 0 < ε) (hκ : 0 < κ) (hδ : 0 < δ)
    (hxd : xd ∈ opinionInterval) (hx'' : x'' ∈ opinionInterval)
    (hPx0 : 0 ≤ P x'') (hPx1 : P x'' ≤ 1) (hDx0 : 0 ≤ D x'') (hDx1 : D x'' ≤ 1) :
    |liarQuasiIncrement P D ε κ xd x'' θ'| ^ (2 + δ) ≤
      2 ^ (2 + δ) * ((2 * ε * ((κ + 1) / κ)) ^ (2 + δ) + |θ'| ^ (2 + δ)) := by
  rw [mem_opinionInterval] at hxd hx''
  have habs_diff : |xd - x''| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [hxd.1, hxd.2, hx''.1, hx''.2]
  have hden_pos : 0 < κ + ε * P x'' ^ 2 := by positivity
  have hratio_nonneg : 0 ≤ (κ + P x'') / (κ + ε * P x'' ^ 2) := by positivity
  have hratio_le : (κ + P x'') / (κ + ε * P x'' ^ 2) ≤ (κ + 1) / κ := by
    rw [div_le_div_iff₀ hden_pos hκ]
    have hsq : 0 ≤ ε * P x'' ^ 2 * (κ + 1) := by positivity
    nlinarith
  have habs_inc : |liarQuasiIncrement P D ε κ xd x'' θ'| ≤ 2 * ε * ((κ + 1) / κ) + |θ'| := by
    rw [liarQuasiIncrement_def]
    calc |ε * P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'') + θ' * D x''|
        ≤ |ε * P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * (xd - x'')| + |θ' * D x''| :=
          abs_add_le _ _
      _ = ε * P x'' * ((κ + P x'') / (κ + ε * P x'' ^ 2)) * |xd - x''| + |θ'| * D x'' := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hε.le, abs_of_nonneg hPx0,
            abs_of_nonneg hratio_nonneg, abs_of_nonneg hDx0]
      _ ≤ ε * 1 * ((κ + 1) / κ) * 2 + |θ'| * 1 := by
          have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hPx1 hε.le) hratio_le
            hratio_nonneg (by positivity)
          have h3 := mul_le_mul h2 habs_diff (abs_nonneg _) (by positivity)
          have h4 := mul_le_mul_of_nonneg_left hDx1 (abs_nonneg θ'); linarith
      _ = 2 * ε * ((κ + 1) / κ) + |θ'| := by ring
  calc |liarQuasiIncrement P D ε κ xd x'' θ'| ^ (2 + δ)
      ≤ (2 * ε * ((κ + 1) / κ) + |θ'|) ^ (2 + δ) :=
        Real.rpow_le_rpow (abs_nonneg _) habs_inc (by linarith)
    _ ≤ 2 ^ (2 + δ) * ((2 * ε * ((κ + 1) / κ)) ^ (2 + δ) + |θ'| ^ (2 + δ)) :=
        rpow_add_le_two_rpow (by positivity) (abs_nonneg θ') (by linarith)

/-- Taylor remainder `R₁(ε)` in the quasi-invariant truth-teller collision operator
(`sec:fokker-planck-easyP`, line 729). -/
def boltzmannRemainderTruth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P D φ φ' φ'' fT : ℝ → ℝ) (Θ : ℝ → Ω → ℝ) (cT ε : ℝ) : ℝ :=
  (1 / (cT * ε)) *
    ∫ ω, ∫ x in opinionInterval, ∫ x' in opinionInterval,
      (φ (binaryTruthUpdate P D ε x x' (Θ ε ω)) - φ x -
        truthQuasiIncrement P D ε x x' (Θ ε ω) * φ' x -
        (1 / 2) * truthQuasiIncrement P D ε x x' (Θ ε ω) ^ 2 * φ'' x) *
        fT x * fT x' ∂volume ∂volume ∂μ

lemma boltzmannRemainderTruth_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P D φ φ' φ'' fT : ℝ → ℝ) (Θ : ℝ → Ω → ℝ) (cT ε : ℝ) :
    boltzmannRemainderTruth μ P D φ φ' φ'' fT Θ cT ε =
      (1 / (cT * ε)) *
        ∫ ω, ∫ x in opinionInterval, ∫ x' in opinionInterval,
          (φ (binaryTruthUpdate P D ε x x' (Θ ε ω)) - φ x -
            truthQuasiIncrement P D ε x x' (Θ ε ω) * φ' x -
            (1 / 2) * truthQuasiIncrement P D ε x x' (Θ ε ω) ^ 2 * φ'' x) *
            fT x * fT x' ∂volume ∂volume ∂μ := rfl

/-- Taylor remainder `R₂(ε)` in the quasi-invariant liar collision operator
(`sec:fokker-planck-easyP`, line 731). -/
def boltzmannRemainderLiar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P D φ φ' φ'' fT fL : ℝ → ℝ) (Θ : ℝ → Ω → ℝ) (cL κ xd ε : ℝ) : ℝ :=
  (1 / (cL * ε)) *
    ∫ ω, ∫ x'' in opinionInterval, ∫ x' in opinionInterval,
      (φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x'' -
        liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) * φ' x'' -
        (1 / 2) * liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) ^ 2 * φ'' x'') *
        fT x'' * fL x' ∂volume ∂volume ∂μ

lemma boltzmannRemainderLiar_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P D φ φ' φ'' fT fL : ℝ → ℝ) (Θ : ℝ → Ω → ℝ) (cL κ xd ε : ℝ) :
    boltzmannRemainderLiar μ P D φ φ' φ'' fT fL Θ cL κ xd ε =
      (1 / (cL * ε)) *
        ∫ ω, ∫ x'' in opinionInterval, ∫ x' in opinionInterval,
          (φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x'' -
            liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) * φ' x'' -
            (1 / 2) * liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) ^ 2 * φ'' x'') *
            fT x'' * fL x' ∂volume ∂volume ∂μ := rfl

/-- Taylor remainder `R₂(ε)` in the quasi-invariant liar collision operator integrated against
the exact Dirac liar density `f_L(x) = ρ δ(x - x_d)` (`main.tex:525`, line 731). -/
def boltzmannRemainderLiarDirac {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P D φ φ' φ'' fT : ℝ → ℝ) (Θ : ℝ → Ω → ℝ) (cL κ ρ xd ε : ℝ) : ℝ :=
  (1 / (cL * ε)) * ρ *
    ∫ ω, ∫ x'' in opinionInterval,
      (φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x'' -
        liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) * φ' x'' -
        (1 / 2) * liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) ^ 2 * φ'' x'') *
        fT x'' ∂volume ∂μ

lemma boltzmannRemainderLiarDirac_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P D φ φ' φ'' fT : ℝ → ℝ) (Θ : ℝ → Ω → ℝ) (cL κ ρ xd ε : ℝ) :
    boltzmannRemainderLiarDirac μ P D φ φ' φ'' fT Θ cL κ ρ xd ε =
      (1 / (cL * ε)) * ρ *
        ∫ ω, ∫ x'' in opinionInterval,
          (φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x'' -
            liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) * φ' x'' -
            (1 / 2) * liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) ^ 2 * φ'' x'') *
            fT x'' ∂volume ∂μ := rfl

lemma boltzmannRemainderLiar_eq_dirac {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P D φ φ' φ'' fT fL : ℝ → ℝ} {Θ : ℝ → Ω → ℝ} {cL κ ρ xd ε : ℝ}
    (hfL_mass : ∫ x' in opinionInterval, fL x' ∂volume = ρ) :
    boltzmannRemainderLiar μ P D φ φ' φ'' fT fL Θ cL κ xd ε =
      boltzmannRemainderLiarDirac μ P D φ φ' φ'' fT Θ cL κ ρ xd ε := by
  rw [boltzmannRemainderLiar_def, boltzmannRemainderLiarDirac_def]
  have hinner : ∀ ω x'',
      (∫ x' in opinionInterval,
        (φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x'' -
          liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) * φ' x'' -
          (1 / 2) * liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) ^ 2 * φ'' x'') *
          fT x'' * fL x' ∂volume) =
      ρ * ((φ (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)) - φ x'' -
          liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) * φ' x'' -
          (1 / 2) * liarQuasiIncrement P D ε κ xd x'' (Θ ε ω) ^ 2 * φ'' x'') *
          fT x'') := fun ω x'' ↦ by rw [integral_const_mul, hfL_mass]; ring
  simp_rw [hinner, integral_const_mul]; ring

private lemma weighted_double_integral_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f₁ : ℝ → ℝ} {m₁ : ℝ} {g : Ω → ℝ} {F : Ω → ℝ → ℝ}
    (hf₁_nonneg : ∀ x ∈ opinionInterval, 0 ≤ f₁ x)
    (hf₁_int : IntegrableOn f₁ opinionInterval volume)
    (hf₁_mass : ∫ x in opinionInterval, f₁ x ∂volume = m₁)
    (hg_int : Integrable g μ) (hF : ∀ ω, ∀ x ∈ opinionInterval, |F ω x| ≤ g ω) :
    |∫ ω, ∫ x in opinionInterval, F ω x * f₁ x ∂volume ∂μ| ≤ m₁ * ∫ ω, g ω ∂μ := by
  refine (norm_integral_le_integral_norm
    (fun ω ↦ ∫ x in opinionInterval, F ω x * f₁ x ∂volume)).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hg_int.const_mul m₁) (Eventually.of_forall fun ω ↦ ?_)).trans_eq (integral_const_mul m₁ g)
  dsimp only; rw [Real.norm_eq_abs]
  refine ((norm_integral_le_integral_norm (fun x ↦ F ω x * f₁ x)).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hf₁_int.const_mul (g ω)) ?_)).trans_eq (by rw [integral_const_mul, hf₁_mass]; ring)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf₁_nonneg x hx)]
  exact mul_le_mul_of_nonneg_right (hF ω x hx) (hf₁_nonneg x hx)

private lemma remainder_eps_bound {c C_term ε δ ζ C_noise : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C_term) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hζ : 0 < ζ) :
    (1 / (c * ε)) * (C_term * ε ^ (2 + δ) + C_noise * (ε * ζ) ^ (1 + δ / 2)) ≤
      ((C_term + C_noise * ζ ^ (1 + δ / 2)) / c) * ε ^ (δ / 2) := by
  have hε0 : 0 < ε := hε.1
  have hp2 : (ε * ζ) ^ (1 + δ / 2) = ε ^ (1 + δ / 2) * ζ ^ (1 + δ / 2) :=
    Real.mul_rpow hε0.le hζ.le
  have hexp1 : ε ^ (2 + δ) ≤ ε ^ (1 + δ / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε.2.le (by linarith)
  have hexp_split : ε ^ (1 + δ / 2) = ε * ε ^ (δ / 2) := by rw [Real.rpow_add hε0, Real.rpow_one]
  calc (1 / (c * ε)) * (C_term * ε ^ (2 + δ) + C_noise * (ε * ζ) ^ (1 + δ / 2))
      ≤ (1 / (c * ε)) *
          (C_term * (ε * ε ^ (δ / 2)) + C_noise * (ε * ε ^ (δ / 2) * ζ ^ (1 + δ / 2))) := by
        rw [hp2, ← hexp_split]; gcongr
    _ = ((C_term + C_noise * ζ ^ (1 + δ / 2)) / c) * ε ^ (δ / 2) := by
        field_simp [hc.ne', hε0.ne']

private lemma tendsto_zero_of_abs_le_rpow {f : ℝ → ℝ} {M δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, |f ε| ≤ M * ε ^ (δ / 2)) :
    Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hrpow : Tendsto (fun ε : ℝ ↦ ε ^ (δ / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont := Real.continuousAt_rpow_const 0 (δ / 2) (Or.inr (by positivity))
    simpa [Real.zero_rpow (by positivity : δ / 2 ≠ 0)] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using hrpow.const_mul M))
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  simpa only [Real.norm_eq_abs] using hbound ε hε

private lemma boltzmannRemainderTruth_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {P D φ φ' φ'' fT : ℝ → ℝ} {Θ : ℝ → Ω → ℝ}
    {K δ : NNReal} {cT ζ C_noise : ℝ}
    (hδ0 : 0 < δ) (hcT : 0 < cT) (hζ : 0 < ζ)
    (hP : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1)
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    (hφ : ∀ z ∈ opinionInterval, HasDerivAt φ (φ' z) z)
    (hφ' : ∀ z ∈ opinionInterval, HasDerivAt φ' (φ'' z) z)
    (hHolder : HolderOnWith K δ φ'' opinionInterval)
    (hfT_nonneg : ∀ x ∈ opinionInterval, 0 ≤ fT x)
    (hfT_int : IntegrableOn fT opinionInterval volume)
    (hfT_mass : ∫ x in opinionInterval, fT x ∂volume = 1)
    (hsuppT : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ω, ∀ x ∈ opinionInterval, ∀ x' ∈ opinionInterval,
      binaryTruthUpdate P D ε x x' (Θ ε ω) ∈ opinionInterval)
    (hmom_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun ω ↦ |Θ ε ω| ^ (2 + (δ : ℝ))) μ)
    (hmom : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∫ ω, |Θ ε ω| ^ (2 + (δ : ℝ)) ∂μ ≤ C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2)) :
    let A_const : ℝ := (1 / 2) * (K : ℝ) * 2 ^ (2 + (δ : ℝ))
    let M₁ : ℝ :=
      (A_const * 2 ^ (2 + (δ : ℝ)) + A_const * C_noise * ζ ^ (1 + (δ : ℝ) / 2)) / cT
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      |boltzmannRemainderTruth μ P D φ φ' φ'' fT Θ cT ε| ≤ M₁ * ε ^ ((δ : ℝ) / 2) := by
  intro A_const M₁ ε hε
  have hδR : (0 : ℝ) < (δ : ℝ) := hδ0; have hε0 : 0 < ε := hε.1
  have hA_nonneg : 0 ≤ A_const := by dsimp only [A_const]; positivity
  rw [boltzmannRemainderTruth_def, abs_mul, abs_of_nonneg (by positivity)]
  have hrewrite :
      (∫ ω, ∫ x in opinionInterval, ∫ x' in opinionInterval,
        taylorRem2 φ φ' φ'' x (binaryTruthUpdate P D ε x x' (Θ ε ω)) *
          fT x * fT x' ∂volume ∂volume ∂μ) =
      ∫ ω, ∫ x in opinionInterval, (∫ x' in opinionInterval,
        taylorRem2 φ φ' φ'' x (binaryTruthUpdate P D ε x x' (Θ ε ω)) *
          fT x' ∂volume) * fT x ∂volume ∂μ := by
    congr 1 with ω; congr 1 with x; rw [← integral_mul_const]; congr 1 with x'; ring
  dsimp only [taylorRem2] at hrewrite; simp_rw [binaryTruthUpdate_sub_self] at hrewrite
  rw [hrewrite]
  have hdouble := weighted_double_integral_bound μ hfT_nonneg hfT_int hfT_mass
    (F := fun ω x ↦ ∫ x' in opinionInterval,
      taylorRem2 φ φ' φ'' x (binaryTruthUpdate P D ε x x' (Θ ε ω)) * fT x' ∂volume)
    (g := fun ω ↦ A_const * ((2 * ε) ^ (2 + (δ : ℝ)) + |Θ ε ω| ^ (2 + (δ : ℝ))))
    (Integrable.const_mul ((integrable_const _).add (hmom_int ε hε)) A_const)
    (fun ω x hx ↦ by
      refine ((norm_integral_le_integral_norm (fun x' ↦
        taylorRem2 φ φ' φ'' x (binaryTruthUpdate P D ε x x' (Θ ε ω)) * fT x')).trans
        (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hfT_int.const_mul (A_const * ((2 * ε) ^ (2 + (δ : ℝ)) + |Θ ε ω| ^ (2 + (δ : ℝ)))))
          ?_)).trans_eq (by rw [integral_const_mul, hfT_mass]; ring)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x' hx'
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfT_nonneg x' hx')]
      refine mul_le_mul_of_nonneg_right ?_ (hfT_nonneg x' hx')
      have htay := taylor_second_order_holder_bound hδ0 hφ hφ' hHolder hx
        (hsuppT ε hε ω x hx x' hx')
      rw [binaryTruthUpdate_sub_self] at htay
      have hinc := truthQuasiIncrement_rpow_bound (θ := Θ ε ω) hε0 hδR hx hx'
        (hP x hx).1 (hP x hx).2 (hD x hx).1 (hD x hx).2
      dsimp only [taylorRem2]; rw [binaryTruthUpdate_sub_self]
      calc _ ≤ (1 / 2) * (K : ℝ) * |truthQuasiIncrement P D ε x x' (Θ ε ω)| ^ (2 + (δ : ℝ)) :=
        htay
        _ ≤ (1 / 2) * (K : ℝ) *
              (2 ^ (2 + (δ : ℝ)) * ((2 * ε) ^ (2 + (δ : ℝ)) + |Θ ε ω| ^ (2 + (δ : ℝ)))) := by
            gcongr
        _ = A_const * ((2 * ε) ^ (2 + (δ : ℝ)) + |Θ ε ω| ^ (2 + (δ : ℝ))) := by
            dsimp only [A_const]; ring)
  rw [one_mul, integral_const_mul, integral_add (integrable_const _) (hmom_int ε hε),
    integral_const, probReal_univ, one_smul] at hdouble
  dsimp only [taylorRem2] at hdouble; simp_rw [binaryTruthUpdate_sub_self] at hdouble
  refine (mul_le_mul_of_nonneg_left (hdouble.trans ?_) (by positivity)).trans
    (remainder_eps_bound hcT (by positivity) hε hδR hζ)
  calc A_const * ((2 * ε) ^ (2 + (δ : ℝ)) + ∫ a, |Θ ε a| ^ (2 + (δ : ℝ)) ∂μ)
      ≤ A_const * ((2 * ε) ^ (2 + (δ : ℝ)) + C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2)) := by
        have hm := hmom ε hε; gcongr
    _ = A_const * 2 ^ (2 + (δ : ℝ)) * ε ^ (2 + (δ : ℝ)) +
          A_const * C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2) := by
        rw [Real.mul_rpow (by norm_num) hε0.le]; ring

private lemma boltzmannRemainderLiarDirac_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {P D φ φ' φ'' fT : ℝ → ℝ} {Θ : ℝ → Ω → ℝ}
    {K δ : NNReal} {κ cL ζ ρ xd C_noise : ℝ}
    (hδ0 : 0 < δ) (hκ : 0 < κ) (hcL : 0 < cL) (hζ : 0 < ζ) (hρ : 0 ≤ ρ)
    (hxd : xd ∈ opinionInterval)
    (hP : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1)
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    (hφ : ∀ z ∈ opinionInterval, HasDerivAt φ (φ' z) z)
    (hφ' : ∀ z ∈ opinionInterval, HasDerivAt φ' (φ'' z) z)
    (hHolder : HolderOnWith K δ φ'' opinionInterval)
    (hfT_nonneg : ∀ x ∈ opinionInterval, 0 ≤ fT x)
    (hfT_int : IntegrableOn fT opinionInterval volume)
    (hfT_mass : ∫ x in opinionInterval, fT x ∂volume = 1)
    (hsuppL : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ω, ∀ x'' ∈ opinionInterval,
      binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω) ∈ opinionInterval)
    (hmom_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun ω ↦ |Θ ε ω| ^ (2 + (δ : ℝ))) μ)
    (hmom : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∫ ω, |Θ ε ω| ^ (2 + (δ : ℝ)) ∂μ ≤ C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2)) :
    let A_const : ℝ := (1 / 2) * (K : ℝ) * 2 ^ (2 + (δ : ℝ))
    let M₂ : ℝ := (ρ * A_const * (2 * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) +
      ρ * A_const * C_noise * ζ ^ (1 + (δ : ℝ) / 2)) / cL
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      |boltzmannRemainderLiarDirac μ P D φ φ' φ'' fT Θ cL κ ρ xd ε| ≤ M₂ * ε ^ ((δ : ℝ) / 2) := by
  intro A_const M₂ ε hε
  have hδR : (0 : ℝ) < (δ : ℝ) := hδ0; have hε0 : 0 < ε := hε.1
  have hA_nonneg : 0 ≤ A_const := by dsimp only [A_const]; positivity
  rw [boltzmannRemainderLiarDirac_def, abs_mul, abs_of_nonneg (by positivity)]
  have hdouble := weighted_double_integral_bound μ hfT_nonneg hfT_int hfT_mass
    (F := fun ω x'' ↦ taylorRem2 φ φ' φ'' x'' (binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω)))
    (g := fun ω ↦ A_const * ((2 * ε * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) + |Θ ε ω| ^ (2 + (δ : ℝ))))
    (Integrable.const_mul ((integrable_const _).add (hmom_int ε hε)) A_const)
    (fun ω x'' hx'' ↦ by
      have htay := taylor_second_order_holder_bound hδ0 hφ hφ' hHolder hx''
        (hsuppL ε hε ω x'' hx'')
      rw [binaryLiarUpdate_sub_self hε0] at htay
      have hinc := liarQuasiIncrement_rpow_bound (θ' := Θ ε ω) hε0 hκ hδR hxd hx''
        (hP x'' hx'').1 (hP x'' hx'').2 (hD x'' hx'').1 (hD x'' hx'').2
      dsimp only [taylorRem2]; rw [binaryLiarUpdate_sub_self hε0]
      calc _ ≤ (1 / 2) * (K : ℝ) *
              |liarQuasiIncrement P D ε κ xd x'' (Θ ε ω)| ^ (2 + (δ : ℝ)) := htay
        _ ≤ (1 / 2) * (K : ℝ) * (2 ^ (2 + (δ : ℝ)) *
              ((2 * ε * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) + |Θ ε ω| ^ (2 + (δ : ℝ)))) := by gcongr
        _ = A_const * ((2 * ε * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) + |Θ ε ω| ^ (2 + (δ : ℝ))) := by
            dsimp only [A_const]; ring)
  rw [one_mul, integral_const_mul, integral_add (integrable_const _) (hmom_int ε hε),
    integral_const, probReal_univ, one_smul] at hdouble
  dsimp only [taylorRem2] at hdouble; simp_rw [binaryLiarUpdate_sub_self hε0] at hdouble
  have hp1 : (2 * ε * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) =
      (2 * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) * ε ^ (2 + (δ : ℝ)) := by
    rw [show 2 * ε * ((κ + 1) / κ) = (2 * ((κ + 1) / κ)) * ε by ring]
    exact Real.mul_rpow (by positivity) hε0.le
  have hinner :
      ρ * (A_const * ((2 * ε * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) + ∫ a, |Θ ε a| ^ (2 + (δ : ℝ)) ∂μ)) ≤
      ρ * A_const * (2 * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) * ε ^ (2 + (δ : ℝ)) +
        ρ * A_const * C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2) := by
    calc ρ * (A_const * ((2 * ε * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) +
          ∫ a, |Θ ε a| ^ (2 + (δ : ℝ)) ∂μ))
        ≤ ρ * (A_const * ((2 * ε * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) +
            C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2))) := by have hm := hmom ε hε; gcongr
      _ = ρ * A_const * (2 * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) * ε ^ (2 + (δ : ℝ)) +
            ρ * A_const * C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2) := by rw [hp1]; ring
  refine (mul_le_mul_of_nonneg_left hdouble (by positivity)).trans ?_
  calc (1 / (cL * ε)) * ρ *
        (A_const * ((2 * ε * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) + ∫ a, |Θ ε a| ^ (2 + (δ : ℝ)) ∂μ))
      = (1 / (cL * ε)) * (ρ * (A_const * ((2 * ε * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) +
          ∫ a, |Θ ε a| ^ (2 + (δ : ℝ)) ∂μ))) := by ring
    _ ≤ (1 / (cL * ε)) *
          (ρ * A_const * (2 * ((κ + 1) / κ)) ^ (2 + (δ : ℝ)) * ε ^ (2 + (δ : ℝ)) +
            ρ * A_const * C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2)) := by gcongr
    _ ≤ M₂ * ε ^ ((δ : ℝ) / 2) := remainder_eps_bound hcL (by positivity) hε hδR hζ

/-- Proposition 4.3 (`prop:R2tozero`, lines 741–775): under `C^{2, δ}` Hölder regularity of `φ`
on `[-1, 1]` (`0 < δ ≤ 1`) and `(2 + δ)`-th moment control of the rescaled noise `Θ_ε`, both
remainders `R₁(ε)` and `R₂(ε)` are `O(ε^{δ/2})` and converge to `0` as `ε → 0⁺`. -/
theorem prop_R2tozero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P D φ φ' φ'' fT fL : ℝ → ℝ} {Θ : ℝ → Ω → ℝ}
    {K δ : NNReal} {κ cT cL ζ ρ xd C_noise : ℝ}
    (hδ0 : 0 < δ) (hκ : 0 < κ) (hcT : 0 < cT) (hcL : 0 < cL) (hζ : 0 < ζ)
    (hxd : xd ∈ opinionInterval)
    (hP : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1)
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    (hφ : ∀ z ∈ opinionInterval, HasDerivAt φ (φ' z) z)
    (hφ' : ∀ z ∈ opinionInterval, HasDerivAt φ' (φ'' z) z)
    (hHolder : HolderOnWith K δ φ'' opinionInterval)
    (hfT_nonneg : ∀ x ∈ opinionInterval, 0 ≤ fT x)
    (hfT_int : IntegrableOn fT opinionInterval volume)
    (hfT_mass : ∫ x in opinionInterval, fT x ∂volume = 1)
    (hfL_nonneg : ∀ x ∈ opinionInterval, 0 ≤ fL x)
    (hfL_int : IntegrableOn fL opinionInterval volume)
    (hfL_mass : ∫ x in opinionInterval, fL x ∂volume = ρ)
    (hsuppT : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ω, ∀ x ∈ opinionInterval, ∀ x' ∈ opinionInterval,
      binaryTruthUpdate P D ε x x' (Θ ε ω) ∈ opinionInterval)
    (hsuppL : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ω, ∀ x'' ∈ opinionInterval,
      binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω) ∈ opinionInterval)
    (hmom_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun ω ↦ |Θ ε ω| ^ (2 + (δ : ℝ))) μ)
    (hmom : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∫ ω, |Θ ε ω| ^ (2 + (δ : ℝ)) ∂μ ≤ C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2)) :
    ∃ M₁ M₂ : ℝ,
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        |boltzmannRemainderTruth μ P D φ φ' φ'' fT Θ cT ε| ≤ M₁ * ε ^ ((δ : ℝ) / 2)) ∧
      Tendsto (boltzmannRemainderTruth μ P D φ φ' φ'' fT Θ cT)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        |boltzmannRemainderLiar μ P D φ φ' φ'' fT fL Θ cL κ xd ε| ≤ M₂ * ε ^ ((δ : ℝ) / 2)) ∧
      Tendsto (boltzmannRemainderLiar μ P D φ φ' φ'' fT fL Θ cL κ xd)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hδR : (0 : ℝ) < (δ : ℝ) := hδ0
  have hρ : 0 ≤ ρ := by rw [← hfL_mass]; exact setIntegral_nonneg measurableSet_Icc hfL_nonneg
  have hR₁_bound := boltzmannRemainderTruth_bound μ hδ0 hcT hζ hP hD hφ hφ' hHolder
    hfT_nonneg hfT_int hfT_mass hsuppT hmom_int hmom
  have hR₂_bound := boltzmannRemainderLiarDirac_bound μ hδ0 hκ hcL hζ hρ hxd hP hD hφ hφ' hHolder
    hfT_nonneg hfT_int hfT_mass hsuppL hmom_int hmom
  have hR₂_eq : boltzmannRemainderLiar μ P D φ φ' φ'' fT fL Θ cL κ xd =
      boltzmannRemainderLiarDirac μ P D φ φ' φ'' fT Θ cL κ ρ xd := by
    ext ε; exact boltzmannRemainderLiar_eq_dirac μ hfL_mass
  have _ := hfL_int
  rw [hR₂_eq]
  exact ⟨_, _, hR₁_bound, tendsto_zero_of_abs_le_rpow hδR hR₁_bound,
    hR₂_bound, tendsto_zero_of_abs_le_rpow hδR hR₂_bound⟩

/-- Proposition 4.3 (`prop:R2tozero`) specialized to the exact Dirac liar density
`f_L(x) = ρ δ(x - x_d)` (`main.tex:525`). -/
theorem prop_R2tozero_dirac {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P D φ φ' φ'' fT : ℝ → ℝ} {Θ : ℝ → Ω → ℝ}
    {K δ : NNReal} {κ cL ζ ρ xd C_noise : ℝ}
    (hδ0 : 0 < δ) (hκ : 0 < κ) (hcL : 0 < cL) (hζ : 0 < ζ) (hρ : 0 ≤ ρ)
    (hxd : xd ∈ opinionInterval)
    (hP : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1)
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    (hφ : ∀ z ∈ opinionInterval, HasDerivAt φ (φ' z) z)
    (hφ' : ∀ z ∈ opinionInterval, HasDerivAt φ' (φ'' z) z)
    (hHolder : HolderOnWith K δ φ'' opinionInterval)
    (hfT_nonneg : ∀ x ∈ opinionInterval, 0 ≤ fT x)
    (hfT_int : IntegrableOn fT opinionInterval volume)
    (hfT_mass : ∫ x in opinionInterval, fT x ∂volume = 1)
    (hsuppL : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ω, ∀ x'' ∈ opinionInterval,
      binaryLiarUpdate P D ε (ε * κ) xd x'' (Θ ε ω) ∈ opinionInterval)
    (hmom_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun ω ↦ |Θ ε ω| ^ (2 + (δ : ℝ))) μ)
    (hmom : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∫ ω, |Θ ε ω| ^ (2 + (δ : ℝ)) ∂μ ≤ C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2)) :
    ∃ M₂ : ℝ,
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        |boltzmannRemainderLiarDirac μ P D φ φ' φ'' fT Θ cL κ ρ xd ε| ≤ M₂ * ε ^ ((δ : ℝ) / 2)) ∧
      Tendsto (boltzmannRemainderLiarDirac μ P D φ φ' φ'' fT Θ cL κ ρ xd)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hbound := boltzmannRemainderLiarDirac_bound μ hδ0 hκ hcL hζ hρ hxd hP hD hφ hφ' hHolder
    hfT_nonneg hfT_int hfT_mass hsuppL hmom_int hmom
  exact ⟨_, hbound, tendsto_zero_of_abs_le_rpow hδ0 hbound⟩


/-- Proposition 4.3 (`prop:R2tozero`, truth-teller remainder `R₁(ε)`): under `C^{2, δ}` Hölder
regularity of `φ` on `[-1, 1]` and `(2 + δ)`-th moment control of `Θ_ε`, `R₁(ε)` is `O(ε^{δ/2})`
and converges to `0` as `ε → 0⁺`. -/
theorem prop_R2tozero_truth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {P D φ φ' φ'' fT : ℝ → ℝ} {Θ : ℝ → Ω → ℝ}
    {K δ : NNReal} {cT ζ C_noise : ℝ}
    (hδ0 : 0 < δ) (hcT : 0 < cT) (hζ : 0 < ζ)
    (hP : ∀ x ∈ opinionInterval, 0 ≤ P x ∧ P x ≤ 1)
    (hD : ∀ x ∈ opinionInterval, 0 ≤ D x ∧ D x ≤ 1)
    (hφ : ∀ z ∈ opinionInterval, HasDerivAt φ (φ' z) z)
    (hφ' : ∀ z ∈ opinionInterval, HasDerivAt φ' (φ'' z) z)
    (hHolder : HolderOnWith K δ φ'' opinionInterval)
    (hfT_nonneg : ∀ x ∈ opinionInterval, 0 ≤ fT x)
    (hfT_int : IntegrableOn fT opinionInterval volume)
    (hfT_mass : ∫ x in opinionInterval, fT x ∂volume = 1)
    (hsuppT : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ω, ∀ x ∈ opinionInterval, ∀ x' ∈ opinionInterval,
      binaryTruthUpdate P D ε x x' (Θ ε ω) ∈ opinionInterval)
    (hmom_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun ω ↦ |Θ ε ω| ^ (2 + (δ : ℝ))) μ)
    (hmom : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∫ ω, |Θ ε ω| ^ (2 + (δ : ℝ)) ∂μ ≤ C_noise * (ε * ζ) ^ (1 + (δ : ℝ) / 2)) :
    ∃ M₁ : ℝ,
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        |boltzmannRemainderTruth μ P D φ φ' φ'' fT Θ cT ε| ≤ M₁ * ε ^ ((δ : ℝ) / 2)) ∧
      Tendsto (boltzmannRemainderTruth μ P D φ φ' φ'' fT Θ cT)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hbound := boltzmannRemainderTruth_bound μ hδ0 hcT hζ hP hD hφ hφ' hHolder
    hfT_nonneg hfT_int hfT_mass hsuppT hmom_int hmom
  exact ⟨_, hbound, tendsto_zero_of_abs_le_rpow hδ0 hbound⟩

end Papers.arxiv_2512_11617
