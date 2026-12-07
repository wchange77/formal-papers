module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ramanujam, "Reasoning about Emergence of
   Collective Memory", arXiv:2106.11505v1, https://arxiv.org/abs/2106.11505v1, DOI:
   https://doi.org/10.4204/EPTCS.335.26. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2106_11505.ConeChambers

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational-Wall Theorem and Orthant Coverage (Leroux Cone-Chamber Proof)

This module proves the two analytic pillars of the Leroux cone-chamber extraction theorem:

- `trueWall_is_rational` (Claim 2): every true separating wall between the limit cones of `Y` and
  `Yᶜ` on a residue class is a real scalar multiple of a nonzero integer vector.
- `nonneg_subset_union_cones`: the closed limit cones of the cosets covering a residue class
  outside finitely many thin hyperplanes cover the closed nonnegative orthant `[0, ∞)^k`.
-/

public section

namespace Papers.arxiv_2106_11505

open scoped Pointwise

section ConeWalls


/-- Helper: extract a uniform positive lower bound over a finite list of downward-closed
properties on `ℝ`. -/
private theorem exists_pos_forall_list {α : Type*} {P : α → ℝ → Prop}
    (hmono : ∀ a x y, x ≤ y → P a y → P a x) :
    ∀ L : List α, (∀ a ∈ L, ∃ η : ℝ, 0 < η ∧ P a η) →
      ∃ η : ℝ, 0 < η ∧ ∀ a ∈ L, P a η
  | [], _ => ⟨1, zero_lt_one, by simp⟩
  | a :: tl, hL => by
    obtain ⟨η₁, hη₁, hP₁⟩ := hL a (List.mem_cons_self ..)
    obtain ⟨η₂, hη₂, hP₂⟩ :=
      exists_pos_forall_list hmono tl fun b hb ↦ hL b (List.mem_cons_of_mem _ hb)
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun b hb ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | htl
    · exact hmono _ _ _ (min_le_left _ _) hP₁
    · exact hmono _ _ _ (min_le_right _ _) (hP₂ b htl)

/-- **Claim 2**: Every true wall `w` of `(A, B)` on a residue class `r + D · ℕ^k` (for a set `Y`
satisfying `HasAffineSubmonoidPumping Y`) is a real scalar multiple of a nonzero integer vector! -/
theorem trueWall_is_rational {k : ℕ}
    {Y : Set (Fin k → ℕ)} (hY : HasAffineSubmonoidPumping Y)
    {D : ℕ} (hDpos : 0 < D) (r_nat : Fin k → ℕ)
    {nA nB : ℕ} {xA : Fin nA → Fin k → ℕ} {MA : Fin nA → AddSubmonoid (Fin k → ℕ)}
    {yB : Fin nB → Fin k → ℕ} {NB : Fin nB → AddSubmonoid (Fin k → ℕ)}
    (thin : List ((Fin k → ℤ) × ℤ))
    (hthin_ne : ∀ h ∈ thin, h.1 ≠ 0)
    (hcover_Y : ∀ z : Fin k → ℕ, (∃ m : Fin k → ℕ, z = r_nat + D • m) →
      (∀ h ∈ thin, intDot h.1 z ≠ h.2) →
      (z ∈ Y → ∃ i : Fin nA, z ∈ xA i +ᵥ (MA i : Set (Fin k → ℕ))) ∧
      (z ∉ Y → ∃ j : Fin nB, z ∈ yB j +ᵥ (NB j : Set (Fin k → ℕ))))
    {w : Fin k → ℝ} (hw_ne : w ≠ 0)
    (hwall : IsTrueWall (⋃ i : Fin nA, coneClosure (MA i))
      (⋃ j : Fin nB, coneClosure (NB j)) w) :
    ∃ (c : ℝ) (f : Fin k → ℤ), 0 < c ∧ f ≠ 0 ∧ ∀ r : Fin k, w r = c * (f r : ℝ) := by
  classical
  -- First prove the symmetric core assuming the `< 0 ↦ A \ B, > 0 ↦ B \ A` orientation.
  suffices hcore : ∀ (Z : Set (Fin k → ℕ)) (w' : Fin k → ℝ),
      HasAffineSubmonoidPumping Z → w' ≠ 0 →
      ∀ (mA mB : ℕ) (xA' : Fin mA → Fin k → ℕ) (MA' : Fin mA → AddSubmonoid (Fin k → ℕ))
        (yB' : Fin mB → Fin k → ℕ) (NB' : Fin mB → AddSubmonoid (Fin k → ℕ)),
      (∀ z : Fin k → ℕ, (∃ m : Fin k → ℕ, z = r_nat + D • m) →
        (∀ h ∈ thin, intDot h.1 z ≠ h.2) →
        (z ∈ Z → ∃ i : Fin mA, z ∈ xA' i +ᵥ (MA' i : Set (Fin k → ℕ))) ∧
        (z ∉ Z → ∃ j : Fin mB, z ∈ yB' j +ᵥ (NB' j : Set (Fin k → ℕ)))) →
      (∃ (p : Fin k → ℝ) (ε : ℝ), 0 < ε ∧ (∀ r : Fin k, 0 < p r) ∧ w' ⬝ᵥ p = 0 ∧
        Metric.ball p ε ⊆ { x | ∀ r : Fin k, 0 < x r } ∧
        (∀ x ∈ Metric.ball p ε, w' ⬝ᵥ x < 0 →
          x ∈ (⋃ i, coneClosure (MA' i)) \ (⋃ j, coneClosure (NB' j))) ∧
        (∀ x ∈ Metric.ball p ε, 0 < w' ⬝ᵥ x →
          x ∈ (⋃ j, coneClosure (NB' j)) \ (⋃ i, coneClosure (MA' i)))) →
      ∃ (c : ℝ) (f : Fin k → ℤ), 0 < c ∧ f ≠ 0 ∧ ∀ r : Fin k, w' r = c * (f r : ℝ) by
    rcases hwall with ⟨p, ε, hε, hp_pos, hwp, hball_pos, hord | hrev⟩
    · exact hcore Y w hY hw_ne nA nB xA MA yB NB hcover_Y
        ⟨p, ε, hε, hp_pos, hwp, hball_pos, hord⟩
    · have hcover_Yc : ∀ z : Fin k → ℕ, (∃ m : Fin k → ℕ, z = r_nat + D • m) →
          (∀ h ∈ thin, intDot h.1 z ≠ h.2) →
          (z ∈ Yᶜ → ∃ j : Fin nB, z ∈ yB j +ᵥ (NB j : Set (Fin k → ℕ))) ∧
          (z ∉ Yᶜ → ∃ i : Fin nA, z ∈ xA i +ᵥ (MA i : Set (Fin k → ℕ))) := by
        intro z hR hT
        obtain ⟨h1, h2⟩ := hcover_Y z hR hT
        exact ⟨h2, fun h ↦ h1 (not_not.mp h)⟩
      exact hcore Yᶜ w (hasAffineSubmonoidPumping_compl hY) hw_ne nB nA yB NB xA MA hcover_Yc
        ⟨p, ε, hε, hp_pos, hwp, hball_pos, hrev⟩
  intro Z w' hZ hw'_ne mA mB xA' MA' yB' NB' hcovZ
    ⟨p, ε, hε, hp_pos, hwp, hball_pos, hneg_AB, hpos_BA⟩
  -- Suppose for contradiction that `w'` is NOT a positive real multiple of an integer vector;
  -- equivalently, there exist `α, β : Fin k` with `w' α ≠ 0` and `(w' β) / (w' α) ∉ ℚ`!
  by_contra hnot_rat
  have hex_irr : ∃ α β : Fin k, w' α ≠ 0 ∧ ∀ q : ℚ, w' β / w' α ≠ (q : ℝ) := by
    have hex0 : ∃ α : Fin k, w' α ≠ 0 := by
      by_contra h; push Not at h; exact hw'_ne (funext h)
    rcases hex0 with ⟨α, hα⟩
    by_contra hno
    push Not at hno
    choose q hq using fun β : Fin k ↦ hno α β hα
    let L : ℕ := ∏ β : Fin k, (q β).den
    have hL_pos : 0 < L := Finset.prod_pos fun β _ ↦ (q β).pos
    let f0 : Fin k → ℤ := fun β ↦ (q β).num * (L / (q β).den : ℕ)
    have hf0_cast : ∀ β : Fin k, (f0 β : ℝ) = (L : ℝ) * (q β : ℝ) := by
      intro β
      have hdvd : (q β).den ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ β)
      have hden_ne : ((q β).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (q β).pos)
      simp only [f0, Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div hdvd hden_ne, Rat.cast_def]
      field_simp [hden_ne]
    have hq_alpha : (q α : ℝ) = 1 := by rw [← hq α, div_self hα]
    have hf0_ne : f0 ≠ 0 := by
      intro h0
      have h1 : (f0 α : ℝ) = 0 := by rw [h0, Pi.zero_apply, Int.cast_zero]
      rw [hf0_cast α, hq_alpha, mul_one] at h1
      exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL_pos)) h1
    rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
    · apply hnot_rat
      refine ⟨(-w' α) / (L : ℝ), -f0, div_pos (neg_pos.mpr hα_neg) (Nat.cast_pos.mpr hL_pos),
        neg_ne_zero.mpr hf0_ne, fun β ↦ ?_⟩
      simp only [Pi.neg_apply, Int.cast_neg, hf0_cast β, ← hq β]
      have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL_pos)
      field_simp [hLr, hα]
    · apply hnot_rat
      refine ⟨w' α / (L : ℝ), f0, div_pos hα_pos (Nat.cast_pos.mpr hL_pos), hf0_ne, fun β ↦ ?_⟩
      rw [hf0_cast β, ← hq β]
      have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL_pos)
      field_simp [hLr, hα]
  obtain ⟨α, β, hα_ne, hαβ_irr⟩ := hex_irr
  -- No thin hyperplane vector `(h.1 : Fin k → ℝ)` can be parallel to `w'`!
  let thinReal : List (Fin k → ℝ) := thin.map fun h r ↦ (h.1 r : ℝ)
  have hthin_nonpar : ∀ v ∈ thinReal, ∀ c : ℝ, v ≠ c • w' := by
    intro v hv c heq
    simp only [thinReal, List.mem_map] at hv
    rcases hv with ⟨h, hh, rfl⟩
    have hc_ne : c ≠ 0 := by
      intro hc0; subst hc0
      apply hthin_ne h hh
      funext r
      have hr := congrFun heq r
      simp only [zero_smul, Pi.zero_apply] at hr
      exact_mod_cast hr
    have hr_α : (h.1 α : ℝ) = c * w' α := congrFun heq α
    have hr_β : (h.1 β : ℝ) = c * w' β := congrFun heq β
    have hrat : w' β / w' α = (((h.1 β : ℚ) / (h.1 α : ℚ) : ℚ) : ℝ) := by
      have hα_int_ne : (h.1 α : ℝ) ≠ 0 := by rw [hr_α]; exact mul_ne_zero hc_ne hα_ne
      push_cast
      rw [hr_α, hr_β]
      field_simp [hc_ne, hα_ne]
    exact hαβ_irr ((h.1 β : ℚ) / (h.1 α : ℚ)) hrat
  -- Shrink `(p, ε)` inside `ker(w')` to `(p', ε')` avoiding all `thinReal`.
  obtain ⟨p', ε', hε', hwp', hsub', havoid_thin⟩ :=
    exists_ball_in_ker_disjoint_hyperplanes hε hwp thinReal hthin_nonpar
  have hp'_pos : ∀ r : Fin k, 0 < p' r := (hball_pos (hsub' (Metric.mem_ball_self hε')))
  -- Pick `q_-, q_+ ∈ D · ℕ^k` inside `cone(ball p' (ε' / 4))` with `w' ⬝ᵥ q_- < 0 < w' ⬝ᵥ q_+`
  -- and `(w' ⬝ᵥ q_+) / (-(w' ⬝ᵥ q_-)) ∉ ℚ`!
  have hpick_dir : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      ∃ (t : ℝ) (q : Fin k → ℕ), 0 < t ∧ (∀ r : Fin k, D ∣ q r) ∧
        (t • toRealVec q) ∈ Metric.ball p' (ε' / 8) ∧ 0 < sgn * (w' ⬝ᵥ toRealVec q) := by
    intro sgn hsgn
    let i0 : Fin k := α
    have hshift_sign : 0 < sgn * (w' i0 * (sgn * (if 0 < w' i0 then 1 else -1))) := by
      rcases hsgn with rfl | rfl <;> split_ifs with hpos <;>
        (rcases lt_or_gt_of_ne hα_ne with hlt | hgt <;> nlinarith)
    let dir : ℝ := sgn * (if 0 < w' i0 then 1 else -1)
    let p_side : Fin k → ℝ := p' + (ε' / 16 * dir) • Pi.single i0 1
    have hp_side_ball : p_side ∈ Metric.ball p' (ε' / 8) := by
      rw [Metric.mem_ball, dist_eq_norm, show p_side - p' = (ε' / 16 * dir) • Pi.single i0 1 by
        simp [p_side], norm_smul, Real.norm_eq_abs, Pi.norm_single, Real.norm_eq_abs, abs_one,
        mul_one]
      have hdir_abs : |dir| = 1 := by
        dsimp only [dir]; rcases hsgn with rfl | rfl <;> split_ifs <;> norm_num
      rw [abs_mul, abs_of_pos (by linarith : 0 < ε' / 16), hdir_abs, mul_one]
      linarith
    have hside_val : 0 < sgn * (w' ⬝ᵥ p_side) := by
      have hdot : w' ⬝ᵥ p_side = (ε' / 16) * (w' i0 * dir) := by
        simp only [p_side, dotProduct_add, dotProduct_smul, smul_eq_mul, hwp', zero_add]
        simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
      rw [hdot]
      have : sgn * (ε' / 16 * (w' i0 * dir)) = (ε' / 16) * (sgn * (w' i0 * dir)) := by ring
      rw [this]
      exact mul_pos (by linarith) hshift_sign
    -- Find an open ball around `p_side` inside `ball p' (ε'/8) ∩ (0,∞)^k ∩ {0 < sgn * (w' ⬝ᵥ x)}`.
    have hopen_s : IsOpen (Metric.ball p' (ε' / 8) ∩
        { x : Fin k → ℝ | ∀ r : Fin k, 0 < x r } ∩
        { x : Fin k → ℝ | 0 < sgn * (w' ⬝ᵥ x) }) := by
      refine (Metric.isOpen_ball.inter ?_).inter ?_
      · have heq : { x : Fin k → ℝ | ∀ r : Fin k, 0 < x r } =
            ⋂ r : Fin k, { x | 0 < x r } := by ext x; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun r ↦ isOpen_lt continuous_const (continuous_apply r)
      · have hdot : Continuous (fun x : Fin k → ℝ ↦ sgn * (w' ⬝ᵥ x)) := by
          simp only [dotProduct]
          exact continuous_const.mul (continuous_finsetSum _ fun r _ ↦
            continuous_const.mul (continuous_apply r))
        exact isOpen_lt continuous_const hdot
    have hp_side_pos : ∀ r : Fin k, 0 < p_side r :=
      hball_pos (hsub' (Metric.ball_subset_ball (by linarith) hp_side_ball))
    obtain ⟨ρ, hρ, hρ_sub⟩ :=
      Metric.isOpen_iff.mp hopen_s p_side ⟨⟨hp_side_ball, hp_side_pos⟩, hside_val⟩
    -- Pick a positive rational vector inside `ball p_side ρ`.
    have hrat_coord : ∀ r : Fin k, ∃ q : ℚ, p_side r < (q : ℝ) ∧ (q : ℝ) < p_side r + ρ :=
      fun r ↦ exists_rat_btwn (by linarith)
    choose qr hqr1 hqr2 using hrat_coord
    let L : ℕ := ∏ r : Fin k, (qr r).den
    have hL_pos : 0 < L := Finset.prod_pos fun r _ ↦ (qr r).pos
    let q_nat : Fin k → ℕ := fun r ↦ D * ((qr r).num.toNat * (L / (qr r).den))
    have hq_real : ((D * L : ℕ) : ℝ)⁻¹ • toRealVec q_nat = fun r ↦ (qr r : ℝ) := by
      funext r
      have hpos_q : (0 : ℚ) < qr r := by exact_mod_cast lt_trans (hp_side_pos r) (hqr1 r)
      have hnum_nn : 0 ≤ (qr r).num := le_of_lt (Rat.num_pos.mpr hpos_q)
      have hdvd : (qr r).den ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
      have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL_pos)
      have hden_ne : ((qr r).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (qr r).pos)
      simp only [Pi.smul_apply, smul_eq_mul, toRealVec_apply, q_nat, Nat.cast_mul]
      rw [Nat.cast_div hdvd hden_ne]
      have hnum_cast : (((qr r).num.toNat : ℕ) : ℝ) = ((qr r).num : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum_nn
      rw [hnum_cast, Rat.cast_def]
      field_simp [hD_ne, hL_ne, hden_ne]
    have hqr_ball : (fun r ↦ (qr r : ℝ)) ∈ Metric.ball p_side ρ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hρ]
      intro r
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hqr1 r))]
      linarith [hqr2 r]
    have hmem := hρ_sub hqr_ball
    refine ⟨((D * L : ℕ) : ℝ)⁻¹, q_nat, by positivity, fun r ↦ dvd_mul_right D _,
      by rw [hq_real]; exact hmem.1.1, ?_⟩
    have hdot_s : 0 < sgn * (w' ⬝ᵥ (fun r ↦ (qr r : ℝ))) := hmem.2
    rw [← hq_real, dotProduct_smul, smul_eq_mul] at hdot_s
    have hinv_pos : (0 : ℝ) < ((D * L : ℕ) : ℝ)⁻¹ := by positivity
    have : 0 < ((D * L : ℕ) : ℝ)⁻¹ * (sgn * (w' ⬝ᵥ toRealVec q_nat)) := by linarith
    exact (mul_pos_iff_of_pos_left hinv_pos).mp this
  obtain ⟨t_neg, q_neg, ht_neg, hD_neg, hq_neg_ball, hq_neg_sign⟩ := hpick_dir (-1) (Or.inr rfl)
  obtain ⟨t_pos0, q_pos0, ht_pos0, hD_pos0, hq_pos0_ball, hq_pos0_sign⟩ := hpick_dir 1 (Or.inl rfl)
  have hwn : w' ⬝ᵥ toRealVec q_neg < 0 := by linarith
  have hwp0 : 0 < w' ⬝ᵥ toRealVec q_pos0 := by linarith
  -- Obtain `q_pos ∈ D · ℕ^k` inside `cone(ball p' (ε' / 4))` with `w' ⬝ᵥ q_pos > 0` AND
  -- `(w' ⬝ᵥ q_pos) / (-(w' ⬝ᵥ q_neg)) ∉ ℚ`.
  have hq_pos_exists : ∃ (t_pos : ℝ) (q_pos : Fin k → ℕ), 0 < t_pos ∧ (∀ r : Fin k, D ∣ q_pos r) ∧
      (t_pos • toRealVec q_pos) ∈ Metric.ball p' (ε' / 4) ∧
      0 < w' ⬝ᵥ toRealVec q_pos ∧
      ∀ q : ℚ, (w' ⬝ᵥ toRealVec q_pos) / (-(w' ⬝ᵥ toRealVec q_neg)) ≠ (q : ℝ) := by
    by_cases hirr0 : ∀ q : ℚ, (w' ⬝ᵥ toRealVec q_pos0) / (-(w' ⬝ᵥ toRealVec q_neg)) ≠ (q : ℝ)
    · exact ⟨t_pos0, q_pos0, ht_pos0, hD_pos0,
        Metric.ball_subset_ball (by linarith) hq_pos0_ball, hwp0, hirr0⟩
    · push Not at hirr0
      rcases hirr0 with ⟨q0, hq0⟩
      -- Choose large `M : ℕ` so `M • q_pos0 + D • e_γ` stays in `cone(ball p' (ε' / 4))` with
      -- `w' > 0`.
      let B_e : ℝ := max (|w' α|) (|w' β|) * (D : ℝ)
      obtain ⟨M, hM⟩ := exists_nat_gt (max (B_e / (w' ⬝ᵥ toRealVec q_pos0) + 1)
        ((t_pos0 * (D : ℝ)) / (ε' / 8) + 1))
      have hM_pos : 0 < M := by
        have h1 : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_trans (by positivity)
          (le_max_left _ _)) hM
        exact_mod_cast h1
      have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hpert : ∀ γ : Fin k, (γ = α ∨ γ = β) →
          let q' := M • q_pos0 + D • Pi.single γ 1
          (∀ r : Fin k, D ∣ q' r) ∧
          ((t_pos0 / (M : ℝ)) • toRealVec q') ∈ Metric.ball p' (ε' / 4) ∧
          0 < w' ⬝ᵥ toRealVec q' := by
        intro γ hγ
        refine ⟨fun r ↦ ?_, ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          refine dvd_add (dvd_mul_of_dvd_right (hD_pos0 r) M) ?_
          split_ifs <;> simp
        · have hvec : (t_pos0 / (M : ℝ)) • toRealVec (M • q_pos0 + D • Pi.single γ 1) =
              t_pos0 • toRealVec q_pos0 + ((t_pos0 * (D : ℝ)) / (M : ℝ)) • Pi.single γ 1 := by
            funext r
            have hMr : (M : ℝ) ≠ 0 := ne_of_gt hM_real
            simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, toRealVec_apply, Nat.cast_add,
              Nat.cast_mul, Pi.single_apply]
            split_ifs <;> (field_simp [hMr]; ring)
          rw [hvec, Metric.mem_ball]
          have hdist1 : dist (t_pos0 • toRealVec q_pos0) p' < ε' / 8 :=
            Metric.mem_ball.mp hq_pos0_ball
          have hnorm_pert : ‖((t_pos0 * (D : ℝ)) / (M : ℝ)) •
              (Pi.single γ (1 : ℝ) : Fin k → ℝ)‖ < ε' / 8 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), Pi.norm_single,
              Real.norm_eq_abs, abs_one, mul_one]
            have hM2 : (t_pos0 * (D : ℝ)) / (ε' / 8) < (M : ℝ) := by
              have := lt_of_le_of_lt (le_max_right _ _) hM; linarith
            exact (div_lt_iff₀ hM_real).mpr ((div_lt_iff₀ (by linarith)).mp hM2 |>.trans_eq
              (mul_comm _ _))
          calc dist (t_pos0 • toRealVec q_pos0 +
                ((t_pos0 * (D : ℝ)) / (M : ℝ)) • Pi.single γ 1) p'
              ≤ dist (t_pos0 • toRealVec q_pos0 +
                ((t_pos0 * (D : ℝ)) / (M : ℝ)) • Pi.single γ 1) (t_pos0 • toRealVec q_pos0) +
                dist (t_pos0 • toRealVec q_pos0) p' := dist_triangle _ _ _
            _ = ‖((t_pos0 * (D : ℝ)) / (M : ℝ)) • (Pi.single γ (1 : ℝ) : Fin k → ℝ)‖ +
                dist (t_pos0 • toRealVec q_pos0) p' := by rw [dist_eq_norm, add_sub_cancel_left]
            _ < ε' / 8 + ε' / 8 := add_lt_add hnorm_pert hdist1
            _ = ε' / 4 := by ring
        · have hdot : w' ⬝ᵥ toRealVec (M • q_pos0 + D • Pi.single γ 1) =
              (M : ℝ) * (w' ⬝ᵥ toRealVec q_pos0) + (D : ℝ) * w' γ := by
            simp only [map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, dotProduct_add,
              dotProduct_smul, smul_eq_mul]
            congr 1
            simp only [dotProduct, toRealVec_apply, Pi.single_apply, Nat.cast_ite, Nat.cast_one,
              Nat.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]
          rw [hdot]
          have hM1 : B_e / (w' ⬝ᵥ toRealVec q_pos0) < (M : ℝ) := by
            have := lt_of_le_of_lt (le_max_left _ _) hM; linarith
          have hBe_lt : B_e < (M : ℝ) * (w' ⬝ᵥ toRealVec q_pos0) := (div_lt_iff₀ hwp0).mp hM1
          have hle_Be : |(D : ℝ) * w' γ| ≤ B_e := by
            rw [abs_mul, abs_of_pos (Nat.cast_pos.mpr hDpos), mul_comm]
            dsimp only [B_e]
            gcongr
            rcases hγ with rfl | rfl
            · exact le_max_left _ _
            · exact le_max_right _ _
          have hneg_le : -((D : ℝ) * w' γ) ≤ |(D : ℝ) * w' γ| := neg_le_abs _
          linarith
      by_cases h1 : ∀ q : ℚ,
          (w' ⬝ᵥ toRealVec (M • q_pos0 + D • Pi.single α 1)) / (-(w' ⬝ᵥ toRealVec q_neg)) ≠ (q : ℝ)
      · obtain ⟨hD1, hb1, hp1⟩ := hpert α (Or.inl rfl)
        exact ⟨t_pos0 / (M : ℝ), M • q_pos0 + D • Pi.single α 1, div_pos ht_pos0 hM_real,
          hD1, hb1, hp1, h1⟩
      · by_cases h2 : ∀ q : ℚ,
            (w' ⬝ᵥ toRealVec (M • q_pos0 + D • Pi.single β 1)) / (-(w' ⬝ᵥ toRealVec q_neg)) ≠
              (q : ℝ)
        · obtain ⟨hD2, hb2, hp2⟩ := hpert β (Or.inr rfl)
          exact ⟨t_pos0 / (M : ℝ), M • q_pos0 + D • Pi.single β 1, div_pos ht_pos0 hM_real,
            hD2, hb2, hp2, h2⟩
        · exfalso
          push Not at h1 h2
          rcases h1 with ⟨q1, hq1⟩
          rcases h2 with ⟨q2, hq2⟩
          have hdot_pert : ∀ γ : Fin k, w' ⬝ᵥ toRealVec (M • q_pos0 + D • Pi.single γ 1) =
              (M : ℝ) * (w' ⬝ᵥ toRealVec q_pos0) + (D : ℝ) * w' γ := fun γ ↦ by
            simp only [map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, dotProduct_add,
              dotProduct_smul, smul_eq_mul]
            congr 1
            simp only [dotProduct, toRealVec_apply, Pi.single_apply, Nat.cast_ite, Nat.cast_one,
              Nat.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]
          have hden_ne : -(w' ⬝ᵥ toRealVec q_neg) ≠ 0 := by linarith
          have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
          have hqα_eq : (D : ℝ) * w' α / (-(w' ⬝ᵥ toRealVec q_neg)) =
              ((q1 - (M : ℚ) * q0 : ℚ) : ℝ) := by
            rw [hdot_pert α] at hq1
            push_cast
            rw [← hq1, ← hq0]
            field_simp [hden_ne]
            ring
          have hqβ_eq : (D : ℝ) * w' β / (-(w' ⬝ᵥ toRealVec q_neg)) =
              ((q2 - (M : ℚ) * q0 : ℚ) : ℝ) := by
            rw [hdot_pert β] at hq2
            push_cast
            rw [← hq2, ← hq0]
            field_simp [hden_ne]
            ring
          have hqα_ne : ((q1 - (M : ℚ) * q0 : ℚ) : ℝ) ≠ 0 := by
            rw [← hqα_eq]
            exact div_ne_zero (mul_ne_zero hD_ne hα_ne) hden_ne
          have hratio : w' β / w' α = (((q2 - (M : ℚ) * q0) / (q1 - (M : ℚ) * q0) : ℚ) : ℝ) := by
            rw [Rat.cast_div, ← hqα_eq, ← hqβ_eq]
            field_simp [hden_ne, ne_of_lt hwn, hD_ne, hα_ne]
          exact hαβ_irr ((q2 - (M : ℚ) * q0) / (q1 - (M : ℚ) * q0)) hratio
  obtain ⟨t_pos, q_pos, ht_pos, hD_pos, hq_pos_ball, hq_pos_pos, hirr_ratio⟩ := hq_pos_exists
  -- Define the far-out threshold `T₀` so `z₀ := r_nat + T₀ • q_neg` guarantees that EVERY
  -- `z = z₀ + a • q_pos + b • q_neg` lies in `cone(ball p' (ε' / 2))`, avoids `thin`, and has
  -- `z - xA' i`, `z - yB' j ∈ cone(ball p' ε')`, with `w' ⬝ᵥ z₀ < L_A`.
  -- Use `Finset.fold` / explicit `0`-guarded bounds so `mA = 0` or `mB = 0` never fail!
  let L_A' : ℝ := -((Finset.univ : Finset (Fin mB)).sum fun j ↦ |w' ⬝ᵥ toRealVec (yB' j)|) - 1
  let U_B' : ℝ := ((Finset.univ : Finset (Fin mA)).sum fun i ↦ |w' ⬝ᵥ toRealVec (xA' i)|) + 1
  have hLA'_le : ∀ j : Fin mB, L_A' < w' ⬝ᵥ toRealVec (yB' j) := by
    intro j
    have h1 : |w' ⬝ᵥ toRealVec (yB' j)| ≤
        ∑ l : Fin mB, |w' ⬝ᵥ toRealVec (yB' l)| :=
      Finset.single_le_sum (f := fun l : Fin mB ↦ |w' ⬝ᵥ toRealVec (yB' l)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 : -(w' ⬝ᵥ toRealVec (yB' j)) ≤ |w' ⬝ᵥ toRealVec (yB' j)| := neg_le_abs _
    dsimp only [L_A']; linarith
  have hUB'_ge : ∀ i : Fin mA, w' ⬝ᵥ toRealVec (xA' i) < U_B' := by
    intro i
    have h1 : |w' ⬝ᵥ toRealVec (xA' i)| ≤
        ∑ l : Fin mA, |w' ⬝ᵥ toRealVec (xA' l)| :=
      Finset.single_le_sum (f := fun l : Fin mA ↦ |w' ⬝ᵥ toRealVec (xA' l)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have h2 : w' ⬝ᵥ toRealVec (xA' i) ≤ |w' ⬝ᵥ toRealVec (xA' i)| := le_abs_self _
    dsimp only [U_B']; linarith
  -- Lower bound on `|(h.1 : ℝ) ⬝ᵥ x|` for `x ∈ closedBall p' (ε' / 2)`!
  have hthin_gap : ∀ h ∈ thin, ∃ η_h : ℝ, 0 < η_h ∧
      ∀ x ∈ Metric.closedBall p' (ε' / 2), η_h ≤ |(fun r ↦ (h.1 r : ℝ)) ⬝ᵥ x| := by
    intro h hh
    have hcont : Continuous (fun x : Fin k → ℝ ↦ |(fun r ↦ (h.1 r : ℝ)) ⬝ᵥ x|) :=
      continuous_abs.comp (show Continuous (fun x : Fin k → ℝ ↦ (fun r ↦ (h.1 r : ℝ)) ⬝ᵥ x) by
        simp only [dotProduct]
        exact continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_apply r))
    have hcomp : IsCompact (Metric.closedBall p' (ε' / 2)) := isCompact_closedBall _ _
    have hne : (Metric.closedBall p' (ε' / 2)).Nonempty :=
      ⟨p', Metric.mem_closedBall_self (by linarith)⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hx₀_ball : x₀ ∈ Metric.ball p' ε' :=
      Metric.closedBall_subset_ball (by linarith) hx₀
    have hne0 : (fun r ↦ (h.1 r : ℝ)) ⬝ᵥ x₀ ≠ 0 :=
      havoid_thin (fun r ↦ (h.1 r : ℝ)) (List.mem_map.mpr ⟨h, hh, rfl⟩) x₀ hx₀_ball
    exact ⟨|(fun r ↦ (h.1 r : ℝ)) ⬝ᵥ x₀|, abs_pos.mpr hne0, fun x hx ↦ hmin hx⟩
  -- Uniform lower bound `η_thin > 0` across all `h ∈ thin`, and max shift `M_shift`.
  obtain ⟨η_thin, hη_thin, hthin_lb⟩ := exists_pos_forall_list
    (P := fun (h : (Fin k → ℤ) × ℤ) (η : ℝ) ↦
      ∀ x ∈ Metric.closedBall p' (ε' / 2), η ≤ |(fun r ↦ (h.1 r : ℝ)) ⬝ᵥ x|)
    (fun _ _ _ hle hP x hx ↦ le_trans hle (hP x hx)) thin hthin_gap
  let C_thin : ℝ := (thin.map fun h ↦ |(h.2 : ℝ)|).sum + 1
  let M_base : ℝ := ‖toRealVec r_nat‖ +
    (∑ i : Fin mA, ‖toRealVec (xA' i)‖) + (∑ j : Fin mB, ‖toRealVec (yB' j)‖) + 1
  -- Pick `T₀ : ℕ` large enough that `t_neg / T₀` is tiny AND `w' ⬝ᵥ (r_nat + T₀ • q_neg) < L_A'`.
  let R_need : ℝ := max (max (4 * M_base / ε') (C_thin / η_thin))
    ((w' ⬝ᵥ toRealVec r_nat - L_A') / (-(w' ⬝ᵥ toRealVec q_neg))) + 1
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (max (R_need * t_neg) R_need + 1)
  have hT₀_pos : 0 < T₀ := by
    have hRpos : 0 < R_need := by
      dsimp only [R_need]
      have : 0 ≤ max (4 * M_base / ε') (C_thin / η_thin) :=
        le_trans (by positivity) (le_max_left _ _)
      linarith [le_max_left (max (4 * M_base / ε') (C_thin / η_thin))
        ((w' ⬝ᵥ toRealVec r_nat - L_A') / (-(w' ⬝ᵥ toRealVec q_neg)))]
    have : (0 : ℝ) < (T₀ : ℝ) :=
      lt_of_lt_of_le (lt_of_lt_of_le hRpos (le_max_right (R_need * t_neg) R_need))
        (by linarith)
    exact_mod_cast this
  have hT₀_gt_R : R_need < (T₀ : ℝ) :=
    lt_of_le_of_lt (le_max_right (R_need * t_neg) R_need) (by linarith)
  have hT₀_inv : R_need < (T₀ : ℝ) / t_neg := by
    rw [lt_div_iff₀ ht_neg]
    exact lt_of_le_of_lt (le_max_left (R_need * t_neg) R_need) (by linarith)
  let z₀ : Fin k → ℕ := r_nat + T₀ • q_neg
  -- Every `z = z₀ + a • q_pos + b • q_neg` lies in `R_r`, avoids `thin`, and satisfies the
  -- two-sided threshold characterization!
  have hz_prop : ∀ a b : ℕ,
      let z := z₀ + a • q_pos + b • q_neg
      (w' ⬝ᵥ toRealVec z < L_A' → z ∈ Z) ∧ (U_B' < w' ⬝ᵥ toRealVec z → z ∉ Z) := by
    intro a b
    dsimp only
    let z := z₀ + a • q_pos + b • q_neg
    -- Write `z = r_nat + ((T₀ + b) • q_neg + a • q_pos)` and scale by
    -- `Λ⁻¹ := ((T₀ + b) / t_neg + a / t_pos)⁻¹`.
    let Λ : ℝ := ((T₀ + b : ℕ) : ℝ) / t_neg + (a : ℝ) / t_pos
    have hΛ_ge : R_need < Λ := by
      have h1 : (T₀ : ℝ) / t_neg ≤ ((T₀ + b : ℕ) : ℝ) / t_neg := by
        gcongr; exact Nat.cast_le.mpr (Nat.le_add_right _ _)
      have h2 : 0 ≤ (a : ℝ) / t_pos := by positivity
      dsimp only [Λ]; linarith
    have hRpos : 0 < R_need := by
      dsimp only [R_need]
      have : 0 ≤ max (4 * M_base / ε') (C_thin / η_thin) :=
        le_trans (by positivity) (le_max_left _ _)
      linarith [le_max_left (max (4 * M_base / ε') (C_thin / η_thin))
        ((w' ⬝ᵥ toRealVec r_nat - L_A') / (-(w' ⬝ᵥ toRealVec q_neg)))]
    have hΛ_pos : 0 < Λ := lt_trans hRpos hΛ_ge
    let y_comb : Fin k → ℝ := Λ⁻¹ • toRealVec ((T₀ + b) • q_neg + a • q_pos)
    have hy_ball : y_comb ∈ Metric.ball p' (ε' / 4) := by
      -- Convex combination of `t_neg • q_neg ∈ ball p' (ε'/8)` and `t_pos • q_pos`.
      let θ₁ : ℝ := (((T₀ + b : ℕ) : ℝ) / t_neg) / Λ
      let θ₂ : ℝ := ((a : ℝ) / t_pos) / Λ
      have hθ₁ : 0 ≤ θ₁ := by positivity
      have hθ₂ : 0 ≤ θ₂ := by positivity
      have hθsum : θ₁ + θ₂ = 1 := by
        dsimp only [θ₁, θ₂, Λ]; field_simp [ne_of_gt hΛ_pos]
      have hy_eq : y_comb = θ₁ • (t_neg • toRealVec q_neg) + θ₂ • (t_pos • toRealVec q_pos) := by
        funext r
        have hΛne : Λ ≠ 0 := ne_of_gt hΛ_pos
        have htn : t_neg ≠ 0 := ne_of_gt ht_neg
        have htp : t_pos ≠ 0 := ne_of_gt ht_pos
        simp only [y_comb, θ₁, θ₂, Pi.smul_apply, Pi.add_apply, smul_eq_mul, toRealVec_apply,
          Nat.cast_add, Nat.cast_mul]
        field_simp [hΛne, htn, htp]
      rw [hy_eq]
      exact (convex_ball p' (ε' / 4)) (Metric.ball_subset_ball (by linarith) hq_neg_ball)
        hq_pos_ball hθ₁ hθ₂ hθsum
    have hres : ∃ m : Fin k → ℕ, z = r_nat + D • m := by
      choose m_neg hm_neg using hD_neg
      choose m_pos hm_pos using hD_pos
      refine ⟨(T₀ + b) • m_neg + a • m_pos, ?_⟩
      funext r
      simp only [z, z₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm_neg, hm_pos]
      ring
    have hz_eq_r : toRealVec z = toRealVec r_nat + Λ • y_comb := by
      have hΛne : Λ ≠ 0 := ne_of_gt hΛ_pos
      funext r
      simp only [z, z₀, y_comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, toRealVec_apply,
        Nat.cast_add, Nat.cast_mul]
      field_simp [hΛne]; ring
    have hz_scaled_ball : Λ⁻¹ • toRealVec z ∈ Metric.closedBall p' (ε' / 2) := by
      have hΛne : Λ ≠ 0 := ne_of_gt hΛ_pos
      rw [hz_eq_r, smul_add, smul_smul, inv_mul_cancel₀ hΛne, one_smul, Metric.mem_closedBall]
      have h1 : dist y_comb p' < ε' / 4 := Metric.mem_ball.mp hy_ball
      have h2 : ‖Λ⁻¹ • toRealVec r_nat‖ < ε' / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΛ_pos)]
        have hM1 : 4 * M_base / ε' < Λ := lt_of_le_of_lt (le_trans (le_max_left _ _)
          (le_trans (le_max_left _ _) (by dsimp only [R_need]; linarith))) hΛ_ge
        have hr_le : ‖toRealVec r_nat‖ < M_base := by
          dsimp only [M_base]
          have hA0 : 0 ≤ ∑ i : Fin mA, ‖toRealVec (xA' i)‖ :=
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          have hB0 : 0 ≤ ∑ j : Fin mB, ‖toRealVec (yB' j)‖ :=
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          linarith
        have hmul : 4 * M_base < Λ * ε' := (div_lt_iff₀ hε').mp hM1
        have : ‖toRealVec r_nat‖ < Λ * (ε' / 4) := by linarith
        rw [inv_mul_lt_iff₀ hΛ_pos]; linarith
      calc dist (Λ⁻¹ • toRealVec r_nat + y_comb) p'
          ≤ dist (Λ⁻¹ • toRealVec r_nat + y_comb) y_comb + dist y_comb p' := dist_triangle _ _ _
        _ = ‖Λ⁻¹ • toRealVec r_nat‖ + dist y_comb p' := by rw [dist_eq_norm, add_sub_cancel_right]
        _ ≤ ε' / 4 + ε' / 4 := by linarith
        _ = ε' / 2 := by ring
    have hnot_thin : ∀ h ∈ thin, intDot h.1 z ≠ h.2 := by
      intro h hh heq
      have hlb := hthin_lb h hh (Λ⁻¹ • toRealVec z) hz_scaled_ball
      have hdot_eq : (fun r ↦ (h.1 r : ℝ)) ⬝ᵥ (Λ⁻¹ • toRealVec z) = Λ⁻¹ * (h.2 : ℝ) := by
        rw [dotProduct_smul, smul_eq_mul]
        congr 1
        have : (intDot h.1 z : ℝ) = (h.2 : ℝ) := by exact_mod_cast heq
        rwa [intDot_cast_real] at this
      rw [hdot_eq, abs_mul, abs_of_pos (inv_pos.mpr hΛ_pos)] at hlb
      have hCh : |(h.2 : ℝ)| < C_thin := by
        dsimp only [C_thin]
        have hle : |(h.2 : ℝ)| ≤ (thin.map fun h' ↦ |(h'.2 : ℝ)|).sum :=
          List.single_le_sum (fun x hx ↦ by
            simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; exact abs_nonneg _)
            _ (List.mem_map.mpr ⟨h, hh, rfl⟩)
        linarith
      have hC_lt : C_thin / η_thin < Λ := lt_of_le_of_lt (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (by dsimp only [R_need]; linarith))) hΛ_ge
      have h1 : C_thin < Λ * η_thin := (div_lt_iff₀ hη_thin).mp hC_lt
      have h2 : Λ * η_thin ≤ |(h.2 : ℝ)| := by
        have := mul_le_mul_of_nonneg_left hlb (le_of_lt hΛ_pos)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hΛ_pos), one_mul] at this
      linarith
    obtain ⟨hcA, hcB⟩ := hcovZ z hres hnot_thin
    constructor
    · intro hlt
      by_contra hz_notZ
      obtain ⟨j, n, hn_NB, hzj⟩ := hcB hz_notZ
      have hn_eq : toRealVec n = toRealVec z - toRealVec (yB' j) := by
        funext r
        have hr : yB' j r + n r = z r := congrFun hzj r
        have hrc : (yB' j r : ℝ) + (n r : ℝ) = (z r : ℝ) := by exact_mod_cast hr
        simp only [Pi.sub_apply, toRealVec_apply]; linarith
      have hn_ball : Λ⁻¹ • toRealVec n ∈ Metric.ball p' ε' := by
        have hΛne : Λ ≠ 0 := ne_of_gt hΛ_pos
        rw [hn_eq, smul_sub, Metric.mem_ball]
        have h1 : dist (Λ⁻¹ • toRealVec z) p' ≤ ε' / 2 := Metric.mem_closedBall.mp hz_scaled_ball
        have h2 : ‖Λ⁻¹ • toRealVec (yB' j)‖ < ε' / 4 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΛ_pos)]
          have hM1 : 4 * M_base / ε' < Λ := lt_of_le_of_lt (le_trans (le_max_left _ _)
            (le_trans (le_max_left _ _) (by dsimp only [R_need]; linarith))) hΛ_ge
          have hj_le : ‖toRealVec (yB' j)‖ < M_base := by
            dsimp only [M_base]
            have h1' : ‖toRealVec (yB' j)‖ ≤ ∑ l : Fin mB, ‖toRealVec (yB' l)‖ :=
              Finset.single_le_sum (f := fun l : Fin mB ↦ ‖toRealVec (yB' l)‖)
                (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
            have hA0 : 0 ≤ ∑ i : Fin mA, ‖toRealVec (xA' i)‖ :=
              Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            linarith [norm_nonneg (toRealVec r_nat)]
          have hmul : 4 * M_base < Λ * ε' := (div_lt_iff₀ hε').mp hM1
          rw [inv_mul_lt_iff₀ hΛ_pos]; linarith
        calc dist (Λ⁻¹ • toRealVec z - Λ⁻¹ • toRealVec (yB' j)) p'
            ≤ dist (Λ⁻¹ • toRealVec z - Λ⁻¹ • toRealVec (yB' j)) (Λ⁻¹ • toRealVec z) +
              dist (Λ⁻¹ • toRealVec z) p' := dist_triangle _ _ _
          _ = ‖Λ⁻¹ • toRealVec (yB' j)‖ + dist (Λ⁻¹ • toRealVec z) p' := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          _ < ε' / 4 + ε' / 2 := by linarith
          _ < ε' := by linarith
      have hn_wneg : w' ⬝ᵥ (Λ⁻¹ • toRealVec n) < 0 := by
        rw [dotProduct_smul, smul_eq_mul, hn_eq, dotProduct_sub]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr hΛ_pos) (by linarith [hLA'_le j])
      have hnotB := (hneg_AB _ (hsub' hn_ball) hn_wneg).2
      exact hnotB (Set.mem_iUnion.mpr ⟨j, smul_mem_coneClosure (le_of_lt (inv_pos.mpr hΛ_pos))
        (toRealVec_mem_coneClosure hn_NB)⟩)
    · intro hgt hz_Z
      obtain ⟨i, m, hm_MA, hzi⟩ := hcA hz_Z
      have hm_eq : toRealVec m = toRealVec z - toRealVec (xA' i) := by
        funext r
        have hr : xA' i r + m r = z r := congrFun hzi r
        have hrc : (xA' i r : ℝ) + (m r : ℝ) = (z r : ℝ) := by exact_mod_cast hr
        simp only [Pi.sub_apply, toRealVec_apply]; linarith
      have hm_ball : Λ⁻¹ • toRealVec m ∈ Metric.ball p' ε' := by
        rw [hm_eq, smul_sub, Metric.mem_ball]
        have h1 : dist (Λ⁻¹ • toRealVec z) p' ≤ ε' / 2 := Metric.mem_closedBall.mp hz_scaled_ball
        have h2 : ‖Λ⁻¹ • toRealVec (xA' i)‖ < ε' / 4 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΛ_pos)]
          have hM1 : 4 * M_base / ε' < Λ := lt_of_le_of_lt (le_trans (le_max_left _ _)
            (le_trans (le_max_left _ _) (by dsimp only [R_need]; linarith))) hΛ_ge
          have hi_le : ‖toRealVec (xA' i)‖ < M_base := by
            dsimp only [M_base]
            have h1' : ‖toRealVec (xA' i)‖ ≤ ∑ l : Fin mA, ‖toRealVec (xA' l)‖ :=
              Finset.single_le_sum (f := fun l : Fin mA ↦ ‖toRealVec (xA' l)‖)
                (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
            have hB0 : 0 ≤ ∑ j : Fin mB, ‖toRealVec (yB' j)‖ :=
              Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            linarith [norm_nonneg (toRealVec r_nat)]
          have hmul : 4 * M_base < Λ * ε' := (div_lt_iff₀ hε').mp hM1
          rw [inv_mul_lt_iff₀ hΛ_pos]; linarith
        calc dist (Λ⁻¹ • toRealVec z - Λ⁻¹ • toRealVec (xA' i)) p'
            ≤ dist (Λ⁻¹ • toRealVec z - Λ⁻¹ • toRealVec (xA' i)) (Λ⁻¹ • toRealVec z) +
              dist (Λ⁻¹ • toRealVec z) p' := dist_triangle _ _ _
          _ = ‖Λ⁻¹ • toRealVec (xA' i)‖ + dist (Λ⁻¹ • toRealVec z) p' := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          _ < ε' / 4 + ε' / 2 := by linarith
          _ < ε' := by linarith
      have hm_wpos : 0 < w' ⬝ᵥ (Λ⁻¹ • toRealVec m) := by
        rw [dotProduct_smul, smul_eq_mul, hm_eq, dotProduct_sub]
        exact mul_pos (inv_pos.mpr hΛ_pos) (by linarith [hUB'_ge i])
      have hnotA := (hpos_BA _ (hsub' hm_ball) hm_wpos).2
      exact hnotA (Set.mem_iUnion.mpr ⟨i, smul_mem_coneClosure (le_of_lt (inv_pos.mpr hΛ_pos))
        (toRealVec_mem_coneClosure hm_MA)⟩)
  -- Check `w' ⬝ᵥ toRealVec z₀ < L_A'`.
  have hz₀_lt : w' ⬝ᵥ toRealVec z₀ < L_A' := by
    have hdot : w' ⬝ᵥ toRealVec z₀ =
        w' ⬝ᵥ toRealVec r_nat + (T₀ : ℝ) * (w' ⬝ᵥ toRealVec q_neg) := by
      simp only [z₀, map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    rw [hdot]
    have hR3 : (w' ⬝ᵥ toRealVec r_nat - L_A') / (-(w' ⬝ᵥ toRealVec q_neg)) < (T₀ : ℝ) := by
      have hle : (w' ⬝ᵥ toRealVec r_nat - L_A') / (-(w' ⬝ᵥ toRealVec q_neg)) ≤ R_need := by
        dsimp only [R_need]; linarith [le_max_right (max (4 * M_base / ε') (C_thin / η_thin))
          ((w' ⬝ᵥ toRealVec r_nat - L_A') / (-(w' ⬝ᵥ toRealVec q_neg)))]
      exact lt_of_le_of_lt hle hT₀_gt_R
    have hpos_neg : 0 < -(w' ⬝ᵥ toRealVec q_neg) := by linarith
    have := (div_lt_iff₀ hpos_neg).mp hR3
    linarith
  -- Apply `HasPumping` to the 2D affine map `(a, b) ↦ z₀ + a • q_pos + b • q_neg`!
  let L2 : (Fin 2 → ℕ) →+ (Fin k → ℕ) :=
    { toFun := fun v ↦ v 0 • q_pos + v 1 • q_neg
      map_zero' := by simp
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, add_smul]
        abel }
  let Y2 : Set (Fin 2 → ℕ) := { v | z₀ + L2 v ∈ Z }
  have hY2_pump := (hZ 2 z₀ L2).1.2
  -- Build a sequence `seq : ℕ → Fin 2 → ℕ` with `w' ⬝ᵥ (z₀ + L2 (seq n))` strictly increasing
  -- below `L_A'`.
  let val2 : (Fin 2 → ℕ) → ℝ := fun v ↦ w' ⬝ᵥ toRealVec (z₀ + L2 v)
  have hval2_eq : ∀ v : Fin 2 → ℕ,
      val2 v = w' ⬝ᵥ toRealVec z₀ + (v 0 : ℝ) * (w' ⬝ᵥ toRealVec q_pos) -
        (v 1 : ℝ) * (-(w' ⬝ᵥ toRealVec q_neg)) := by
    intro v
    simp only [val2, L2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℝ, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hstep_seq : ∀ v : Fin 2 → ℕ, val2 v < L_A' →
      ∃ v' : Fin 2 → ℕ, val2 v < val2 v' ∧ val2 v' < L_A' := by
    intro v hv
    obtain ⟨u, w_v, hpos_uv, hlt_uv⟩ :=
      exists_small_pos_comb_of_irrational hq_pos_pos (by linarith : 0 < -(w' ⬝ᵥ toRealVec q_neg))
        hirr_ratio (sub_pos.mpr hv)
    refine ⟨v + ![u, w_v], ?_, ?_⟩
    · rw [hval2_eq, hval2_eq]
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add]
      linarith
    · rw [hval2_eq]
      rw [hval2_eq] at hlt_uv
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add]
      linarith
  let seqPair : ℕ → { v : Fin 2 → ℕ // val2 v < L_A' } :=
    Nat.rec ⟨0, by simpa [val2, L2] using hz₀_lt⟩ fun _ prev ↦
      ⟨(hstep_seq prev.1 prev.2).choose, (hstep_seq prev.1 prev.2).choose_spec.2⟩
  let seq : ℕ → Fin 2 → ℕ := fun n ↦ (seqPair n).1
  have hseq_lt : ∀ n : ℕ, val2 (seq n) < L_A' := fun n ↦ (seqPair n).2
  have hseq_mono : StrictMono (fun n ↦ val2 (seq n)) :=
    strictMono_nat_of_lt_succ fun n ↦ (hstep_seq (seqPair n).1 (seqPair n).2).choose_spec.1
  have hseq_mem : ∀ n : ℕ, seq n ∈ Y2 := by
    intro n
    have hlt := hseq_lt n
    have hz_eq : z₀ + L2 (seq n) = z₀ + (seq n 0) • q_pos + (seq n 1) • q_neg := by
      simp [L2, add_assoc]
    dsimp only [Y2]
    rw [Set.mem_ofPred_eq, hz_eq]
    refine (hz_prop (seq n 0) (seq n 1)).1 ?_
    dsimp only [val2] at hlt
    rwa [hz_eq] at hlt
  obtain ⟨i, j, hij, hle_ij, M2, hdiff_M2, hM2_sub⟩ := hY2_pump seq hseq_mem
  have hΔ_pos : 0 < val2 (seq j) - val2 (seq i) := sub_pos.mpr (hseq_mono hij)
  let Δ : ℝ := val2 (seq j) - val2 (seq i)
  obtain ⟨t, ht⟩ := exists_nat_gt ((U_B' - val2 (seq i)) / Δ)
  have hmem_t : seq i + t • (seq j - seq i) ∈ Y2 := hM2_sub _ (M2.nsmul_mem hdiff_M2 t)
  have hval_t : val2 (seq i + t • (seq j - seq i)) = val2 (seq i) + (t : ℝ) * Δ := by
    have hsub0 : ((seq j 0 - seq i 0 : ℕ) : ℝ) = (seq j 0 : ℝ) - (seq i 0 : ℝ) :=
      Nat.cast_sub (hle_ij 0)
    have hsub1 : ((seq j 1 - seq i 1 : ℕ) : ℝ) = (seq j 1 : ℝ) - (seq i 1 : ℝ) :=
      Nat.cast_sub (hle_ij 1)
    rw [hval2_eq, hval2_eq, show Δ = val2 (seq j) - val2 (seq i) from rfl, hval2_eq, hval2_eq]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
      hsub0, hsub1]
    ring
  have hgt_UB : U_B' < val2 (seq i + t • (seq j - seq i)) := by
    rw [hval_t]
    have := (div_lt_iff₀ hΔ_pos).mp ht
    linarith
  let vt := seq i + t • (seq j - seq i)
  have hz_eq_t : z₀ + L2 vt = z₀ + vt 0 • q_pos + vt 1 • q_neg := by simp [L2, add_assoc]
  refine (hz_prop (vt 0) (vt 1)).2 ?_ ?_
  · dsimp only [val2] at hgt_UB
    rwa [show seq i + t • (seq j - seq i) = vt from rfl, hz_eq_t] at hgt_UB
  · dsimp only [Y2] at hmem_t
    rwa [Set.mem_ofPred_eq, show seq i + t • (seq j - seq i) = vt from rfl, hz_eq_t] at hmem_t

/-- If cosets `xA i +ᵥ MA i` and `yB j +ᵥ NB j` cover all points of a residue class
`r_nat + D • ℕ^k` avoiding finitely many nontrivial integer hyperplanes `thin`, then the union of
the closed limit cones `coneClosure (MA i)` and `coneClosure (NB j)` covers the closed nonnegative
orthant `[0, ∞)^k`. -/
theorem nonneg_subset_union_cones {k : ℕ}
    {D : ℕ} (hDpos : 0 < D) (r_nat : Fin k → ℕ)
    {nA nB : ℕ} {xA : Fin nA → Fin k → ℕ} {MA : Fin nA → AddSubmonoid (Fin k → ℕ)}
    {yB : Fin nB → Fin k → ℕ} {NB : Fin nB → AddSubmonoid (Fin k → ℕ)}
    (thin : List ((Fin k → ℤ) × ℤ))
    (hthin_ne : ∀ h ∈ thin, h.1 ≠ 0)
    (hcover : ∀ z : Fin k → ℕ, (∃ m : Fin k → ℕ, z = r_nat + D • m) →
      (∀ h ∈ thin, intDot h.1 z ≠ h.2) →
      (∃ i : Fin nA, z ∈ xA i +ᵥ (MA i : Set (Fin k → ℕ))) ∨
      (∃ j : Fin nB, z ∈ yB j +ᵥ (NB j : Set (Fin k → ℕ)))) :
    { x : Fin k → ℝ | ∀ r : Fin k, 0 ≤ x r } ⊆
      (⋃ i : Fin nA, coneClosure (MA i)) ∪ (⋃ j : Fin nB, coneClosure (NB j)) := by
  let U : Set (Fin k → ℝ) :=
    (⋃ i : Fin nA, coneClosure (MA i)) ∪ (⋃ j : Fin nB, coneClosure (NB j))
  have hU_closed : IsClosed U :=
    (isClosed_iUnion_of_finite fun i ↦ isClosed_coneClosure (MA i)).union
      (isClosed_iUnion_of_finite fun j ↦ isClosed_coneClosure (NB j))
  intro p hp
  change p ∈ U
  rw [← hU_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  -- Shift `p` slightly into the strictly positive orthant `(0, ∞)^k`.
  let p₁ : Fin k → ℝ := fun r ↦ p r + ε / 4
  have hp₁_dist : dist p₁ p < ε / 2 := by
    rw [dist_pi_lt_iff (by linarith)]
    intro r
    simp only [p₁, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith : 0 < ε / 4)]
    linarith
  have hball₁_pos : ∀ x ∈ Metric.ball p₁ (ε / 8), ∀ r : Fin k, 0 < x r := by
    intro x hx r
    have hr := (dist_pi_lt_iff (by linarith)).mp (Metric.mem_ball.mp hx) r
    rw [Real.dist_eq] at hr
    have := (abs_lt.mp hr).1
    have hpr := hp r
    dsimp only [p₁] at this
    linarith
  -- Find a sub-ball `ball p₂ δ₂ ⊆ ball p₁ (ε / 8)` disjoint from all `ker(h.1)` for `h ∈ thin`.
  let thinReal : List ((Fin k → ℝ) × ℝ) := thin.map fun h ↦ (fun r ↦ (h.1 r : ℝ), 0)
  have hthinReal_ne : ∀ h ∈ thinReal, h.1 ≠ 0 := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨h, hh, rfl⟩
    intro h0
    apply hthin_ne h hh
    funext r
    have hr : (h.1 r : ℝ) = 0 := congrFun h0 r
    exact_mod_cast hr
  obtain ⟨p₂, δ₂, hδ₂, hball₂_sub, havoid⟩ :=
    exists_ball_disjoint_hyperplanes (p := p₁) (ε := ε / 8) (by linarith) thinReal hthinReal_ne
  -- Uniform compact lower bound `η > 0` for `|(h.1 : ℝ) ⬝ᵥ x|` on `closedBall p₂ (δ₂ / 2)`.
  have hthin_gap : ∀ h ∈ thin, ∃ η_h : ℝ, 0 < η_h ∧
      ∀ x ∈ Metric.closedBall p₂ (δ₂ / 2), η_h ≤ |(fun r ↦ (h.1 r : ℝ)) ⬝ᵥ x| := by
    intro h hh
    have hcont : Continuous (fun x : Fin k → ℝ ↦ |(fun r ↦ (h.1 r : ℝ)) ⬝ᵥ x|) :=
      continuous_abs.comp (show Continuous (fun x : Fin k → ℝ ↦ (fun r ↦ (h.1 r : ℝ)) ⬝ᵥ x) by
        simp only [dotProduct]
        exact continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_apply r))
    obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall p₂ (δ₂ / 2)).exists_isMinOn
      ⟨p₂, Metric.mem_closedBall_self (by linarith)⟩ hcont.continuousOn
    have hx₀_ball : x₀ ∈ Metric.ball p₂ δ₂ := Metric.closedBall_subset_ball (by linarith) hx₀
    have hne0 : (fun r ↦ (h.1 r : ℝ)) ⬝ᵥ x₀ ≠ 0 :=
      havoid (fun r ↦ (h.1 r : ℝ), 0) (List.mem_map.mpr ⟨h, hh, rfl⟩) x₀ hx₀_ball
    exact ⟨|(fun r ↦ (h.1 r : ℝ)) ⬝ᵥ x₀|, abs_pos.mpr hne0, fun x hx ↦ hmin hx⟩
  obtain ⟨η, hη_pos, hthin_lb⟩ := exists_pos_forall_list
    (P := fun (h : (Fin k → ℤ) × ℤ) (η : ℝ) ↦
      ∀ x ∈ Metric.closedBall p₂ (δ₂ / 2), η ≤ |(fun r ↦ (h.1 r : ℝ)) ⬝ᵥ x|)
    (fun _ _ _ hle hP x hx ↦ le_trans hle (hP x hx)) thin hthin_gap
  -- Pick a strictly positive rational point `q_rat` in `Metric.ball p₂ (δ₂ / 4)`.
  have hq_ex : ∀ r : Fin k, ∃ q : ℚ, p₂ r < (q : ℝ) ∧ (q : ℝ) < p₂ r + δ₂ / 4 :=
    fun r ↦ exists_rat_btwn (by linarith : p₂ r < p₂ r + δ₂ / 4)
  choose q_rat hq_gt hq_lt using hq_ex
  have hp₂_pos : ∀ r : Fin k, 0 < p₂ r :=
    hball₁_pos p₂ (hball₂_sub (Metric.mem_ball_self hδ₂))
  have hq_pos : ∀ r : Fin k, 0 < q_rat r := by
    intro r
    have : (0 : ℝ) < (q_rat r : ℝ) := lt_trans (hp₂_pos r) (hq_gt r)
    exact_mod_cast this
  let Q_den : ℕ := ∏ r : Fin k, (q_rat r).den
  have hQ_pos : 0 < Q_den := Finset.prod_pos fun r _ ↦ (q_rat r).pos
  let u : Fin k → ℕ := fun r ↦ ((q_rat r).num.toNat) * (Q_den / (q_rat r).den)
  have hu_real : (Q_den : ℝ)⁻¹ • toRealVec u = fun r ↦ (q_rat r : ℝ) := by
    funext r
    have hden_dvd : (q_rat r).den ∣ Q_den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
    have hnum_nonneg : 0 ≤ (q_rat r).num := le_of_lt (Rat.num_pos.mpr (hq_pos r))
    have hQne : (Q_den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ_pos)
    have hdne : ((q_rat r).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (q_rat r).pos)
    have hdiv_cast : ((Q_den / (q_rat r).den : ℕ) : ℝ) = (Q_den : ℝ) / ((q_rat r).den : ℝ) := by
      rw [Nat.cast_div hden_dvd hdne]
    simp only [Pi.smul_apply, smul_eq_mul, toRealVec_apply, u, Nat.cast_mul, hdiv_cast]
    have htoNat : (((q_rat r).num.toNat : ℕ) : ℝ) = ((q_rat r).num : ℝ) := by
      have : (((q_rat r).num.toNat : ℕ) : ℤ) = (q_rat r).num := Int.toNat_of_nonneg hnum_nonneg
      exact_mod_cast this
    rw [htoNat, Rat.cast_def]
    field_simp [hQne, hdne]
  have hq_ball : (Q_den : ℝ)⁻¹ • toRealVec u ∈ Metric.ball p₂ (δ₂ / 4) := by
    rw [hu_real, Metric.mem_ball, dist_pi_lt_iff (by linarith)]
    intro r
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hq_gt r))]
    linarith [hq_lt r]
  -- Pick `N : ℕ` large so `Λ := (N * D * Q_den : ℝ)` dominates shifts and `thin` constants.
  let M_base : ℝ := ‖toRealVec r_nat‖ +
    (∑ i : Fin nA, ‖toRealVec (xA i)‖) + (∑ j : Fin nB, ‖toRealVec (yB j)‖) + 1
  let C_thin : ℝ := (thin.map fun h ↦ |(h.2 : ℝ)|).sum + 1
  have hDQ_pos : (0 : ℝ) < (D : ℝ) * (Q_den : ℝ) := by positivity
  obtain ⟨N, hN⟩ :=
    exists_nat_gt ((max (4 * M_base / δ₂) (C_thin / η) + 1) / ((D : ℝ) * (Q_den : ℝ)))
  have hN_pos : 0 < N := by
    have hM0 : 0 ≤ 4 * M_base / δ₂ := by
      have : 0 ≤ M_base := by
        dsimp only [M_base]
        have h1 : 0 ≤ ∑ i : Fin nA, ‖toRealVec (xA i)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have h2 : 0 ≤ ∑ j : Fin nB, ‖toRealVec (yB j)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith [norm_nonneg (toRealVec r_nat)]
      positivity
    have hnum : 0 < max (4 * M_base / δ₂) (C_thin / η) + 1 :=
      by linarith [le_max_left (4 * M_base / δ₂) (C_thin / η)]
    have : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos hnum hDQ_pos) hN
    exact_mod_cast this
  let Λ : ℝ := (N : ℝ) * (D : ℝ) * (Q_den : ℝ)
  have hΛ_pos : 0 < Λ := by positivity
  have hΛ_gt : max (4 * M_base / δ₂) (C_thin / η) + 1 < Λ := by
    have := (div_lt_iff₀ hDQ_pos).mp hN
    dsimp only [Λ]; linarith
  let z : Fin k → ℕ := r_nat + D • (N • u)
  have hz_eq : Λ⁻¹ • toRealVec z = Λ⁻¹ • toRealVec r_nat + (Q_den : ℝ)⁻¹ • toRealVec u := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
    have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
    have hQne : (Q_den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ_pos)
    funext r
    simp only [z, Λ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, toRealVec_apply, Nat.cast_add,
      Nat.cast_mul]
    field_simp [hNne, hDne, hQne]
  have hnorm_lt : ∀ v : Fin k → ℝ, ‖v‖ < M_base → ‖Λ⁻¹ • v‖ < δ₂ / 4 := by
    intro v hv
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΛ_pos)]
    have h1 : 4 * M_base / δ₂ < Λ := lt_of_le_of_lt (le_max_left _ _) (by linarith)
    have h2 : 4 * M_base < Λ * δ₂ := (div_lt_iff₀ hδ₂).mp h1
    rw [inv_mul_lt_iff₀ hΛ_pos]
    linarith
  have hr_lt_M : ‖toRealVec r_nat‖ < M_base := by
    dsimp only [M_base]
    have h1 : 0 ≤ ∑ i : Fin nA, ‖toRealVec (xA i)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∑ j : Fin nB, ‖toRealVec (yB j)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hz_ball : Λ⁻¹ • toRealVec z ∈ Metric.closedBall p₂ (δ₂ / 2) := by
    rw [hz_eq, Metric.mem_closedBall]
    calc dist (Λ⁻¹ • toRealVec r_nat + (Q_den : ℝ)⁻¹ • toRealVec u) p₂
        ≤ dist (Λ⁻¹ • toRealVec r_nat + (Q_den : ℝ)⁻¹ • toRealVec u) ((Q_den : ℝ)⁻¹ • toRealVec u) +
          dist ((Q_den : ℝ)⁻¹ • toRealVec u) p₂ := dist_triangle _ _ _
      _ = ‖Λ⁻¹ • toRealVec r_nat‖ + dist ((Q_den : ℝ)⁻¹ • toRealVec u) p₂ := by
          rw [dist_eq_norm, add_sub_cancel_right]
      _ ≤ δ₂ / 4 + δ₂ / 4 := by
          linarith [hnorm_lt _ hr_lt_M, Metric.mem_ball.mp hq_ball]
      _ = δ₂ / 2 := by ring
  have hnot_thin : ∀ h ∈ thin, intDot h.1 z ≠ h.2 := by
    intro h hh heq
    have hlb := hthin_lb h hh (Λ⁻¹ • toRealVec z) hz_ball
    have hdot_eq : (fun r ↦ (h.1 r : ℝ)) ⬝ᵥ (Λ⁻¹ • toRealVec z) = Λ⁻¹ * (h.2 : ℝ) := by
      rw [dotProduct_smul, smul_eq_mul]
      congr 1
      have : (intDot h.1 z : ℝ) = (h.2 : ℝ) := by exact_mod_cast heq
      rwa [intDot_cast_real] at this
    rw [hdot_eq, abs_mul, abs_of_pos (inv_pos.mpr hΛ_pos)] at hlb
    have hCh : |(h.2 : ℝ)| < C_thin := by
      dsimp only [C_thin]
      have hle : |(h.2 : ℝ)| ≤ (thin.map fun h' ↦ |(h'.2 : ℝ)|).sum :=
        List.single_le_sum (fun x hx ↦ by
          simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; exact abs_nonneg _)
          _ (List.mem_map.mpr ⟨h, hh, rfl⟩)
      linarith
    have h1 : C_thin / η < Λ := lt_of_le_of_lt (le_max_right _ _) (by linarith)
    have h2 : C_thin < Λ * η := (div_lt_iff₀ hη_pos).mp h1
    have h3 : Λ * η ≤ |(h.2 : ℝ)| := by
      have := mul_le_mul_of_nonneg_left hlb (le_of_lt hΛ_pos)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hΛ_pos), one_mul] at this
    linarith
  have hshift_ball : ∀ (s m : Fin k → ℕ), s + m = z → ‖toRealVec s‖ < M_base →
      dist (Λ⁻¹ • toRealVec m) p < ε := by
    intro s m hsm hsM
    have hm_eq : toRealVec m = toRealVec z - toRealVec s := by
      funext r
      have hr : s r + m r = z r := congrFun hsm r
      have hrc : (s r : ℝ) + (m r : ℝ) = (z r : ℝ) := by exact_mod_cast hr
      simp only [Pi.sub_apply, toRealVec_apply]; linarith
    have hm_b2 : Λ⁻¹ • toRealVec m ∈ Metric.ball p₂ δ₂ := by
      rw [hm_eq, smul_sub, Metric.mem_ball]
      calc dist (Λ⁻¹ • toRealVec z - Λ⁻¹ • toRealVec s) p₂
          ≤ dist (Λ⁻¹ • toRealVec z - Λ⁻¹ • toRealVec s) (Λ⁻¹ • toRealVec z) +
            dist (Λ⁻¹ • toRealVec z) p₂ := dist_triangle _ _ _
        _ = ‖Λ⁻¹ • toRealVec s‖ + dist (Λ⁻¹ • toRealVec z) p₂ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        _ < δ₂ / 4 + δ₂ / 2 := by linarith [hnorm_lt _ hsM, Metric.mem_closedBall.mp hz_ball]
        _ < δ₂ := by linarith
    have hm_b1 : dist (Λ⁻¹ • toRealVec m) p₁ < ε / 8 := Metric.mem_ball.mp (hball₂_sub hm_b2)
    calc dist (Λ⁻¹ • toRealVec m) p
        ≤ dist (Λ⁻¹ • toRealVec m) p₁ + dist p₁ p := dist_triangle _ _ _
      _ < ε / 8 + ε / 2 := by linarith
      _ < ε := by linarith
  rcases hcover z ⟨N • u, rfl⟩ hnot_thin with ⟨i, m, hm_MA, hzi⟩ | ⟨j, n, hn_NB, hzj⟩
  · refine ⟨Λ⁻¹ • toRealVec m, Or.inl (Set.mem_iUnion.mpr ⟨i,
      smul_mem_coneClosure (le_of_lt (inv_pos.mpr hΛ_pos)) (toRealVec_mem_coneClosure hm_MA)⟩), ?_⟩
    rw [dist_comm]
    have hxM : ‖toRealVec (xA i)‖ < M_base := by
      dsimp only [M_base]
      have h1 : ‖toRealVec (xA i)‖ ≤ ∑ l : Fin nA, ‖toRealVec (xA l)‖ :=
        Finset.single_le_sum (f := fun l : Fin nA ↦ ‖toRealVec (xA l)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j : Fin nB, ‖toRealVec (yB j)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith [norm_nonneg (toRealVec r_nat)]
    exact hshift_ball (xA i) m hzi hxM
  · refine ⟨Λ⁻¹ • toRealVec n, Or.inr (Set.mem_iUnion.mpr ⟨j,
      smul_mem_coneClosure (le_of_lt (inv_pos.mpr hΛ_pos)) (toRealVec_mem_coneClosure hn_NB)⟩), ?_⟩
    rw [dist_comm]
    have hyM : ‖toRealVec (yB j)‖ < M_base := by
      dsimp only [M_base]
      have h1 : ‖toRealVec (yB j)‖ ≤ ∑ l : Fin nB, ‖toRealVec (yB l)‖ :=
        Finset.single_le_sum (f := fun l : Fin nB ↦ ‖toRealVec (yB l)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      have h2 : 0 ≤ ∑ i : Fin nA, ‖toRealVec (xA i)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith [norm_nonneg (toRealVec r_nat)]
    exact hshift_ball (yB j) n hzj hyM

end ConeWalls

end Papers.arxiv_2106_11505
