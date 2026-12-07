module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Nicole Mücke, Dimitri
   Meunier, Arthur Gretton, "Regularized least squares learning with heavy-tailed noise is
   minimax optimal", arXiv:2505.14214 (v1), https://arxiv.org/abs/2505.14214. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import PaperLib.Analysis.PositiveOperator.Cordes
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Miscellaneous Analytical and Operator Inequalities

This module formalizes Appendix D (`\label{app:miscellaneous}`, `appendix.tex:2151–2259`) of
Mattes Mollenhauer, Nicole Mücke, Dimitri Meunier, and Arthur Gretton, *"Regularized least squares
learning with heavy-tailed noise is minimax optimal"*, `arXiv:2505.14214v1`, together with the
companion spectral qualification bounds invoked in Appendix A (`appendix.tex:223, 523, 615, 675`).

## Source Correspondence

- `\label{lem:qualification}` (`appendix.tex:2158–2170`): Tikhonov regularization qualification
  bound `tikhonov_qualification_le`, its supremum formulation `sSup_tikhonov_qualification_le`,
  its constant-`1` specialization `tikhonov_qualification_le_of_nu_le_one_or_kappa_le_one`, and
  the companion spectral bounds `rpow_add_half_div_add_le`, `sSup_rpow_add_half_div_add_le`,
  `mul_rpow_add_half_div_rpow_three_halves_le`, and
  `sSup_mul_rpow_add_half_div_rpow_three_halves_le` (`appendix.tex:223, 523, 615, 675`).
- `\label{lem:cordes}` (`appendix.tex:2176–2184`): Cordes' inequality `cordes_inequality_real`
  (and `cordes_inequality_real_of_isPositive`) for positive self-adjoint bounded operators on a
  complete real Hilbert space, deduced from complexification compatibility (`complexifyL2_nonneg`,
  `complexifyL2_rpow`, `continuousLinearMap_nonneg_iff_isPositive`) and the complex Hilbert-space
  Cordes inequality.
- `\label{lem:fromRio17Prop3.5}` and `\label{eq:fromRio17Prop3.5:1}` (`appendix.tex:2196–2222`):
  Rio's moment interpolation inequality `moment_interp_ratio_le`, `moment_interp_le`, and its
  nonnegative extension `moment_interp_le_nonneg`.
- `\label{lem:polylog_exp_bound}` (`appendix.tex:2226–2257`): polylogarithmic-polynomial pointwise
  bound `polylog_rpow_le`, exact supremum evaluation `sSup_polylog_rpow_eq`, and supremum bound
  `sSup_polylog_rpow_le`.

Source discrepancies: None. All declarations are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_14214

/-! ### Tikhonov Qualification and Companion Spectral Bounds -/

/-- Elementary sublinear power bound `u ^ ν ≤ u + 1` for `u ≥ 0` and `ν ∈ [0, 1]`. -/
private theorem rpow_le_add_one_of_le_one {u ν : ℝ} (hu : 0 ≤ u) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    u ^ ν ≤ u + 1 := by
  rcases le_or_gt u 1 with hu1 | hu1
  · exact (Real.rpow_le_one hu hu1 hν0).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le hu1.le hν1).trans (by rw [Real.rpow_one]; linarith)

/-- Sub-saturation Tikhonov qualification bound valid for all `t ≥ 0` when `0 < ν ≤ 1`. -/
private theorem tikhonov_qualification_le_of_le_one {α ν t : ℝ} (hα : 0 < α) (hν0 : 0 < ν)
    (hν1 : ν ≤ 1) (ht : 0 ≤ t) :
    α * t ^ ν / (t + α) ≤ α ^ ν := by
  have hu : 0 ≤ t / α := div_nonneg ht hα.le
  have ht_eq : t = (t / α) * α := (div_mul_cancel₀ t hα.ne').symm
  have hpow : t ^ ν = (t / α) ^ ν * α ^ ν := by
    conv_lhs => rw [ht_eq]
    exact Real.mul_rpow hu hα.le
  have hden : t + α = (t / α + 1) * α := by linear_combination ht_eq
  have hu1_pos : 0 < t / α + 1 := by linarith
  have hrew : α * t ^ ν / (t + α) = ((t / α) ^ ν / (t / α + 1)) * α ^ ν := by
    rw [hpow, hden]; field_simp [hα.ne', hu1_pos.ne']
  rw [hrew]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hα.le ν)
    ((div_le_one hu1_pos).mpr (rpow_le_add_one_of_le_one hu hν0.le hν1))

/-- Pointwise Tikhonov regularization qualification inequality on `[0, κ ^ 2]`: for `α > 0`,
`ν > 0`, `κ ≥ 0`, and `t ∈ [0, κ ^ 2]`,
`α * t ^ ν / (t + α) ≤ max 1 (κ ^ (2 * (ν - 1))) * α ^ min ν 1`. -/
theorem tikhonov_qualification_le {α ν κ t : ℝ} (hα : 0 < α) (hν : 0 < ν) (hκ : 0 ≤ κ)
    (ht : t ∈ Set.Icc (0 : ℝ) (κ ^ 2)) :
    α * t ^ ν / (t + α) ≤ max 1 (κ ^ (2 * (ν - 1))) * α ^ min ν 1 := by
  rcases le_or_gt ν 1 with hν1 | hν1
  · rw [min_eq_left hν1]
    calc
      α * t ^ ν / (t + α) ≤ α ^ ν := tikhonov_qualification_le_of_le_one hα hν hν1 ht.1
      _ = 1 * α ^ ν := (one_mul _).symm
      _ ≤ max 1 (κ ^ (2 * (ν - 1))) * α ^ ν :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hα.le ν)
  · rw [min_eq_right hν1.le, Real.rpow_one]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [Real.zero_rpow hν.ne', mul_zero, zero_div]
      exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) hα.le
    · have hpow : t ^ ν = t ^ (ν - 1) * t := by
        conv_lhs => rw [show ν = (ν - 1) + 1 by ring]
        rw [Real.rpow_add ht0, Real.rpow_one]
      have hrew : α * t ^ ν / (t + α) = t ^ (ν - 1) * (t / (t + α)) * α := by rw [hpow]; ring
      have hdiv_nonneg : 0 ≤ t / (t + α) := div_nonneg ht0.le (by linarith)
      have hdiv_le : t / (t + α) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have htκ : t ^ (ν - 1) ≤ κ ^ (2 * (ν - 1)) := by
        calc
          t ^ (ν - 1) ≤ (κ ^ 2) ^ (ν - 1) := Real.rpow_le_rpow ht.1 ht.2 (by linarith)
          _ = (κ ^ (2 : ℝ)) ^ (ν - 1) := by rw [Real.rpow_two]
          _ = κ ^ (2 * (ν - 1)) := (Real.rpow_mul hκ 2 (ν - 1)).symm
      have hprod : t ^ (ν - 1) * (t / (t + α)) ≤ κ ^ (2 * (ν - 1)) := by
        calc
          t ^ (ν - 1) * (t / (t + α)) ≤ κ ^ (2 * (ν - 1)) * 1 :=
              mul_le_mul htκ hdiv_le hdiv_nonneg (Real.rpow_nonneg hκ _)
          _ = κ ^ (2 * (ν - 1)) := mul_one _
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (hprod.trans (le_max_right _ _)) hα.le

/-- Supremum form of the Tikhonov regularization qualification inequality over `[0, κ ^ 2]`. -/
theorem sSup_tikhonov_qualification_le {α ν κ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hκ : 0 ≤ κ) :
    sSup ((fun t : ℝ ↦ α * t ^ ν / (t + α)) '' Set.Icc (0 : ℝ) (κ ^ 2)) ≤
      max 1 (κ ^ (2 * (ν - 1))) * α ^ min ν 1 := by
  refine csSup_le (Set.Nonempty.image _ ⟨0, Set.left_mem_Icc.mpr (sq_nonneg κ)⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact tikhonov_qualification_le hα hν hκ ht

/-- Constant-`1` specialization of the Tikhonov qualification bound when either `ν ≤ 1`
(sub-saturation regime, regardless of `κ`) or `κ ≤ 1`. -/
theorem tikhonov_qualification_le_of_nu_le_one_or_kappa_le_one {α ν κ t : ℝ} (hα : 0 < α)
    (hν : 0 < ν) (hκ : 0 ≤ κ) (h : ν ≤ 1 ∨ κ ≤ 1) (ht : t ∈ Set.Icc (0 : ℝ) (κ ^ 2)) :
    α * t ^ ν / (t + α) ≤ α ^ min ν 1 := by
  rcases le_or_gt ν 1 with hν1 | hν1
  · rw [min_eq_left hν1]
    exact tikhonov_qualification_le_of_le_one hα hν hν1 ht.1
  · have hκ1 : κ ≤ 1 := h.resolve_left hν1.not_ge
    have hmax : max 1 (κ ^ (2 * (ν - 1))) = 1 :=
      max_eq_left (Real.rpow_le_one hκ hκ1 (by linarith))
    simpa only [hmax, one_mul] using tikhonov_qualification_le hα hν hκ ht

/-- Pointwise spectral bound `t ^ (ν + 1 / 2) / (t + α) ≤ κ ^ (2 * ν - 1)` on `[0, κ ^ 2]`
for `α > 0` and `ν ≥ 1 / 2`. -/
theorem rpow_add_half_div_add_le {α ν κ t : ℝ} (hα : 0 < α) (hν : (1 / 2 : ℝ) ≤ ν) (hκ : 0 ≤ κ)
    (ht : t ∈ Set.Icc (0 : ℝ) (κ ^ 2)) :
    t ^ (ν + 1 / 2) / (t + α) ≤ κ ^ (2 * ν - 1) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hpos : (0 : ℝ) < ν + 1 / 2 := by linarith
    rw [Real.zero_rpow hpos.ne', zero_div]
    exact Real.rpow_nonneg hκ (2 * ν - 1)
  · have hpow : t ^ (ν + 1 / 2) = t ^ (ν - 1 / 2) * t := by
      conv_lhs => rw [show ν + 1 / 2 = (ν - 1 / 2) + 1 by ring]
      rw [Real.rpow_add ht0, Real.rpow_one]
    have hrew : t ^ (ν + 1 / 2) / (t + α) = t ^ (ν - 1 / 2) * (t / (t + α)) := by
      rw [hpow, mul_div_assoc]
    have hdiv_nonneg : 0 ≤ t / (t + α) := div_nonneg ht0.le (by linarith)
    have hdiv_le : t / (t + α) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have htκ : t ^ (ν - 1 / 2) ≤ κ ^ (2 * ν - 1) := by
      calc
        t ^ (ν - 1 / 2) ≤ (κ ^ 2) ^ (ν - 1 / 2) := Real.rpow_le_rpow ht.1 ht.2 (by linarith)
        _ = (κ ^ (2 : ℝ)) ^ (ν - 1 / 2) := by rw [Real.rpow_two]
        _ = κ ^ (2 * (ν - 1 / 2)) := (Real.rpow_mul hκ 2 (ν - 1 / 2)).symm
        _ = κ ^ (2 * ν - 1) := by ring_nf
    rw [hrew]
    exact (mul_le_mul htκ hdiv_le hdiv_nonneg (Real.rpow_nonneg hκ _)).trans (by rw [mul_one])

/-- Supremum form of `rpow_add_half_div_add_le` over `[0, κ ^ 2]`. -/
theorem sSup_rpow_add_half_div_add_le {α ν κ : ℝ} (hα : 0 < α) (hν : (1 / 2 : ℝ) ≤ ν)
    (hκ : 0 ≤ κ) :
    sSup ((fun t : ℝ ↦ t ^ (ν + 1 / 2) / (t + α)) '' Set.Icc (0 : ℝ) (κ ^ 2)) ≤
      κ ^ (2 * ν - 1) := by
  refine csSup_le (Set.Nonempty.image _ ⟨0, Set.left_mem_Icc.mpr (sq_nonneg κ)⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact rpow_add_half_div_add_le hα hν hκ ht

/-- Contraction of the extra `(t / (t + α)) ^ (1 / 2)` factor for `t ≥ 0` and `α > 0`. -/
private theorem mul_rpow_add_half_div_rpow_three_halves_le_tikhonov {α ν t : ℝ} (hα : 0 < α)
    (hν : 0 < ν) (ht : 0 ≤ t) :
    α * t ^ (ν + 1 / 2) / (t + α) ^ (3 / 2 : ℝ) ≤ α * t ^ ν / (t + α) := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · have hpos : (0 : ℝ) < ν + 1 / 2 := by linarith
    rw [Real.zero_rpow hpos.ne', Real.zero_rpow hν.ne', mul_zero, zero_div, zero_div]
  · have hden_pos : 0 < t + α := by linarith
    have hnum : t ^ (ν + 1 / 2) = t ^ ν * t ^ (1 / 2 : ℝ) := Real.rpow_add ht0 ν (1 / 2)
    have hden : (t + α) ^ (3 / 2 : ℝ) = (t + α) * (t + α) ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
      rw [Real.rpow_add hden_pos, Real.rpow_one]
    have hrew : α * t ^ (ν + 1 / 2) / (t + α) ^ (3 / 2 : ℝ) =
        (α * t ^ ν / (t + α)) * (t ^ (1 / 2 : ℝ) / (t + α) ^ (1 / 2 : ℝ)) := by
      rw [hnum, hden, ← mul_assoc, div_mul_div_comm]
    have hhalf_le : t ^ (1 / 2 : ℝ) / (t + α) ^ (1 / 2 : ℝ) ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos hden_pos _)).mpr
        (Real.rpow_le_rpow ht0.le (by linarith) (by norm_num))
    have hbase_nonneg : 0 ≤ α * t ^ ν / (t + α) :=
      div_nonneg (mul_nonneg hα.le (Real.rpow_nonneg ht0.le ν)) hden_pos.le
    rw [hrew]
    exact mul_le_of_le_one_right hbase_nonneg hhalf_le

/-- Companion qualification bound `α * t ^ (ν + 1 / 2) / (t + α) ^ (3 / 2) ≤
max 1 (κ ^ (2 * (ν - 1))) * α ^ min ν 1` on `[0, κ ^ 2]`. -/
theorem mul_rpow_add_half_div_rpow_three_halves_le {α ν κ t : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hκ : 0 ≤ κ) (ht : t ∈ Set.Icc (0 : ℝ) (κ ^ 2)) :
    α * t ^ (ν + 1 / 2) / (t + α) ^ (3 / 2 : ℝ) ≤
      max 1 (κ ^ (2 * (ν - 1))) * α ^ min ν 1 :=
  (mul_rpow_add_half_div_rpow_three_halves_le_tikhonov hα hν ht.1).trans
    (tikhonov_qualification_le hα hν hκ ht)

/-- Supremum form of `mul_rpow_add_half_div_rpow_three_halves_le` over `[0, κ ^ 2]`. -/
theorem sSup_mul_rpow_add_half_div_rpow_three_halves_le {α ν κ : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hκ : 0 ≤ κ) :
    sSup ((fun t : ℝ ↦ α * t ^ (ν + 1 / 2) / (t + α) ^ (3 / 2 : ℝ)) ''
        Set.Icc (0 : ℝ) (κ ^ 2)) ≤
      max 1 (κ ^ (2 * (ν - 1))) * α ^ min ν 1 := by
  refine csSup_le (Set.Nonempty.image _ ⟨0, Set.left_mem_Icc.mpr (sq_nonneg κ)⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact mul_rpow_add_half_div_rpow_three_halves_le hα hν hκ ht

/-! ### Cordes' Inequality on Real Hilbert Spaces -/

/-- Equivalence between Loewner nonnegativity `0 ≤ A` and `ContinuousLinearMap.IsPositive A`
for bounded linear operators on a real inner product space. -/
theorem continuousLinearMap_nonneg_iff_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →L[ℝ] H} :
    0 ≤ A ↔ A.IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive

/-- Complexification of a nonnegative bounded operator on a complete real Hilbert space is
nonnegative in the Loewner order on the complexified Hilbert space. -/
theorem complexifyL2_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →L[ℝ] H} (hA : 0 ≤ A) :
    0 ≤ A.complexifyL2 := by
  simpa only [ContinuousLinearMap.complexifyL2StarAlgHom_apply] using
    map_nonneg (ContinuousLinearMap.complexifyL2StarAlgHom H) hA

/-- Complexification commutes with real operator powers `A ^ s` for any nonnegative bounded
operator `A` on a complete real Hilbert space and any exponent `s : ℝ`. -/
theorem complexifyL2_rpow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →L[ℝ] H} (hA : 0 ≤ A) (s : ℝ) :
    (A ^ s).complexifyL2 = A.complexifyL2 ^ s := by
  have hA_cplx : 0 ≤ A.complexifyL2 := complexifyL2_nonneg hA
  have hA_sa : IsSelfAdjoint A := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSelfAdjoint
  rw [CFC.rpow_eq_cfc_real hA, CFC.rpow_eq_cfc_real hA_cplx]
  exact ContinuousLinearMap.complexifyL2_cfc (fun x : ℝ ↦ x ^ s) A

/-- Cordes' inequality for nonnegative self-adjoint bounded operators on a complete real Hilbert
space: `‖(A ^ s) ∘L (B ^ s)‖ ≤ ‖A ∘L B‖ ^ s` for `0 ≤ A`, `0 ≤ B`, and `s ∈ [0, 1]`. -/
theorem cordes_inequality_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A B : H →L[ℝ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖(A ^ s) ∘L (B ^ s)‖ ≤ ‖A ∘L B‖ ^ s := by
  rw [← ContinuousLinearMap.norm_complexifyL2 ((A ^ s) ∘L (B ^ s)),
    ContinuousLinearMap.complexifyL2_comp, complexifyL2_rpow hA s, complexifyL2_rpow hB s,
    ← ContinuousLinearMap.norm_complexifyL2 (A ∘L B), ContinuousLinearMap.complexifyL2_comp]
  exact ContinuousLinearMap.norm_rpow_comp_rpow_le
    (complexifyL2_nonneg hA) (complexifyL2_nonneg hB) hs

/-- Cordes' inequality on a complete real Hilbert space phrased in terms of
`ContinuousLinearMap.IsPositive`. -/
theorem cordes_inequality_real_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H →L[ℝ] H} (hA : A.IsPositive)
    (hB : B.IsPositive) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖(A ^ s) ∘L (B ^ s)‖ ≤ ‖A ∘L B‖ ^ s :=
  cordes_inequality_real (continuousLinearMap_nonneg_iff_isPositive.mpr hA)
    (continuousLinearMap_nonneg_iff_isPositive.mpr hB) hs

/-! ### Moment Interpolation Inequality -/

/-- Convexity of `s ↦ exp (log y * s)` on `[0, t]` yields `t * y ^ s ≤ s * y ^ t + (t - s)` for
`y > 0`, `t > 0`, and `s ∈ [0, t]`. -/
private theorem mul_rpow_le_mul_rpow_add_sub {y t s : ℝ} (hy : 0 < y) (ht : 0 < t)
    (hs : s ∈ Set.Icc (0 : ℝ) t) :
    t * y ^ s ≤ s * y ^ t + (t - s) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (Real.log y * u)
  have hf_conv : ConvexOn ℝ Set.univ f :=
    convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (Real.log y))
  have ha_nonneg : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht).mpr hs.2)
  have hb_nonneg : 0 ≤ s / t := div_nonneg hs.1 ht.le
  have hab : (1 - s / t) + s / t = 1 := sub_add_cancel 1 (s / t)
  have hcomb : (1 - s / t) • (0 : ℝ) + (s / t) • t = s := by simp [div_mul_cancel₀ s ht.ne']
  have hsec := hf_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t) ha_nonneg hb_nonneg hab
  rw [hcomb, show f 0 = 1 by simp [f], show f s = y ^ s from (Real.rpow_def_of_pos hy s).symm,
    show f t = y ^ t from (Real.rpow_def_of_pos hy t).symm, smul_eq_mul, smul_eq_mul,
    mul_one] at hsec
  have hmul := mul_le_mul_of_nonneg_left hsec ht.le
  have hrhs : t * (1 - s / t + s / t * y ^ t) = s * y ^ t + (t - s) := by
    field_simp [ht.ne']; ring
  linarith

/-- Dimensionless ratio form of the moment interpolation inequality: for `q > 2`, `ρ ∈ [2, q]`,
`a > 0`, and `x > 0`, `(q - 2) * (x / a) ^ (ρ - 2) ≤ (ρ - 2) * (x / a) ^ (q - 2) + (q - ρ)`. -/
theorem moment_interp_ratio_le {q ρ a x : ℝ} (hq : 2 < q) (hρ : ρ ∈ Set.Icc 2 q) (ha : 0 < a)
    (hx : 0 < x) :
    (q - 2) * (x / a) ^ (ρ - 2) ≤ (ρ - 2) * (x / a) ^ (q - 2) + (q - ρ) := by
  have h := mul_rpow_le_mul_rpow_add_sub (div_pos hx ha) (sub_pos.mpr hq)
    ⟨sub_nonneg.mpr hρ.1, sub_le_sub_right hρ.2 2⟩
  rwa [show (q - 2) - (ρ - 2) = q - ρ by ring] at h

/-- Rio's moment interpolation inequality: for `q > 2`, `ρ ∈ [2, q]`, `a > 0`, and `x > 0`,
`(q - 2) * x ^ ρ ≤ (ρ - 2) * a ^ (ρ - q) * x ^ q + (q - ρ) * a ^ (ρ - 2) * x ^ 2`. -/
theorem moment_interp_le {q ρ a x : ℝ} (hq : 2 < q) (hρ : ρ ∈ Set.Icc 2 q) (ha : 0 < a)
    (hx : 0 < x) :
    (q - 2) * x ^ ρ ≤ (ρ - 2) * a ^ (ρ - q) * x ^ q + (q - ρ) * a ^ (ρ - 2) * x ^ 2 := by
  have hscale_nonneg : 0 ≤ a ^ (ρ - 2) * x ^ 2 :=
    mul_nonneg (Real.rpow_nonneg ha.le _) (sq_nonneg x)
  have hmul := mul_le_mul_of_nonneg_right (moment_interp_ratio_le hq hρ ha hx) hscale_nonneg
  have ha_rho_ne : a ^ (ρ - 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hlhs : (q - 2) * (x / a) ^ (ρ - 2) * (a ^ (ρ - 2) * x ^ 2) = (q - 2) * x ^ ρ := by
    rw [Real.div_rpow hx.le ha.le]
    have hx_add : x ^ (ρ - 2) * x ^ 2 = x ^ ρ := by
      rw [← Real.rpow_two, ← Real.rpow_add hx]; ring_nf
    calc
      (q - 2) * (x ^ (ρ - 2) / a ^ (ρ - 2)) * (a ^ (ρ - 2) * x ^ 2)
          = (q - 2) * (x ^ (ρ - 2) * x ^ 2) * (a ^ (ρ - 2) / a ^ (ρ - 2)) := by ring
      _ = (q - 2) * x ^ ρ := by rw [hx_add, div_self ha_rho_ne, mul_one]
  have hrhs1 :
      (ρ - 2) * (x / a) ^ (q - 2) * (a ^ (ρ - 2) * x ^ 2) = (ρ - 2) * a ^ (ρ - q) * x ^ q := by
    rw [Real.div_rpow hx.le ha.le]
    have hx_add : x ^ (q - 2) * x ^ 2 = x ^ q := by
      rw [← Real.rpow_two, ← Real.rpow_add hx]; ring_nf
    have ha_sub : a ^ (ρ - 2) / a ^ (q - 2) = a ^ (ρ - q) := by
      rw [← Real.rpow_sub ha]; ring_nf
    calc
      (ρ - 2) * (x ^ (q - 2) / a ^ (q - 2)) * (a ^ (ρ - 2) * x ^ 2)
          = (ρ - 2) * (a ^ (ρ - 2) / a ^ (q - 2)) * (x ^ (q - 2) * x ^ 2) := by ring
      _ = (ρ - 2) * a ^ (ρ - q) * x ^ q := by rw [ha_sub, hx_add]
  rw [add_mul, hlhs, hrhs1] at hmul
  linarith

/-- Nonnegative extension of Rio's moment interpolation inequality valid for all `x ≥ 0`. -/
theorem moment_interp_le_nonneg {q ρ a x : ℝ} (hq : 2 < q) (hρ : ρ ∈ Set.Icc 2 q) (ha : 0 < a)
    (hx : 0 ≤ x) :
    (q - 2) * x ^ ρ ≤ (ρ - 2) * a ^ (ρ - q) * x ^ q + (q - ρ) * a ^ (ρ - 2) * x ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hρ_pos : 0 < ρ := by linarith [hρ.1]
    have hq_pos : 0 < q := by linarith
    simp [Real.zero_rpow hρ_pos.ne', Real.zero_rpow hq_pos.ne']
  · exact moment_interp_le hq hρ ha hx_pos

/-! ### Polylogarithmic-Polynomial Supremum Bound -/

/-- Transformed exponential-polynomial bound `x ^ q * exp (-(s * x)) ≤ exp (-q) * (q / s) ^ q`
for `s > 0`, `q > 0`, and `x ≥ 0`. -/
private theorem rpow_mul_exp_neg_mul_le {s q x : ℝ} (hs : 0 < s) (hq : 0 < q) (hx : 0 ≤ x) :
    x ^ q * Real.exp (-(s * x)) ≤ Real.exp (-q) * (q / s) ^ q := by
  have hlin : s * x / q ≤ Real.exp (s * x / q - 1) := by
    have h := Real.add_one_le_exp (s * x / q - 1); linarith
  have hpow : (s * x / q) ^ q ≤ (Real.exp (s * x / q - 1)) ^ q :=
    Real.rpow_le_rpow (div_nonneg (mul_nonneg hs.le hx) hq.le) hlin hq.le
  have hlhs : (s * x / q) ^ q = x ^ q / (q / s) ^ q := by
    rw [show s * x / q = x / (q / s) by field_simp [hs.ne', hq.ne'],
      Real.div_rpow hx (div_pos hq hs).le]
  have hrhs : (Real.exp (s * x / q - 1)) ^ q = Real.exp (s * x) * Real.exp (-q) := by
    rw [← Real.exp_mul, sub_mul, div_mul_cancel₀ _ hq.ne', one_mul, sub_eq_add_neg, Real.exp_add]
  rw [hlhs, hrhs] at hpow
  have hmul1 : x ^ q ≤ Real.exp (s * x) * Real.exp (-q) * (q / s) ^ q :=
    (div_le_iff₀ (Real.rpow_pos_of_pos (div_pos hq hs) q)).mp hpow
  calc
    x ^ q * Real.exp (-(s * x))
        ≤ Real.exp (s * x) * Real.exp (-q) * (q / s) ^ q * Real.exp (-(s * x)) :=
          mul_le_mul_of_nonneg_right hmul1 (Real.exp_pos (-(s * x))).le
    _ = (Real.exp (s * x) * Real.exp (-(s * x))) * (Real.exp (-q) * (q / s) ^ q) := by ring
    _ = Real.exp (-q) * (q / s) ^ q := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Pointwise polylogarithmic-polynomial bound on `(0, 1)`: for `s > 0`, `q > 0`, and
`α ∈ (0, 1)`, `Real.log (1 / α) ^ q * α ^ s ≤ Real.exp (-q) * (q / s) ^ q`. -/
theorem polylog_rpow_le {s q α : ℝ} (hs : 0 < s) (hq : 0 < q) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (1 / α) ^ q * α ^ s ≤ Real.exp (-q) * (q / s) ^ q := by
  have hx_nonneg : 0 ≤ Real.log (1 / α) := (Real.log_pos (one_lt_one_div hα.1 hα.2)).le
  have hα_rpow : α ^ s = Real.exp (-(s * Real.log (1 / α))) := by
    rw [one_div, Real.log_inv, Real.rpow_def_of_pos hα.1 s]; ring_nf
  rw [hα_rpow]
  exact rpow_mul_exp_neg_mul_le hs hq hx_nonneg

/-- Exact supremum of `α ↦ Real.log (1 / α) ^ q * α ^ s` over `α ∈ (0, 1)`, attained at the
interior maximizer `α = Real.exp (-(q / s))`. -/
theorem sSup_polylog_rpow_eq {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    sSup ((fun α : ℝ ↦ Real.log (1 / α) ^ q * α ^ s) '' Set.Ioo (0 : ℝ) 1) =
      Real.exp (-q) * (q / s) ^ q := by
  have hupper : ∀ y ∈ (fun α : ℝ ↦ Real.log (1 / α) ^ q * α ^ s) '' Set.Ioo (0 : ℝ) 1,
      y ≤ Real.exp (-q) * (q / s) ^ q := by
    rintro _ ⟨α, hα, rfl⟩; exact polylog_rpow_le hs hq hα
  let α₀ : ℝ := Real.exp (-(q / s))
  have hα₀_mem : α₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hq hs))⟩
  have hα₀_val : Real.log (1 / α₀) ^ q * α₀ ^ s = Real.exp (-q) * (q / s) ^ q := by
    have hlog : Real.log (1 / α₀) = q / s := by simp [α₀, one_div, ← Real.exp_neg]
    have hrpow : α₀ ^ s = Real.exp (-q) := by
      dsimp [α₀]; rw [← Real.exp_mul, neg_mul, div_mul_cancel₀ _ hs.ne']
    rw [hlog, hrpow, mul_comm]
  refine le_antisymm (csSup_le ⟨_, ⟨α₀, hα₀_mem, rfl⟩⟩ hupper) ?_
  exact le_csSup ⟨Real.exp (-q) * (q / s) ^ q, hupper⟩ ⟨α₀, hα₀_mem, hα₀_val⟩

/-- Supremum polylogarithmic-polynomial inequality over `(0, 1)`. -/
theorem sSup_polylog_rpow_le {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    sSup ((fun α : ℝ ↦ Real.log (1 / α) ^ q * α ^ s) '' Set.Ioo (0 : ℝ) 1) ≤
      Real.exp (-q) * (q / s) ^ q :=
  (sSup_polylog_rpow_eq hs hq).le

end Papers.arxiv_2505_14214
