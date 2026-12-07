module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Becker, Konstantinos Panagiotou,
   "Limit Laws for Consensus Protocols on the Complete Graph", arXiv:2605.19131 (v2),
   https://arxiv.org/abs/2605.19131v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19131.SchroderLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Strict Monotonicity of `h` and Oscillation Bound for `g`

This module establishes the derivative lower bounds, strict monotonicity, and injectivity of the
companion function `auxH` (`h(x) = g(x) + x`), together with global boundedness and oscillation
`< 1` of the periodic fluctuation profile `auxG` (`g`), from Julian Becker and Konstantinos
Panagiotou, *Limit Laws for Consensus Protocols on the Complete Graph* (`arXiv:2605.19131v2`).

## Main declarations

* `Papers.arxiv_2605_19131.IsMajorityTypeWith.strictMono_auxH` and `injective_auxH`: strict
  monotonicity and injectivity of `h` on `ℝ`.
* `Papers.arxiv_2605_19131.IsMajorityTypeWith.bddAbove_range_auxG`, `bddBelow_range_auxG`,
  `exists_auxG_eq_sInf`, `exists_auxG_eq_sSup`, `sSup_auxG_sub_sInf_auxG_lt_one`, and
  `auxG_bounded`: attainment of extrema and oscillation `< 1` for `g`.

## Source correspondence

* Section 1.3 (`\label{subsec: technical preliminaries}`, lines 541–549):
  `sSup_auxG_sub_sInf_auxG_lt_one`, `auxG_bounded`, and
  `injective_auxH`.
* Section 2 (`\label{sec: proof of prop of h}`, lines 1441–1534): uniform derivative lower bounds
  for `u_a` and `w_{b-a}` and strict monotonicity of `h`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter Function Set
open scoped Topology

namespace IsMajorityTypeWith

variable {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}

private lemma one_lt_m_real (hf : IsMajorityTypeWith f m β γ) : (1 : ℝ) < (m : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hf.two_le_m

private lemma m_real_pos (hf : IsMajorityTypeWith f m β γ) : (0 : ℝ) < (m : ℝ) :=
  zero_lt_one.trans hf.one_lt_m_real

private lemma tendsto_gamma_neg_sub (hf : IsMajorityTypeWith f m β γ) (A : ℝ) :
    Tendsto (fun a : ℕ ↦ γ ^ (-(a : ℝ) - A)) atTop (𝓝 0) := by
  have hsub := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hf.gamma_pos.le)
    (inv_lt_one_of_one_lt₀ hf.gamma_gt_one)).const_mul (γ ^ (-A))
  rw [mul_zero] at hsub; refine hsub.congr fun a ↦ ?_
  rw [show -(a : ℝ) - A = -A + -(a : ℝ) by ring, Real.rpow_add hf.gamma_pos,
    Real.rpow_neg hf.gamma_pos.le (a : ℝ), Real.rpow_natCast, inv_pow]

private lemma sum_geom_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne, show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    field_simp [h1r.ne', sub_ne_zero.mpr hr1.ne]; ring]
  exact (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 _)) h1r.le).trans_eq
    (one_div _)

/-! ### Step C: Strict Monotonicity of `auxH` and Oscillation `< 1` of `auxG` -/

private lemma prod_one_sub_ge_one_sub_sum {t : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j ∈ Finset.range t, a j ∈ Icc (0 : ℝ) 1) :
    1 - ∑ j ∈ Finset.range t, a j ≤ ∏ j ∈ Finset.range t, (1 - a j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hat := ha t (Finset.mem_range.mpr (Nat.lt_succ_self t))
    have ha_lt : ∀ j ∈ Finset.range t, a j ∈ Icc (0 : ℝ) 1 := fun j hj ↦
      ha j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hmul := mul_le_mul_of_nonneg_right (ih ha_lt) (sub_nonneg.mpr hat.2)
    have hsum : 0 ≤ ∑ j ∈ Finset.range t, a j := Finset.sum_nonneg fun j hj ↦ (ha_lt j hj).1
    nlinarith [hat.1]

private lemma iterate_antitone_Ioo_half (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) {j k : ℕ} (hjk : j ≤ k) : f^[k] u ≤ f^[j] u := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hjk; clear hjk
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, Function.iterate_succ_apply']
    exact (hf.apply_lt_self (hf.mapsTo_iterate_Ioo_half (j + s) hu)).le.trans ih

private lemma hasDerivAt_iterate_f (hf : IsMajorityTypeWith f m β γ) (t : ℕ) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt (f^[t]) (∏ j ∈ Finset.range t, deriv f (f^[j] z)) z := by
  induction t with
  | zero => simpa using hasDerivAt_id z
  | succ t ih =>
    have hft := hf.mapsTo_iterate_Ioo_half t hz
    rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
    exact ((hf.differentiableAt ⟨hft.1, hft.2.trans (by norm_num)⟩).hasDerivAt).comp z ih

private lemma hasDerivAt_iterLogScaled (hf : IsMajorityTypeWith f m β γ) (b' : ℕ) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt (iterLogScaled f m b')
      (((m : ℝ) ^ b' * f^[b'] z)⁻¹ * ∏ j ∈ Finset.range b', deriv f (f^[j] z)) z := by
  rw [iterLogScaled_def]
  refine (((hf.hasDerivAt_iterate_f b' hz).log
    (hf.mapsTo_iterate_Ioo_half b' hz).1.ne').const_mul (((m : ℝ) ^ b')⁻¹)).congr_deriv ?_
  rw [mul_inv]; ring

private lemma prod_deriv_telescoping {d : ℕ → ℝ} (hd : ∀ j, 0 < d j) {m_r α : ℝ}
    (hm : m_r ≠ 0) (s : ℕ) :
    (m_r ^ s)⁻¹ * ∏ j ∈ Finset.range s, d j =
      d 0 ^ (-α) * d s ^ α * ∏ j ∈ Finset.range s, (d j ^ (1 + α) / (m_r * d (j + 1) ^ α)) := by
  induction s with
  | zero => simp [← Real.rpow_add (hd 0)]
  | succ s ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ, mul_inv]
    have hds : d s ^ (1 + α) = d s * d s ^ α := by rw [Real.rpow_add (hd s), Real.rpow_one]
    have hdα := (Real.rpow_pos_of_pos (hd (s + 1)) α).ne'
    rw [show (m_r ^ s)⁻¹ * m_r⁻¹ * ((∏ j ∈ Finset.range s, d j) * d s) =
        ((m_r ^ s)⁻¹ * ∏ j ∈ Finset.range s, d j) * (d s * m_r⁻¹) by ring, ih, hds]
    field_simp [hm, hdα]

private lemma exists_deriv_ratio_tail_ge (hf : IsMajorityTypeWith f m β γ) :
    ∃ K_r > 0, ∃ δ₂ ∈ Ioo (0 : ℝ) (1 / 2), ∀ u ∈ Ioo (0 : ℝ) δ₂,
      (((1 / 2 : ℝ) * β * (m : ℝ)) ^ (((m : ℝ) - 1)⁻¹) ≤
        deriv f u ^ (((m : ℝ) - 1)⁻¹) / u) ∧
      (1 - K_r * √u ≤ deriv f u ^ (1 + ((m : ℝ) - 1)⁻¹) /
        ((m : ℝ) * deriv f (f u) ^ (((m : ℝ) - 1)⁻¹))) := by
  obtain ⟨C₀, hC₀, δ₀, hδ₀, hpoly⟩ := hf.exists_abs_sub_monomial_le
  obtain ⟨C₁, hC₁, δ₁, hδ₁, hderiv⟩ := hf.exists_deriv_approx_zero
  have hm_pos := hf.m_real_pos; have hβ_pos := hf.beta_pos
  have hm1_ge : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hf.two_le_m
    linarith
  let α : ℝ := ((m : ℝ) - 1)⁻¹; have hα_pos : 0 < α := inv_pos.mpr (by linarith)
  let A₁ := C₁ / (β * (m : ℝ)); let B₀ := C₀ / β; let K_r := 2 * A₁ + (B₀ + A₁ + B₀ * A₁)
  have hA₁_pos : 0 < A₁ := div_pos hC₁ (mul_pos hβ_pos hm_pos)
  have hB₀_pos : 0 < B₀ := div_pos hC₀ hβ_pos
  let δ₂ := min δ₀ (min δ₁ (min (1 / 4) (1 / (4 * A₁ ^ 2))))
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₀.1 (lt_min hδ₁.1 (lt_min (by norm_num) (by positivity)))
  have hδ₂_half : δ₂ < 1 / 2 :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by norm_num)
  refine ⟨K_r, by positivity, δ₂, ⟨hδ₂_pos, hδ₂_half⟩, fun u hu ↦ ?_⟩
  have hu_pos := hu.1
  have hu_lt_δ₁ : u < δ₁ := hu.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hfu_mem : f u ∈ Ioo (0 : ℝ) (1 / 2) :=
    hf.mapsTo_iterate_Ioo_half 1 ⟨hu_pos, hu.2.trans hδ₂_half⟩
  have hfu_pos : 0 < f u := hfu_mem.1
  have hfu_lt : f u < u := hf.apply_lt_self ⟨hu_pos, hu.2.trans hδ₂_half⟩
  have hu_le_sqrt : u ≤ √u := by
    have h1 : √u ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hu.2.trans hδ₂_half])
    nlinarith [Real.mul_self_sqrt hu_pos.le, Real.sqrt_nonneg u]
  have hA₁_half : A₁ * √u ≤ 1 / 2 := by
    have h4 : u ≤ 1 / (4 * A₁ ^ 2) :=
      hu.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h4
    have hsq : (A₁ * √u) ^ 2 ≤ (1 / 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt hu_pos.le]; linarith
    rcases le_or_gt (A₁ * √u) (1 / 2) with h | h <;> [exact h; nlinarith]
  have hC₁_eq : C₁ = β * (m : ℝ) * A₁ := by simp only [A₁]; field_simp
  have hdu_lo : β * (m : ℝ) * u ^ (m - 1) * (1 - A₁ * √u) ≤ deriv f u := by
    have hdu := (abs_le.mp (hderiv u ⟨hu_pos, hu_lt_δ₁⟩)).1; rw [hC₁_eq] at hdu; linarith
  have hpow_m1 : ∀ x : ℝ, 0 ≤ x → (x ^ (m - 1)) ^ α = x := fun x hx ↦ by
    rw [← Real.rpow_natCast x (m - 1), Nat.cast_sub hf.one_le_m, Nat.cast_one,
      Real.rpow_rpow_inv hx (by linarith : (m : ℝ) - 1 ≠ 0)]
  have hpart1 : ((1 / 2 : ℝ) * β * (m : ℝ)) ^ α ≤ deriv f u ^ α / u := by
    have hdu_half : (1 / 2 : ℝ) * β * (m : ℝ) * u ^ (m - 1) ≤ deriv f u :=
      ((mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ 1 - A₁ * √u)
        (by positivity : 0 ≤ β * (m : ℝ) * u ^ (m - 1))).trans_eq' (by ring)).trans hdu_lo
    rw [le_div_iff₀ hu_pos]
    calc ((1 / 2 : ℝ) * β * (m : ℝ)) ^ α * u
        = ((1 / 2 : ℝ) * β * (m : ℝ) * u ^ (m - 1)) ^ α := by
          rw [Real.mul_rpow (by positivity) (pow_nonneg hu_pos.le _), hpow_m1 u hu_pos.le]
      _ ≤ deriv f u ^ α := Real.rpow_le_rpow (by positivity) hdu_half hα_pos.le
  refine ⟨hpart1, ?_⟩
  have hpow_m : (u ^ (m - 1)) ^ (1 + α) = u ^ m := by
    have hexp : ((m : ℝ) - 1) * (1 + α) = (m : ℝ) := by
      simp only [α]; field_simp [(by linarith : (m : ℝ) - 1 ≠ 0)]; ring
    rw [← Real.rpow_natCast u (m - 1), ← Real.rpow_mul hu_pos.le, Nat.cast_sub hf.one_le_m,
      Nat.cast_one, hexp, Real.rpow_natCast]
  have hnum_ge : (β * (m : ℝ)) ^ (1 + α) * u ^ m * (1 - 2 * A₁ * √u) ≤ deriv f u ^ (1 + α) := by
    have h1 : 1 - 2 * A₁ * √u ≤ (1 - A₁ * √u) ^ (1 + α) :=
      (by rw [Real.rpow_two]; nlinarith [sq_nonneg (A₁ * √u)] :
        1 - 2 * A₁ * √u ≤ (1 - A₁ * √u) ^ (2 : ℝ)).trans (Real.rpow_le_rpow_of_exponent_ge
        (by linarith) (by linarith [mul_nonneg (by positivity : 0 ≤ A₁) (Real.sqrt_nonneg u)])
        (by linarith [inv_le_one_of_one_le₀ hm1_ge]))
    have h3 := Real.rpow_le_rpow (mul_nonneg (by positivity) (by linarith : 0 ≤ 1 - A₁ * √u))
      hdu_lo (by positivity : 0 ≤ 1 + α)
    rw [Real.mul_rpow (by positivity) (by linarith),
      Real.mul_rpow (by positivity) (pow_nonneg hu_pos.le _), hpow_m] at h3
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h3
  have hfu_le : f u ≤ β * u ^ m * (1 + B₀ * √u) := by
    have hp := (abs_le.mp (hpoly u ⟨hu_pos.le, hu.2.le.trans (min_le_left _ _)⟩)).2
    have hpow_succ : u ^ (m + 1) ≤ u ^ m * √u :=
      (pow_succ u m).symm ▸ mul_le_mul_of_nonneg_left hu_le_sqrt (pow_nonneg hu_pos.le m)
    rw [show C₀ = β * B₀ by simp only [B₀]; field_simp] at hp
    linarith [mul_le_mul_of_nonneg_left hpow_succ (by positivity : 0 ≤ β * B₀)]
  have hdfu_le : deriv f (f u) ≤ β * (m : ℝ) * (f u) ^ (m - 1) * (1 + A₁ * √u) := by
    have hdu1 := (abs_le.mp (hderiv (f u) ⟨hfu_mem.1, hfu_lt.trans hu_lt_δ₁⟩)).2
    rw [hC₁_eq] at hdu1
    linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfu_lt.le)
      (by positivity : 0 ≤ β * (m : ℝ) * A₁ * (f u) ^ (m - 1))]
  have hfu_dpos : 0 < deriv f (f u) := hf.deriv_pos ⟨hfu_mem.1, hfu_mem.2.trans (by norm_num)⟩
  have hden_le : (m : ℝ) * deriv f (f u) ^ α ≤
      (β * (m : ℝ)) ^ (1 + α) * u ^ m * (1 + (B₀ + A₁ + B₀ * A₁) * √u) := by
    have h1 := Real.rpow_le_rpow hfu_dpos.le hdfu_le hα_pos.le
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (pow_nonneg hfu_mem.1.le _), hpow_m1 _ hfu_mem.1.le] at h1
    have hA₁_nn : 0 ≤ A₁ * √u := mul_nonneg (by positivity) (Real.sqrt_nonneg u)
    have hpow_fac : (1 + A₁ * √u) ^ α ≤ 1 + A₁ * √u :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (inv_le_one_of_one_le₀ hm1_ge)).trans_eq (Real.rpow_one _)
    have h2 : deriv f (f u) ^ α ≤
        (β * (m : ℝ)) ^ α * (β * u ^ m * (1 + B₀ * √u)) * (1 + A₁ * √u) :=
      h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hfu_le (by positivity)) hpow_fac
        (by positivity) (by positivity))
    have hbm_eq : (β * (m : ℝ)) ^ (1 + α) = (m : ℝ) * (β * (m : ℝ)) ^ α * β := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
    have hsq : √u * √u ≤ √u := (Real.mul_self_sqrt hu_pos.le).symm ▸ hu_le_sqrt
    have hprod_fac : (1 + B₀ * √u) * (1 + A₁ * √u) ≤ 1 + (B₀ + A₁ + B₀ * A₁) * √u := by
      nlinarith [show 0 ≤ B₀ * A₁ by positivity]
    exact ((mul_le_mul_of_nonneg_left h2 hm_pos.le).trans_eq (by rw [hbm_eq]; ring)).trans
      (mul_le_mul_of_nonneg_left hprod_fac (by positivity))
  have hdiv_ge : (1 - 2 * A₁ * √u) / (1 + (B₀ + A₁ + B₀ * A₁) * √u) ≤
      deriv f u ^ (1 + α) / ((m : ℝ) * deriv f (f u) ^ α) := by
    rw [div_le_div_iff₀ (by positivity) (mul_pos hm_pos (Real.rpow_pos_of_pos hfu_dpos α))]
    exact ((mul_le_mul_of_nonneg_left hden_le (by linarith)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hnum_ge (by positivity))
  refine le_trans ?_ hdiv_ge; rw [le_div_iff₀ (by positivity)]
  have hsub_eq : (1 - K_r * √u) * (1 + (B₀ + A₁ + B₀ * A₁) * √u) = (1 - 2 * A₁ * √u) -
      ((B₀ + A₁ + B₀ * A₁) * √u) * (2 * A₁ * √u + (B₀ + A₁ + B₀ * A₁) * √u) := by
    simp only [K_r]; ring
  linarith [show (0 : ℝ) ≤
    ((B₀ + A₁ + B₀ * A₁) * √u) * (2 * A₁ * √u + (B₀ + A₁ + B₀ * A₁) * √u) by positivity]

private lemma exists_iterLogScaled_deriv_lower (hf : IsMajorityTypeWith f m β γ)
    {x_lo x_hi : ℝ} (hx_lo : 0 < x_lo) (hle : x_lo ≤ x_hi) (hx_hi : x_hi < 1 / 2) :
    ∃ c_W > 0, ∃ J₀ : ℕ, ∀ b' ≥ J₀, ∀ z ∈ Icc x_lo x_hi,
      c_W ≤ ((m : ℝ) ^ b' * f^[b'] z)⁻¹ * ∏ j ∈ Finset.range b', deriv f (f^[j] z) := by
  obtain ⟨K_r, hKr, δ₂, hδ₂, htail⟩ := hf.exists_deriv_ratio_tail_ge
  obtain ⟨c₁, hc₁, hpow⟩ := hf.iterate_le_half_pow
  have hxlo_mem : x_lo ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hx_lo, hle.trans_lt hx_hi⟩
  have hxhi_mem : x_hi ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hx_lo.trans_le hle, hx_hi⟩
  have hIcc : Ioo (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 := fun _ h ↦ ⟨h.1.le, h.2.le.trans (by norm_num)⟩
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp ((hf.tendsto_iterate_zero ⟨hxhi_mem.1.le, hx_hi⟩)
    (Iio_mem_nhds (lt_min hδ₂.1 (by positivity : 0 < 1 / (2 * c₁)))))
  let r : ℝ := 1 / √2; have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr
    (Real.sqrt_one.symm ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num))
  have htend_r : Tendsto (fun n : ℕ ↦ K_r * r ^ n / (1 - r)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul K_r).div_const (1 - r)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend_r (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let J₀ := k₁ + N₀
  have hsub_Ioo : Icc (f^[J₀] x_lo) x_hi ⊆ Ioo (0 : ℝ) 1 := fun u hu ↦
    ⟨(hf.mapsTo_iterate_Ioo_half J₀ hxlo_mem).1.trans_le hu.1,
      hu.2.trans_lt (hx_hi.trans (by norm_num))⟩
  have hcont_d : ContinuousOn (deriv f) (Icc (f^[J₀] x_lo) x_hi) :=
    (hf.continuousOn_derivWithin.mono (fun _ hu ↦ Ioo_subset_Icc_self (hsub_Ioo hu))).congr
      fun _ hu ↦ (derivWithin_of_mem_nhds (Icc_mem_nhds (hsub_Ioo hu).1 (hsub_Ioo hu).2)).symm
  obtain ⟨u_min, hu_min, humin⟩ := isCompact_Icc.exists_isMinOn
    ⟨x_hi, (hf.iterate_antitone_Ioo_half hxlo_mem (Nat.zero_le J₀)).trans hle, le_rfl⟩ hcont_d
  have hd_min_pos : 0 < deriv f u_min := hf.deriv_pos (hsub_Ioo hu_min)
  let α : ℝ := ((m : ℝ) - 1)⁻¹
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hf.two_le_m
    linarith
  let c_pref := ((m : ℝ) ^ J₀)⁻¹ * (deriv f u_min) ^ J₀
  let c_tail := γ ^ (-α) * ((1 / 2 : ℝ) * β * (m : ℝ)) ^ α * (1 / 2)
  have hbm_pos : 0 < (1 / 2 : ℝ) * β * (m : ℝ) := by
    have := hf.beta_pos; have := hf.m_real_pos; positivity
  have hc_tail : 0 < c_tail := by have := hf.gamma_pos; positivity
  refine ⟨c_pref * c_tail, mul_pos (mul_pos (inv_pos.mpr (pow_pos hf.m_real_pos _))
    (pow_pos hd_min_pos _)) hc_tail, J₀, fun b' hb' z hz ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hb'
  have hz_mem : z ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hx_lo.trans_le hz.1, hz.2.trans_lt hx_hi⟩
  let w := f^[J₀] z; have hw_mem : w ∈ Ioo (0 : ℝ) (1 / 2) := hf.mapsTo_iterate_Ioo_half J₀ hz_mem
  have hsplit : ((m : ℝ) ^ (J₀ + s) * f^[J₀ + s] z)⁻¹ *
        ∏ j ∈ Finset.range (J₀ + s), deriv f (f^[j] z) =
      (((m : ℝ) ^ J₀)⁻¹ * ∏ j ∈ Finset.range J₀, deriv f (f^[j] z)) *
        (((m : ℝ) ^ s * f^[s] w)⁻¹ * ∏ k ∈ Finset.range s, deriv f (f^[k] w)) := by
    rw [Finset.prod_range_add, show ∏ k ∈ Finset.range s, deriv f (f^[J₀ + k] z) =
        ∏ k ∈ Finset.range s, deriv f (f^[k] w) from Finset.prod_congr rfl fun k _ ↦ by
      dsimp only [w]; rw [add_comm J₀ k, Function.iterate_add_apply], pow_add,
      show f^[J₀ + s] z = f^[s] w by dsimp only [w]; rw [add_comm J₀ s,
        Function.iterate_add_apply], mul_inv, mul_inv]; ring
  have hpref_ge : c_pref ≤ ((m : ℝ) ^ J₀)⁻¹ * ∏ j ∈ Finset.range J₀, deriv f (f^[j] z) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show (deriv f u_min) ^ J₀ = ∏ _j ∈ Finset.range J₀, deriv f u_min by simp]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hd_min_pos.le) fun j hj ↦ humin
      ⟨(hf.iterate_antitone_Ioo_half hxlo_mem (Finset.mem_range.mp hj).le).trans
        ((hf.strictMonoOn_iterate j).monotoneOn (hIcc hxlo_mem) (hIcc hz_mem) hz.1),
        ((hf.strictMonoOn_iterate j).monotoneOn (hIcc hz_mem) (hIcc hxhi_mem) hz.2).trans
          (hf.iterate_antitone_Ioo_half hxhi_mem (Nat.zero_le j))⟩
  have hk₁_xhi := hf.mapsTo_iterate_Ioo_half k₁ hxhi_mem
  have hk₁_lt : f^[k₁] x_hi < min δ₂ (1 / (2 * c₁)) := hk₁ k₁ le_rfl
  have hfk_bound : ∀ k : ℕ, f^[k] w ∈ Ioo (0 : ℝ) δ₂ ∧ √(f^[k] w) ≤ r ^ (N₀ + k) := fun k ↦ by
    have hfk_mem := hf.mapsTo_iterate_Ioo_half k hw_mem
    have hfk_le_hi : f^[k] w ≤ f^[N₀ + k] (f^[k₁] x_hi) := by
      rw [show f^[k] w = f^[N₀ + k] (f^[k₁] z) by
        dsimp only [w]; rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          show k + J₀ = N₀ + k + k₁ by dsimp only [J₀]; ring]]
      exact (hf.strictMonoOn_iterate (N₀ + k)).monotoneOn
        (hIcc (hf.mapsTo_iterate_Ioo_half k₁ hz_mem)) (hIcc hk₁_xhi)
        ((hf.strictMonoOn_iterate k₁).monotoneOn (hIcc hz_mem) (hIcc hxhi_mem) hz.2)
    have hfk_le_pow : f^[k] w ≤ (1 / 2 : ℝ) ^ (N₀ + k) :=
      (hfk_le_hi.trans (le_mul_of_one_le_left (hf.mapsTo_iterate_Ioo_half _ hk₁_xhi).1.le
        hc₁)).trans ((hpow (f^[k₁] x_hi) ⟨hk₁_xhi.1.le, hk₁_lt.le.trans (min_le_right _ _)⟩
          (N₀ + k)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            ((Nat.lt_pow_self (by omega : 1 < 2)).le.trans (Nat.pow_le_pow_left hf.two_le_m _))))
    have hsqrt_eq : √((1 / 2 : ℝ) ^ (N₀ + k)) = r ^ (N₀ + k) := by
      rw [show (1 / 2 : ℝ) = r ^ 2 by
          simp only [r, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)],
        ← pow_mul, mul_comm 2 (N₀ + k), pow_mul, Real.sqrt_sq (pow_nonneg hr0 _)]
    exact ⟨⟨hfk_mem.1, hfk_le_hi.trans_lt ((hf.iterate_antitone_Ioo_half hk₁_xhi
      (Nat.zero_le (N₀ + k))).trans_lt (hk₁_lt.trans_le (min_le_left _ _)))⟩,
      (Real.sqrt_le_sqrt hfk_le_pow).trans_eq hsqrt_eq⟩
  have htail_ge : c_tail ≤
      ((m : ℝ) ^ s * f^[s] w)⁻¹ * ∏ k ∈ Finset.range s, deriv f (f^[k] w) := by
    let d : ℕ → ℝ := fun k ↦ deriv f (f^[k] w)
    have hd_pos : ∀ k, 0 < d k := fun k ↦ hf.deriv_pos
      ⟨(hf.mapsTo_iterate_Ioo_half k hw_mem).1,
        (hf.mapsTo_iterate_Ioo_half k hw_mem).2.trans (by norm_num)⟩
    have htele := prod_deriv_telescoping hd_pos (α := α) hf.m_real_pos.ne' s
    rw [show ((m : ℝ) ^ s * f^[s] w)⁻¹ * ∏ k ∈ Finset.range s, d k =
        d 0 ^ (-α) * (d s ^ α / f^[s] w) *
          ∏ k ∈ Finset.range s, (d k ^ (1 + α) / ((m : ℝ) * d (k + 1) ^ α)) by
      rw [mul_inv, mul_comm ((m : ℝ) ^ s)⁻¹ _, mul_assoc, htele]; ring]
    have hf1 : γ ^ (-α) ≤ d 0 ^ (-α) := Real.rpow_le_rpow_of_nonpos (hd_pos 0)
      (hf.deriv_le_gamma ⟨hw_mem.1, hw_mem.2.trans (by norm_num)⟩)
      (neg_nonpos.mpr (inv_nonneg.mpr hm1_pos.le))
    let a_seq : ℕ → ℝ := fun k ↦ K_r * √(f^[k] w)
    have hsum_le : ∑ k ∈ Finset.range s, a_seq k ≤ 1 / 2 := by
      have hgeom : ∑ k ∈ Finset.range s, K_r * r ^ (N₀ + k) ≤ K_r * r ^ N₀ / (1 - r) := by
        rw [show ∑ k ∈ Finset.range s, K_r * r ^ (N₀ + k) =
            K_r * r ^ N₀ * ∑ k ∈ Finset.range s, r ^ k by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring]
        exact (mul_le_mul_of_nonneg_left (sum_geom_le_inv hr0 hr1 s)
          (by positivity)).trans_eq (div_eq_mul_inv _ _).symm
      exact (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hfk_bound k).2 hKr.le).trans
        (hgeom.trans (hN₀ N₀ le_rfl).le)
    have ha_nn : ∀ j, 0 ≤ a_seq j := fun _ ↦ mul_nonneg hKr.le (Real.sqrt_nonneg _)
    have ha_mem : ∀ k ∈ Finset.range s, a_seq k ∈ Icc (0 : ℝ) 1 := fun k hk ↦
      ⟨ha_nn k, (Finset.single_le_sum (fun j _ ↦ ha_nn j) hk).trans (hsum_le.trans (by norm_num))⟩
    have hf3 : 1 / 2 ≤ ∏ k ∈ Finset.range s, (d k ^ (1 + α) / ((m : ℝ) * d (k + 1) ^ α)) :=
      ((by linarith : (1 / 2 : ℝ) ≤ 1 - ∑ k ∈ Finset.range s, a_seq k).trans
        (prod_one_sub_ge_one_sub_sum ha_mem)).trans
        (Finset.prod_le_prod₀ (fun k hk ↦ sub_nonneg.mpr (ha_mem k hk).2) fun k _ ↦ by
          simpa [d, a_seq, Function.iterate_succ_apply'] using (htail (f^[k] w) (hfk_bound k).1).2)
    exact mul_le_mul (mul_le_mul hf1 (htail (f^[s] w) (hfk_bound s).1).1
      (Real.rpow_pos_of_pos hbm_pos _).le (Real.rpow_pos_of_pos (hd_pos 0) _).le) hf3
      (by norm_num) (mul_nonneg (Real.rpow_pos_of_pos (hd_pos 0) _).le (div_nonneg
        (Real.rpow_pos_of_pos (hd_pos s) _).le (hf.mapsTo_iterate_Ioo_half s hw_mem).1.le))
  rw [hsplit]
  exact mul_le_mul hpref_ge htail_ge hc_tail.le (mul_nonneg
    (inv_nonneg.mpr (pow_nonneg hf.m_real_pos.le J₀)) (Finset.prod_nonneg fun j _ ↦
      (hf.deriv_pos ⟨(hf.mapsTo_iterate_Ioo_half j hz_mem).1,
        (hf.mapsTo_iterate_Ioo_half j hz_mem).2.trans (by norm_num)⟩).le))

private lemma strictMonoOn_auxH_Icc_large (hf : IsMajorityTypeWith f m β γ) :
    ∃ y : ℝ, StrictMonoOn (auxH f m γ) (Icc y (y + 1)) := by
  obtain ⟨c, hc, hquad⟩ := hf.exists_quadratic_lower_bound_iterate
  obtain ⟨M₂, hM₂, hlip⟩ := hf.exists_deriv_sub_gamma_le
  have hγ1 := hf.gamma_gt_one; have hγpos := hf.gamma_pos
  let thr := min (1 / 4) (min ((2 * c + 2)⁻¹) ((γ - 1) / (2 * M₂)))
  have hthr_pos : 0 < thr :=
    lt_min (by norm_num) (lt_min (by positivity) (div_pos (sub_pos.mpr hγ1) (by positivity)))
  obtain ⟨N_y, hN_y⟩ :=
    eventually_atTop.mp ((hf.tendsto_gamma_neg_sub 0) (Iio_mem_nhds hthr_pos))
  let y : ℝ := (N_y : ℝ)
  have hy_bound : γ ^ (-y) < thr := by simpa [y] using hN_y N_y le_rfl
  let x_lo : ℝ := 1 / 4; let x_hi : ℝ := 1 / 2 - (1 / 2) * γ ^ (-(y + 1))
  have hx_hi_lt : x_hi < 1 / 2 := sub_lt_self _ (by positivity)
  have hx_le : x_lo ≤ x_hi := by
    have : γ ^ (-y) ≤ 1 / 4 := hy_bound.le.trans (min_le_left _ _)
    have := Real.rpow_le_rpow_of_exponent_le hγ1.le (show -(y + 1) ≤ -y by linarith)
    dsimp only [x_lo, x_hi]; linarith
  obtain ⟨c_W, hc_W, J₀, hderiv_W⟩ :=
    hf.exists_iterLogScaled_deriv_lower (by norm_num) hx_le hx_hi_lt
  let c_u := (1 / 2 : ℝ) * Real.log γ * γ ^ (-(y + 1))
  have hc_u : 0 < c_u := by have := Real.log_pos hγ1; positivity
  refine ⟨y, fun x₁ hx₁ x₂ hx₂ hx₁₂ ↦ ?_⟩
  let u_a : ℕ → ℝ → ℝ := fun a z ↦ f^[a] (1 / 2 - γ ^ (-(a : ℝ) - z))
  let du_a : ℕ → ℝ → ℝ := fun a z ↦
    (∏ j ∈ Finset.range a, deriv f (f^[j] (1 / 2 - γ ^ (-(a : ℝ) - z)))) *
      (Real.log γ * γ ^ (-(a : ℝ) - z))
  have h_core : ∀ a : ℕ, ∀ x ∈ Icc y (y + 1), u_a a x ∈ Icc x_lo x_hi ∧
      γ ^ (-(a : ℝ) - x) < 1 / 2 ∧ c_u ≤ du_a a x ∧ HasDerivAt (u_a a) (du_a a x) x := by
    intro a x hx; let d := γ ^ (-(a : ℝ) - x)
    have hd_pos : 0 < d := Real.rpow_pos_of_pos hγpos _
    have hγad_eq : γ ^ a * d = γ ^ (-x) := by
      dsimp only [d]; rw [← Real.rpow_natCast γ a, ← Real.rpow_add hγpos]; congr 1; ring
    have hγad_le : γ ^ a * d ≤ γ ^ (-y) :=
      hγad_eq ▸ Real.rpow_le_rpow_of_exponent_le hγ1.le (by linarith [hx.1])
    have hγad_ge : γ ^ (-(y + 1)) ≤ γ ^ a * d :=
      hγad_eq ▸ Real.rpow_le_rpow_of_exponent_le hγ1.le (by linarith [hx.2])
    have hd_half : d < 1 / 2 := ((le_mul_of_one_le_left hd_pos.le
      (one_le_pow₀ hγ1.le)).trans hγad_le).trans_lt
      (hy_bound.trans_le ((min_le_left _ _).trans (by norm_num)))
    have hd_Icc : d ∈ Icc (0 : ℝ) (1 / 2) := ⟨hd_pos.le, hd_half.le⟩
    have hu_lo : x_lo ≤ u_a a x := by
      have := hf.iterate_half_sub_ge hd_Icc a
      dsimp only [u_a, x_lo]; linarith [hγad_le.trans (hy_bound.le.trans (min_le_left _ _))]
    have hu_hi : u_a a x ≤ x_hi := by
      have hthr2 : γ ^ a * d ≤ (2 * c + 2)⁻¹ :=
        hγad_le.trans (hy_bound.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hq := hquad a d hd_Icc hthr2
      have hc_le : c * (γ ^ a * d) ≤ 1 / 2 := by
        have hpos2c : 0 < 2 * c + 2 := by positivity
        rw [inv_eq_one_div, le_div_iff₀ hpos2c] at hthr2
        nlinarith [hc]
      have hsym := hf.symm_iterate a (x := 1 / 2 + d) ⟨by linarith, by linarith⟩
      rw [show (1 : ℝ) - (1 / 2 + d) = 1 / 2 - d by ring] at hsym
      have h12_mul : (1 / 2 : ℝ) * (γ ^ a * d) ≤ (γ ^ a * d) * (1 - c * γ ^ a * d) := by
        nlinarith [mul_nonneg (pow_nonneg hγpos.le a) hd_pos.le]
      dsimp only [u_a, x_hi]; linarith
    refine ⟨⟨hu_lo, hu_hi⟩, hd_half, ?_⟩
    let g_a : ℝ → ℝ := fun z ↦ 1 / 2 - γ ^ (-(a : ℝ) - z)
    have hg_deriv : HasDerivAt g_a (Real.log γ * d) x :=
      ((hasDerivAt_const x (1 / 2 : ℝ)).sub
        (((hasDerivAt_const x (-(a : ℝ))).sub (hasDerivAt_id x)).const_rpow hγpos)).congr_deriv
        (by simp only [d, Pi.sub_apply, id_eq]; ring)
    have hg_mem : g_a x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨sub_pos.mpr hd_half, sub_lt_self _ hd_pos⟩
    refine ⟨?_, (hf.hasDerivAt_iterate_f a hg_mem).comp x hg_deriv⟩
    let a_seq : ℕ → ℝ := fun j ↦ (M₂ * γ⁻¹ * d) * γ ^ j
    have ha_sum : ∑ j ∈ Finset.range a, a_seq j ≤ 1 / 2 := by
      have hγ1_pos : 0 < γ - 1 := sub_pos.mpr hγ1
      have h2 : M₂ * (γ ^ a * d) ≤ (γ - 1) / 2 := by
        have h3 := hγad_le.trans (hy_bound.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        rw [le_div_iff₀ (by positivity)] at h3; linarith
      rw [show ∑ j ∈ Finset.range a, a_seq j = (M₂ * γ⁻¹ * d) * ∑ j ∈ Finset.range a, γ ^ j by
        simp only [a_seq]; rw [Finset.mul_sum], geom_sum_eq hγ1.ne']
      calc (M₂ * γ⁻¹ * d) * ((γ ^ a - 1) / (γ - 1))
          ≤ (M₂ * 1 * d) * (γ ^ a / (γ - 1)) := mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hγ1.le) hM₂.le) hd_pos.le)
            (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hγ1_pos.le)
            (div_nonneg (sub_nonneg.mpr (one_le_pow₀ hγ1.le)) hγ1_pos.le) (by positivity)
        _ ≤ 1 / 2 := by rw [show (M₂ * 1 * d) * (γ ^ a / (γ - 1)) =
            M₂ * (γ ^ a * d) / (γ - 1) by ring, div_le_iff₀ hγ1_pos]; linarith
    have ha_mem : ∀ j ∈ Finset.range a, a_seq j ∈ Icc (0 : ℝ) 1 := fun j hj ↦
      ⟨by positivity, (Finset.single_le_sum (fun k _ ↦ by positivity) hj).trans
        (ha_sum.trans (by norm_num))⟩
    have hfac_ge : ∀ j ∈ Finset.range a, γ * (1 - a_seq j) ≤ deriv f (f^[j] (g_a x)) := by
      intro j _; have hfj := hf.mapsTo_iterate_Ioo_half j hg_mem
      have hsub := (abs_le.mp (hlip (f^[j] (g_a x)) ⟨hfj.1, hfj.2.trans (by norm_num)⟩)).1
      have hge := hf.iterate_half_sub_ge hd_Icc j; rw [abs_of_neg (by linarith [hfj.2])] at hsub
      have hmul : M₂ * (1 / 2 - f^[j] (g_a x)) ≤ M₂ * (γ ^ j * d) :=
        mul_le_mul_of_nonneg_left (by dsimp only [g_a]; linarith) hM₂.le
      have : γ * (1 - a_seq j) = γ - M₂ * (γ ^ j * d) := by
        dsimp only [a_seq]; field_simp [hγpos.ne']
      linarith
    have hprod_ge : γ ^ a * (1 / 2) ≤ ∏ j ∈ Finset.range a, deriv f (f^[j] (g_a x)) :=
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
          exact mul_le_mul_of_nonneg_left ((by linarith : (1 / 2 : ℝ) ≤
            1 - ∑ j ∈ Finset.range a, a_seq j).trans (prod_one_sub_ge_one_sub_sum ha_mem))
            (pow_nonneg hγpos.le a) :
        γ ^ a * (1 / 2) ≤ ∏ j ∈ Finset.range a, (γ * (1 - a_seq j))).trans
        (Finset.prod_le_prod₀
          (fun j hj ↦ mul_nonneg hγpos.le (sub_nonneg.mpr (ha_mem j hj).2)) hfac_ge)
    exact ((mul_le_mul_of_nonneg_left hγad_ge (mul_nonneg (by norm_num)
      (Real.log_pos hγ1).le)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hprod_ge (mul_nonneg (Real.log_pos hγ1).le hd_pos.le))
  have hmvt_a : ∀ a : ℕ, c_W * c_u * (x₂ - x₁) ≤
      (m : ℝ) ^ (-auxGInner f m γ a x₁) - (m : ℝ) ^ (-auxGInner f m γ a x₂) := by
    intro a
    have hx_Ioo : ∀ x ∈ Icc y (y + 1), u_a a x ∈ Ioo (0 : ℝ) (1 / 2) := fun x hx ↦
      ⟨(by norm_num : (0 : ℝ) < x_lo).trans_le (h_core a x hx).1.1,
        (h_core a x hx).1.2.trans_lt hx_hi_lt⟩
    have hmvt_b : ∀ b' ≥ J₀, c_W * c_u * (x₂ - x₁) ≤
        iterLogScaled f m b' (u_a a x₂) - iterLogScaled f m b' (u_a a x₁) := fun b' hb' ↦ by
      let F : ℝ → ℝ := fun z ↦ iterLogScaled f m b' (u_a a z)
      let F' : ℝ → ℝ := fun z ↦ (((m : ℝ) ^ b' * f^[b'] (u_a a z))⁻¹ *
        ∏ j ∈ Finset.range b', deriv f (f^[j] (u_a a z))) * du_a a z
      have hF_deriv : ∀ z ∈ Icc x₁ x₂, HasDerivAt F (F' z) z := fun z hz ↦
        (hf.hasDerivAt_iterLogScaled b' (hx_Ioo z ⟨hx₁.1.trans hz.1, hz.2.trans hx₂.2⟩)).comp
          z (h_core a z ⟨hx₁.1.trans hz.1, hz.2.trans hx₂.2⟩).2.2.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F F' hx₁₂
        (fun z hz ↦ (hF_deriv z hz).continuousAt.continuousWithinAt)
        (fun z hz ↦ hF_deriv z (Ioo_subset_Icc_self hz))
      have hξ_y : ξ ∈ Icc y (y + 1) := ⟨hx₁.1.trans hξ.1.le, hξ.2.le.trans hx₂.2⟩
      have hW := hderiv_W b' hb' (u_a a ξ) (h_core a ξ hξ_y).1
      exact (le_div_iff₀ (sub_pos.mpr hx₁₂)).mp
        ((mul_le_mul hW (h_core a ξ hξ_y).2.2.1 hc_u.le (hc_W.le.trans hW)).trans_eq hslope)
    have hdiff_W := le_of_tendsto_of_tendsto tendsto_const_nhds
      ((hf.tendsto_iterLogScaled (hx_Ioo x₂ hx₂)).sub (hf.tendsto_iterLogScaled (hx_Ioo x₁ hx₁)))
      (eventually_atTop.mpr ⟨J₀, hmvt_b⟩)
    have hW_eq : ∀ x ∈ Icc y (y + 1),
        -iterLogLim f m (u_a a x) = (m : ℝ) ^ (-auxGInner f m γ a x) := fun x hx ↦ by
      have hγx := (h_core a x hx).2.1; let v := 1 / 2 - γ ^ (-(a : ℝ) - x)
      have hv : v ∈ Ioo (0 : ℝ) (1 / 2) :=
        ⟨sub_pos.mpr hγx, sub_lt_self _ (Real.rpow_pos_of_pos hγpos _)⟩
      have hrpow : -iterLogLim f m v = (m : ℝ) ^ (-(a : ℝ) - auxGInner f m γ a x) := by
        rw [show -(a : ℝ) - auxGInner f m γ a x = Real.logb (m : ℝ) (-iterLogLim f m v) by
          linarith [(hf.auxGInner_eq_iterLogLim hγx).2], Real.rpow_logb hf.m_real_pos
          hf.one_lt_m_real.ne' (neg_pos.mpr (hf.iterLogLim_neg hv))]
      dsimp only [u_a]
      rw [hf.iterLogLim_iterate hv a, neg_mul_eq_mul_neg, hrpow,
        ← Real.rpow_natCast (m : ℝ) a, ← Real.rpow_add hf.m_real_pos]; congr 1; ring
    linarith [hW_eq x₁ hx₁, hW_eq x₂ hx₂]
  have hlim_pow : ∀ x : ℝ, Tendsto (fun a : ℕ ↦ (m : ℝ) ^ (-auxGInner f m γ a x)) atTop
      (𝓝 ((m : ℝ) ^ (-(auxH f m γ x - 1)))) := fun x ↦
    ((continuous_const.rpow continuous_neg
      fun _ ↦ Or.inl hf.m_real_pos.ne').continuousAt.tendsto).comp (hf.tendsto_auxGInner x)
  have hdiff_lim := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hlim_pow x₁).sub (hlim_pow x₂)) (Eventually.of_forall hmvt_a)
  have hlt_pow : (m : ℝ) ^ (-(auxH f m γ x₂ - 1)) <
      (m : ℝ) ^ (-(auxH f m γ x₁ - 1)) := by
    linarith [mul_pos (mul_pos hc_W hc_u) (sub_pos.mpr hx₁₂)]
  rw [Real.rpow_lt_rpow_left_iff hf.one_lt_m_real] at hlt_pow; linarith

/-- Strict monotonicity of `auxH f m γ` on `ℝ`. -/
theorem strictMono_auxH (hf : IsMajorityTypeWith f m β γ) : StrictMono (auxH f m γ) := by
  obtain ⟨y, hy⟩ := hf.strictMonoOn_auxH_Icc_large
  have hblock : ∀ k : ℤ, StrictMonoOn (auxH f m γ) (Icc (y + k) (y + k + 1)) :=
    fun k a ha b hb hab ↦ by
      have h1 := hf.auxH_add_int (a - k) k; have h2 := hf.auxH_add_int (b - k) k
      rw [sub_add_cancel] at h1 h2
      linarith [hy (a := a - k) (b := b - k) ⟨by linarith [ha.1], by linarith [ha.2]⟩
        ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)]
  have hspan : ∀ n : ℕ, StrictMonoOn (auxH f m γ) (Icc y (y + (n : ℝ) + 1)) := fun n ↦ by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      intro a ha b hb hab; set mid : ℝ := y + (n : ℝ) + 1
      have hmid : y ≤ mid := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hblk := hblock ((n : ℤ) + 1)
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one, ← add_assoc] at hblk
      rcases le_or_gt b mid with hbm | hmb
      · exact ih ⟨ha.1, hab.le.trans hbm⟩ ⟨hb.1, hbm⟩ hab
      · rcases le_or_gt mid a with ham | hma
        · exact hblk ⟨ham, by push_cast at ha; linarith [ha.2]⟩
            ⟨ham.trans hab.le, by push_cast at hb; linarith [hb.2]⟩ hab
        · exact (ih ⟨ha.1, hma.le⟩ ⟨hmid, le_rfl⟩ hma).trans
            (hblk ⟨le_rfl, by linarith⟩ ⟨hmb.le, by push_cast at hb; linarith [hb.2]⟩ hmb)
  intro x₁ x₂ hx₁₂; let k : ℤ := ⌊x₁ - y⌋; obtain ⟨n, hn⟩ := exists_nat_ge (x₂ - k - y)
  have hfl := Int.floor_le (x₁ - y); have hceil := Int.lt_floor_add_one (x₁ - y)
  have h1 := hf.auxH_add_int (x₁ - k) k; have h2 := hf.auxH_add_int (x₂ - k) k
  rw [sub_add_cancel] at h1 h2
  linarith [hspan n (a := x₁ - k) (b := x₂ - k)
    ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩ ⟨by linarith, by linarith⟩
    (by linarith)]

/-- Injectivity of `auxH f m γ` on `ℝ`. -/
theorem injective_auxH (hf : IsMajorityTypeWith f m β γ) : Function.Injective (auxH f m γ) :=
  hf.strictMono_auxH.injective

private lemma auxG_range_eq_image_Icc (hf : IsMajorityTypeWith f m β γ) :
    range (auxG f m γ) = auxG f m γ '' Icc 0 1 := by
  ext z; refine ⟨fun ⟨x, hx⟩ ↦ ⟨Int.fract x,
    ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, by rw [hf.auxG_fract, hx]⟩,
    fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩

/-- Upper boundedness of `Set.range (auxG f m γ)`. -/
theorem bddAbove_range_auxG (hf : IsMajorityTypeWith f m β γ) : BddAbove (range (auxG f m γ)) :=
  hf.auxG_range_eq_image_Icc ▸ isCompact_Icc.bddAbove_image hf.continuous_auxG.continuousOn

/-- Lower boundedness of `Set.range (auxG f m γ)`. -/
theorem bddBelow_range_auxG (hf : IsMajorityTypeWith f m β γ) : BddBelow (range (auxG f m γ)) :=
  hf.auxG_range_eq_image_Icc ▸ isCompact_Icc.bddBelow_image hf.continuous_auxG.continuousOn

/-- Lower bound `sInf (range (auxG f m γ)) ≤ auxG f m γ x`. -/
theorem sInf_le_auxG (hf : IsMajorityTypeWith f m β γ) (x : ℝ) :
    sInf (range (auxG f m γ)) ≤ auxG f m γ x :=
  csInf_le hf.bddBelow_range_auxG ⟨x, rfl⟩

/-- Upper bound `auxG f m γ x ≤ sSup (range (auxG f m γ))`. -/
theorem auxG_le_sSup (hf : IsMajorityTypeWith f m β γ) (x : ℝ) :
    auxG f m γ x ≤ sSup (range (auxG f m γ)) :=
  le_csSup hf.bddAbove_range_auxG ⟨x, rfl⟩

/-- Attainment of the global infimum of `auxG f m γ` on `[0, 1)`. -/
theorem exists_auxG_eq_sInf (hf : IsMajorityTypeWith f m β γ) :
    ∃ x ∈ Ico (0 : ℝ) 1, auxG f m γ x = sInf (range (auxG f m γ)) := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by norm_num, by norm_num⟩
    (hf.continuous_auxG.continuousOn (s := Icc (0 : ℝ) 1))
  have hinf : auxG f m γ x₀ = sInf (range (auxG f m γ)) := le_antisymm
    (le_csInf (range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ (hf.auxG_fract y) ▸
      hmin ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩) (hf.sInf_le_auxG x₀)
  rcases eq_or_lt_of_le hx₀.2 with rfl | hlt
  · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simpa [hinf] using (hf.auxG_add_one 0).symm⟩
  · exact ⟨x₀, ⟨hx₀.1, hlt⟩, hinf⟩

/-- Attainment of the global supremum of `auxG f m γ` on `[0, 1)`. -/
theorem exists_auxG_eq_sSup (hf : IsMajorityTypeWith f m β γ) :
    ∃ x ∈ Ico (0 : ℝ) 1, auxG f m γ x = sSup (range (auxG f m γ)) := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩
    (hf.continuous_auxG.continuousOn (s := Icc (0 : ℝ) 1))
  have hsup : auxG f m γ x₀ = sSup (range (auxG f m γ)) := le_antisymm
    (hf.auxG_le_sSup x₀) (csSup_le (range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ (hf.auxG_fract y) ▸
      hmax ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩)
  rcases eq_or_lt_of_le hx₀.2 with rfl | hlt
  · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simpa [hsup] using (hf.auxG_add_one 0).symm⟩
  · exact ⟨x₀, ⟨hx₀.1, hlt⟩, hsup⟩

/-- Oscillation bound `sSup (range (auxG f m γ)) - sInf (range (auxG f m γ)) < 1`. -/
theorem sSup_auxG_sub_sInf_auxG_lt_one (hf : IsMajorityTypeWith f m β γ) :
    sSup (range (auxG f m γ)) - sInf (range (auxG f m γ)) < 1 := by
  obtain ⟨u, hu, hu_eq⟩ := hf.exists_auxG_eq_sInf
  obtain ⟨v, hv, hv_eq⟩ := hf.exists_auxG_eq_sSup
  rw [← hu_eq, ← hv_eq]
  rcases le_or_gt u v with huv | hvu
  · have hlt := hf.strictMono_auxH (show v < u + 1 by linarith [hv.2, hu.1])
    rw [hf.auxH_add_one, auxH_def, auxH_def] at hlt; linarith
  · have hlt := hf.strictMono_auxH hvu
    rw [auxH_def, auxH_def] at hlt; linarith [hv.1, hu.2]

/-- Boundedness with oscillation `< 1` for `auxG f m γ`. -/
theorem auxG_bounded (hf : IsMajorityTypeWith f m β γ) :
    ∃ g_min g_max : ℝ,
      (∀ x : ℝ, g_min ≤ auxG f m γ x ∧ auxG f m γ x ≤ g_max) ∧ g_max - g_min < 1 :=
  ⟨sInf (range (auxG f m γ)), sSup (range (auxG f m γ)),
    fun x ↦ ⟨hf.sInf_le_auxG x, hf.auxG_le_sSup x⟩, hf.sSup_auxG_sub_sInf_auxG_lt_one⟩

end IsMajorityTypeWith

end Papers.arxiv_2605_19131
