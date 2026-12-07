module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zea, Marco Laudato, Joakim Andén, "A
   boostlet transform for wave-based acoustic signal processing in space-time", arXiv:2403.11362
   (v1), https://arxiv.org/abs/2403.11362, DOI: https://doi.org/10.1016/j.sigpro.2026.110528.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11362.GroupAndMatrices
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Meyer Wavelet and Boost Bump Construction for Discrete Boostlet Frames

This module formalizes Section 4.2 of Zea, Laudato, and Andén (`arXiv:2403.11362v1`):

* Section 4.2.1 (`meyerAux`, `meyerDilationWavelet`): the polynomial transition function $\nu(u)$
  (Eq. 49), the Meyer dilation wavelet $\varphi_1(a)$ (Eq. 48), the two-scale identity
  $\varphi_1^2(a) + \varphi_1^2(2a) = 1$ on $[1/3, 2/3]$ (Eq. 50), and the dyadic partition of
  unity $\sum_{\ell \in \mathbb{Z}} |\varphi_1(2^\ell a)|^2 = 1$ for $a > 0$ (Eq. 51).
* Section 4.2.2 (`meyerBoostBump`): the normalized boost bump
  $\varphi_2(\theta) = \sqrt{\nu(1 - |\theta|/\delta)}$ (corrected from the unnormalized
  $\sqrt{\nu(\delta(1 - |\theta|))}$ in Eq. 52, with an explicit counterexample at $\delta = 1/2$
  in `erratum_paperBoostBump_not_partition`), the two-shift identity on $[0, \delta]$ (Eq. 53),
  and the integer-shift partition of unity
  $\sum_{n \in \mathbb{Z}} |\varphi_2(\theta - n\delta)|^2 = 1$ (Eq. 54).
* Section 4.2.3 (`meyerScaling1D`, `meyerBoostletScaling`): the 1D Meyer scaling function $\phi(a)$
  (Eq. 55), the finite-scale partition of unity including $\ell \le L$ (repaired from $\ell < L$ in
  Eq. 56, with an explicit counterexample at $L = 0, a = 1/2$ in
  `erratum_paperScaling_lt_L_ne_one`), and the 2D scale-boost tensor partition of unity on the
  radiation cones (Eqs. 47, 58–59).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2403_11362

/-! ### Section 4.2.1: Auxiliary Polynomial $\nu(u)$ and Dilation Wavelet $\varphi_1(a)$ -/

/-- Auxiliary $C^3$-smooth transition polynomial $\nu(u)$ from Eq. (39):
$\nu(u) = 0$ for $u < 0$, $35u^4 - 84u^5 + 70u^6 - 20u^7$ for $0 \le u \le 1$,
and $1$ for $u > 1$. -/
noncomputable def meyerAux (u : ℝ) : ℝ :=
  if u < 0 then 0
  else if u ≤ 1 then 35 * u ^ 4 - 84 * u ^ 5 + 70 * u ^ 6 - 20 * u ^ 7
  else 1

@[simp]
theorem meyerAux_of_lt_zero {u : ℝ} (hu : u < 0) : meyerAux u = 0 := by
  simp [meyerAux, hu]

theorem meyerAux_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    meyerAux u = 35 * u ^ 4 - 84 * u ^ 5 + 70 * u ^ 6 - 20 * u ^ 7 := by
  simp [meyerAux, not_lt.mpr hu0, hu1]

@[simp]
theorem meyerAux_of_gt_one {u : ℝ} (hu : 1 < u) : meyerAux u = 1 := by
  have h0 : ¬ u < 0 := not_lt.mpr (by linarith)
  have h1 : ¬ u ≤ 1 := not_le.mpr hu
  simp [meyerAux, h0, h1]

@[simp]
theorem meyerAux_zero : meyerAux 0 = 0 := by
  simp [meyerAux]

@[simp]
theorem meyerAux_one : meyerAux 1 = 1 := by
  rw [meyerAux_of_mem_Icc zero_le_one le_rfl]
  norm_num

theorem meyerAux_half : meyerAux (1 / 2) = 1 / 2 := by
  rw [meyerAux_of_mem_Icc (by norm_num) (by norm_num)]
  norm_num

@[simp]
theorem meyerAux_inv_two : meyerAux 2⁻¹ = 2⁻¹ := by
  simpa using meyerAux_half

theorem meyerAux_nonneg (u : ℝ) : 0 ≤ meyerAux u := by
  rcases lt_or_ge u 0 with hu0 | hu0
  · simp [hu0]
  · rcases le_or_gt u 1 with hu1 | hu1
    · rw [meyerAux_of_mem_Icc hu0 hu1]
      have hfac : 35 * u ^ 4 - 84 * u ^ 5 + 70 * u ^ 6 - 20 * u ^ 7 =
          u ^ 4 * (35 * (1 - u) ^ 3 + 21 * u * (1 - u) ^ 2 + 7 * u ^ 2 * (1 - u) + u ^ 3) := by
        ring
      rw [hfac]
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      positivity
    · simp [hu1]

theorem meyerAux_le_one (u : ℝ) : meyerAux u ≤ 1 := by
  rcases lt_or_ge u 0 with hu0 | hu0
  · simp [hu0]
  · rcases le_or_gt u 1 with hu1 | hu1
    · rw [meyerAux_of_mem_Icc hu0 hu1]
      have hfac : 1 - (35 * u ^ 4 - 84 * u ^ 5 + 70 * u ^ 6 - 20 * u ^ 7) =
          (1 - u) ^ 4 * (1 + 4 * u + 10 * u ^ 2 + 20 * u ^ 3) := by ring
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      have hpos : 0 ≤ (1 - u) ^ 4 * (1 + 4 * u + 10 * u ^ 2 + 20 * u ^ 3) := by positivity
      linarith
    · simp [hu1]

/-- Symmetry identity $\nu(1 - u) = 1 - \nu(u)$ for all $u \in \mathbb{R}$ (Section 4.2.2). -/
theorem meyerAux_symm (u : ℝ) : meyerAux (1 - u) = 1 - meyerAux u := by
  rcases lt_or_ge u 0 with hu0 | hu0
  · have h1 : 1 < 1 - u := by linarith
    simp [hu0, h1]
  · rcases le_or_gt u 1 with hu1 | hu1
    · have h0' : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      have h1' : 1 - u ≤ 1 := by linarith
      rw [meyerAux_of_mem_Icc h0' h1', meyerAux_of_mem_Icc hu0 hu1]
      ring
    · have h0' : 1 - u < 0 := by linarith
      simp [hu1, h0']

theorem meyerAux_add_symm (u : ℝ) : meyerAux u + meyerAux (1 - u) = 1 := by
  linarith [meyerAux_symm u]

/-- Meyer dilation wavelet $\varphi_1(a)$ defined in Eq. (38). -/
noncomputable def meyerDilationWavelet (a : ℝ) : ℝ :=
  if 1 / 3 ≤ |a| ∧ |a| ≤ 2 / 3 then
    Real.sin (Real.pi / 2 * meyerAux (3 * |a| - 1))
  else if 2 / 3 < |a| ∧ |a| ≤ 4 / 3 then
    Real.cos (Real.pi / 2 * meyerAux (3 * |a| / 2 - 1))
  else 0

theorem meyerDilationWavelet_of_lt_third {a : ℝ} (ha : |a| < 1 / 3) :
    meyerDilationWavelet a = 0 := by
  unfold meyerDilationWavelet
  split_ifs with h1 h2
  · linarith [h1.1]
  · linarith [h2.1]
  · rfl

theorem meyerDilationWavelet_of_four_thirds_le {a : ℝ} (ha : 4 / 3 ≤ |a|) :
    meyerDilationWavelet a = 0 := by
  unfold meyerDilationWavelet
  split_ifs with h1 h2
  · linarith [h1.2]
  · have heq : |a| = 4 / 3 := le_antisymm h2.2 ha
    have harg : 3 * |a| / 2 - 1 = 1 := by linarith
    rw [harg, meyerAux_one, mul_one, Real.cos_pi_div_two]
  · rfl

theorem meyerDilationWavelet_of_mem_first {a : ℝ} (ha1 : 1 / 3 ≤ |a|) (ha2 : |a| ≤ 2 / 3) :
    meyerDilationWavelet a = Real.sin (Real.pi / 2 * meyerAux (3 * |a| - 1)) := by
  unfold meyerDilationWavelet
  exact ite_eq_left ⟨ha1, ha2⟩

theorem meyerDilationWavelet_of_mem_second {a : ℝ} (ha1 : 2 / 3 < |a|) (ha2 : |a| ≤ 4 / 3) :
    meyerDilationWavelet a = Real.cos (Real.pi / 2 * meyerAux (3 * |a| / 2 - 1)) := by
  unfold meyerDilationWavelet
  rw [ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨ha1, ha2⟩]

/-- Two-scale identity $\varphi_1^2(a) + \varphi_1^2(2a) = 1$ for $a \in [1/3, 2/3]$ (Eq. 40). -/
theorem meyerDilationWavelet_two_scale {a : ℝ} (ha1 : 1 / 3 ≤ a) (ha2 : a ≤ 2 / 3) :
    meyerDilationWavelet a ^ 2 + meyerDilationWavelet (2 * a) ^ 2 = 1 := by
  have ha_pos : 0 < a := by linarith
  have habs1 : |a| = a := abs_of_pos ha_pos
  have habs2 : |2 * a| = 2 * a := abs_of_pos (by linarith)
  rw [meyerDilationWavelet_of_mem_first (by linarith) (by linarith), habs1]
  rcases eq_or_lt_of_le ha1 with rfl | hgt
  · norm_num [meyerDilationWavelet_of_mem_first]
  · rw [meyerDilationWavelet_of_mem_second (by linarith) (by linarith), habs2]
    have harg : 3 * (2 * a) / 2 - 1 = 3 * a - 1 := by ring
    rw [harg]
    exact Real.sin_sq_add_cos_sq _

/-- Dyadic partition of unity $\sum_{\ell \in \mathbb{Z}} |\varphi_1(2^\ell a)|^2 = 1$ for all
$a > 0$ (Eq. 41). -/
theorem hasSum_meyerDilationWavelet_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun ℓ : ℤ ↦ meyerDilationWavelet ((2 : ℝ) ^ ℓ * a) ^ 2) 1 := by
  set k : ℤ := ⌊Real.log (3 * a) / Real.log 2⌋
  set ℓ₀ : ℤ := -k
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_le : (k : ℝ) ≤ Real.log (3 * a) / Real.log 2 := Int.floor_le _
  have hlt_k : Real.log (3 * a) / Real.log 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h2k_le : (2 : ℝ) ^ k ≤ 3 * a := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
    have hmul : Real.log 2 * (k : ℝ) ≤ Real.log (3 * a) := by
      have := (mul_le_mul_iff_of_pos_left hlog2_pos).mpr hk_le
      rwa [mul_div_cancel₀ _ hlog2_pos.ne'] at this
    exact (Real.exp_le_exp.mpr hmul).trans (Real.exp_log (by positivity)).le
  have hlt_2k1 : 3 * a < (2 : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num), Int.cast_add, Int.cast_one]
    have hmul : Real.log (3 * a) < Real.log 2 * ((k : ℝ) + 1) := by
      have := (mul_lt_mul_iff_of_pos_left hlog2_pos).mpr hlt_k
      rwa [mul_div_cancel₀ _ hlog2_pos.ne'] at this
    exact (Real.exp_log (by positivity)).symm.trans_lt (Real.exp_lt_exp.mpr hmul)
  have h2ℓ₀_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ₀ := zpow_pos (by norm_num) _
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
  have h2ℓ₀_eq : (2 : ℝ) ^ ℓ₀ = ((2 : ℝ) ^ k)⁻¹ := zpow_neg 2 k
  have hlower : 1 / 3 ≤ (2 : ℝ) ^ ℓ₀ * a := by
    rw [h2ℓ₀_eq, inv_mul_eq_div, le_div_iff₀ h2k_pos]
    linarith
  have hupper : (2 : ℝ) ^ ℓ₀ * a < 2 / 3 := by
    have h2k1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    rw [h2ℓ₀_eq, inv_mul_eq_div, div_lt_iff₀ h2k_pos]
    linarith
  have hsupp : ∀ ℓ : ℤ, ℓ ∉ ({ℓ₀, ℓ₀ + 1} : Finset ℤ) →
      meyerDilationWavelet ((2 : ℝ) ^ ℓ * a) ^ 2 = 0 := by
    intro ℓ hℓ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
    have hpos : 0 < (2 : ℝ) ^ ℓ * a := mul_pos (zpow_pos (by norm_num) _) ha
    rcases lt_or_gt_of_ne hℓ.1 with hlt | hgt
    · have hle1 : ℓ ≤ ℓ₀ - 1 := Int.le_sub_one_of_lt hlt
      have hpow : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (ℓ₀ - 1) :=
        zpow_le_zpow_right₀ (by norm_num) hle1
      have hsub : (2 : ℝ) ^ (ℓ₀ - 1) = (2 : ℝ) ^ ℓ₀ / 2 := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      have habs : |(2 : ℝ) ^ ℓ * a| < 1 / 3 := by
        rw [abs_of_pos hpos]
        have : (2 : ℝ) ^ ℓ * a ≤ (2 : ℝ) ^ ℓ₀ * a / 2 := by
          calc (2 : ℝ) ^ ℓ * a ≤ (2 : ℝ) ^ (ℓ₀ - 1) * a := mul_le_mul_of_nonneg_right hpow ha.le
            _ = (2 : ℝ) ^ ℓ₀ * a / 2 := by rw [hsub]; ring
        linarith
      rw [meyerDilationWavelet_of_lt_third habs, sq, zero_mul]
    · have hge2 : ℓ₀ + 2 ≤ ℓ := by omega
      have hpow : (2 : ℝ) ^ (ℓ₀ + 2) ≤ (2 : ℝ) ^ ℓ :=
        zpow_le_zpow_right₀ (by norm_num) hge2
      have hadd : (2 : ℝ) ^ (ℓ₀ + 2) = 4 * (2 : ℝ) ^ ℓ₀ := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num,
          mul_comm]
      have habs : 4 / 3 ≤ |(2 : ℝ) ^ ℓ * a| := by
        rw [abs_of_pos hpos]
        have : 4 * ((2 : ℝ) ^ ℓ₀ * a) ≤ (2 : ℝ) ^ ℓ * a := by
          calc 4 * ((2 : ℝ) ^ ℓ₀ * a) = (2 : ℝ) ^ (ℓ₀ + 2) * a := by rw [hadd]; ring
            _ ≤ (2 : ℝ) ^ ℓ * a := mul_le_mul_of_nonneg_right hpow ha.le
        linarith
      rw [meyerDilationWavelet_of_four_thirds_le habs, sq, zero_mul]
  have hfin : ∑ ℓ ∈ ({ℓ₀, ℓ₀ + 1} : Finset ℤ), meyerDilationWavelet ((2 : ℝ) ^ ℓ * a) ^ 2 = 1 := by
    have hne : ℓ₀ ≠ ℓ₀ + 1 := by omega
    rw [Finset.sum_pair hne]
    have hnext : (2 : ℝ) ^ (ℓ₀ + 1) * a = 2 * ((2 : ℝ) ^ ℓ₀ * a) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    rw [hnext]
    exact meyerDilationWavelet_two_scale hlower hupper.le
  rw [← hfin]
  exact hasSum_sum_of_ne_finset_zero hsupp

/-! ### Section 4.2.2: Boost Bumps $\varphi_2(\theta)$ and Eq. (52) Counterexample -/

/-- Unnormalized formula printed in Eq. (52) of the source:
$\varphi_2^{\mathrm{raw}}(\theta) = \sqrt{\nu(\delta(1 - |\theta|))}$. -/
noncomputable def paperBoostBump (δ θ : ℝ) : ℝ :=
  Real.sqrt (meyerAux (δ * (1 - |θ|)))

/-- Counterexample showing that the unnormalized formula $\sqrt{\nu(\delta(1 - |\theta|))}$ in
Eq. (52) fails Eqs. (53)–(54) for $\delta \ne 1$: at $\delta = 1/2$ and
$\theta = 1/4 \in [0, 1/2]$,
$|\varphi_2^{\mathrm{raw}}(1/4)|^2 + |\varphi_2^{\mathrm{raw}}(1/4 - 1/2)|^2 = 127413/262144 \ne 1$
(and the full sum over $n \in \mathbb{Z}$ is $32671/65536 \ne 1$). -/
theorem erratum_paperBoostBump_not_partition :
    paperBoostBump (1 / 2) (1 / 4) ^ 2 + paperBoostBump (1 / 2) (1 / 4 - 1 / 2) ^ 2 ≠ 1 := by
  unfold paperBoostBump
  rw [Real.sq_sqrt (meyerAux_nonneg _), Real.sq_sqrt (meyerAux_nonneg _)]
  have h1 : (1 / 2 : ℝ) * (1 - |(1 / 4 : ℝ)|) = 3 / 8 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
  have h2 : (1 / 2 : ℝ) * (1 - |(1 / 4 - 1 / 2 : ℝ)|) = 3 / 8 := by
    rw [show (1 / 4 - 1 / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
  rw [h1, h2, meyerAux_of_mem_Icc (by norm_num) (by norm_num)]
  norm_num

/-- Normalized boost bump $\varphi_2(\theta) = \sqrt{\nu(1 - |\theta|/\delta)}$ for $\delta > 0$,
repaired from Eq. (42) so that Eqs. (43)–(44) hold for every $\delta > 0$. -/
noncomputable def meyerBoostBump (δ θ : ℝ) : ℝ :=
  Real.sqrt (meyerAux (1 - |θ| / δ))

theorem meyerBoostBump_sq (δ θ : ℝ) :
    meyerBoostBump δ θ ^ 2 = meyerAux (1 - |θ| / δ) :=
  Real.sq_sqrt (meyerAux_nonneg _)

/-- Two-shift partition identity $|\varphi_2(\theta)|^2 + |\varphi_2(\theta - \delta)|^2 = 1$ on
$[0, \delta]$ for any $\delta > 0$ (Eq. 43). -/
theorem meyerBoostBump_two_shift {δ θ : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ θ) (h1 : θ ≤ δ) :
    meyerBoostBump δ θ ^ 2 + meyerBoostBump δ (θ - δ) ^ 2 = 1 := by
  rw [meyerBoostBump_sq, meyerBoostBump_sq, abs_of_nonneg h0,
    abs_of_nonpos (sub_nonpos.mpr h1)]
  have harg : 1 - -(θ - δ) / δ = 1 - (1 - θ / δ) := by
    field_simp [hδ.ne']
    ring
  rw [harg]
  exact meyerAux_add_symm (1 - θ / δ)

/-- Integer-shift partition of unity $\sum_{n \in \mathbb{Z}} |\varphi_2(\theta - n\delta)|^2 = 1$
for all $\delta > 0$ and $\theta \in \mathbb{R}$ (Eq. 44). -/
theorem hasSum_meyerBoostBump_sq {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    HasSum (fun n : ℤ ↦ meyerBoostBump δ (θ - (n : ℝ) * δ) ^ 2) 1 := by
  set n₀ : ℤ := ⌊θ / δ⌋
  have hn₀_le : (n₀ : ℝ) * δ ≤ θ := by
    have := (mul_le_mul_iff_of_pos_right hδ).mpr (Int.floor_le (θ / δ))
    rwa [div_mul_cancel₀ _ hδ.ne'] at this
  have hlt_n₀ : θ < ((n₀ : ℝ) + 1) * δ := by
    have := (mul_lt_mul_iff_of_pos_right hδ).mpr (Int.lt_floor_add_one (θ / δ))
    rwa [div_mul_cancel₀ _ hδ.ne'] at this
  have hsupp : ∀ n : ℤ, n ∉ ({n₀, n₀ + 1} : Finset ℤ) →
      meyerBoostBump δ (θ - (n : ℝ) * δ) ^ 2 = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [meyerBoostBump_sq]
    rcases lt_or_gt_of_ne hn.1 with hlt | hgt
    · have hle : (n : ℝ) ≤ (n₀ : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hge_δ : δ ≤ θ - (n : ℝ) * δ := by nlinarith
      have h1_le : 1 ≤ |θ - (n : ℝ) * δ| / δ := by
        rw [abs_of_nonneg (by linarith), le_div_iff₀ hδ]
        linarith
      rcases eq_or_lt_of_le h1_le with heq | hlt1
      · have hzero : 1 - |θ - (n : ℝ) * δ| / δ = 0 := by linarith
        rw [hzero, meyerAux_zero]
      · exact meyerAux_of_lt_zero (by linarith)
    · have hge : (n₀ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show n₀ + 2 ≤ n by omega)
      have hlt_negδ : θ - (n : ℝ) * δ < -δ := by nlinarith
      have h1_lt : 1 < |θ - (n : ℝ) * δ| / δ := by
        rw [abs_of_neg (by linarith), lt_div_iff₀ hδ]
        linarith
      exact meyerAux_of_lt_zero (by linarith)
  have hfin : ∑ n ∈ ({n₀, n₀ + 1} : Finset ℤ), meyerBoostBump δ (θ - (n : ℝ) * δ) ^ 2 = 1 := by
    have hne : n₀ ≠ n₀ + 1 := by omega
    rw [Finset.sum_pair hne]
    have hsub : θ - ((n₀ + 1 : ℤ) : ℝ) * δ = (θ - (n₀ : ℝ) * δ) - δ := by
      push_cast
      ring
    rw [hsub]
    exact meyerBoostBump_two_shift hδ (by linarith) (by linarith)
  rw [← hfin]
  exact hasSum_sum_of_ne_finset_zero hsupp

/-! ### Section 4.2.3: Scaling Function $\phi$ and Eq. (46) Counterexample -/

/-- 1D Meyer scaling function $\phi(a)$ defined in Eq. (45). -/
noncomputable def meyerScaling1D (a : ℝ) : ℝ :=
  if |a| ≤ 1 / 3 then 1
  else if |a| ≤ 2 / 3 then Real.cos (Real.pi / 2 * meyerAux (3 * |a| - 1))
  else 0

theorem meyerScaling1D_of_le_third {a : ℝ} (ha : |a| ≤ 1 / 3) : meyerScaling1D a = 1 := by
  unfold meyerScaling1D
  exact ite_eq_left ha

theorem meyerScaling1D_of_mem_middle {a : ℝ} (ha1 : 1 / 3 < |a|) (ha2 : |a| ≤ 2 / 3) :
    meyerScaling1D a = Real.cos (Real.pi / 2 * meyerAux (3 * |a| - 1)) := by
  unfold meyerScaling1D
  rw [ite_eq_right (fun h ↦ by linarith), ite_eq_left ha2]

theorem meyerScaling1D_of_gt_two_thirds {a : ℝ} (ha : 2 / 3 < |a|) : meyerScaling1D a = 0 := by
  unfold meyerScaling1D
  rw [ite_eq_right (fun h ↦ by linarith), ite_eq_right (fun h ↦ by linarith)]

/-- Counterexample showing that summing strictly over $\ell < L$ in Eq. (46) omits the $\ell = L$
band: for $L = 0$ and $a = 1/2 > 0$,
$|\phi(2^0 \cdot \tfrac{1}{2})|^2 + \sum_{k=0}^\infty |\varphi_1(2^{-k-1} \cdot \tfrac{1}{2})|^2
= \tfrac{1}{2} + 0 \ne 1$. -/
theorem erratum_paperScaling_lt_L_ne_one :
    meyerScaling1D ((2 : ℝ) ^ (0 : ℤ) * (1 / 2)) ^ 2 +
      ∑' k : ℕ, meyerDilationWavelet ((2 : ℝ) ^ (-(k : ℤ) - 1) * (1 / 2)) ^ 2 ≠ 1 := by
  have hzero : ∀ k : ℕ, meyerDilationWavelet ((2 : ℝ) ^ (-(k : ℤ) - 1) * (1 / 2)) ^ 2 = 0 := by
    intro k
    have hpos : 0 < (2 : ℝ) ^ (-(k : ℤ) - 1) * (1 / 2) :=
      mul_pos (zpow_pos (by norm_num) _) (by norm_num)
    have hle : (2 : ℝ) ^ (-(k : ℤ) - 1) * (1 / 2) ≤ 1 / 4 := by
      have hp : (2 : ℝ) ^ (-(k : ℤ) - 1) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2m1 : (2 : ℝ) ^ (-1 : ℤ) = (1 / 2 : ℝ) := by norm_num
      calc (2 : ℝ) ^ (-(k : ℤ) - 1) * (1 / 2) ≤ (2 : ℝ) ^ (-1 : ℤ) * (1 / 2) :=
            mul_le_mul_of_nonneg_right hp (by norm_num)
        _ = 1 / 4 := by rw [h2m1]; norm_num
    rw [meyerDilationWavelet_of_lt_third (by rw [abs_of_pos hpos]; linarith), sq, zero_mul]
  rw [(hasSum_zero.congr_fun hzero).tsum_eq, add_zero, zpow_zero, one_mul,
    meyerScaling1D_of_mem_middle (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num)
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have harg : Real.pi / 2 * meyerAux (3 * (1 / 2 : ℝ) - 1) = Real.pi / 4 := by
    rw [show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num, meyerAux_half]
    ring
  rw [harg, Real.cos_pi_div_four]
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

/-- Repaired finite-scale partition of unity (Eq. 46 with $\ell \le L$, i.e., $\ell = L - k$ for
$k \in \mathbb{N}$): for every $L \in \mathbb{Z}$ and $a > 0$,
$\sum_{k=0}^\infty |\varphi_1(2^{L - k} a)|^2 = 1 - |\phi(2^L a)|^2$. -/
theorem hasSum_meyerDilationWavelet_le_L {L : ℤ} {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ ↦ meyerDilationWavelet ((2 : ℝ) ^ (L - (k : ℤ)) * a) ^ 2)
      (1 - meyerScaling1D ((2 : ℝ) ^ L * a) ^ 2) := by
  set x : ℝ := (2 : ℝ) ^ L * a
  have hx_pos : 0 < x := mul_pos (zpow_pos (by norm_num) _) ha
  have hx_abs : |x| = x := abs_of_pos hx_pos
  rcases le_or_gt x (1 / 3) with hx1 | hx1
  · rw [meyerScaling1D_of_le_third (by rw [hx_abs]; exact hx1)]
    norm_num
    refine hasSum_zero.congr_fun fun k ↦ ?_
    have hk_pos : 0 < (2 : ℝ) ^ (L - (k : ℤ)) * a := mul_pos (zpow_pos (by norm_num) _) ha
    have hk_le : (2 : ℝ) ^ (L - (k : ℤ)) * a ≤ x := by
      have hp : (2 : ℝ) ^ (L - (k : ℤ)) ≤ (2 : ℝ) ^ L :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_right hp ha.le
    rcases eq_or_lt_of_le (hk_le.trans hx1) with heq | hlt
    · have habs : |(2 : ℝ) ^ (L - (k : ℤ)) * a| = 1 / 3 := by rw [abs_of_pos hk_pos, heq]
      rw [meyerDilationWavelet_of_mem_first (by linarith) (by linarith), habs]
      norm_num
    · rw [meyerDilationWavelet_of_lt_third (by rw [abs_of_pos hk_pos]; exact hlt), sq, zero_mul]
  · rcases le_or_gt x (2 / 3) with hx2 | hx2
    · rw [meyerScaling1D_of_mem_middle (by rw [hx_abs]; exact hx1) (by rw [hx_abs]; exact hx2),
        hx_abs]
      have h1sub : 1 - Real.cos (Real.pi / 2 * meyerAux (3 * x - 1)) ^ 2 =
          meyerDilationWavelet x ^ 2 := by
        rw [meyerDilationWavelet_of_mem_first (by rw [hx_abs]; exact hx1.le)
          (by rw [hx_abs]; exact hx2), hx_abs]
        linarith [Real.sin_sq_add_cos_sq (Real.pi / 2 * meyerAux (3 * x - 1))]
      rw [h1sub]
      have hsupp : ∀ k : ℕ, k ∉ ({0} : Finset ℕ) →
          meyerDilationWavelet ((2 : ℝ) ^ (L - (k : ℤ)) * a) ^ 2 = 0 := by
        intro k hk
        rw [Finset.mem_singleton] at hk
        have hk_pos : 0 < (2 : ℝ) ^ (L - (k : ℤ)) * a := mul_pos (zpow_pos (by norm_num) _) ha
        have hk_le : (2 : ℝ) ^ (L - (k : ℤ)) * a ≤ x / 2 := by
          have hp : (2 : ℝ) ^ (L - (k : ℤ)) ≤ (2 : ℝ) ^ (L - 1) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          have hsub : (2 : ℝ) ^ (L - 1) = (2 : ℝ) ^ L / 2 := by
            rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
          calc (2 : ℝ) ^ (L - (k : ℤ)) * a ≤ (2 : ℝ) ^ (L - 1) * a :=
                mul_le_mul_of_nonneg_right hp ha.le
            _ = x / 2 := by simp only [x]; rw [hsub]; ring
        rcases eq_or_lt_of_le (hk_le.trans (by linarith : x / 2 ≤ 1 / 3)) with heq | hlt
        · have habs : |(2 : ℝ) ^ (L - (k : ℤ)) * a| = 1 / 3 := by rw [abs_of_pos hk_pos, heq]
          rw [meyerDilationWavelet_of_mem_first (by linarith) (by linarith), habs]
          norm_num
        · rw [meyerDilationWavelet_of_lt_third (by rw [abs_of_pos hk_pos]; exact hlt), sq, zero_mul]
      have hfin : ∑ k ∈ ({0} : Finset ℕ),
          meyerDilationWavelet ((2 : ℝ) ^ (L - (k : ℤ)) * a) ^ 2 = meyerDilationWavelet x ^ 2 := by
        simp [x]
      rw [← hfin]
      exact hasSum_sum_of_ne_finset_zero hsupp
    · rw [meyerScaling1D_of_gt_two_thirds (by rw [hx_abs]; exact hx2)]
      norm_num
      have hfull := hasSum_meyerDilationWavelet_sq ha
      have hsplit : HasSum
          (fun p : ℕ ⊕ ℕ ↦ match p with
            | Sum.inl k => meyerDilationWavelet ((2 : ℝ) ^ (L - (k : ℤ)) * a) ^ 2
            | Sum.inr k => meyerDilationWavelet ((2 : ℝ) ^ (L + 1 + (k : ℤ)) * a) ^ 2) 1 := by
        let e : ℕ ⊕ ℕ ≃ ℤ :=
          { toFun := fun p ↦ match p with
              | Sum.inl k => L - (k : ℤ)
              | Sum.inr k => L + 1 + (k : ℤ)
            invFun := fun ℓ ↦ if ℓ ≤ L then Sum.inl (L - ℓ).toNat else Sum.inr (ℓ - (L + 1)).toNat
            left_inv := fun p ↦ by
              cases p with
              | inl k =>
                have hle : L - (k : ℤ) ≤ L := by omega
                simp [hle]
              | inr k =>
                have hgt : ¬ L + 1 + (k : ℤ) ≤ L := by omega
                simp [hgt]
            right_inv := fun ℓ ↦ by
              by_cases hle : ℓ ≤ L
              · simp only [hle, ↓reduceIte]
                omega
              · simp only [hle, ↓reduceIte]
                omega }
        have hcomp := (Equiv.hasSum_iff e).mpr hfull
        refine hcomp.congr_fun fun p ↦ ?_
        cases p <;> rfl
      have hsub_zero : ∀ p : ℕ ⊕ ℕ,
          (match p with
            | Sum.inl k => meyerDilationWavelet ((2 : ℝ) ^ (L - (k : ℤ)) * a) ^ 2
            | Sum.inr _ => 0) =
          (match p with
            | Sum.inl k => meyerDilationWavelet ((2 : ℝ) ^ (L - (k : ℤ)) * a) ^ 2
            | Sum.inr k => meyerDilationWavelet ((2 : ℝ) ^ (L + 1 + (k : ℤ)) * a) ^ 2) := by
        intro p
        cases p with
        | inl k => rfl
        | inr k =>
          dsimp only
          have hk_pos : 0 < (2 : ℝ) ^ (L + 1 + (k : ℤ)) * a :=
            mul_pos (zpow_pos (by norm_num) _) ha
          have hk_ge : 2 * x ≤ (2 : ℝ) ^ (L + 1 + (k : ℤ)) * a := by
            have hp : (2 : ℝ) ^ (L + 1) ≤ (2 : ℝ) ^ (L + 1 + (k : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            have hadd : (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L := by
              rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
            calc 2 * x = (2 : ℝ) ^ (L + 1) * a := by simp only [x]; rw [hadd]; ring
              _ ≤ (2 : ℝ) ^ (L + 1 + (k : ℤ)) * a := mul_le_mul_of_nonneg_right hp ha.le
          rw [meyerDilationWavelet_of_four_thirds_le (by rw [abs_of_pos hk_pos]; linarith), sq,
            zero_mul]
      have hsplit' := hsplit.congr_fun hsub_zero
      refine (Function.Injective.hasSum_iff
        (f := fun p : ℕ ⊕ ℕ ↦ match p with
          | Sum.inl k => meyerDilationWavelet ((2 : ℝ) ^ (L - (k : ℤ)) * a) ^ 2
          | Sum.inr _ => 0)
        Sum.inl_injective ?_).mpr hsplit'
      intro p hp
      cases p with
      | inl k => exact absurd (Set.mem_range_self k) hp
      | inr k => rfl

/-- Corollary (repaired Eq. 46): $|\phi(2^L a)|^2 + \sum_{k=0}^\infty |\varphi_1(2^{L-k} a)|^2 = 1$
for all $L \in \mathbb{Z}$ and $a > 0$. -/
theorem meyerScaling1D_sq_add_tsum_eq_one {L : ℤ} {a : ℝ} (ha : 0 < a) :
    meyerScaling1D ((2 : ℝ) ^ L * a) ^ 2 +
      ∑' k : ℕ, meyerDilationWavelet ((2 : ℝ) ^ (L - (k : ℤ)) * a) ^ 2 = 1 := by
  rw [(hasSum_meyerDilationWavelet_le_L ha).tsum_eq]
  ring

/-! ### 2D Tensor Meyer Boostlets and Cone Partition of Unity (Eqs. 33–35, 47–49) -/

theorem coneScale_pos_of_nearFieldCone {ξ : SpaceTime} (hξ : ξ ∈ nearFieldCone) :
    0 < coneScale ξ := by
  have h1 : ξ 1 ^ 2 < ξ 0 ^ 2 := sq_lt_sq.mpr hξ
  exact Real.sqrt_pos.mpr (by linarith)

theorem coneBoost_dilationBoost_nearFieldCone {a' : ℝ} (ha' : 0 < a') (θ' : ℝ) {ξ : SpaceTime}
    (hξ : ξ ∈ nearFieldCone) :
    coneBoost (matAction (dilationBoostMatrix a' θ') ξ) = coneBoost ξ - θ' := by
  have hne : ξ 0 ≠ 0 := by
    intro h0
    have : |ξ 1| < 0 := by simpa [nearFieldCone_def, h0] using hξ
    linarith [abs_nonneg (ξ 1)]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hpos_neg : -ξ ∈ posNearFieldCone := by
      refine ⟨?_, ?_⟩
      · simp only [PiLp.neg_apply]
        linarith
      · simp only [PiLp.neg_apply, abs_neg]
        have habs : |ξ 0| = -ξ 0 := abs_of_neg hneg
        have hξ' : |ξ 1| < |ξ 0| := hξ
        linarith
    have hcb_neg : coneBoost (-ξ) = coneBoost ξ := by
      simp [coneBoost_def, neg_div_neg_eq]
    have hact_neg : matAction (dilationBoostMatrix a' θ') (-ξ) =
        -matAction (dilationBoostMatrix a' θ') ξ := by
      apply spaceTime_ext <;>
        simp [matAction_zero, matAction_one, dilationBoostMatrix_def, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        ring
    have hcb_act : coneBoost (matAction (dilationBoostMatrix a' θ') (-ξ)) =
        coneBoost (matAction (dilationBoostMatrix a' θ') ξ) := by
      rw [hact_neg]
      simp only [coneBoost_def, PiLp.neg_apply]
      congr 1
      ring
    rw [← hcb_act, coneBoost_dilationBoost ha' θ' hpos_neg, hcb_neg]
  · have hpos_mem : ξ ∈ posNearFieldCone := by
      refine ⟨hpos, ?_⟩
      have habs : |ξ 0| = ξ 0 := abs_of_pos hpos
      have hξ' : |ξ 1| < |ξ 0| := hξ
      linarith
    exact coneBoost_dilationBoost ha' θ' hpos_mem

/-- Tensor product $\hat{\Psi}(a, \theta) = \varphi_1(a)\varphi_2(\theta)$ on scale-boost space
(Eq. 33). -/
noncomputable def meyerTensorSpec (δ a θ : ℝ) : ℝ :=
  meyerDilationWavelet a * meyerBoostBump δ θ

/-- Near-field Meyer mother boostlet spectrum $\hat{\psi}(\xi)$ supported on
$\mathcal{C}^{\mathrm{near}}$ (Eqs. 25, 33). -/
noncomputable def meyerNearFieldSpec (δ : ℝ) (ξ : SpaceTime) : ℝ := by
  classical
  exact if ξ ∈ nearFieldCone then meyerTensorSpec δ (coneScale ξ) (coneBoost ξ) else 0

/-- Far-field Meyer mother boostlet spectrum $\hat{\psi}^*(\xi) = \hat{\psi}(\omega, k)$ supported
on $\mathcal{C}^{\mathrm{far}}$ (Eq. 17). -/
noncomputable def meyerFarFieldSpec (δ : ℝ) (ξ : SpaceTime) : ℝ :=
  meyerNearFieldSpec δ (mkST (ξ 1) (ξ 0))

/-- 2D Meyer boostlet scaling function $\phi^{(L)}(k, \omega) = \phi(2^L a(k, \omega))$ on the
near- and far-field radiation cones (Eq. 47). -/
noncomputable def meyerBoostletScaling (L : ℤ) (ξ : SpaceTime) : ℝ := by
  classical
  exact if ξ ∈ nearFieldCone then meyerScaling1D ((2 : ℝ) ^ L * coneScale ξ)
    else if ξ ∈ farFieldCone then meyerScaling1D ((2 : ℝ) ^ L * coneScale (mkST (ξ 1) (ξ 0)))
    else 0

/-- Equivariance of the Meyer near-field mother boostlet under $D_{2^\ell} B_{n\delta}$ (Eq. 32):
$\hat{\psi}(D_{2^\ell} B_{n\delta} \xi) = \hat{\Psi}(2^\ell a(\xi), \theta(\xi) - n\delta)$ for
$\xi \in \mathcal{C}^{\mathrm{near}}$. -/
theorem meyerNearFieldSpec_dilationBoost (δ : ℝ) (ℓ n : ℤ) {ξ : SpaceTime}
    (hξ : ξ ∈ nearFieldCone) :
    meyerNearFieldSpec δ (matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) =
      meyerTensorSpec δ ((2 : ℝ) ^ ℓ * coneScale ξ) (coneBoost ξ - (n : ℝ) * δ) := by
  have hpos : 0 < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) _
  have hcone : matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ ∈ nearFieldCone :=
    dilationBoost_mem_nearFieldCone hpos.ne' ((n : ℝ) * δ) hξ
  unfold meyerNearFieldSpec
  rw [ite_eq_left hcone, coneScale_dilationBoost hpos ((n : ℝ) * δ) ξ,
    coneBoost_dilationBoost_nearFieldCone hpos ((n : ℝ) * δ) hξ]

/-- Near-field dyadic-boost partition of unity (Eq. 31 / Eq. 35): for all $\delta > 0$ and
$\xi \in \mathcal{C}^{\mathrm{near}}$,
$\sum_{\ell \in \mathbb{Z}} \sum_{n \in \mathbb{Z}}
|\hat{\psi}(D_{2^\ell} B_{n\delta} \xi)|^2 = 1$. -/
theorem meyerNearFieldSpec_partition {δ : ℝ} (hδ : 0 < δ) {ξ : SpaceTime}
    (hξ : ξ ∈ nearFieldCone) :
    ∑' ℓ : ℤ, ∑' n : ℤ,
      meyerNearFieldSpec δ (matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) ^ 2 =
    1 := by
  have ha_pos : 0 < coneScale ξ := coneScale_pos_of_nearFieldCone hξ
  have hterm : ∀ ℓ n : ℤ,
      meyerNearFieldSpec δ (matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) ^ 2 =
        meyerDilationWavelet ((2 : ℝ) ^ ℓ * coneScale ξ) ^ 2 *
          meyerBoostBump δ (coneBoost ξ - (n : ℝ) * δ) ^ 2 := by
    intro ℓ n
    rw [meyerNearFieldSpec_dilationBoost δ ℓ n hξ]
    simp only [meyerTensorSpec, mul_pow]
  simp_rw [hterm, tsum_mul_left, (hasSum_meyerBoostBump_sq hδ (coneBoost ξ)).tsum_eq, mul_one]
  exact (hasSum_meyerDilationWavelet_sq ha_pos).tsum_eq

/-- Full radiation-cone partition of unity for the discrete Meyer boostlet system (Eq. 30):
for all $\delta > 0$ and $\xi \in \mathcal{C}^{\mathrm{near}} \cup \mathcal{C}^{\mathrm{far}}$,
$\sum_{\ell \in \mathbb{Z}} \sum_{n \in \mathbb{Z}}
(|\hat{\psi}(D_{2^\ell} B_{n\delta} \xi)|^2 + |\hat{\psi}^*(D_{2^\ell} B_{n\delta} \xi)|^2) = 1$. -/
theorem meyerFullCone_partition {δ : ℝ} (hδ : 0 < δ) {ξ : SpaceTime}
    (hξ : ξ ∈ nearFieldCone ∨ ξ ∈ farFieldCone) :
    ∑' ℓ : ℤ, ∑' n : ℤ,
      (meyerNearFieldSpec δ (matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) ^ 2 +
       meyerFarFieldSpec δ (matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) ^ 2) =
    1 := by
  have hswap_comm : ∀ ℓ n : ℤ,
      mkST ((matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 1)
           ((matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 0) =
      matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) (mkST (ξ 1) (ξ 0)) := by
    intro ℓ n
    apply spaceTime_ext <;>
      simp only [mkST_zero, mkST_one, matAction_zero, matAction_one, dilationBoostMatrix_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      ring
  rcases hξ with hnear | hfar
  · have hfar0 : ∀ ℓ n : ℤ,
        meyerFarFieldSpec δ
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) ^ 2 = 0 := by
      intro ℓ n
      have hpos : 0 < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) _
      have hc : matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ ∈ nearFieldCone :=
        dilationBoost_mem_nearFieldCone hpos.ne' ((n : ℝ) * δ) hnear
      have hnot : mkST ((matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 1)
          ((matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 0) ∉ nearFieldCone := by
        change ¬ (|(mkST ((matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 1)
          ((matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 0)) 1| <
          |(mkST ((matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 1)
          ((matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 0)) 0|)
        rw [mkST_zero, mkST_one]
        have hc' : |(matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 1| <
            |(matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 0| := hc
        linarith
      unfold meyerFarFieldSpec meyerNearFieldSpec
      rw [ite_eq_right hnot]
      norm_num
    simp_rw [hfar0, add_zero]
    exact meyerNearFieldSpec_partition hδ hnear
  · have hswap_near : mkST (ξ 1) (ξ 0) ∈ nearFieldCone := by
      change |(mkST (ξ 1) (ξ 0)) 1| < |(mkST (ξ 1) (ξ 0)) 0|
      rw [mkST_zero, mkST_one]
      exact hfar
    have hnear0 : ∀ ℓ n : ℤ,
        meyerNearFieldSpec δ
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) ^ 2 = 0 := by
      intro ℓ n
      have hpos : 0 < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) _
      have hc : matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ ∈ farFieldCone :=
        dilationBoost_mem_farFieldCone hpos.ne' ((n : ℝ) * δ) hfar
      have hnot :
          matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ ∉ nearFieldCone := by
        intro hn
        have hc' : |(matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 0| <
            |(matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 1| := hc
        have hn' : |(matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 1| <
            |(matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) 0| := hn
        linarith
      unfold meyerNearFieldSpec
      rw [ite_eq_right hnot]
      norm_num
    have hfar_eq : ∀ ℓ n : ℤ,
        meyerFarFieldSpec δ (matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ)) ξ) ^ 2 =
          meyerNearFieldSpec δ (matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ) ((n : ℝ) * δ))
            (mkST (ξ 1) (ξ 0))) ^ 2 := by
      intro ℓ n
      simp only [meyerFarFieldSpec, hswap_comm]
    simp_rw [hnear0, zero_add, hfar_eq]
    exact meyerNearFieldSpec_partition hδ hswap_near

/-- Finite-scale near-field partition of unity with scaling function $\phi^{(L)}$ (repaired Eq. 48):
for all $L \in \mathbb{Z}$, $\delta > 0$, and $\xi \in \mathcal{C}^{\mathrm{near}}$,
$|\phi^{(L)}(\xi)|^2 + \sum_{k=0}^\infty \sum_{n \in \mathbb{Z}}
|\hat{\psi}(D_{2^{L-k}} B_{n\delta} \xi)|^2 = 1$. -/
theorem meyerNearFieldScaling_partition (L : ℤ) {δ : ℝ} (hδ : 0 < δ) {ξ : SpaceTime}
    (hξ : ξ ∈ nearFieldCone) :
    meyerBoostletScaling L ξ ^ 2 +
      ∑' k : ℕ, ∑' n : ℤ,
        meyerNearFieldSpec δ
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) ^ 2 =
    1 := by
  have ha_pos : 0 < coneScale ξ := coneScale_pos_of_nearFieldCone hξ
  have hsc : meyerBoostletScaling L ξ = meyerScaling1D ((2 : ℝ) ^ L * coneScale ξ) := by
    unfold meyerBoostletScaling
    exact ite_eq_left hξ
  have hterm : ∀ k : ℕ, ∀ n : ℤ,
      meyerNearFieldSpec δ
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) ^ 2 =
        meyerDilationWavelet ((2 : ℝ) ^ (L - (k : ℤ)) * coneScale ξ) ^ 2 *
          meyerBoostBump δ (coneBoost ξ - (n : ℝ) * δ) ^ 2 := by
    intro k n
    rw [meyerNearFieldSpec_dilationBoost δ (L - (k : ℤ)) n hξ]
    simp only [meyerTensorSpec, mul_pow]
  rw [hsc]
  simp_rw [hterm, tsum_mul_left, (hasSum_meyerBoostBump_sq hδ (coneBoost ξ)).tsum_eq, mul_one]
  exact meyerScaling1D_sq_add_tsum_eq_one ha_pos

/-- Finite-scale full-cone partition of unity with scaling function $\phi^{(L)}$ (repaired Eq. 49):
for all $L \in \mathbb{Z}$, $\delta > 0$, and $\xi \in \mathcal{C}^{\mathrm{near}} \cup
\mathcal{C}^{\mathrm{far}}$,
$|\phi^{(L)}(\xi)|^2 + \sum_{k=0}^\infty \sum_{n \in \mathbb{Z}}
(|\hat{\psi}(D_{2^{L-k}} B_{n\delta} \xi)|^2 +
|\hat{\psi}^*(D_{2^{L-k}} B_{n\delta} \xi)|^2) = 1$. -/
theorem meyerFullConeScaling_partition (L : ℤ) {δ : ℝ} (hδ : 0 < δ) {ξ : SpaceTime}
    (hξ : ξ ∈ nearFieldCone ∨ ξ ∈ farFieldCone) :
    meyerBoostletScaling L ξ ^ 2 +
      ∑' k : ℕ, ∑' n : ℤ,
        (meyerNearFieldSpec δ
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) ^ 2 +
          meyerFarFieldSpec δ
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) ^ 2) =
    1 := by
  have hswap_comm : ∀ k : ℕ, ∀ n : ℤ,
      mkST ((matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) 1)
           ((matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) 0) =
      matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ))
        (mkST (ξ 1) (ξ 0)) := by
    intro k n
    apply spaceTime_ext <;>
      simp only [mkST_zero, mkST_one, matAction_zero, matAction_one, dilationBoostMatrix_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      ring
  rcases hξ with hnear | hfar
  · have hfar0 : ∀ k : ℕ, ∀ n : ℤ,
        meyerFarFieldSpec δ
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) ^ 2 = 0 := by
      intro k n
      have hpos : 0 < (2 : ℝ) ^ (L - (k : ℤ)) := zpow_pos (by norm_num) _
      have hc : matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ ∈
          nearFieldCone :=
        dilationBoost_mem_nearFieldCone hpos.ne' ((n : ℝ) * δ) hnear
      have hnot :
          mkST ((matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) 1)
               ((matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) 0) ∉
            nearFieldCone := by
        intro hn
        have hn' : |(mkST ((matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ)))
            ((n : ℝ) * δ)) ξ) 1)
            ((matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) 0)) 1| <
          |(mkST ((matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) 1)
            ((matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) 0)) 0| :=
          hn
        rw [mkST_zero, mkST_one] at hn'
        have hc' : |(matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) 1| <
            |(matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) 0| := hc
        linarith
      unfold meyerFarFieldSpec meyerNearFieldSpec
      rw [ite_eq_right hnot]
      norm_num
    simp_rw [hfar0, add_zero]
    exact meyerNearFieldScaling_partition L hδ hnear
  · have hswap_near : mkST (ξ 1) (ξ 0) ∈ nearFieldCone := by
      change |(mkST (ξ 1) (ξ 0)) 1| < |(mkST (ξ 1) (ξ 0)) 0|
      rw [mkST_zero, mkST_one]
      exact hfar
    have hnot_near : ξ ∉ nearFieldCone := by
      intro hn
      have hc' : |ξ 0| < |ξ 1| := hfar
      have hn' : |ξ 1| < |ξ 0| := hn
      linarith
    have hsc_swap : meyerBoostletScaling L ξ = meyerBoostletScaling L (mkST (ξ 1) (ξ 0)) := by
      unfold meyerBoostletScaling
      rw [ite_eq_right hnot_near, ite_eq_left hfar, ite_eq_left hswap_near]
    have hnear0 : ∀ k : ℕ, ∀ n : ℤ,
        meyerNearFieldSpec δ
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) ^ 2 = 0 := by
      intro k n
      have hpos : 0 < (2 : ℝ) ^ (L - (k : ℤ)) := zpow_pos (by norm_num) _
      have hc : matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ ∈
          farFieldCone :=
        dilationBoost_mem_farFieldCone hpos.ne' ((n : ℝ) * δ) hfar
      have hnot :
          matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ ∉
            nearFieldCone := by
        intro hn
        have hc' : |(matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) 0| <
            |(matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) 1| := hc
        have hn' : |(matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) 1| <
            |(matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) 0| := hn
        linarith
      unfold meyerNearFieldSpec
      rw [ite_eq_right hnot]
      norm_num
    have hfar_eq : ∀ k : ℕ, ∀ n : ℤ,
        meyerFarFieldSpec δ
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ)) ξ) ^ 2 =
          meyerNearFieldSpec δ
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ (L - (k : ℤ))) ((n : ℝ) * δ))
              (mkST (ξ 1) (ξ 0))) ^ 2 := by
      intro k n
      simp only [meyerFarFieldSpec, hswap_comm]
    rw [hsc_swap]
    simp_rw [hnear0, zero_add, hfar_eq]
    exact meyerNearFieldScaling_partition L hδ hswap_near

end Papers.arxiv_2403_11362
