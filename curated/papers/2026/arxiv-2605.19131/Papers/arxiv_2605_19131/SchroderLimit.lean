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

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Papers.arxiv_2605_19131.UpdateFunction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Log-Iterate Asymptotics, Schröder Coordinates, and Periodicity of `g`

This module constructs the de Bruijn rescaled log-iterate limit `iterLogLim`, the Schröder
linearizing coordinate near `1/2`, and the locally uniform double-limit representation,
continuity, and `1`-periodicity of the auxiliary function `auxG` (`g`) from Julian Becker and
Konstantinos Panagiotou, *Limit Laws for Consensus Protocols on the Complete Graph*
(`arXiv:2605.19131v2`).

## Main declarations

* `Papers.arxiv_2605_19131.IsMajorityTypeWith.iterLogScaled` and `iterLogLim`: rescaled
  log-iterates `m^{-t} ln f^{(t)}(u)` (`w_t` in Section 2) and their uniform limit on `(0, 1/2)`.
* `Papers.arxiv_2605_19131.IsMajorityTypeWith.tendsto_auxGInnerTerm` and
  `tendsto_auxGInnerTerm_uniform`: convergence of `auxGInnerTerm` to `auxGInner`.
* `Papers.arxiv_2605_19131.IsMajorityTypeWith.tendsto_auxGInner_sub_uniform` and
  `tendsto_auxGInner_add_uniform`: locally uniform convergence of the outer limit defining
  `auxG` and `auxH`.
* `Papers.arxiv_2605_19131.IsMajorityTypeWith.continuous_auxG`, `auxG_add_one`, `periodic_auxG`,
  `continuous_auxH`, and `auxH_add_one`: continuity and periodicity/quasi-periodicity of `g` and
  `h`.

## Source correspondence

* Section 1.3 (`\label{subsec: technical preliminaries}`, lines 533–539): `continuous_auxG`,
  `auxG_add_one`, and `continuous_auxH`.
* Section 2 (`\label{sec: proof of prop of g}`, lines 1278–1439): rescaled log-iterate limit,
  Schröder coordinate `M₀`, and `1`-periodic representation of `g`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter Function Set
open scoped Topology

namespace IsMajorityTypeWith

variable {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}

/-! ### Step A: Asymptotic Log-Iterate Function `W` on `(0, 1/2)` -/

/-- Rescaled log-iterate `w_t(u) = m^{-t} ln f^{(t)}(u)` (`\label{sec: proof of prop of h}`,
line 1445). -/
noncomputable def iterLogScaled (f : ℝ → ℝ) (m t : ℕ) (u : ℝ) : ℝ :=
  ((m : ℝ) ^ t)⁻¹ * Real.log (f^[t] u)

/-- Definitional unfolding of `iterLogScaled`. -/
theorem iterLogScaled_def (f : ℝ → ℝ) (m t : ℕ) :
    iterLogScaled f m t = fun u ↦ ((m : ℝ) ^ t)⁻¹ * Real.log (f^[t] u) := by rfl

@[simp]
theorem iterLogScaled_apply (f : ℝ → ℝ) (m t : ℕ) (u : ℝ) :
    iterLogScaled f m t u = ((m : ℝ) ^ t)⁻¹ * Real.log (f^[t] u) := by rfl

/-- Asymptotic rescaled log-iterate limit `lim_{t → ∞} m^{-t} ln f^{(t)}(u)` on `(0, 1/2)`. -/
noncomputable def iterLogLim (f : ℝ → ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  limUnder atTop (fun t : ℕ ↦ iterLogScaled f m t u)

/-- Definitional unfolding of `iterLogLim`. -/
theorem iterLogLim_def (f : ℝ → ℝ) (m : ℕ) (u : ℝ) :
    iterLogLim f m u = limUnder atTop (fun t : ℕ ↦ iterLogScaled f m t u) := by rfl

private lemma one_lt_m_real (hf : IsMajorityTypeWith f m β γ) : (1 : ℝ) < (m : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hf.two_le_m

private lemma m_real_pos (hf : IsMajorityTypeWith f m β γ) : (0 : ℝ) < (m : ℝ) :=
  zero_lt_one.trans hf.one_lt_m_real

private lemma m_inv_lt_one (hf : IsMajorityTypeWith f m β γ) : (m : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ hf.one_lt_m_real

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

private lemma exists_iterLogScaled_step_bound (hf : IsMajorityTypeWith f m β γ) :
    ∃ C > 0, ∀ u ∈ Ioo (0 : ℝ) (1 / 2), ∀ t : ℕ,
      |iterLogScaled f m (t + 1) u - iterLogScaled f m t u| ≤ C * ((m : ℝ)⁻¹) ^ t := by
  obtain ⟨c_l, hc_l, c_u, hc_u, hsand⟩ := hf.exists_monomial_sandwich
  set M_q := max (max |Real.log c_l| |Real.log c_u|) 1
  refine ⟨M_q / (m : ℝ), div_pos (by positivity) hf.m_real_pos, fun u hu t ↦ ?_⟩
  have hft := hf.mapsTo_iterate_Ioo_half t hu; have hxm : 0 < (f^[t] u) ^ m := pow_pos hft.1 m
  have hft1_pos : 0 < f (f^[t] u) := hf.apply_pos ⟨hft.1, hft.2.le.trans (by norm_num)⟩
  have hs := hsand (f^[t] u) ⟨hft.1.le, hft.2.le.trans (by norm_num)⟩
  have hlo : c_l ≤ f (f^[t] u) / (f^[t] u) ^ m := (le_div_iff₀ hxm).mpr hs.1
  have hlog_lo := Real.log_le_log hc_l hlo
  have hlog_hi := Real.log_le_log (hc_l.trans_le hlo) ((div_le_iff₀ hxm).mpr hs.2)
  have hM1 : |Real.log c_l| ≤ M_q := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : |Real.log c_u| ≤ M_q := le_trans (le_max_right _ _) (le_max_left _ _)
  have hlog_abs : |Real.log (f (f^[t] u) / (f^[t] u) ^ m)| ≤ M_q := abs_le.mpr
    ⟨by linarith [neg_le_abs (Real.log c_l)], by linarith [le_abs_self (Real.log c_u)]⟩
  have hsub : iterLogScaled f m (t + 1) u - iterLogScaled f m t u =
      ((m : ℝ) ^ (t + 1))⁻¹ * Real.log (f (f^[t] u) / (f^[t] u) ^ m) := by
    simp only [iterLogScaled_apply, Function.iterate_succ_apply',
      Real.log_div hft1_pos.ne' (pow_ne_zero m hft.1.ne'), Real.log_pow]
    rw [pow_succ]; field_simp [hf.m_real_pos.ne', (pow_pos hf.m_real_pos t).ne']
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hf.m_real_pos _)), pow_succ, mul_inv, inv_pow]
  exact (mul_le_mul_of_nonneg_left hlog_abs (by positivity)).trans_eq (by ring)

private lemma dist_le_of_step_geom {a : ℕ → ℝ} {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ k : ℕ, |a (k + 1) - a k| ≤ C * r ^ k) {L : ℝ} (hlim : Tendsto a atTop (𝓝 L))
    (t : ℕ) : |L - a t| ≤ (C / (1 - r)) * r ^ t := by
  refine le_of_tendsto (hlim.sub_const (a t)).abs (eventually_atTop.mpr ⟨t, fun N htN ↦ ?_⟩)
  rw [show a N - a t = ∑ k ∈ Finset.Ico t N, (a (k + 1) - a k) by
    rw [Finset.sum_Ico_eq_sub _ htN, Finset.sum_range_sub, Finset.sum_range_sub]; ring]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hstep k).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range,
    show ∑ j ∈ Finset.range (N - t), r ^ (t + j) = r ^ t * ∑ j ∈ Finset.range (N - t), r ^ j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_add r t j]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_geom_le_inv hr0 hr1 _)
    (pow_nonneg hr0 _)) hC).trans_eq (by ring)

/-- Pointwise convergence `iterLogScaled f m t u → iterLogLim f m u` on `(0, 1/2)`. -/
theorem tendsto_iterLogScaled (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun t : ℕ ↦ iterLogScaled f m t u) atTop (𝓝 (iterLogLim f m u)) := by
  obtain ⟨C, _, hstep⟩ := hf.exists_iterLogScaled_step_bound
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ((m : ℝ)⁻¹) C
    hf.m_inv_lt_one (f := fun t ↦ iterLogScaled f m t u) fun k ↦ by
      rw [Real.dist_eq, abs_sub_comm]; exact hstep u hu k)
  rwa [← hL.limUnder_eq] at hL

private lemma abs_iterLogLim_sub_iterLogScaled_le (hf : IsMajorityTypeWith f m β γ) :
    ∃ K > 0, ∀ u ∈ Ioo (0 : ℝ) (1 / 2), ∀ t : ℕ,
      |iterLogLim f m u - iterLogScaled f m t u| ≤ K * ((m : ℝ)⁻¹) ^ t := by
  obtain ⟨C, hC, hstep⟩ := hf.exists_iterLogScaled_step_bound
  exact ⟨C / (1 - (m : ℝ)⁻¹), div_pos hC (sub_pos.mpr hf.m_inv_lt_one), fun u hu t ↦
    dist_le_of_step_geom hC.le (inv_nonneg.mpr hf.m_real_pos.le) hf.m_inv_lt_one
      (hstep u hu) (hf.tendsto_iterLogScaled hu) t⟩

private lemma tendstoUniformlyOn_iterLogScaled (hf : IsMajorityTypeWith f m β γ) :
    TendstoUniformlyOn (iterLogScaled f m) (iterLogLim f m) atTop (Ioo (0 : ℝ) (1 / 2)) := by
  obtain ⟨K, _, hbound⟩ := hf.abs_iterLogLim_sub_iterLogScaled_le
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have htend0 : Tendsto (fun t : ℕ ↦ K * ((m : ℝ)⁻¹) ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hf.m_real_pos.le)
      hf.m_inv_lt_one).const_mul K
  filter_upwards [htend0 (Iio_mem_nhds hε)] with t ht u hu
  simpa [Real.dist_eq] using (hbound u hu t).trans_lt ht

private lemma continuousOn_iterLogLim (hf : IsMajorityTypeWith f m β γ) :
    ContinuousOn (iterLogLim f m) (Ioo (0 : ℝ) (1 / 2)) :=
  hf.tendstoUniformlyOn_iterLogScaled.continuousOn (Eventually.of_forall fun t ↦
    continuousOn_const.mul (((hf.continuousOn_iterate t).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num)))).log
      fun _ hu ↦ (hf.mapsTo_iterate_Ioo_half t hu).1.ne')).frequently

private lemma iterLogLim_apply (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) :
    iterLogLim f m (f u) = (m : ℝ) * iterLogLim f m u := by
  have hsucc : ∀ t : ℕ, iterLogScaled f m t (f u) = (m : ℝ) * iterLogScaled f m (t + 1) u :=
    fun t ↦ by
      simp only [iterLogScaled_apply, Function.iterate_succ_apply, pow_succ]
      field_simp [hf.m_real_pos.ne', (pow_pos hf.m_real_pos t).ne']
  exact tendsto_nhds_unique
    ((hf.tendsto_iterLogScaled (hf.mapsTo_iterate_Ioo_half 1 hu)).congr hsucc)
    (((hf.tendsto_iterLogScaled hu).comp (tendsto_add_atTop_nat 1)).const_mul (m : ℝ))

/-- Functional equation `iterLogLim f m (f^[k] u) = m^k * iterLogLim f m u` on `(0, 1/2)`. -/
theorem iterLogLim_iterate (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) (k : ℕ) :
    iterLogLim f m (f^[k] u) = (m : ℝ) ^ k * iterLogLim f m u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', hf.iterLogLim_apply (hf.mapsTo_iterate_Ioo_half k hu), ih,
      pow_succ']; ring

/-- Doubly-exponential upper bound `c₁ * f^[t](x) ≤ (1/2)^{m^t}` near `0`. -/
theorem iterate_le_half_pow (hf : IsMajorityTypeWith f m β γ) :
    ∃ c₁ ≥ (1 : ℝ), ∀ x ∈ Icc (0 : ℝ) (1 / (2 * c₁)), ∀ t : ℕ,
      c₁ * f^[t] x ≤ (1 / 2 : ℝ) ^ (m ^ t) := by
  obtain ⟨_, _, c_u, _, hsand⟩ := hf.exists_monomial_sandwich
  set c₁ := max c_u 1; have hc₁_ge : 1 ≤ c₁ := le_max_right c_u 1
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans_le hc₁_ge
  refine ⟨c₁, hc₁_ge, fun x hx t ↦ ?_⟩
  have hcx : c₁ * x ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * c₁)).mp hx.2; linarith
  have hx_Icc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, by nlinarith⟩
  induction t with
  | zero => simpa using hcx
  | succ t ih =>
    have hft := hf.mapsTo_iterate t hx_Icc
    have hfy : f (f^[t] x) ≤ c₁ * (f^[t] x) ^ m := (hsand _ hft).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left c_u 1) (pow_nonneg hft.1 m))
    have hstep : c₁ * f (f^[t] x) ≤ (c₁ * f^[t] x) ^ m :=
      ((mul_le_mul_of_nonneg_left hfy hc₁_pos.le).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc₁_ge hf.two_le_m)
          (pow_nonneg hft.1 m)).trans_eq (mul_pow c₁ (f^[t] x) m).symm)
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    exact hstep.trans (pow_le_pow_left₀ (mul_nonneg hc₁_pos.le hft.1) ih m)

/-- Strict negativity `iterLogLim f m u < 0` for `u ∈ (0, 1/2)`. -/
theorem iterLogLim_neg (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) : iterLogLim f m u < 0 := by
  obtain ⟨c₁, hc₁_ge, hpow_le⟩ := hf.iterate_le_half_pow
  obtain ⟨k, hk⟩ := eventually_atTop.mp ((hf.tendsto_iterate_zero ⟨hu.1.le, hu.2⟩)
    (Iio_mem_nhds (by positivity : 0 < 1 / (2 * c₁))))
  have hfk_mem := hf.mapsTo_iterate_Ioo_half k hu
  have hfk_le : iterLogLim f m (f^[k] u) ≤ Real.log (1 / 2) := by
    refine le_of_tendsto (hf.tendsto_iterLogScaled hfk_mem) (Eventually.of_forall fun t ↦ ?_)
    have hft_pos : 0 < f^[t] (f^[k] u) := (hf.mapsTo_iterate_Ioo_half t hfk_mem).1
    have h1 := Real.log_le_log hft_pos (le_mul_of_one_le_left hft_pos.le hc₁_ge)
    have h2 := Real.log_le_log (mul_pos (zero_lt_one.trans_le hc₁_ge) hft_pos)
      (hpow_le (f^[k] u) ⟨hfk_mem.1.le, (hk k le_rfl).le⟩ t)
    rw [Real.log_pow, Nat.cast_pow] at h2
    rw [iterLogScaled_apply, ← div_eq_inv_mul, div_le_iff₀ (pow_pos hf.m_real_pos t)]; linarith
  have hfk_neg : iterLogLim f m (f^[k] u) < 0 :=
    hfk_le.trans_lt (Real.log_neg (by norm_num) (by norm_num))
  rw [hf.iterLogLim_iterate hu k] at hfk_neg
  exact (mul_neg_iff.mp hfk_neg).elim (fun h ↦ h.2)
    fun h ↦ False.elim (not_lt_of_ge (pow_pos hf.m_real_pos k).le h.1)

/-- Rewriting `auxGInnerTerm f m γ a x b` via the rescaled log-iterate `m^{-b} ln f^[b](...)`
when `1/2 - γ^{-a - x} ∈ (0, 1/2)`. -/
theorem auxGInnerTerm_eq (hf : IsMajorityTypeWith f m β γ) {a : ℕ} {x : ℝ}
    (hγ : γ ^ (-(a : ℝ) - x) < 1 / 2) (b : ℕ) :
    auxGInnerTerm f m γ a x b =
      -(a : ℝ) - Real.logb (m : ℝ)
        (-(((m : ℝ) ^ b)⁻¹ * Real.log (f^[b] (1 / 2 - γ ^ (-(a : ℝ) - x))))) := by
  let u := 1 / 2 - γ ^ (-(a : ℝ) - x)
  have hfb := hf.mapsTo_iterate_Ioo_half b
    ⟨sub_pos.mpr hγ, sub_lt_self _ (Real.rpow_pos_of_pos hf.gamma_pos _)⟩
  have hlog_neg : Real.log (f^[b] u) < 0 := Real.log_neg hfb.1 (hfb.2.trans (by norm_num))
  have hmb_pos : 0 < (m : ℝ) ^ b := pow_pos hf.m_real_pos b
  have hscaled_pos : 0 < -(((m : ℝ) ^ b)⁻¹ * Real.log (f^[b] u)) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hmb_pos) hlog_neg)
  have habs : |Real.log (f^[b] u)| =
      (m : ℝ) ^ b * (-(((m : ℝ) ^ b)⁻¹ * Real.log (f^[b] u))) := by
    rw [abs_of_neg hlog_neg]; field_simp [hmb_pos.ne']
  rw [auxGInnerTerm_def]; change (b : ℝ) - (a : ℝ) - Real.logb (m : ℝ) |Real.log (f^[b] u)| = _
  rw [habs, Real.logb_mul hmb_pos.ne' hscaled_pos.ne', Real.logb_pow,
    Real.logb_self_eq_one hf.one_lt_m_real, mul_one]; ring

/-- Symmetry rewrite `auxGInnerTerm` in terms of `1 - f^[b](1/2 + γ^{-a - x})` when
`γ^{-a - x} < 1/2`. -/
theorem auxGInnerTerm_eq_one_sub (hf : IsMajorityTypeWith f m β γ) {a : ℕ} {x : ℝ}
    (hγ : γ ^ (-(a : ℝ) - x) < 1 / 2) (b : ℕ) :
    auxGInnerTerm f m γ a x b = (b : ℝ) - (a : ℝ) -
      Real.logb (m : ℝ) |Real.log (1 - f^[b] (1 / 2 + γ ^ (-(a : ℝ) - x)))| := by
  have hpos := Real.rpow_pos_of_pos hf.gamma_pos (-(a : ℝ) - x)
  have hsym := hf.symm_iterate b (x := 1 / 2 + γ ^ (-(a : ℝ) - x)) ⟨by linarith, by linarith⟩
  rw [show (1 : ℝ) - (1 / 2 + γ ^ (-(a : ℝ) - x)) = 1 / 2 - γ ^ (-(a : ℝ) - x) by ring] at hsym
  rw [auxGInnerTerm_def, hsym]

/-- Representation of `auxGInner f m γ a x` in terms of `iterLogLim`. -/
theorem auxGInner_eq_iterLogLim (hf : IsMajorityTypeWith f m β γ) {a : ℕ} {x : ℝ}
    (hγ : γ ^ (-(a : ℝ) - x) < 1 / 2) :
    Tendsto (auxGInnerTerm f m γ a x) atTop
      (𝓝 (-(a : ℝ) - Real.logb (m : ℝ) (-iterLogLim f m (1 / 2 - γ ^ (-(a : ℝ) - x))))) ∧
    auxGInner f m γ a x =
      -(a : ℝ) - Real.logb (m : ℝ) (-iterLogLim f m (1 / 2 - γ ^ (-(a : ℝ) - x))) := by
  let u := 1 / 2 - γ ^ (-(a : ℝ) - x)
  have hu : u ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨sub_pos.mpr hγ, sub_lt_self _ (Real.rpow_pos_of_pos hf.gamma_pos _)⟩
  have htend : Tendsto (auxGInnerTerm f m γ a x) atTop
      (𝓝 (-(a : ℝ) - Real.logb (m : ℝ) (-iterLogLim f m u))) :=
    (tendsto_const_nhds.sub (((Real.continuousAt_log
      (neg_pos.mpr (hf.iterLogLim_neg hu)).ne').div_const _).tendsto.comp
      (hf.tendsto_iterLogScaled hu).neg)).congr fun b ↦ (hf.auxGInnerTerm_eq hγ b).symm
  exact ⟨htend, by rw [auxGInner_def, htend.limUnder_eq]⟩

/-- Convergence of the inner sequence `auxGInnerTerm f m γ a x b → auxGInner f m γ a x` as
`b → ∞` whenever `γ ^ (-(a : ℝ) - x) < 1 / 2`. -/
theorem tendsto_auxGInnerTerm (hf : IsMajorityTypeWith f m β γ) {a : ℕ} {x : ℝ}
    (hγ : γ ^ (-(a : ℝ) - x) < 1 / 2) :
    Tendsto (auxGInnerTerm f m γ a x) atTop (𝓝 (auxGInner f m γ a x)) := by
  obtain ⟨htend, heq⟩ := hf.auxGInner_eq_iterLogLim hγ; rwa [heq]

private lemma abs_log_sub_log_le {c p q : ℝ} (hc : 0 < c) (hp : c ≤ p) (hq : c ≤ q) :
    |Real.log p - Real.log q| ≤ c⁻¹ * |p - q| := by
  wlog hpq : p ≤ q generalizing p q
  · rw [abs_sub_comm, abs_sub_comm p q]; exact this hq hp (le_of_not_ge hpq)
  rw [← Real.log_div (hc.trans_le hp).ne' (hc.trans_le hq).ne', abs_of_nonpos (Real.log_nonpos
    (div_pos (hc.trans_le hp) (hc.trans_le hq)).le ((div_le_one (hc.trans_le hq)).mpr hpq)),
    ← Real.log_inv, inv_div, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpq)]
  exact ((Real.log_le_sub_one_of_pos (div_pos (hc.trans_le hq) (hc.trans_le hp))).trans_eq
    (by field_simp [(hc.trans_le hp).ne'])).trans
    ((div_le_div_of_nonneg_left (sub_nonneg.mpr hpq) hc hp).trans_eq (by ring))

/-- Uniform convergence `auxGInnerTerm f m γ a x b → auxGInner f m γ a x` as `b → ∞` on any
interval `[A, B]` satisfying `γ ^ (-(a : ℝ) - x) < 1 / 2`. -/
theorem tendsto_auxGInnerTerm_uniform (hf : IsMajorityTypeWith f m β γ) {A B : ℝ} {a : ℕ}
    (ha : ∀ x ∈ Icc A B, γ ^ (-(a : ℝ) - x) < 1 / 2) :
    TendstoUniformlyOn (fun b x ↦ auxGInnerTerm f m γ a x b) (auxGInner f m γ a)
      atTop (Icc A B) := by
  rcases lt_or_ge B A with hBA | hAB
  · rw [Icc_eq_empty (not_le_of_gt hBA)]; exact tendstoUniformlyOn_empty
  let u : ℝ → ℝ := fun x ↦ 1 / 2 - γ ^ (-(a : ℝ) - x)
  have hu_cont : Continuous u := continuous_const.sub (continuous_const.rpow
    (continuous_const.sub continuous_id) fun _ ↦ Or.inl hf.gamma_pos.ne')
  have hu_mem : ∀ x ∈ Icc A B, u x ∈ Ioo (0 : ℝ) (1 / 2) := fun x hx ↦
    ⟨sub_pos.mpr (ha x hx), sub_lt_self _ (Real.rpow_pos_of_pos hf.gamma_pos _)⟩
  obtain ⟨x_min, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn ⟨A, left_mem_Icc.mpr hAB⟩
    ((hf.continuousOn_iterLogLim.comp hu_cont.continuousOn hu_mem).neg)
  set c₀ := -iterLogLim f m (u x_min)
  have hc₀_pos : 0 < c₀ := neg_pos.mpr (hf.iterLogLim_neg (hu_mem x_min hxmin_mem))
  have hm_log : 0 < Real.log (m : ℝ) := Real.log_pos hf.one_lt_m_real
  obtain ⟨K, _, hbound⟩ := hf.abs_iterLogLim_sub_iterLogScaled_le
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have htend0 : Tendsto (fun b : ℕ ↦ K * ((m : ℝ)⁻¹) ^ b) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hf.m_real_pos.le)
      hf.m_inv_lt_one).const_mul K
  filter_upwards [htend0 (Iio_mem_nhds (by positivity :
    0 < min (c₀ / 2) ((c₀ / 2) * Real.log (m : ℝ) * ε)))] with b hb x hx
  have hdiff : |iterLogLim f m (u x) - iterLogScaled f m b (u x)| <
      min (c₀ / 2) ((c₀ / 2) * Real.log (m : ℝ) * ε) :=
    (hbound (u x) (hu_mem x hx) b).trans_lt hb
  have hmin_x : c₀ ≤ -iterLogLim f m (u x) := hxmin hx
  have hsb_ge : c₀ / 2 ≤ -iterLogScaled f m b (u x) := by
    linarith [(abs_lt.mp (hdiff.trans_le (min_le_left _ _))).1, hmin_x]
  rw [Real.dist_eq, (hf.auxGInner_eq_iterLogLim (ha x hx)).2, hf.auxGInnerTerm_eq (ha x hx) b]
  change |(-(a : ℝ) - Real.logb (m : ℝ) (-iterLogLim f m (u x))) -
      (-(a : ℝ) - Real.logb (m : ℝ) (-iterLogScaled f m b (u x)))| < ε
  rw [show (-(a : ℝ) - Real.logb (m : ℝ) (-iterLogLim f m (u x))) -
      (-(a : ℝ) - Real.logb (m : ℝ) (-iterLogScaled f m b (u x))) =
    (Real.log (-iterLogScaled f m b (u x)) - Real.log (-iterLogLim f m (u x))) / Real.log (m : ℝ)
    by simp only [Real.logb]; ring, abs_div, abs_of_pos hm_log, div_lt_iff₀ hm_log, abs_sub_comm]
  have hlog_le := abs_log_sub_log_le (show 0 < c₀ / 2 by positivity)
    (show c₀ / 2 ≤ -iterLogLim f m (u x) by linarith [hmin_x]) hsb_ge
  rw [show |(-iterLogLim f m (u x)) - (-iterLogScaled f m b (u x))| =
    |iterLogLim f m (u x) - iterLogScaled f m b (u x)| by rw [← abs_neg]; ring_nf] at hlog_le
  exact (hlog_le.trans_lt (mul_lt_mul_of_pos_left (hdiff.trans_le (min_le_right _ _))
    (inv_pos.mpr (show 0 < c₀ / 2 by positivity)))).trans_eq (by field_simp)

/-! ### Step B: Schröder Coordinate `M₀` and `1`-Periodic Representation -/

private noncomputable def fInv (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  Function.invFunOn f (Icc (0 : ℝ) (1 / 2)) u

private lemma f_mapsTo_Icc_half (hf : IsMajorityTypeWith f m β γ) :
    MapsTo f (Icc (0 : ℝ) (1 / 2)) (Icc (0 : ℝ) (1 / 2)) := by
  simpa using hf.mapsTo_iterate_Icc_half 1

private lemma f_strictMonoOn_half (hf : IsMajorityTypeWith f m β γ) :
    StrictMonoOn f (Icc (0 : ℝ) (1 / 2)) :=
  hf.strictMonoOn.mono (Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1))

private lemma f_image_Icc_half (hf : IsMajorityTypeWith f m β γ) :
    Icc (0 : ℝ) (1 / 2) ⊆ f '' Icc (0 : ℝ) (1 / 2) := by
  have h := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (hf.continuousOn.mono (Icc_subset_Icc_right (by norm_num)))
  rwa [hf.apply_zero, hf.apply_half] at h

private lemma fInv_mem_Icc (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) : fInv f u ∈ Icc (0 : ℝ) (1 / 2) :=
  Function.invFunOn_mem (hf.f_image_Icc_half hu)

private lemma f_fInv (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) : f (fInv f u) = u :=
  Function.invFunOn_eq (hf.f_image_Icc_half hu)

private lemma fInv_f (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) : fInv f (f u) = u :=
  hf.f_strictMonoOn_half.injOn (hf.fInv_mem_Icc (hf.f_mapsTo_Icc_half hu)) hu
    (hf.f_fInv (hf.f_mapsTo_Icc_half hu))

private lemma fInv_zero (hf : IsMajorityTypeWith f m β γ) : fInv f 0 = 0 := by
  simpa [hf.apply_zero] using hf.fInv_f ⟨le_rfl, by norm_num⟩

private lemma fInv_half (hf : IsMajorityTypeWith f m β γ) : fInv f (1 / 2) = 1 / 2 := by
  have h := hf.fInv_f (u := 1 / 2) ⟨by norm_num, le_rfl⟩; rwa [hf.apply_half] at h

private lemma fInv_strictMonoOn (hf : IsMajorityTypeWith f m β γ) :
    StrictMonoOn (fInv f) (Icc (0 : ℝ) (1 / 2)) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
  by_contra hle; push Not at hle
  have h1 := hf.f_strictMonoOn_half.monotoneOn (hf.fInv_mem_Icc hu₂) (hf.fInv_mem_Icc hu₁) hle
  rw [hf.f_fInv hu₂, hf.f_fInv hu₁] at h1; linarith

private lemma fInv_mapsTo_Ioo (hf : IsMajorityTypeWith f m β γ) :
    MapsTo (fInv f) (Ioo (0 : ℝ) (1 / 2)) (Ioo (0 : ℝ) (1 / 2)) := fun _ hu ↦
  ⟨hf.fInv_zero ▸ hf.fInv_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hu.1.le, hu.2.le⟩ hu.1,
    hf.fInv_half ▸ hf.fInv_strictMonoOn ⟨hu.1.le, hu.2.le⟩ ⟨by norm_num, le_rfl⟩ hu.2⟩

private lemma continuousOn_fInv (hf : IsMajorityTypeWith f m β γ) :
    ContinuousOn (fInv f) (Icc (0 : ℝ) (1 / 2)) := by
  rw [continuousOn_iff_isClosed]; intro t ht
  refine ⟨f '' (Icc (0 : ℝ) (1 / 2) ∩ t), ((isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter ht) inter_subset_left).image_of_continuousOn (hf.continuousOn.mono
      (inter_subset_left.trans (Icc_subset_Icc_right (by norm_num))))).isClosed, ?_⟩
  ext v; exact ⟨fun ⟨hvt, hv⟩ ↦ ⟨⟨fInv f v, ⟨hf.fInv_mem_Icc hv, hvt⟩, hf.f_fInv hv⟩, hv⟩,
    fun ⟨⟨w, ⟨hw, hwt⟩, hwv⟩, hv⟩ ↦
      ⟨Set.mem_preimage.mpr (by rw [← hwv, hf.fInv_f hw]; exact hwt), hv⟩⟩

private lemma fInv_iterate_mem (hf : IsMajorityTypeWith f m β γ) (j : ℕ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) : (fInv f)^[j] u ∈ Icc (0 : ℝ) (1 / 2) :=
  MapsTo.iterate (fun _ h ↦ hf.fInv_mem_Icc h) j hu

private lemma f_iterate_fInv_iterate (hf : IsMajorityTypeWith f m β γ) (j : ℕ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) : f^[j] ((fInv f)^[j] u) = u := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      hf.f_fInv (hf.fInv_iterate_mem j hu), ih hu]

private lemma continuousOn_fInv_iterate (hf : IsMajorityTypeWith f m β γ) (j : ℕ) :
    ContinuousOn ((fInv f)^[j]) (Icc (0 : ℝ) (1 / 2)) := by
  induction j with
  | zero => exact continuousOn_id
  | succ j ih =>
    rw [Function.iterate_succ']
    exact hf.continuousOn_fInv.comp ih fun _ h ↦ hf.fInv_iterate_mem j h

private lemma self_le_fInv (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) : u ≤ fInv f u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0; · simp [hf.fInv_zero]
  rcases eq_or_lt_of_le hu.2 with rfl | hu1; · rw [hf.fInv_half]
  have hle := hf.fInv_strictMonoOn (hf.f_mapsTo_Icc_half hu) hu (hf.apply_lt_self ⟨hu0, hu1⟩)
  rw [hf.fInv_f hu] at hle; exact hle.le

private noncomputable def schroderApprox (f : ℝ → ℝ) (γ : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  γ ^ j * (1 / 2 - (fInv f)^[j] u)

private noncomputable def schroderLim (f : ℝ → ℝ) (γ : ℝ) (u : ℝ) : ℝ :=
  limUnder atTop (fun j : ℕ ↦ schroderApprox f γ j u)

private lemma schroderApprox_monotone (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) : Monotone (fun j : ℕ ↦ schroderApprox f γ j u) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  have hmem := hf.fInv_iterate_mem (j + 1) hu
  have hge := hf.iterate_half_sub_ge (x := 1 / 2 - (fInv f)^[j + 1] u)
    ⟨by linarith [hmem.2], by linarith [hmem.1]⟩ 1
  simp only [Function.iterate_one, pow_one, sub_sub_cancel] at hge
  rw [Function.iterate_succ_apply', hf.f_fInv (hf.fInv_iterate_mem j hu)] at hge
  dsimp only [schroderApprox]; rw [Function.iterate_succ_apply', pow_succ']
  exact (mul_le_mul_of_nonneg_left (by linarith : 1 / 2 - (fInv f)^[j] u ≤
    γ * (1 / 2 - fInv f ((fInv f)^[j] u))) (pow_nonneg hf.gamma_pos.le j)).trans_eq (by ring)

private lemma exists_schroder_contraction (hf : IsMajorityTypeWith f m β γ) :
    ∃ c > 0, ∃ δ ∈ Ioo (0 : ℝ) (1 / 2),
      0 < 2 / (1 + γ) ∧ 2 / (1 + γ) < 1 ∧ γ * (2 / (1 + γ)) ^ 2 < 1 ∧
      (∀ v ∈ Icc (1 / 2 - δ) (1 / 2),
        1 / 2 - fInv f v ≤ (2 / (1 + γ)) * (1 / 2 - v) ∧ (1 / 2 - fInv f v) ∈ Icc (0 : ℝ) δ ∧
        γ * (1 / 2 - fInv f v) - (1 / 2 - v) ≤ c * γ ^ 2 * (1 / 2 - fInv f v) ^ 2) := by
  obtain ⟨c, hc, hquad⟩ := hf.exists_quadratic_lower_bound_iterate
  have hγ1 := hf.gamma_gt_one; have hγpos := hf.gamma_pos
  have hγρ2 : γ * (2 / (1 + γ)) ^ 2 < 1 := by
    rw [show γ * (2 / (1 + γ)) ^ 2 = (4 * γ) / (1 + γ) ^ 2 by field_simp; ring,
      div_lt_one (by positivity)]; nlinarith
  set δ := min (1 / 4) (min ((γ * (2 * c + 2))⁻¹) ((γ - 1) / (2 * c * γ ^ 2 + 1)))
  have hδ_lt : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨c, hc, δ, ⟨by positivity, hδ_lt⟩, by positivity,
    (div_lt_one (by linarith)).mpr (by linarith), hγρ2, fun v hv ↦ ?_⟩
  have hv_Icc : v ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hv.1, hδ_lt], hv.2⟩
  have hy_nn : 0 ≤ 1 / 2 - fInv f v := sub_nonneg.mpr (hf.fInv_mem_Icc hv_Icc).2
  have hy_le : 1 / 2 - fInv f v ≤ δ := by linarith [hv.1, hf.self_le_fInv hv_Icc]
  set y := 1 / 2 - fInv f v
  have hγy : γ * y ≤ (2 * c + 2)⁻¹ := by
    have h1 := hy_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)] at h1 ⊢; linarith
  have hq := hquad 1 y ⟨hy_nn, hy_le.trans hδ_lt.le⟩ (by simpa using hγy)
  have hsym := hf.symm_apply (x := 1 / 2 + y) ⟨by linarith, by linarith [hy_le, hδ_lt]⟩
  rw [show (1 : ℝ) - (1 / 2 + y) = 1 / 2 - y by ring,
    show (1 / 2 : ℝ) - y = fInv f v by simp only [y]; ring, hf.f_fInv hv_Icc] at hsym
  have hcy : c * γ ^ 2 * y ≤ (γ - 1) / 2 := by
    have h2 := hy_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h2; nlinarith [sub_pos.mpr hγ1]
  have hy_mul : (1 + γ) / 2 * y ≤ 1 / 2 - v := by
    have h1 := mul_le_mul_of_nonneg_right hcy hy_nn; simp only [pow_one, Function.iterate_one] at hq
    linarith [show c * γ ^ 2 * y ^ 2 = c * γ ^ 2 * y * y by ring]
  exact ⟨(mul_le_mul_of_nonneg_left hy_mul (by positivity)).trans_eq' (by field_simp),
    ⟨hy_nn, hy_le⟩, by simp only [pow_one, Function.iterate_one] at hq; nlinarith⟩

private lemma schroderLim_contraction_tail (hf : IsMajorityTypeWith f m β γ)
    {c δ : ℝ} (hc : 0 < c) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hγρ2 : γ * (2 / (1 + γ)) ^ 2 < 1)
    (hcontr : ∀ w ∈ Icc (1 / 2 - δ) (1 / 2),
      1 / 2 - fInv f w ≤ (2 / (1 + γ)) * (1 / 2 - w) ∧ (1 / 2 - fInv f w) ∈ Icc (0 : ℝ) δ ∧
      γ * (1 / 2 - fInv f w) - (1 / 2 - w) ≤ c * γ ^ 2 * (1 / 2 - fInv f w) ^ 2)
    {v : ℝ} (hv : v ∈ Icc (1 / 2 - δ) (1 / 2)) :
    Tendsto (fun j : ℕ ↦ schroderApprox f γ j v) atTop (𝓝 (schroderLim f γ v)) ∧
    ∀ t : ℕ, |schroderLim f γ v - schroderApprox f γ t v| ≤
      (c * γ ^ 2 * (1 / 2 - v) ^ 2 / (1 - γ * (2 / (1 + γ)) ^ 2)) *
        (γ * (2 / (1 + γ)) ^ 2) ^ t := by
  have hγ_pos := hf.gamma_pos; set ρ := 2 / (1 + γ); set r := γ * ρ ^ 2
  have hv_Icc : v ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hv.1, hδ.2], hv.2⟩
  have hinv : ∀ j : ℕ, (fInv f)^[j] v ∈ Icc (1 / 2 - δ) (1 / 2) ∧
      1 / 2 - (fInv f)^[j] v ≤ ρ ^ j * (1 / 2 - v) := fun j ↦ by
    induction j with
    | zero => simpa using hv
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ']; have h1 := hcontr _ ih.1
      exact ⟨⟨by linarith [h1.2.1.2], by linarith [h1.2.1.1]⟩,
        h1.1.trans ((mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans_eq
          (mul_assoc _ _ _).symm)⟩
  have hstep : ∀ j : ℕ, |schroderApprox f γ (j + 1) v - schroderApprox f γ j v| ≤
      (c * γ ^ 2 * (1 / 2 - v) ^ 2) * r ^ j := fun j ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (hf.schroderApprox_monotone hv_Icc (Nat.le_succ j)))]
    have hy_le : 1 / 2 - fInv f ((fInv f)^[j] v) ≤ ρ ^ j * (1 / 2 - v) := by
      linarith [hf.self_le_fInv (hf.fInv_iterate_mem j hv_Icc), (hinv j).2]
    have hmul := (hcontr _ (hinv j).1).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sub_nonneg.mpr (hf.fInv_mem_Icc (hf.fInv_iterate_mem j hv_Icc)).2) hy_le 2)
      (by positivity))
    dsimp only [schroderApprox]; rw [Function.iterate_succ_apply', pow_succ']
    exact ((mul_le_mul_of_nonneg_left hmul (pow_nonneg hγ_pos.le j)).trans_eq' (by ring)).trans_eq
      (by simp only [r, mul_pow, pow_right_comm ρ 2 j]; ring)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r
    (c * γ ^ 2 * (1 / 2 - v) ^ 2) hγρ2 (f := fun j ↦ schroderApprox f γ j v) fun j ↦ by
      rw [Real.dist_eq, abs_sub_comm]; exact hstep j)
  have hlim : Tendsto (fun j : ℕ ↦ schroderApprox f γ j v) atTop (𝓝 (schroderLim f γ v)) := by
    rwa [← hL.limUnder_eq] at hL
  exact ⟨hlim, fun t ↦ dist_le_of_step_geom (by positivity) (by positivity) hγρ2 hstep hlim t⟩

private lemma tendstoUniformlyOn_schroderApprox (hf : IsMajorityTypeWith f m β γ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) (1 / 2)) :
    TendstoUniformlyOn (schroderApprox f γ) (schroderLim f γ) atTop (Icc x₀ (1 / 2)) := by
  obtain ⟨c, hc, δ, hδ, _, _, hγρ2, hcontr⟩ := hf.exists_schroder_contraction
  have hγ_pos := hf.gamma_pos; set r := γ * (2 / (1 + γ)) ^ 2
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((hf.tendsto_iterate_zero (x := 1 / 2 - δ)
    ⟨by linarith [hδ.2], by linarith [hδ.1]⟩) (Iio_mem_nhds hx₀.1))
  have hge_δ : ∀ u ∈ Icc x₀ (1 / 2), (fInv f)^[k₀] u ∈ Icc (1 / 2 - δ) (1 / 2) := fun u hu ↦ by
    have hu_Icc : u ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx₀.1.le.trans hu.1, hu.2⟩
    refine ⟨?_, (hf.fInv_iterate_mem k₀ hu_Icc).2⟩
    by_contra hlt; push Not at hlt
    have h1 := ((hf.strictMonoOn_iterate k₀).mono (Icc_subset_Icc_right (by norm_num)))
      (hf.fInv_iterate_mem k₀ hu_Icc) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩ hlt
    rw [hf.f_iterate_fInv_iterate k₀ hu_Icc] at h1
    linarith [Set.mem_Iio.mp (hk₀ k₀ le_rfl), hu.1]
  have hshift : ∀ u : ℝ, ∀ t₀ : ℕ,
      schroderApprox f γ (k₀ + t₀) u = γ ^ k₀ * schroderApprox f γ t₀ ((fInv f)^[k₀] u) :=
    fun u t₀ ↦ by
      simp only [schroderApprox]
      rw [add_comm k₀ t₀, Function.iterate_add_apply, add_comm t₀ k₀, pow_add]; ring
  have hlim_eq : ∀ u ∈ Icc x₀ (1 / 2),
      schroderLim f γ u = γ ^ k₀ * schroderLim f γ ((fInv f)^[k₀] u) := fun u hu ↦
    (((tendsto_add_atTop_iff_nat k₀ (f := fun n ↦ schroderApprox f γ n u)).mp
      (((hf.schroderLim_contraction_tail hc hδ hγρ2 hcontr (hge_δ u hu)).1.const_mul
        (γ ^ k₀)).congr fun t₀ ↦ by rw [add_comm t₀ k₀, hshift u t₀])).limUnder_eq)
  set C_k := γ ^ k₀ * (c * γ ^ 2 * δ ^ 2); rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have htend_r : Tendsto (fun t : ℕ ↦ (C_k / (1 - r)) * r ^ (t - k₀)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hγρ2).comp
      (tendsto_sub_atTop_nat k₀)).const_mul (C_k / (1 - r))
  filter_upwards [eventually_ge_atTop k₀, htend_r (Iio_mem_nhds hε)] with t ht1 ht2 u hu
  have hv := hge_δ u hu
  have htail := (hf.schroderLim_contraction_tail hc hδ hγρ2 hcontr hv).2 (t - k₀)
  have hsq : (1 / 2 - (fInv f)^[k₀] u) ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hv.2) (by linarith [hv.1]) 2
  rw [Real.dist_eq, show schroderApprox f γ t u = schroderApprox f γ (k₀ + (t - k₀)) u by
      rw [Nat.add_sub_cancel' ht1], hlim_eq u hu, hshift u (t - k₀), ← mul_sub, abs_mul,
    abs_of_nonneg (pow_nonneg hγ_pos.le k₀)]
  exact (((mul_le_mul_of_nonneg_left htail (pow_nonneg hγ_pos.le k₀)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by positivity)) (sub_pos.mpr hγρ2).le) (by positivity))
      (pow_nonneg hγ_pos.le k₀))).trans_eq (by simp only [C_k]; ring)).trans_lt ht2

private lemma tendsto_schroderApprox (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun j : ℕ ↦ schroderApprox f γ j u) atTop (𝓝 (schroderLim f γ u)) :=
  (hf.tendstoUniformlyOn_schroderApprox hu).tendsto_at ⟨le_rfl, hu.2.le⟩

private lemma continuousOn_schroderLim (hf : IsMajorityTypeWith f m β γ) :
    ContinuousOn (schroderLim f γ) (Ioo (0 : ℝ) (1 / 2)) := fun u hu ↦ by
  have hu2 : u / 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcont_sub : ContinuousOn (schroderLim f γ) (Icc (u / 2) (1 / 2)) :=
    (hf.tendstoUniformlyOn_schroderApprox hu2).continuousOn (Eventually.of_forall fun j ↦
      continuousOn_const.mul (continuousOn_const.sub ((hf.continuousOn_fInv_iterate j).mono
        (Icc_subset_Icc_left (by linarith [hu.1]))))).frequently
  exact ((hcont_sub u ⟨by linarith [hu.1], hu.2.le⟩).mono_left
    (nhdsWithin_mono u fun _ hv ↦ hv)).mono_left (le_inf inf_le_left (le_principal_iff.mpr
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith [hu.1]) hu.2))))

private lemma half_sub_le_schroderLim (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) : 1 / 2 - u ≤ schroderLim f γ u := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (hf.tendsto_schroderApprox hu)
    (Eventually.of_forall fun j ↦ ?_)
  simpa [schroderApprox] using hf.schroderApprox_monotone ⟨hu.1.le, hu.2.le⟩ (Nat.zero_le j)

private lemma schroderLim_pos (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) : 0 < schroderLim f γ u :=
  (sub_pos.mpr hu.2).trans_le (hf.half_sub_le_schroderLim hu)

private lemma schroderLim_apply (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) : schroderLim f γ (f u) = γ * schroderLim f γ u := by
  have hshift : ∀ j : ℕ, schroderApprox f γ (j + 1) (f u) = γ * schroderApprox f γ j u :=
    fun j ↦ by
      rw [schroderApprox, schroderApprox, Function.iterate_succ_apply,
        hf.fInv_f ⟨hu.1.le, hu.2.le⟩, pow_succ']; ring
  exact tendsto_nhds_unique (((hf.tendsto_schroderApprox (hf.mapsTo_iterate_Ioo_half 1 hu)).comp
    (tendsto_add_atTop_nat 1)).congr hshift) ((hf.tendsto_schroderApprox hu).const_mul γ)

private lemma sub_le_schroderLim_sub (hf : IsMajorityTypeWith f m β γ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Ioo (0 : ℝ) (1 / 2)) (hu₂ : u₂ ∈ Ioo (0 : ℝ) (1 / 2)) (hle : u₁ ≤ u₂) :
    u₂ - u₁ ≤ schroderLim f γ u₁ - schroderLim f γ u₂ := by
  have hstep : ∀ v₁ ∈ Icc (0 : ℝ) (1 / 2), ∀ v₂ ∈ Icc (0 : ℝ) (1 / 2), v₁ ≤ v₂ →
      v₂ - v₁ ≤ γ * (fInv f v₂ - fInv f v₁) := fun v₁ hv₁ v₂ hv₂ hv ↦ by
    have h1 := hf.fInv_mem_Icc hv₁; have h2 := hf.fInv_mem_Icc hv₂
    have hlip := hf.abs_sub_le ⟨h2.1, h2.2.trans (by norm_num)⟩ ⟨h1.1, h1.2.trans (by norm_num)⟩
    rwa [hf.f_fInv hv₂, hf.f_fInv hv₁, abs_of_nonneg (sub_nonneg.mpr hv),
      abs_of_nonneg (sub_nonneg.mpr (hf.fInv_strictMonoOn.monotoneOn hv₁ hv₂ hv))] at hlip
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hf.tendsto_schroderApprox hu₁).sub (hf.tendsto_schroderApprox hu₂))
    (Eventually.of_forall fun j ↦ ?_)
  suffices h : ∀ k : ℕ, u₂ - u₁ ≤ γ ^ k * ((fInv f)^[k] u₂ - (fInv f)^[k] u₁) ∧
      (fInv f)^[k] u₁ ≤ (fInv f)^[k] u₂ by simpa [schroderApprox, mul_sub] using (h j).1
  intro k; induction k with
  | zero => exact ⟨by simp, hle⟩
  | succ k ih =>
    have h1 := hf.fInv_iterate_mem k ⟨hu₁.1.le, hu₁.2.le⟩
    have h2 := hf.fInv_iterate_mem k ⟨hu₂.1.le, hu₂.2.le⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    exact ⟨(ih.1.trans (mul_le_mul_of_nonneg_left (hstep _ h1 _ h2 ih.2)
      (pow_nonneg hf.gamma_pos.le k))).trans_eq (by ring),
      hf.fInv_strictMonoOn.monotoneOn h1 h2 ih.2⟩

private lemma strictAntiOn_schroderLim (hf : IsMajorityTypeWith f m β γ) :
    StrictAntiOn (schroderLim f γ) (Ioo (0 : ℝ) (1 / 2)) :=
  fun _ hu₁ _ hu₂ hlt ↦ by linarith [hf.sub_le_schroderLim_sub hu₁ hu₂ hlt.le]

private lemma exists_schroderLim_half_sub_bound (hf : IsMajorityTypeWith f m β γ) :
    ∃ δ > 0, δ < 1 / 2 ∧ ∃ C_M > 0, ∀ d ∈ Ioo (0 : ℝ) δ,
      0 ≤ schroderLim f γ (1 / 2 - d) - d ∧ schroderLim f γ (1 / 2 - d) - d ≤ C_M * d ^ 2 := by
  obtain ⟨c, hc, δ, hδ, _, _, hγρ2, hcontr⟩ := hf.exists_schroder_contraction
  have hγ_pos := hf.gamma_pos; set r := γ * (2 / (1 + γ)) ^ 2
  refine ⟨δ, hδ.1, hδ.2, c * γ ^ 2 / (1 - r), div_pos (by positivity) (sub_pos.mpr hγρ2),
    fun d hd ↦ ?_⟩
  have hlo : 0 ≤ schroderLim f γ (1 / 2 - d) - d := by
    linarith [hf.half_sub_le_schroderLim (u := 1 / 2 - d)
      ⟨by linarith [hd.2, hδ.2], by linarith [hd.1]⟩]
  have htail := (hf.schroderLim_contraction_tail hc hδ hγρ2 hcontr (v := 1 / 2 - d)
    ⟨by linarith [hd.2], by linarith [hd.1]⟩).2 0
  simp only [pow_zero, mul_one, schroderApprox, Function.iterate_zero, id_eq, one_mul] at htail
  rw [show (1 / 2 : ℝ) - (1 / 2 - d) = d by ring, abs_of_nonneg hlo] at htail
  exact ⟨hlo, by simpa [div_mul_eq_mul_div, mul_assoc] using htail⟩

private noncomputable def phiCoord (f : ℝ → ℝ) (γ u : ℝ) : ℝ :=
  Real.logb γ (schroderLim f γ u)

private lemma continuousOn_phiCoord (hf : IsMajorityTypeWith f m β γ) :
    ContinuousOn (phiCoord f γ) (Ioo (0 : ℝ) (1 / 2)) := fun u hu ↦
  ((Real.continuousAt_log (hf.schroderLim_pos hu).ne').div_const _).comp_continuousWithinAt
    (hf.continuousOn_schroderLim u hu)

private lemma strictAntiOn_phiCoord (hf : IsMajorityTypeWith f m β γ) :
    StrictAntiOn (phiCoord f γ) (Ioo (0 : ℝ) (1 / 2)) := fun _ hu₁ _ hu₂ hlt ↦
  Real.logb_lt_logb hf.gamma_gt_one (hf.schroderLim_pos hu₂)
    (hf.strictAntiOn_schroderLim hu₁ hu₂ hlt)

private lemma phiCoord_apply (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) : phiCoord f γ (f u) = phiCoord f γ u + 1 := by
  rw [phiCoord, phiCoord, hf.schroderLim_apply hu,
    Real.logb_mul hf.gamma_pos.ne' (hf.schroderLim_pos hu).ne',
    Real.logb_self_eq_one hf.gamma_gt_one]; ring

private lemma phiCoord_iterate (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) (k : ℕ) :
    phiCoord f γ (f^[k] u) = phiCoord f γ u + (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', hf.phiCoord_apply (hf.mapsTo_iterate_Ioo_half k hu), ih,
      Nat.cast_add, Nat.cast_one]; ring

private lemma phiCoord_fInv_iterate (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) (k : ℕ) :
    phiCoord f γ ((fInv f)^[k] u) = phiCoord f γ u - (k : ℝ) := by
  have hk := hf.phiCoord_iterate ((hf.fInv_mapsTo_Ioo.iterate k) hu) k
  rw [hf.f_iterate_fInv_iterate k ⟨hu.1.le, hu.2.le⟩] at hk; linarith

private lemma phiCoord_surjOn (hf : IsMajorityTypeWith f m β γ) (y : ℝ) :
    ∃ u ∈ Ioo (0 : ℝ) (1 / 2), phiCoord f γ u = y := by
  have h14 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hf_le : ∀ k : ℕ, f^[k] (1 / 4) ≤ 1 / 4 := Nat.rec le_rfl fun n ih ↦ by
    rw [Function.iterate_succ_apply']
    exact (hf.apply_lt_self (hf.mapsTo_iterate_Ioo_half n h14)).le.trans ih
  have hfinv_ge : ∀ k : ℕ, 1 / 4 ≤ (fInv f)^[k] (1 / 4) := Nat.rec le_rfl fun n ih ↦ by
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf.self_le_fInv (hf.fInv_iterate_mem n ⟨by norm_num, by norm_num⟩))
  obtain ⟨N, hN⟩ := exists_nat_ge (|y - phiCoord f γ (1 / 4)|)
  have hlo := hf.mapsTo_iterate_Ioo_half N h14; have hhi := (hf.fInv_mapsTo_Ioo.iterate N) h14
  have hsub : Icc (f^[N] (1 / 4)) ((fInv f)^[N] (1 / 4)) ⊆ Ioo (0 : ℝ) (1 / 2) :=
    fun _ hz ↦ ⟨hlo.1.trans_le hz.1, hz.2.trans_lt hhi.2⟩
  have hy_mem : y ∈ Icc (phiCoord f γ ((fInv f)^[N] (1 / 4))) (phiCoord f γ (f^[N] (1 / 4))) := by
    rw [hf.phiCoord_fInv_iterate h14 N, hf.phiCoord_iterate h14 N]
    exact ⟨by linarith [(abs_le.mp hN).1], by linarith [(abs_le.mp hN).2]⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' ((hf_le N).trans (hfinv_ge N))
    (hf.continuousOn_phiCoord.mono hsub) hy_mem
  exact ⟨u, hsub hu_mem, hu_eq⟩

private noncomputable def phiInv (hf : IsMajorityTypeWith f m β γ) (y : ℝ) : ℝ :=
  Classical.choose (hf.phiCoord_surjOn y)

private lemma phiInv_mem (hf : IsMajorityTypeWith f m β γ) (y : ℝ) :
    hf.phiInv y ∈ Ioo (0 : ℝ) (1 / 2) := (Classical.choose_spec (hf.phiCoord_surjOn y)).1

private lemma phiCoord_phiInv (hf : IsMajorityTypeWith f m β γ) (y : ℝ) :
    phiCoord f γ (hf.phiInv y) = y := (Classical.choose_spec (hf.phiCoord_surjOn y)).2

private lemma phiInv_phiCoord (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) : hf.phiInv (phiCoord f γ u) = u :=
  hf.strictAntiOn_phiCoord.injOn (hf.phiInv_mem (phiCoord f γ u)) hu
    (hf.phiCoord_phiInv (phiCoord f γ u))

private lemma continuous_phiInv (hf : IsMajorityTypeWith f m β γ) : Continuous hf.phiInv := by
  rw [Metric.continuous_iff]; intro y ε hε
  set u := hf.phiInv y; have hu := hf.phiInv_mem y
  set u₁ := max (u / 2) (u - ε / 2); set u₂ := min ((u + 1 / 2) / 2) (u + ε / 2)
  have hu₁ : u₁ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨lt_max_of_lt_left (by linarith [hu.1]),
    max_lt (by linarith [hu.2]) (by linarith [hu.2])⟩
  have hu₂ : u₂ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨lt_min (by linarith [hu.1]) (by linarith [hu.1]),
    min_lt_of_left_lt (by linarith [hu.2])⟩
  have hφ₁ : y < phiCoord f γ u₁ := by
    simpa [hf.phiCoord_phiInv y] using hf.strictAntiOn_phiCoord hu₁ hu
      (max_lt (by linarith [hu.1]) (by linarith))
  have hφ₂ : phiCoord f γ u₂ < y := by
    simpa [hf.phiCoord_phiInv y] using hf.strictAntiOn_phiCoord hu hu₂
      (lt_min (by linarith [hu.2]) (by linarith))
  set δ := min (phiCoord f γ u₁ - y) (y - phiCoord f γ u₂)
  refine ⟨δ, lt_min (sub_pos.mpr hφ₁) (sub_pos.mpr hφ₂), fun y' hy' ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy' ⊢; have hu' := hf.phiInv_mem y'
  have hlt : ∀ a ∈ Ioo (0 : ℝ) (1 / 2), ∀ b ∈ Ioo (0 : ℝ) (1 / 2),
      phiCoord f γ a < phiCoord f γ b → b < a := fun a ha b hb h ↦ by
    by_contra hle; exact h.not_ge (hf.strictAntiOn_phiCoord.antitoneOn ha hb (not_lt.mp hle))
  have hδ1 : δ ≤ phiCoord f γ u₁ - y := min_le_left _ _
  have hδ2 : δ ≤ y - phiCoord f γ u₂ := min_le_right _ _
  have hu1_le : u - ε / 2 ≤ u₁ := le_max_right _ _
  have hu2_le : u₂ ≤ u + ε / 2 := min_le_right _ _
  have h1 : u₁ < hf.phiInv y' := hlt _ hu' _ hu₁ (by rw [hf.phiCoord_phiInv]; linarith [hy'.2])
  have h2 : hf.phiInv y' < u₂ := hlt _ hu₂ _ hu' (by rw [hf.phiCoord_phiInv]; linarith [hy'.1])
  exact ⟨by linarith, by linarith⟩

private noncomputable def perW (hf : IsMajorityTypeWith f m β γ) (y : ℝ) : ℝ :=
  -iterLogLim f m (hf.phiInv y) / (m : ℝ) ^ y

private lemma continuous_perW (hf : IsMajorityTypeWith f m β γ) : Continuous hf.perW :=
  (continuous_iff_continuousAt.mpr fun y ↦ ((hf.continuousOn_iterLogLim.continuousAt
    (Ioo_mem_nhds (hf.phiInv_mem y).1 (hf.phiInv_mem y).2)).neg).comp
    hf.continuous_phiInv.continuousAt).div
    (continuous_const.rpow continuous_id fun _ ↦ Or.inl hf.m_real_pos.ne')
    fun y ↦ (Real.rpow_pos_of_pos hf.m_real_pos y).ne'

private lemma perW_pos (hf : IsMajorityTypeWith f m β γ) (y : ℝ) : 0 < hf.perW y :=
  div_pos (neg_pos.mpr (hf.iterLogLim_neg (hf.phiInv_mem y)))
    (Real.rpow_pos_of_pos hf.m_real_pos y)

private lemma perW_add_one (hf : IsMajorityTypeWith f m β γ) (y : ℝ) :
    hf.perW (y + 1) = hf.perW y := by
  let u := hf.phiInv y; have hu := hf.phiInv_mem y
  have hinv : hf.phiInv (y + 1) = f u := by
    have h := hf.phiInv_phiCoord (hf.mapsTo_iterate_Ioo_half 1 hu)
    rwa [Function.iterate_one, hf.phiCoord_apply hu, hf.phiCoord_phiInv y] at h
  rw [perW, hinv, hf.iterLogLim_apply hu, Real.rpow_add hf.m_real_pos, Real.rpow_one, perW]
  change -((m : ℝ) * iterLogLim f m u) / ((m : ℝ) ^ y * (m : ℝ)) = -iterLogLim f m u / (m : ℝ) ^ y
  field_simp [(Real.rpow_pos_of_pos hf.m_real_pos y).ne', hf.m_real_pos.ne']

private lemma perW_add_int (hf : IsMajorityTypeWith f m β γ) (y : ℝ) (k : ℤ) :
    hf.perW (y + (k : ℝ)) = hf.perW y := by
  simpa using Function.Periodic.int_mul hf.perW_add_one k y

private lemma iterLogLim_eq_neg_rpow_mul_perW (hf : IsMajorityTypeWith f m β γ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) :
    -iterLogLim f m u = (m : ℝ) ^ (phiCoord f γ u) * hf.perW (phiCoord f γ u) := by
  rw [perW, hf.phiInv_phiCoord hu]; field_simp [(Real.rpow_pos_of_pos hf.m_real_pos _).ne']

private lemma auxGInner_eq_perW (hf : IsMajorityTypeWith f m β γ) {a : ℕ} {x : ℝ}
    (hγ : γ ^ (-(a : ℝ) - x) < 1 / 2) :
    1 - x + auxGInner f m γ a x =
      1 - (phiCoord f γ (1 / 2 - γ ^ (-(a : ℝ) - x)) + (a : ℝ) + x) -
        Real.logb (m : ℝ) (hf.perW (-x +
          (phiCoord f γ (1 / 2 - γ ^ (-(a : ℝ) - x)) + (a : ℝ) + x))) := by
  let u := 1 / 2 - γ ^ (-(a : ℝ) - x)
  have hu : u ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨sub_pos.mpr hγ, sub_lt_self _ (Real.rpow_pos_of_pos hf.gamma_pos _)⟩
  have hlog : Real.logb (m : ℝ) (-iterLogLim f m u) =
      phiCoord f γ u + Real.logb (m : ℝ) (hf.perW (phiCoord f γ u)) := by
    rw [hf.iterLogLim_eq_neg_rpow_mul_perW hu,
      Real.logb_mul (Real.rpow_pos_of_pos hf.m_real_pos _).ne' (hf.perW_pos _).ne',
      Real.logb_rpow hf.m_real_pos hf.one_lt_m_real.ne']
  have hper : hf.perW (phiCoord f γ u) = hf.perW (-x + (phiCoord f γ u + (a : ℝ) + x)) := by
    conv_lhs => rw [show phiCoord f γ u = (-x + (phiCoord f γ u + (a : ℝ) + x)) +
      ((-(a : ℤ) : ℤ) : ℝ) by push_cast; ring]
    exact hf.perW_add_int _ (-(a : ℤ))
  rw [(hf.auxGInner_eq_iterLogLim hγ).2]
  change 1 - x + (-(a : ℝ) - Real.logb (m : ℝ) (-iterLogLim f m u)) = _
  rw [hlog, hper]; ring

private lemma tendstoUniformlyOn_auxGInner_sub_perW (hf : IsMajorityTypeWith f m β γ) (A B : ℝ) :
    TendstoUniformlyOn (fun a x ↦ 1 - x + auxGInner f m γ a x)
      (fun x ↦ 1 - Real.logb (m : ℝ) (hf.perW (-x)))
      atTop (Icc A B) := by
  rcases lt_or_ge B A with hBA | _
  · rw [Icc_eq_empty (not_le_of_gt hBA)]; exact tendstoUniformlyOn_empty
  obtain ⟨δ_s, hδ_s_pos, hδ_s_lt, C_M, hC_M, hschrod⟩ := hf.exists_schroderLim_half_sub_bound
  have htend_γ := hf.tendsto_gamma_neg_sub A
  have err_tend0 : Tendsto (fun a : ℕ ↦ Real.logb γ (1 + C_M * γ ^ (-(a : ℝ) - A))) atTop (𝓝 0) :=
    by simpa [Real.logb, Function.comp_def] using ((Real.continuousAt_log one_ne_zero).div_const
      (Real.log γ)).tendsto.comp (by simpa using tendsto_const_nhds.add (htend_γ.const_mul C_M))
  let logW : ℝ → ℝ := fun y ↦ Real.logb (m : ℝ) (hf.perW y)
  have hlogW_cont : Continuous logW := continuous_iff_continuousAt.mpr fun y ↦
    ((Real.continuousAt_log (hf.perW_pos y).ne').div_const _).comp hf.continuous_perW.continuousAt
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨η, _, hη⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous
    hlogW_cont.continuousOn (s := Icc (-B - 1) (-A + 1))) (ε / 2) (by positivity)
  filter_upwards [htend_γ (Iio_mem_nhds hδ_s_pos),
    err_tend0 (Iio_mem_nhds (by positivity : 0 < min (min (ε / 2) 1) η))] with a ha1 ha2 x hx
  have hγx_le : γ ^ (-(a : ℝ) - x) ≤ γ ^ (-(a : ℝ) - A) :=
    Real.rpow_le_rpow_of_exponent_le hf.gamma_gt_one.le (by linarith [hx.1])
  have hγx_lt_δ : γ ^ (-(a : ℝ) - x) < δ_s := hγx_le.trans_lt ha1
  have hγx_lt_half : γ ^ (-(a : ℝ) - x) < 1 / 2 := hγx_lt_δ.trans hδ_s_lt
  have hγx_pos : 0 < γ ^ (-(a : ℝ) - x) := Real.rpow_pos_of_pos hf.gamma_pos _
  have hu_mem : 1 / 2 - γ ^ (-(a : ℝ) - x) ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨sub_pos.mpr hγx_lt_half, sub_lt_self _ hγx_pos⟩
  have hsb := hschrod (γ ^ (-(a : ℝ) - x)) ⟨hγx_pos, hγx_lt_δ⟩
  have hratio_le : schroderLim f γ (1 / 2 - γ ^ (-(a : ℝ) - x)) / γ ^ (-(a : ℝ) - x) ≤
      1 + C_M * γ ^ (-(a : ℝ) - A) := by
    rw [div_le_iff₀ hγx_pos]; have := hsb.2; nlinarith [mul_le_mul_of_nonneg_left hγx_le hC_M.le]
  let err := phiCoord f γ (1 / 2 - γ ^ (-(a : ℝ) - x)) + (a : ℝ) + x
  have herr_eq : err = Real.logb γ
      (schroderLim f γ (1 / 2 - γ ^ (-(a : ℝ) - x)) / γ ^ (-(a : ℝ) - x)) := by
    simp only [err, phiCoord]; rw [Real.logb_div (hf.schroderLim_pos hu_mem).ne' hγx_pos.ne',
      Real.logb_rpow hf.gamma_pos hf.gamma_gt_one.ne']; ring
  have herr_nn : 0 ≤ err :=
    herr_eq ▸ Real.logb_nonneg hf.gamma_gt_one ((one_le_div hγx_pos).mpr (by linarith [hsb.1]))
  have herr_lt : err < min (min (ε / 2) 1) η := herr_eq ▸ (Real.logb_le_logb_of_le hf.gamma_gt_one
    (div_pos (hf.schroderLim_pos hu_mem) hγx_pos) hratio_le).trans_lt ha2
  have hlogW_diff := hη (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-x + err)
    ⟨by linarith [hx.2, herr_nn],
      by linarith [hx.1, herr_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))]⟩
    (by simpa [Real.dist_eq, abs_of_nonneg herr_nn] using herr_lt.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at hlogW_diff ⊢; rw [hf.auxGInner_eq_perW hγx_lt_half]
  have htri : |1 - logW (-x) - (1 - err - logW (-x + err))| ≤
      err + |logW (-x) - logW (-x + err)| := by
    rw [show 1 - logW (-x) - (1 - err - logW (-x + err)) =
      err + (logW (-x + err) - logW (-x)) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg herr_nn, abs_sub_comm])
  change |1 - logW (-x) - (1 - err - logW (-x + err))| < ε
  linarith [herr_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hlogW_diff]

private lemma auxG_eq_perW (hf : IsMajorityTypeWith f m β γ) (x : ℝ) :
    auxG f m γ x = 1 - Real.logb (m : ℝ) (hf.perW (-x)) := by
  have hpoint := (hf.tendstoUniformlyOn_auxGInner_sub_perW x x).tendsto_at ⟨le_rfl, le_rfl⟩
  have hsub : Tendsto (fun a : ℕ ↦ auxGInner f m γ a x) atTop (𝓝 ((1 -
      Real.logb (m : ℝ) (hf.perW (-x))) - (1 - x))) := by
    simpa using hpoint.sub_const (1 - x)
  rw [auxG_def, hsub.limUnder_eq]; ring

/-- Uniform convergence of `1 - x + auxGInner f m γ a x` to `auxG f m γ x`
on every compact interval `[A, B]` as `a → ∞`. -/
theorem tendsto_auxGInner_sub_uniform (hf : IsMajorityTypeWith f m β γ) (A B : ℝ) :
    TendstoUniformlyOn (fun a x ↦ 1 - x + auxGInner f m γ a x)
      (auxG f m γ) atTop (Icc A B) := by
  simpa only [funext hf.auxG_eq_perW] using hf.tendstoUniformlyOn_auxGInner_sub_perW A B

/-- Uniform convergence of `1 + auxGInner f m γ a x` to `auxH f m γ x`
on every compact interval `[A, B]` as `a → ∞`. -/
theorem tendsto_auxGInner_add_uniform (hf : IsMajorityTypeWith f m β γ) (A B : ℝ) :
    TendstoUniformlyOn (fun a x ↦ 1 + auxGInner f m γ a x)
      (auxH f m γ) atTop (Icc A B) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hf.tendsto_auxGInner_sub_uniform A B)) ε hε]
    with a ha x hx
  have h1 := ha x hx; rw [Real.dist_eq] at h1 ⊢; rw [auxH_def]
  simpa [show auxG f m γ x + x - (1 + auxGInner f m γ a x) =
    auxG f m γ x - (1 - x + auxGInner f m γ a x) by ring] using h1

/-- Pointwise convergence of `1 - x + auxGInner f m γ a x → auxG f m γ x`
as `a → ∞`. -/
theorem tendsto_auxG_approx (hf : IsMajorityTypeWith f m β γ) (x : ℝ) :
    Tendsto (fun a : ℕ ↦ 1 - x + auxGInner f m γ a x)
      atTop (𝓝 (auxG f m γ x)) :=
  (hf.tendsto_auxGInner_sub_uniform x x).tendsto_at ⟨le_rfl, le_rfl⟩

/-- Pointwise convergence of `1 + auxGInner f m γ a x → auxH f m γ x`
as `a → ∞`. -/
theorem tendsto_auxH_approx (hf : IsMajorityTypeWith f m β γ) (x : ℝ) :
    Tendsto (fun a : ℕ ↦ 1 + auxGInner f m γ a x)
      atTop (𝓝 (auxH f m γ x)) :=
  (hf.tendsto_auxGInner_add_uniform x x).tendsto_at ⟨le_rfl, le_rfl⟩

/-- Convergence of the outer sequence `auxGInner f m γ a x` as `a → ∞`. -/
theorem tendsto_auxGInner (hf : IsMajorityTypeWith f m β γ) (x : ℝ) :
    Tendsto (fun a : ℕ ↦ auxGInner f m γ a x) atTop
      (𝓝 (auxH f m γ x - 1)) := by
  simpa using (hf.tendsto_auxH_approx x).sub_const 1

/-- Quantitative double-limit uniform approximation of `auxH` by `auxGInnerTerm` on `[A, B]`. -/
theorem exists_auxGInnerTerm_sub_auxH_le (hf : IsMajorityTypeWith f m β γ) {A B ε : ℝ}
    (hε : 0 < ε) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, (∀ x ∈ Icc A B, γ ^ (-(a : ℝ) - x) < 1 / 2) ∧
      ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ x ∈ Icc A B,
        |1 + auxGInnerTerm f m γ a x b - auxH f m γ x| ≤ ε := by
  obtain ⟨a₁, ha₁⟩ := eventually_atTop.mp
    ((hf.tendsto_gamma_neg_sub A) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨a₂, ha₂⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
    (hf.tendsto_auxGInner_add_uniform A B)) (ε / 2) (by positivity))
  refine ⟨max a₁ a₂, fun a ha ↦ ?_⟩
  have ha_γ : ∀ x ∈ Icc A B, γ ^ (-(a : ℝ) - x) < 1 / 2 := fun x hx ↦
    (Real.rpow_le_rpow_of_exponent_le hf.gamma_gt_one.le (by linarith [hx.1])).trans_lt
      (ha₁ a ((le_max_left a₁ a₂).trans ha))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
    (hf.tendsto_auxGInnerTerm_uniform ha_γ)) (ε / 2) (by positivity))
  refine ⟨ha_γ, b₀, fun b hb x hx ↦ ?_⟩
  have houter := ha₂ a ((le_max_right a₁ a₂).trans ha) x hx
  have hinner := hb₀ b hb x hx; rw [Real.dist_eq, abs_sub_comm] at houter hinner
  exact (_root_.abs_sub_le (1 + auxGInnerTerm f m γ a x b)
    (1 + auxGInner f m γ a x) (auxH f m γ x)).trans (by
      rw [show 1 + auxGInnerTerm f m γ a x b -
        (1 + auxGInner f m γ a x) =
        auxGInnerTerm f m γ a x b - auxGInner f m γ a x by ring]; linarith)

/-- Quantitative double-limit uniform approximation of `auxG` by `auxGInnerTerm` on `[A, B]`. -/
theorem exists_auxGInnerTerm_sub_auxG_le (hf : IsMajorityTypeWith f m β γ) {A B ε : ℝ}
    (hε : 0 < ε) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, (∀ x ∈ Icc A B, γ ^ (-(a : ℝ) - x) < 1 / 2) ∧
      ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ x ∈ Icc A B,
        |(1 - x + auxGInnerTerm f m γ a x b) - auxG f m γ x| ≤ ε := by
  obtain ⟨a₀, ha₀⟩ := hf.exists_auxGInnerTerm_sub_auxH_le (A := A) (B := B) hε
  refine ⟨a₀, fun a ha ↦ ⟨(ha₀ a ha).1, (ha₀ a ha).2.imp fun b₀ hb₀ b hb x hx ↦ ?_⟩⟩
  have h := hb₀ b hb x hx
  rwa [auxH_def, show 1 + auxGInnerTerm f m γ a x b - (auxG f m γ x + x) =
    1 - x + auxGInnerTerm f m γ a x b - auxG f m γ x by ring] at h

/-- Continuity of `auxG f m γ` on `ℝ`. -/
theorem continuous_auxG (hf : IsMajorityTypeWith f m β γ) : Continuous (auxG f m γ) := by
  simp only [funext hf.auxG_eq_perW]
  exact continuous_const.sub (continuous_iff_continuousAt.mpr fun x ↦
    (((Real.continuousAt_log (hf.perW_pos (-x)).ne').div_const _).comp
      (hf.continuous_perW.continuousAt (x := -x))).comp (continuous_neg.continuousAt (x := x)))

/-- Unit periodicity `auxG f m γ (x + 1) = auxG f m γ x`. -/
theorem auxG_add_one (hf : IsMajorityTypeWith f m β γ) (x : ℝ) :
    auxG f m γ (x + 1) = auxG f m γ x := by
  rw [hf.auxG_eq_perW, hf.auxG_eq_perW, show -(x + 1) = -x + ((-1 : ℤ) : ℝ) by push_cast; ring,
    hf.perW_add_int _ (-1)]

/-- `1`-periodicity of `auxG f m γ`. -/
theorem periodic_auxG (hf : IsMajorityTypeWith f m β γ) : Function.Periodic (auxG f m γ) 1 :=
  hf.auxG_add_one

/-- Integer-shift invariance `auxG f m γ (x + k) = auxG f m γ x`. -/
theorem auxG_add_int (hf : IsMajorityTypeWith f m β γ) (x : ℝ) (k : ℤ) :
    auxG f m γ (x + (k : ℝ)) = auxG f m γ x := by
  simpa using hf.periodic_auxG.int_mul k x

/-- Reduction of `auxG` to the fractional part `Int.fract x ∈ [0, 1)`. -/
theorem auxG_fract (hf : IsMajorityTypeWith f m β γ) (x : ℝ) :
    auxG f m γ (Int.fract x) = auxG f m γ x := by
  rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, hf.auxG_add_int]

/-- Continuity of `auxH f m γ` on `ℝ`. -/
theorem continuous_auxH (hf : IsMajorityTypeWith f m β γ) : Continuous (auxH f m γ) := by
  rw [show auxH f m γ = fun x ↦ auxG f m γ x + x from funext (auxH_def f m γ)]
  exact hf.continuous_auxG.add continuous_id

/-- Quasi-periodicity `auxH f m γ (x + 1) = auxH f m γ x + 1`. -/
theorem auxH_add_one (hf : IsMajorityTypeWith f m β γ) (x : ℝ) :
    auxH f m γ (x + 1) = auxH f m γ x + 1 := by
  rw [auxH_def, auxH_def, hf.auxG_add_one]; ring

/-- Integer-shift equivariance `auxH f m γ (x + k) = auxH f m γ x + k`. -/
theorem auxH_add_int (hf : IsMajorityTypeWith f m β γ) (x : ℝ) (k : ℤ) :
    auxH f m γ (x + (k : ℝ)) = auxH f m γ x + (k : ℝ) := by
  rw [auxH_def, auxH_def, hf.auxG_add_int]; ring

end IsMajorityTypeWith

end Papers.arxiv_2605_19131
