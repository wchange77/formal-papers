module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Gokce Dogan, Jaimin Shah, Martina
   Cardone, Christina Fragouli, Wei Mao, Hosein Nikopour, Rath Vannithamby, "Achieving Low
   Latency at Low Outage: Multilevel Coding for mmWave Channels", arXiv:2402.06941 (v1),
   https://arxiv.org/abs/2402.06941v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06941.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Channel Polarization Asymptotics and Multilevel Coding Guarantees

This module formalizes the asymptotic channel polarization behavior of single-path and multi-path
mmWave blockage channels (`Proposition 2`, `Appendix C`), the rate identities of symmetric
multilevel coding (`Section IV`, `Remark 2`), the concavity, uniqueness, and rate-diversity
monotonicity of the packet-fraction optimization problem (`Section IV-A`), the low-complexity
subset reduction `MC-RC` (`Section IV-B`), and the baseline `EC-RO` and quality-of-service (`QoS`)
priority guarantee (`Section V`) from Dogan et al., *Achieving Low Latency at Low Outage:
Multilevel Coding for mmWave Channels* (`arXiv:2402.06941v1`).
-/

namespace Papers.arxiv_2402_06941

public section

open scoped BigOperators ENNReal

/-! ## 1. Channel Polarization Asymptotics (Proposition 2, Appendix C) -/

private theorem singlePathZeroProb_closed {T L : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) (ε : ℝ) :
    singlePathZeroProb T L ε = 1 - ε * ((T : ℝ) - 1) * (1 - ε) ^ L - (1 - ε) ^ L := by
  induction T, hT using Nat.le_induction with
  | base =>
    rw [singlePathZeroProb_def]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.min_eq_left,
      Nat.zero_le, pow_zero, mul_one, pow_one, Nat.cast_one, sub_self, mul_zero, zero_mul]
    have h1 : (1 - ε) * (1 - (1 - ε) ^ (L - 1)) = (1 - ε) - (1 - ε) ^ (1 + (L - 1)) := by
      rw [pow_add, pow_one]; ring
    rw [h1, Nat.add_sub_of_le hLT]
    ring
  | succ k hk ih =>
    have hkL : k ≤ L := Nat.le_of_succ_le hLT
    have ihk := ih hkL
    rw [singlePathZeroProb_def] at ihk ⊢
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hk_not_mem : k ∉ Finset.Icc 1 (k - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hcongr :
        ∑ i ∈ Finset.Icc 1 (k - 1),
            (1 - ε) ^ i * ε ^ min (k + 1 - i) 1 * (1 - (1 - ε) ^ (L - i)) =
          ∑ i ∈ Finset.Icc 1 (k - 1),
            (1 - ε) ^ i * ε ^ min (k - i) 1 * (1 - (1 - ε) ^ (L - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Icc] at hi
      have hm1 : min (k + 1 - i) 1 = 1 := by omega
      have hm2 : min (k - i) 1 = 1 := by omega
      rw [hm1, hm2]
    rw [hsplit, Finset.sum_insert hk_not_mem] at ihk ⊢
    rw [hcongr]
    simp only [Nat.sub_self, Nat.min_eq_left, Nat.zero_le, pow_zero, mul_one] at ihk ⊢
    have hmin1 : min (k + 1 - k) 1 = 1 := by omega
    rw [hmin1, pow_one]
    have hp1 : (1 - ε) ^ k * (1 - ε) ^ (L - k) = (1 - ε) ^ L := by
      rw [← pow_add, Nat.add_sub_of_le hkL]
    have hp2 : (1 - ε) ^ (k + 1) * (1 - ε) ^ (L - (k + 1)) = (1 - ε) ^ L := by
      rw [← pow_add, Nat.add_sub_of_le hLT]
    have hp3 : (1 - ε) ^ (k + 1) = (1 - ε) ^ k * (1 - ε) := pow_succ (1 - ε) k
    have hstep :
        (1 - ε) ^ k * ε * (1 - (1 - ε) ^ (L - k)) +
          (1 - ε) ^ (k + 1) * (1 - (1 - ε) ^ (L - (k + 1))) -
        (1 - ε) ^ k * (1 - (1 - ε) ^ (L - k)) = -ε * (1 - ε) ^ L := by
      calc
        _ = (1 - ε) ^ k * ε - (1 - ε) ^ k + (1 - ε) ^ (k + 1) -
              ε * ((1 - ε) ^ k * (1 - ε) ^ (L - k)) -
              (1 - ε) ^ (k + 1) * (1 - ε) ^ (L - (k + 1)) +
              (1 - ε) ^ k * (1 - ε) ^ (L - k) := by ring
        _ = -ε * (1 - ε) ^ L := by rw [hp1, hp2, hp3]; ring
    push_cast
    linarith

private theorem singlePathPosProb_top_closed {T L : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) (ε : ℝ) :
    singlePathPosProb T L ε T = (1 - ε) ^ L * (1 - ε) ^ (T - 1) := by
  rw [singlePathPosProb_def]
  simp only [Nat.sub_self, Finset.Icc_self, Finset.sum_singleton, add_zero, Nat.min_eq_left,
    Nat.zero_le, pow_zero, mul_one]
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- Exact closed-form sum `P_{X_j}(0) + P_{X_j}(T)` of the extreme-outcome probabilities for a
single mmWave blockage path when `1 ≤ T ≤ L` (`Appendix C`, eq. (32)). -/
theorem singlePathZero_add_top_eq {T L : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) (ε : ℝ) :
    singlePathZeroProb T L ε + singlePathPosProb T L ε T =
      1 - ε * ((T : ℝ) - 1) * (1 - ε) ^ L - (1 - ε) ^ L * (1 - (1 - ε) ^ (T - 1)) := by
  rw [singlePathZeroProb_closed hT hLT ε, singlePathPosProb_top_closed hT hLT ε]
  ring

/-- Upper bound `P_{X_j}(0) + P_{X_j}(T) ≤ 1` for `ε ∈ [0, 1]` and `1 ≤ T ≤ L`. -/
theorem singlePathZero_add_top_le_one {T L : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    singlePathZeroProb T L ε + singlePathPosProb T L ε T ≤ 1 := by
  rw [singlePathZero_add_top_eq hT hLT ε]
  have h1ε0 : 0 ≤ 1 - ε := by linarith
  have h1ε1 : 1 - ε ≤ 1 := by linarith
  have hT1 : (0 : ℝ) ≤ (T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    linarith
  have hpL : 0 ≤ (1 - ε) ^ L := pow_nonneg h1ε0 L
  have hpT : (1 - ε) ^ (T - 1) ≤ 1 := pow_le_one₀ h1ε0 h1ε1
  have hterm1 : 0 ≤ ε * ((T : ℝ) - 1) * (1 - ε) ^ L := by positivity
  have hterm2 : 0 ≤ (1 - ε) ^ L * (1 - (1 - ε) ^ (T - 1)) :=
    mul_nonneg hpL (by linarith)
  linarith

/-- First-regime polarization lower bound `P_{X_j}(0) + P_{X_j}(T) ≥ 1 - 2 ε (T - 1) (1 - ε)^L`
obtained via Bernoulli's inequality (`Proposition 2`, `Appendix C`). -/
theorem prop_asymptotic_regime_one {T L : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - 2 * ε * ((T : ℝ) - 1) * (1 - ε) ^ L ≤
      singlePathZeroProb T L ε + singlePathPosProb T L ε T := by
  rw [singlePathZero_add_top_eq hT hLT ε]
  have h1ε0 : 0 ≤ 1 - ε := by linarith
  have h1ε1 : 1 - ε ≤ 1 := by linarith
  have hpL : 0 ≤ (1 - ε) ^ L := pow_nonneg h1ε0 L
  have hbern : 1 + ((T - 1 : ℕ) : ℝ) * (-ε) ≤ (1 + -ε) ^ (T - 1) :=
    one_add_mul_le_pow (by linarith) (T - 1)
  have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by rw [Nat.cast_sub hT, Nat.cast_one]
  have hsub : (1 + -ε) ^ (T - 1) = (1 - ε) ^ (T - 1) := by ring
  rw [hcast, hsub] at hbern
  have hbound : (1 - ε) ^ L * (1 - (1 - ε) ^ (T - 1)) ≤ ε * ((T : ℝ) - 1) * (1 - ε) ^ L := by
    calc
      (1 - ε) ^ L * (1 - (1 - ε) ^ (T - 1)) ≤ (1 - ε) ^ L * (((T : ℝ) - 1) * ε) :=
        mul_le_mul_of_nonneg_left (by linarith) hpL
      _ = ε * ((T : ℝ) - 1) * (1 - ε) ^ L := by ring
  linarith

/-- Second-regime polarization lower bound `P_{X_j}(0) + P_{X_j}(T) ≥ 1 - ε (T - 1) (1 - ε)^L -
(1 - ε)^L` (`Proposition 2`, `Appendix C`). -/
theorem prop_asymptotic_regime_two {T L : ℕ} (hT : 1 ≤ T) (hLT : T ≤ L) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - ε * ((T : ℝ) - 1) * (1 - ε) ^ L - (1 - ε) ^ L ≤
      singlePathZeroProb T L ε + singlePathPosProb T L ε T := by
  rw [singlePathZero_add_top_eq hT hLT ε]
  have h1ε0 : 0 ≤ 1 - ε := by linarith
  have h1ε1 : 1 - ε ≤ 1 := by linarith
  have hpL : 0 ≤ (1 - ε) ^ L := pow_nonneg h1ε0 L
  have hpT : 0 ≤ (1 - ε) ^ (T - 1) := pow_nonneg h1ε0 (T - 1)
  have hbound : (1 - ε) ^ L * (1 - (1 - ε) ^ (T - 1)) ≤ (1 - ε) ^ L := by
    calc
      (1 - ε) ^ L * (1 - (1 - ε) ^ (T - 1)) ≤ (1 - ε) ^ L * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hpL
      _ = (1 - ε) ^ L := mul_one _
  linarith

/-- For fixed `ε ∈ (0, 1]` and `T ≥ 1`, `P_{X_j}(0) → 1` as `L → ∞` (`Proposition 2`). -/
theorem tendsto_singlePathZeroProb_atTop {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    Filter.Tendsto (fun L => singlePathZeroProb T L ε) Filter.atTop (nhds 1) := by
  have hpow : Filter.Tendsto (fun L : ℕ => (1 - ε) ^ L) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hlim :
      Filter.Tendsto (fun L : ℕ => 1 - ε * ((T : ℝ) - 1) * (1 - ε) ^ L - (1 - ε) ^ L)
        Filter.atTop (nhds (1 - ε * ((T : ℝ) - 1) * 0 - 0)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)).sub hpow
  simp only [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop T] with L hLT
  exact (singlePathZeroProb_closed hT hLT ε).symm

/-- For fixed `ε ∈ (0, 1]` and `T ≥ 1`, `P_{X_j}(T) → 0` as `L → ∞` (`Proposition 2`). -/
theorem tendsto_singlePathPosProb_top_atTop {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    Filter.Tendsto (fun L => singlePathPosProb T L ε T) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun L : ℕ => (1 - ε) ^ L) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hlim :
      Filter.Tendsto (fun L : ℕ => (1 - ε) ^ L * (1 - ε) ^ (T - 1))
        Filter.atTop (nhds (0 * (1 - ε) ^ (T - 1))) :=
    hpow.mul tendsto_const_nhds
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop T] with L hLT
  exact (singlePathPosProb_top_closed hT hLT ε).symm

private theorem tendsto_one_sub_div_pow_exp (κ : ℝ) :
    Filter.Tendsto (fun L : ℕ => (1 - κ / (L : ℝ)) ^ L) Filter.atTop (nhds (Real.exp (-κ))) := by
  refine (Real.tendsto_one_add_div_pow_exp (-κ)).congr fun L => ?_
  ring

/-- In the scaled regime `ε = κ / L`, `P_{X_j}(T) → exp(-κ)` as `L → ∞` (`Proposition 2`). -/
theorem tendsto_singlePath_scaled_top {T : ℕ} (hT : 1 ≤ T) (κ : ℝ) :
    Filter.Tendsto (fun L : ℕ => singlePathPosProb T L (κ / (L : ℝ)) T)
      Filter.atTop (nhds (Real.exp (-κ))) := by
  have h1 := tendsto_one_sub_div_pow_exp κ
  have hdiv : Filter.Tendsto (fun L : ℕ => κ / (L : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 :
      Filter.Tendsto (fun L : ℕ => (1 - κ / (L : ℝ)) ^ (T - 1))
        Filter.atTop (nhds ((1 - 0) ^ (T - 1))) :=
    (tendsto_const_nhds.sub hdiv).pow (T - 1)
  simp only [sub_zero, one_pow] at h2
  have hlim := h1.mul h2
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop T] with L hLT
  exact (singlePathPosProb_top_closed hT hLT (κ / (L : ℝ))).symm

/-- In the scaled regime `ε = κ / L`, `P_{X_j}(0) → 1 - exp(-κ)` as `L → ∞` (`Proposition 2`). -/
theorem tendsto_singlePath_scaled_zero {T : ℕ} (hT : 1 ≤ T) (κ : ℝ) :
    Filter.Tendsto (fun L : ℕ => singlePathZeroProb T L (κ / (L : ℝ)))
      Filter.atTop (nhds (1 - Real.exp (-κ))) := by
  have hexp := tendsto_one_sub_div_pow_exp κ
  have hdiv : Filter.Tendsto (fun L : ℕ => κ / (L : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hmid :
      Filter.Tendsto (fun L : ℕ => (κ / (L : ℝ)) * ((T : ℝ) - 1) * (1 - κ / (L : ℝ)) ^ L)
        Filter.atTop (nhds (0 * ((T : ℝ) - 1) * Real.exp (-κ))) :=
    (hdiv.mul tendsto_const_nhds).mul hexp
  simp only [zero_mul] at hmid
  have hlim :
      Filter.Tendsto
        (fun L : ℕ =>
          1 - (κ / (L : ℝ)) * ((T : ℝ) - 1) * (1 - κ / (L : ℝ)) ^ L - (1 - κ / (L : ℝ)) ^ L)
        Filter.atTop (nhds (1 - 0 - Real.exp (-κ))) :=
    (tendsto_const_nhds.sub hmid).sub hexp
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop T] with L hLT
  exact (singlePathZeroProb_closed hT hLT (κ / (L : ℝ))).symm

private theorem multiPathPMF_eq_pure_zero_of_zero {H : ℕ} {P : Fin H → PMF ℕ}
    (hP : ∀ j r, 0 < r → P j r = 0) :
    multiPathPMF H P = PMF.pure 0 := by
  induction H with
  | zero => simp
  | succ H ih =>
    have h0 : P 0 = PMF.pure 0 := by
      ext r
      rcases eq_or_ne r 0 with rfl | hr
      · have hsum : ∑' x, P 0 x = 1 := (P 0).tsum_coe
        rw [tsum_eq_single 0 (fun x hx => hP 0 x (Nat.pos_of_ne_zero hx))] at hsum
        simpa using hsum
      · rw [hP 0 r (Nat.pos_of_ne_zero hr), PMF.pure_apply_of_ne _ _ hr]
    rw [multiPathPMF_succ, h0, ih (fun j r hr => hP j.succ r hr), pmfConv_def]
    simp

private theorem pmfConv_pair_sum_le (p q : PMF ℕ) {T : ℕ} (hT : 0 < T) (B A : Finset ℕ)
    (hBA : ∀ b ∈ B, b ∈ A ∧ T + b ∈ A) :
    ((p 0).toReal + (p T).toReal) * ∑ b ∈ B, (q b).toReal ≤
      ∑ r ∈ A, (pmfConv p q r).toReal := by
  have h0T : (0 : ℕ) ≠ T := Nat.ne_of_lt hT
  have henn :
      (p 0 + p T) * ∑ b ∈ B, q b ≤ ∑ r ∈ A, pmfConv p q r := by
    have h0 :
        ∑ b ∈ B, ∑ r ∈ A, q b * PMF.pure (0 + b) r = ∑ b ∈ B, q b := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← Finset.mul_sum, zero_add]
      rw [Finset.sum_eq_single b
        (fun r _ hr => PMF.pure_apply_of_ne _ _ hr)
        (fun hnot => absurd (hBA b hb).1 hnot)]
      simp
    have hT_sum :
        ∑ b ∈ B, ∑ r ∈ A, q b * PMF.pure (T + b) r = ∑ b ∈ B, q b := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← Finset.mul_sum]
      rw [Finset.sum_eq_single (T + b)
        (fun r _ hr => PMF.pure_apply_of_ne _ _ hr)
        (fun hnot => absurd (hBA b hb).2 hnot)]
      simp
    have hstep :
        (p 0 + p T) * ∑ b ∈ B, q b =
          ∑ r ∈ A, ∑ a ∈ ({0, T} : Finset ℕ), p a * ∑ b ∈ B, q b * PMF.pure (a + b) r := by
      calc
        (p 0 + p T) * ∑ b ∈ B, q b
            = p 0 * (∑ b ∈ B, ∑ r ∈ A, q b * PMF.pure (0 + b) r) +
                p T * (∑ b ∈ B, ∑ r ∈ A, q b * PMF.pure (T + b) r) := by
              rw [h0, hT_sum, add_mul]
        _ = ∑ r ∈ A, (p 0 * ∑ b ∈ B, q b * PMF.pure (0 + b) r) +
              ∑ r ∈ A, (p T * ∑ b ∈ B, q b * PMF.pure (T + b) r) := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm, Finset.sum_comm (s := B)]
        _ = ∑ r ∈ A, ∑ a ∈ ({0, T} : Finset ℕ), p a * ∑ b ∈ B, q b * PMF.pure (a + b) r := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_pair h0T]
    rw [hstep]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [pmfConv_def, PMF.bind_apply]
    refine le_trans ?_ (sum_le_tsum ({0, T} : Finset ℕ))
    refine Finset.sum_le_sum fun a _ => ?_
    rw [PMF.bind_apply]
    exact mul_le_mul_of_nonneg_left (sum_le_tsum B) zero_le
  have hA_ne_top : ∑ r ∈ A, pmfConv p q r ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((sum_le_tsum A).trans (le_of_eq (pmfConv p q).tsum_coe))
  have hmono := ENNReal.toReal_mono hA_ne_top henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (p.apply_ne_top 0) (p.apply_ne_top T),
    ENNReal.toReal_sum (fun b _ => q.apply_ne_top b),
    ENNReal.toReal_sum (fun r _ => (pmfConv p q).apply_ne_top r)] at hmono
  exact hmono

/-- Multi-path polarization concentration: if each of the `H` independent paths concentrates at
least `1 - η` probability mass on `{0, T}`, then the total received packet PMF concentrates at
least `1 - H η` probability mass on `{0, T, 2T, ..., HT}` (`Proposition 2`). -/
theorem multipath_polarization_concentration (H T : ℕ) (P : Fin H → PMF ℕ) {η : ℝ}
    (hη : 0 ≤ η) (hP_supp : ∀ j r, T < r → P j r = 0)
    (hP_pol : ∀ j, 1 - η ≤ (P j 0).toReal + (P j T).toReal) :
    1 - (H : ℝ) * η ≤
      ∑ r ∈ (Finset.range (H + 1)).image (fun j => j * T), (multiPathPMF H P r).toReal := by
  rcases eq_or_ne T 0 with rfl | hT0
  · rw [multiPathPMF_eq_pure_zero_of_zero hP_supp]
    have h0mem : (0 : ℕ) ∈ (Finset.range (H + 1)).image (fun j => j * 0) :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ H), rfl⟩
    have hle : (1 : ℝ) ≤
        ∑ r ∈ (Finset.range (H + 1)).image (fun j => j * 0), (PMF.pure (0 : ℕ) r).toReal := by
      have h1 : ((PMF.pure (0 : ℕ) 0).toReal) = 1 := by simp
      rw [← h1]
      exact Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) h0mem
    have hHη : 0 ≤ (H : ℝ) * η := by positivity
    linarith
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
    induction H with
    | zero => simp
    | succ H ih =>
      set B := (Finset.range (H + 1)).image (fun j => j * T)
      set A := (Finset.range (H + 2)).image (fun j => j * T)
      set Q := multiPathPMF H (fun j => P j.succ)
      have hBA : ∀ b ∈ B, b ∈ A ∧ T + b ∈ A := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        refine ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩,
          Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), by ring⟩⟩
      have hconv : ((P 0 0).toReal + (P 0 T).toReal) * ∑ b ∈ B, (Q b).toReal ≤
          ∑ r ∈ A, (multiPathPMF (H + 1) P r).toReal := by
        rw [multiPathPMF_succ]
        exact pmfConv_pair_sum_le (P 0) Q hTpos B A hBA
      have hih : 1 - (H : ℝ) * η ≤ ∑ b ∈ B, (Q b).toReal :=
        ih (fun j => P j.succ) (fun j r hr => hP_supp j.succ r hr) (fun j => hP_pol j.succ)
      have hx0 : 0 ≤ (P 0 0).toReal + (P 0 T).toReal := by positivity
      by_cases hbig : 1 < ((H + 1 : ℕ) : ℝ) * η
      · have hnonneg : 0 ≤ ∑ r ∈ A, (multiPathPMF (H + 1) P r).toReal :=
          Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        linarith
      · push Not at hbig
        push_cast at hbig ⊢
        have h1η : 0 ≤ 1 - η := by
          have : (1 : ℝ) ≤ (H : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) H]
          nlinarith
        have h1Hη : 0 ≤ 1 - (H : ℝ) * η := by nlinarith
        have hprod : (1 - η) * (1 - (H : ℝ) * η) ≤
            ((P 0 0).toReal + (P 0 T).toReal) * ∑ b ∈ B, (Q b).toReal :=
          mul_le_mul (hP_pol 0) hih h1Hη hx0
        have hsq : 0 ≤ (H : ℝ) * η ^ 2 := by positivity
        nlinarith

/-! ## 2. Symmetric Multilevel Coding Rate Identities (Section IV, Remark 2) -/

/-- Instantaneous information rate `mcInstRate f r` is monotone non-decreasing in the number of
received packets `r` when packet fractions are non-negative. -/
theorem mcInstRate_mono {H T : ℕ} {f : Fin (H * T) → ℝ} (hf : ∀ i, 0 ≤ f i)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    mcInstRate f r₁ ≤ mcInstRate f r₂ := by
  rw [mcInstRate_def, mcInstRate_def]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · have hfi := hf i
    positivity
  · exact le_rfl

/-- Instantaneous information rate never exceeds `1` for any allocation `f ∈ mcSimplex H T`. -/
theorem mcInstRate_le_one {H T : ℕ} {f : Fin (H * T) → ℝ} (hf : f ∈ mcSimplex H T) (r : ℕ) :
    mcInstRate f r ≤ 1 := by
  obtain ⟨hf0, hfsum⟩ := mem_mcSimplex_iff.mp hf
  rw [mcInstRate_def]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (le_of_eq hfsum)
  split_ifs
  · have hi : ((i.1 + 1 : ℝ) / (H * T : ℝ)) ≤ 1 := by
      have hpos : (0 : ℝ) < (H * T : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.2)
      rw [div_le_one hpos]
      exact_mod_cast Nat.succ_le_of_lt i.2
    calc
      ((i.1 + 1 : ℝ) / (H * T : ℝ)) * f i ≤ 1 * f i :=
        mul_le_mul_of_nonneg_right hi (hf0 i)
      _ = f i := one_mul _
  · exact hf0 i

/-- Average information rate of symmetric multilevel coding equals the `f`-weighted convex
combination of the constituent erasure-code average rates (`Definition 3`, eq. (6)). -/
theorem mcAvgRate_eq_sum_erasureAvgRate {H T : ℕ} (P : PMF ℕ) (f : Fin (H * T) → ℝ) :
    mcAvgRate P f = ∑ i : Fin (H * T), f i * erasureAvgRate P (H * T) (i.1 + 1) := by
  rw [mcAvgRate_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [erasureAvgRate_def, successProb_def]
  push_cast
  ring

private theorem successProb_eq_sum_range {N k : ℕ} {P : PMF ℕ} (hP : ∀ r > N, P r = 0)
    (hk : k ≤ N) :
    successProb P k = ∑ r ∈ Finset.range (N + 1), if k ≤ r then (P r).toReal else 0 := by
  have htot : ∑ r ∈ Finset.range (N + 1), (P r).toReal = 1 := by
    have htsum : ∑' r, P r = 1 := P.tsum_coe
    rw [tsum_eq_sum (s := Finset.range (N + 1))] at htsum
    · have hreal := congrArg ENNReal.toReal htsum
      rw [ENNReal.toReal_sum (fun r _ => P.apply_ne_top r), ENNReal.toReal_one] at hreal
      exact hreal
    · intro r hr
      simp only [Finset.mem_range, not_lt] at hr
      exact hP r (Nat.lt_of_succ_le hr)
  rw [successProb_def, outageProb_def, ← htot]
  have hsub : Finset.range k ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
  have hsplit := Finset.sum_sdiff hsub (f := fun r => (P r).toReal)
  have hsdiff :
      ∑ r ∈ Finset.range (N + 1) \ Finset.range k, (P r).toReal =
        ∑ r ∈ Finset.range (N + 1), if k ≤ r then (P r).toReal else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter]
    omega
  linarith

/-- Expectation identity `R_{MC} = \mathbb{E}[R_{MC,inst}(X)]` equating average multilevel rate to
the expected instantaneous rate over received packet counts `r ∈ [0 : HT]` (`Remark 2`). -/
theorem mcAvgRate_eq_expectation {H T : ℕ} {P : PMF ℕ} (hP : ∀ r > H * T, P r = 0)
    (f : Fin (H * T) → ℝ) :
    mcAvgRate P f = ∑ r ∈ Finset.range (H * T + 1), (P r).toReal * mcInstRate f r := by
  rw [mcAvgRate_def]
  have hinner :
      ∑ i : Fin (H * T), f i * successProb P (i.1 + 1) * ((i.1 + 1 : ℝ) / (H * T : ℝ)) =
        ∑ i : Fin (H * T), ∑ r ∈ Finset.range (H * T + 1),
          (P r).toReal * (if i.1 + 1 ≤ r then ((i.1 + 1 : ℝ) / (H * T : ℝ)) * f i else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [successProb_eq_sum_range hP (Nat.succ_le_of_lt i.2), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mcInstRate_def, Finset.mul_sum]

/-! ## 3. Packet-Fraction Optimization and Low-Complexity `MC-RC` (Section IV-A–B) -/

/-- The probability simplex `mcSimplex H T` is nonempty whenever `0 < H * T`. -/
theorem mcSimplex_nonempty {H T : ℕ} (hHT : 0 < H * T) : (mcSimplex H T).Nonempty := by
  refine ⟨Pi.single ⟨0, hHT⟩ (1 : ℝ), mem_mcSimplex_iff.mpr ⟨fun i => ?_, ?_⟩⟩
  · simp only [Pi.single_apply]
    split_ifs <;> norm_num
  · simp

/-- The probability simplex `mcSimplex H T` is compact in the product topology on `Fin (H * T) → ℝ`.
-/
theorem isCompact_mcSimplex (H T : ℕ) : IsCompact (mcSimplex H T) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin (H * T) => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
  · have heq :
        mcSimplex H T =
          (⋂ i : Fin (H * T), {f : Fin (H * T) → ℝ | 0 ≤ f i}) ∩
            {f : Fin (H * T) → ℝ | ∑ i, f i = 1} := by
      ext f
      simp only [mem_mcSimplex_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro f hf x _
    obtain ⟨hf0, hfsum⟩ := mem_mcSimplex_iff.mp hf
    refine ⟨hf0 x, ?_⟩
    rw [← hfsum]
    exact Finset.single_le_sum (fun i _ => hf0 i) (Finset.mem_univ x)

/-- The probability simplex `mcSimplex H T` is convex. -/
theorem convex_mcSimplex (H T : ℕ) : Convex ℝ (mcSimplex H T) := by
  rw [convex_iff_forall_pos]
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  obtain ⟨hf₁0, hf₁sum⟩ := mem_mcSimplex_iff.mp hf₁
  obtain ⟨hf₂0, hf₂sum⟩ := mem_mcSimplex_iff.mp hf₂
  rw [mem_mcSimplex_iff]
  refine ⟨fun i => ?_, ?_⟩
  · dsimp
    have h1 := hf₁0 i
    have h2 := hf₂0 i
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hf₁sum, hf₂sum]
    linarith

private theorem continuous_mcObjective (H T : ℕ) (P : PMF ℕ) (μ : ℝ) :
    Continuous (mcObjective (H := H) (T := T) P μ) := by
  have heq :
      mcObjective (H := H) (T := T) P μ = fun f =>
        (∑ i : Fin (H * T), f i * successProb P (i.1 + 1) * ((i.1 + 1 : ℝ) / (H * T : ℝ))) -
          μ * ∑ i : Fin (H * T), (f i) ^ 2 := by
    ext f
    rw [mcObjective_def, mcAvgRate_def]
  rw [heq]
  fun_prop

/-- Existence of a globally optimal packet-fraction allocation `f^* ∈ mcSimplex H T` for the
regularized multilevel coding objective (`Section IV-A`, eq. (7)). -/
theorem exists_mcObjective_maximizer {H T : ℕ} (hHT : 0 < H * T) (P : PMF ℕ) (μ : ℝ) :
    ∃ fStar ∈ mcSimplex H T, IsMaxOn (mcObjective P μ) (mcSimplex H T) fStar :=
  (isCompact_mcSimplex H T).exists_isMaxOn (mcSimplex_nonempty hHT)
    (continuous_mcObjective H T P μ).continuousOn

/-- For `μ > 0`, the regularized objective `mcObjective P μ` is strictly concave (`Section IV-A`).
-/
theorem mcObjective_strictly_concave {H T : ℕ} (P : PMF ℕ) {μ : ℝ} (hμ : 0 < μ)
    {f₁ f₂ : Fin (H * T) → ℝ} (hne : f₁ ≠ f₂) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t * mcObjective P μ f₁ + (1 - t) * mcObjective P μ f₂ <
      mcObjective P μ (fun i => t * f₁ i + (1 - t) * f₂ i) := by
  rw [mcObjective_def, mcObjective_def, mcObjective_def, mcAvgRate_def, mcAvgRate_def,
    mcAvgRate_def]
  have hlin :
      ∑ i : Fin (H * T),
          (t * f₁ i + (1 - t) * f₂ i) * successProb P (i.1 + 1) *
            ((i.1 + 1 : ℝ) / (H * T : ℝ)) =
        t * ∑ i : Fin (H * T),
            f₁ i * successProb P (i.1 + 1) * ((i.1 + 1 : ℝ) / (H * T : ℝ)) +
          (1 - t) * ∑ i : Fin (H * T),
            f₂ i * successProb P (i.1 + 1) * ((i.1 + 1 : ℝ) / (H * T : ℝ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hquad :
      ∑ i : Fin (H * T), (t * f₁ i + (1 - t) * f₂ i) ^ 2 =
        t * ∑ i : Fin (H * T), (f₁ i) ^ 2 + (1 - t) * ∑ i : Fin (H * T), (f₂ i) ^ 2 -
          t * (1 - t) * ∑ i : Fin (H * T), (f₁ i - f₂ i) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hsq_pos : 0 < (f₁ i₀ - f₂ i₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)
  have hsum_pos : 0 < ∑ i : Fin (H * T), (f₁ i - f₂ i) ^ 2 :=
    lt_of_lt_of_le hsq_pos
      (Finset.single_le_sum (fun i _ => sq_nonneg (f₁ i - f₂ i)) (Finset.mem_univ i₀))
  have hgap : 0 < μ * (t * (1 - t) * ∑ i : Fin (H * T), (f₁ i - f₂ i) ^ 2) := by
    have h1t : 0 < 1 - t := by linarith
    positivity
  rw [hlin, hquad]
  linarith

/-- Uniqueness of the optimal packet-fraction allocation `f^*` whenever `μ > 0` (`Section IV-A`).
-/
theorem unique_mcObjective_maximizer {H T : ℕ} (P : PMF ℕ) {μ : ℝ} (hμ : 0 < μ)
    {f₁ f₂ : Fin (H * T) → ℝ} (hf₁ : f₁ ∈ mcSimplex H T)
    (hmax₁ : IsMaxOn (mcObjective P μ) (mcSimplex H T) f₁)
    (hf₂ : f₂ ∈ mcSimplex H T) (hmax₂ : IsMaxOn (mcObjective P μ) (mcSimplex H T) f₂) :
    f₁ = f₂ := by
  by_contra hne
  set fmid : Fin (H * T) → ℝ := fun i => (1 / 2 : ℝ) * f₁ i + (1 - 1 / 2 : ℝ) * f₂ i
  have hmid_mem : fmid ∈ mcSimplex H T :=
    convex_iff_forall_pos.mp (convex_mcSimplex H T) hf₁ hf₂ (by norm_num) (by norm_num)
      (by norm_num)
  have hstrict :
      (1 / 2 : ℝ) * mcObjective P μ f₁ + (1 - 1 / 2 : ℝ) * mcObjective P μ f₂ <
        mcObjective P μ fmid :=
    mcObjective_strictly_concave P hμ hne (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hle₁ : mcObjective P μ fmid ≤ mcObjective P μ f₁ := hmax₁ hmid_mem
  have hle₂ : mcObjective P μ fmid ≤ mcObjective P μ f₂ := hmax₂ hmid_mem
  linarith

/-- At `μ = 0`, the average multilevel rate of any `f ∈ mcSimplex H T` is bounded above by the
single best erasure code rate `max_i R_{E,(HT,i)}` (`Section IV-A`). -/
theorem mcObjective_zero_mu_le_single {H T : ℕ} {P : PMF ℕ} {f : Fin (H * T) → ℝ}
    (hf : f ∈ mcSimplex H T) (iStar : Fin (H * T))
    (hiStar : ∀ i : Fin (H * T), erasureAvgRate P (H * T) (i.1 + 1) ≤
      erasureAvgRate P (H * T) (iStar.1 + 1)) :
    mcObjective P 0 f ≤ erasureAvgRate P (H * T) (iStar.1 + 1) := by
  obtain ⟨hf0, hfsum⟩ := mem_mcSimplex_iff.mp hf
  rw [mcObjective_zero_mu, mcAvgRate_eq_sum_erasureAvgRate]
  calc
    ∑ i : Fin (H * T), f i * erasureAvgRate P (H * T) (i.1 + 1) ≤
        ∑ i : Fin (H * T), f i * erasureAvgRate P (H * T) (iStar.1 + 1) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hiStar i) (hf0 i)
    _ = (∑ i : Fin (H * T), f i) * erasureAvgRate P (H * T) (iStar.1 + 1) :=
      (Finset.sum_mul _ _ _).symm
    _ = erasureAvgRate P (H * T) (iStar.1 + 1) := by rw [hfsum, one_mul]

/-- At `μ = 0`, concentrating all packets on the single code `i^*` attains the upper bound
`R_{E,(HT,i^*)}`, reducing multilevel coding to a single erasure code (`Section IV-A`). -/
theorem mcObjective_zero_mu_attained_single {H T : ℕ} (P : PMF ℕ) (iStar : Fin (H * T)) :
    Pi.single iStar (1 : ℝ) ∈ mcSimplex H T ∧
      mcObjective P 0 (Pi.single iStar (1 : ℝ)) = erasureAvgRate P (H * T) (iStar.1 + 1) := by
  refine ⟨mem_mcSimplex_iff.mpr ⟨fun i => ?_, ?_⟩, ?_⟩
  · simp only [Pi.single_apply]
    split_ifs <;> norm_num
  · simp
  · rw [mcObjective_zero_mu, mcAvgRate_eq_sum_erasureAvgRate]
    rw [Finset.sum_eq_single iStar]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hnot
      exact absurd (Finset.mem_univ iStar) hnot

private theorem sum_sq_le_one_of_mem_mcSimplex {H T : ℕ} {f : Fin (H * T) → ℝ}
    (hf : f ∈ mcSimplex H T) :
    ∑ i : Fin (H * T), (f i) ^ 2 ≤ 1 := by
  obtain ⟨hf0, hfsum⟩ := mem_mcSimplex_iff.mp hf
  rw [← hfsum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle1 : f i ≤ 1 := by
    rw [← hfsum]
    exact Finset.single_le_sum (fun j _ => hf0 j) (Finset.mem_univ i)
  nlinarith [hf0 i]

/-- Rate-diversity tradeoff monotonicity (`Section IV-A`): as the regularization parameter `μ`
increases, both the squared-norm concentration `‖f‖₂²` and the average rate `R_{MC}` are
monotone non-increasing. -/
theorem mcObjective_tradeoff_mono {H T : ℕ} (P : PMF ℕ) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂)
    {f₁ f₂ : Fin (H * T) → ℝ} (hf₁ : f₁ ∈ mcSimplex H T)
    (hmax₁ : IsMaxOn (mcObjective P μ₁) (mcSimplex H T) f₁)
    (hf₂ : f₂ ∈ mcSimplex H T) (hmax₂ : IsMaxOn (mcObjective P μ₂) (mcSimplex H T) f₂) :
    (μ₁ < μ₂ → ∑ i, (f₂ i) ^ 2 ≤ ∑ i, (f₁ i) ^ 2) ∧ mcAvgRate P f₂ ≤ mcAvgRate P f₁ := by
  have h1 : mcObjective P μ₁ f₂ ≤ mcObjective P μ₁ f₁ := hmax₁ hf₂
  have h2 : mcObjective P μ₂ f₁ ≤ mcObjective P μ₂ f₂ := hmax₂ hf₁
  rw [mcObjective_def, mcObjective_def] at h1 h2
  set S₁ := ∑ i : Fin (H * T), (f₁ i) ^ 2
  set S₂ := ∑ i : Fin (H * T), (f₂ i) ^ 2
  have hnorm_iff : μ₁ < μ₂ → S₂ ≤ S₁ := by
    intro hlt
    have hdiff : (μ₂ - μ₁) * S₂ ≤ (μ₂ - μ₁) * S₁ := by linarith
    exact le_of_mul_le_mul_left hdiff (by linarith)
  refine ⟨hnorm_iff, ?_⟩
  rcases lt_trichotomy μ₁ 0 with hμ1_neg | rfl | hμ1_pos
  · have hHT : 0 < H * T := by
      by_contra h0
      have : IsEmpty (Fin (H * T)) := ⟨fun i => h0 (Nat.zero_lt_of_lt i.2)⟩
      obtain ⟨_, hf1sum⟩ := mem_mcSimplex_iff.mp hf₁
      simp at hf1sum
    obtain ⟨iStar, _, hiStar⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin (H * T) => erasureAvgRate P (H * T) (i.1 + 1)) ⟨⟨0, hHT⟩, Finset.mem_univ _⟩
    set eStar : Fin (H * T) → ℝ := Pi.single iStar (1 : ℝ)
    obtain ⟨he_mem, he_val⟩ := mcObjective_zero_mu_attained_single P iStar
    rw [mcObjective_zero_mu] at he_val
    have hmax_e : mcObjective P μ₁ eStar ≤ mcObjective P μ₁ f₁ := hmax₁ he_mem
    rw [mcObjective_def, mcObjective_def, he_val] at hmax_e
    have he_norm : ∑ i : Fin (H * T), (eStar i) ^ 2 = 1 := by
      rw [Finset.sum_eq_single iStar]
      · simp [eStar]
      · intro i _ hi; simp [eStar, hi]
      · intro hnot; exact absurd (Finset.mem_univ iStar) hnot
    rw [he_norm] at hmax_e
    have hS1_le : S₁ ≤ 1 := sum_sq_le_one_of_mem_mcSimplex hf₁
    have hf1_le := mcObjective_zero_mu_le_single hf₁ iStar (fun i => hiStar i (Finset.mem_univ i))
    have hf2_le := mcObjective_zero_mu_le_single hf₂ iStar (fun i => hiStar i (Finset.mem_univ i))
    rw [mcObjective_zero_mu] at hf1_le hf2_le
    nlinarith
  · linarith
  · rcases eq_or_lt_of_le hμ with rfl | hlt
    · rw [unique_mcObjective_maximizer P hμ1_pos hf₁ hmax₁ hf₂ hmax₂]
    · nlinarith [hnorm_iff hlt]

/-- The canonical `MC-RC` code support `{j * T | j ∈ [1 : H]}` contains exactly `H` erasure codes
whenever `0 < T` (`Section IV-B`). -/
theorem card_mcrcSupport {H T : ℕ} (hT : 0 < T) : (mcrcSupport H T).card = H := by
  have heq : mcrcSupport H T = (Finset.Icc 1 H).attach.image fun j =>
      (⟨j.1 * T - 1, by
        have hj := Finset.mem_Icc.mp j.2
        have := Nat.mul_pos hj.1 hT
        have := Nat.mul_le_mul_right T hj.2
        omega⟩ : Fin (H * T)) := by
    ext i
    rw [mem_mcrcSupport_iff, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, hi⟩
      exact ⟨⟨j, hj⟩, Finset.mem_attach _ _, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨⟨j, hj⟩, _, rfl⟩
      have := Nat.mul_pos (Finset.mem_Icc.mp hj).1 hT
      exact ⟨j, hj, by dsimp; omega⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
    have h1 : 1 ≤ j₁ * T := Nat.mul_pos (Finset.mem_Icc.mp hj₁).1 hT
    have h2 : 1 ≤ j₂ * T := Nat.mul_pos (Finset.mem_Icc.mp hj₂).1 hT
    have hval : j₁ * T - 1 = j₂ * T - 1 := by simpa using congrArg Fin.val h
    have hmul : j₁ * T = j₂ * T := by
      calc j₁ * T = j₁ * T - 1 + 1 := (Nat.sub_add_cancel h1).symm
        _ = j₂ * T - 1 + 1 := by rw [hval]
        _ = j₂ * T := Nat.sub_add_cancel h2
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hT hmul)

/-- Restricting packet fractions to an `MC-RC` subset `S` yields an objective value bounded above
by the unrestricted `MC` optimum (`Section IV-B`). -/
theorem mcrc_le_mc_optimal {H T : ℕ} (P : PMF ℕ) (μ : ℝ) (S : Finset (Fin (H * T)))
    {f_rc f_mc : Fin (H * T) → ℝ} (hrc : f_rc ∈ mcrcSimplex S)
    (hmc : IsMaxOn (mcObjective P μ) (mcSimplex H T) f_mc) :
    mcObjective P μ f_rc ≤ mcObjective P μ f_mc :=
  hmc (mem_mcrcSimplex_iff.mp hrc).1

/-! ## 4. Baseline `EC-RO` and QoS Priority Guarantee (Section V) -/

/-- The `EC-RO` erasure code index `k^*` always lies in `[1 : HT]` when `0 < H * T` (`Section V`).
-/
theorem ecroIndex_mem_Icc {P : PMF ℕ} {H T : ℕ} (hHT : 0 < H * T) (γ : ℝ) :
    ecroIndex P H T γ ∈ Finset.Icc 1 (H * T) := by
  rw [ecroIndex_def]
  split_ifs with hne
  · exact (mem_ecroFeasible_iff.mp ((ecroFeasible P H T γ).max'_mem hne)).1
  · exact Finset.mem_Icc.mpr ⟨le_rfl, hHT⟩

/-- When at least one code satisfies the outage threshold `γ`, the `EC-RO` selected code achieves
`P_{out} ≤ γ` (`Section V`). -/
theorem ecroIndex_outage_le {P : PMF ℕ} {H T : ℕ} {γ : ℝ}
    (hne : (ecroFeasible P H T γ).Nonempty) :
    outageProb P (ecroIndex P H T γ) ≤ γ := by
  simp only [ecroIndex_def, hne, ↓reduceDIte]
  exact (mem_ecroFeasible_iff.mp ((ecroFeasible P H T γ).max'_mem hne)).2

/-- `EC-RO` maximizes the erasure code rate `k / (HT)` over all `k ∈ [1 : HT]` satisfying
`P(X < k) ≤ γ` (`Section V`). -/
theorem ecroIndex_maximizes_rate {P : PMF ℕ} {H T : ℕ} {γ : ℝ} {k : ℕ}
    (hk : k ∈ Finset.Icc 1 (H * T)) (hout : outageProb P k ≤ γ) :
    (k : ℝ) / (H * T : ℝ) ≤ ecroRate P H T γ := by
  have hmem : k ∈ ecroFeasible P H T γ := mem_ecroFeasible_iff.mpr ⟨hk, hout⟩
  have hne : (ecroFeasible P H T γ).Nonempty := ⟨k, hmem⟩
  have hle : k ≤ ecroIndex P H T γ := by
    simp only [ecroIndex_def, hne, ↓reduceDIte]
    exact Finset.le_max' (ecroFeasible P H T γ) k hmem
  rw [ecroRate_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)

/-- When no code in `[1 : HT]` meets the outage threshold `γ`, `EC-RO` defaults to `k^* = 1`
(`Section V`). -/
theorem ecroIndex_eq_one_of_infeasible {P : PMF ℕ} {H T : ℕ} {γ : ℝ}
    (hempty : ¬ (ecroFeasible P H T γ).Nonempty) :
    ecroIndex P H T γ = 1 := by
  simp only [ecroIndex_def, hempty, ↓reduceDIte]

/-- Quality-of-service (`QoS`) guarantee (`Section V`): any allocation `f ∈ mcQoSSimplex P H T γ R`
delivers instantaneous rate at least `R` whenever at least `k^* = ecroIndex P H T γ` packets are
received, matching the `EC-RO` outage probability `P(R_{MC,inst} < R) ≤ P(X < k^*)`. -/
theorem mcQoS_rate_guarantee {P : PMF ℕ} {H T : ℕ} (hHT : 0 < H * T) {γ R : ℝ} (hR : 0 ≤ R)
    {f : Fin (H * T) → ℝ} (hf : f ∈ mcQoSSimplex P H T γ R) {r : ℕ}
    (hr : ecroIndex P H T γ ≤ r) :
    R ≤ mcInstRate f r := by
  obtain ⟨hf_simp, hf_qos⟩ := mem_mcQoSSimplex_iff.mp hf
  obtain ⟨hf0, _⟩ := mem_mcSimplex_iff.mp hf_simp
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · rw [mcInstRate_def]
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · have hfi := hf0 i
      positivity
    · exact le_rfl
  · have hk_mem := ecroIndex_mem_Icc (P := P) hHT γ
    rw [Finset.mem_Icc] at hk_mem
    set kStar := ecroIndex P H T γ
    let iStar : Fin (H * T) := ⟨kStar - 1, by omega⟩
    have hiStar_eq : iStar.1 + 1 = kStar := by
      dsimp [iStar]
      omega
    have hfrac : R / ecroRate P H T γ ≤ f iStar := hf_qos iStar hiStar_eq
    have hrate_pos : 0 < ecroRate P H T γ := by
      rw [ecroRate_def]
      have hk_pos : (0 : ℝ) < (kStar : ℝ) := by exact_mod_cast (by omega : 0 < kStar)
      have hHT_pos : (0 : ℝ) < (H * T : ℝ) := by exact_mod_cast hHT
      positivity
    have hR_le : R ≤ ((iStar.1 + 1 : ℝ) / (H * T : ℝ)) * f iStar := by
      have hmul := (div_le_iff₀ hrate_pos).mp hfrac
      have hrate_eq : ecroRate P H T γ = (iStar.1 + 1 : ℝ) / (H * T : ℝ) := by
        rw [ecroRate_def, show ecroIndex P H T γ = kStar from rfl, ← hiStar_eq,
          Nat.cast_add, Nat.cast_one]
      rw [hrate_eq] at hmul
      linarith
    refine hR_le.trans ?_
    rw [mcInstRate_def]
    have hterm :
        (if iStar.1 + 1 ≤ r then ((iStar.1 + 1 : ℝ) / (H * T : ℝ)) * f iStar else 0) =
          ((iStar.1 + 1 : ℝ) / (H * T : ℝ)) * f iStar :=
      ite_eq_left_iff.mpr fun hnot => absurd (hiStar_eq ▸ hr) hnot
    rw [← hterm]
    refine Finset.single_le_sum
      (f := fun i : Fin (H * T) =>
        if i.1 + 1 ≤ r then ((i.1 + 1 : ℝ) / (H * T : ℝ)) * f i else 0)
      (fun i _ => ?_) (Finset.mem_univ iStar)
    split_ifs
    · have hfi := hf0 i
      positivity
    · exact le_rfl

end

end Papers.arxiv_2402_06941
