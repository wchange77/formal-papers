module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enzhi Zhou, Yue Xiao, Ziyue Liu, Sotiris A.
   Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Beamforming Design for
   Pinching Antenna Systems with Multiple Receive Antennas", arXiv:2509.02166 (v1),
   https://arxiv.org/abs/2509.02166. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2509_02166.CentralPlacement
public import Papers.arxiv_2509_02166.PhaseAlignment
public import Papers.arxiv_2509_02166.SimulationBounds
public import Papers.arxiv_2509_02166.SlidingWindow
public import Papers.arxiv_2509_02166.SystemModel
public import Papers.arxiv_2509_02166.TwoStagePlacement

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simulation Convergence and Joint Intended-Domain Non-Vacuity Witness

This module completes the inductive sub-millimeter convergence proof and constructs a concrete
joint intended-domain non-vacuity witness for `twoStagePlacement` on the Section IV numerical
simulation configuration ($N = 3$, $M = 2$, $\tilde{Z} = 3$, $c = 3 \times 10^8\,\mathrm{m/s}$,
$f_c = 30\,\mathrm{GHz}$, $n_{\mathrm{eff}} = 1.5$, $d = 4\,\mathrm{m}$,
$\tilde{x} = [9.9, 10.1]$, $x_f = 0$, $x_e = 20$) of `arXiv:2509.02166v1`, under standard Lean
axioms.

## Main declarations

* `twoStagePlacement_sim_bound`: proves that every placed pinching antenna lies within
  $5 \times 10^{-4}\,\mathrm{m}$ ($0.5\,\mathrm{mm}$) of the ideal guided-wavelength grid
  $10 + (n - 1) \lambda_g$.
* `twoStagePlacement_sim_step_gain_bound`, `twoStagePlacement_sim_channelNormSq_bound`:
  step-wise incremental channel-gain loss bounds and global `channelNormSq` vs.
  `totalIncrementalGain` bound on the simulation setup.
* `exists_intended_domain_pas_witness`: proves joint satisfiability of `IsFeasiblePlacement`,
  global inverse-path-loss optimality of the central antenna, sub-millimeter alignment, unified
  `mergeSortWithCount` + sliding-window complexity, step incremental gain bounds, and global
  `channelNormSq` approximation on the multi-antenna simulation system.

## Source correspondence

* Two-stage simulation convergence, gain bounds, and joint non-vacuity check: Section III.B–C
  and Section IV of `arXiv:2509.02166v1`.
-/

@[expose] public section

namespace Papers.arxiv_2509_02166

open scoped BigOperators

private noncomputable def simTheta (x : Fin 3 → ℝ) (k : ℕ) (m : Fin 2) : ℝ :=
  Classical.choose (exists_polar_neg_I (cumulativeApproxChannel simC simFc simNeff simD
    0 10 (placementOrder 3) x (simXTilde m) (k + 1)))

private lemma sim_hPrev_polar_near {k : ℕ} (_hk : k ≤ 1) (x : Fin 3 → ℝ)
    (m : Fin 2) (c α : ℝ) (hα0 : 0 ≤ α) (hα : α < Real.pi / 2) (shift : Fin 3 → ℤ)
    (hnear : ∀ j : Fin 3, j.1 ≤ k →
      |simPhi m (x (placementOrder 3 j)) - c - 2 * (shift j : ℝ) * Real.pi| ≤ α) :
    0 < ‖cumulativeApproxChannel simC simFc simNeff simD 0 10
        (placementOrder 3) x (simXTilde m) (k + 1)‖ ∧
      ∃ q : ℤ, |simTheta x k m - c - 2 * (q : ℝ) * Real.pi| ≤ α := by
  set s := Finset.univ.filter (fun j : Fin 3 ↦ j.1 < k + 1)
  have hs : s.Nonempty := ⟨⟨0, by omega⟩, by simp [s]⟩
  set l₀ := approxPathLoss simC simFc simD 10 (simXTilde 0)
  have hl₀ : 0 < l₀ := by
    have hp := simParams_pos
    exact approxPathLoss_pos hp.1 hp.2.1 hp.2.2.2 10 (simXTilde 0)
  set θ : Fin 3 → ℝ := fun j ↦ simPhi m (x (placementOrder 3 j)) - 2 * (shift j : ℝ) * Real.pi
  have hhPrev : cumulativeApproxChannel simC simFc simNeff simD 0 10
      (placementOrder 3) x (simXTilde m) (k + 1) =
      ∑ j ∈ s, (l₀ : ℂ) * Complex.exp (-Complex.I * (θ j : ℂ)) := by
    rw [cumulativeApproxChannel_def]; dsimp only [s]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [simPathLoss_eq m]; congr 1
    rw [show -Complex.I * (channelPhaseDelay simC simFc simNeff simD 0
        (x (placementOrder 3 j)) (simXTilde m) : ℂ) =
        -Complex.I * (θ j : ℂ) + (-(shift j : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by
      rw [← simPhi_def m (x (placementOrder 3 j))]
      dsimp only [θ]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simpa only [simTheta, hhPrev] using sum_exp_polar_bound s hs hα0 hα hl₀ (θ := θ) fun j hj ↦ by
    have hj_le : j.1 ≤ k := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
    simpa only [θ, sub_right_comm] using hnear j hj_le

private lemma sim_exp_I_theta_sub_hPrev {k : ℕ} (x : Fin 3 → ℝ) (m : Fin 2)
    (xRef φ : ℝ) (q : ℤ)
    (hφ : channelPhaseDelay simC simFc simNeff simD 0 xRef (simXTilde m) -
      simTheta x k m = φ + 2 * (q : ℝ) * Real.pi) :
    let s := Finset.univ.filter (fun j : Fin 3 ↦ j.1 < k + 1)
    let l₀ := approxPathLoss simC simFc simD 10 (simXTilde 0)
    let shift₀ : Fin 3 → ℤ := fun j ↦ ((placementOrder 3 j).1 : ℤ) - 1
    ∑ j ∈ s, (l₀ : ℂ) * Complex.exp (Complex.I *
        ((simPhi m xRef - simPhi m (x (placementOrder 3 j)) +
          2 * (shift₀ j : ℝ) * Real.pi : ℝ) : ℂ)) =
      (‖cumulativeApproxChannel simC simFc simNeff simD 0 10 (placementOrder 3) x
        (simXTilde m) (k + 1)‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  intro s l₀ shift₀
  set hPrev := cumulativeApproxChannel simC simFc simNeff simD 0 10 (placementOrder 3) x
    (simXTilde m) (k + 1)
  set θs := channelPhaseDelay simC simFc simNeff simD 0 xRef (simXTilde m)
  set Θ := Classical.choose (exists_polar_neg_I hPrev)
  obtain ⟨_, _, hp⟩ := (exists_polar_neg_I hPrev).choose_spec
  change hPrev = (‖hPrev‖ : ℂ) * Complex.exp (-Complex.I * (Θ : ℂ)) at hp
  have hm : Complex.exp (Complex.I * (θs : ℂ)) * hPrev =
      ∑ j ∈ s, (l₀ : ℂ) * Complex.exp (Complex.I *
        ((simPhi m xRef - simPhi m (x (placementOrder 3 j)) +
          2 * (shift₀ j : ℝ) * Real.pi : ℝ) : ℂ)) := by
    dsimp only [hPrev, s]; rw [cumulativeApproxChannel_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [simPathLoss_eq m, mul_left_comm, ← Complex.exp_add]
    rw [show Complex.I * (θs : ℂ) + -Complex.I * (channelPhaseDelay simC simFc simNeff
        simD 0 (x (placementOrder 3 j)) (simXTilde m) : ℂ) =
        Complex.I * ((simPhi m xRef - simPhi m (x (placementOrder 3 j)) +
          2 * (shift₀ j : ℝ) * Real.pi : ℝ) : ℂ) +
          (-(shift₀ j : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by
      dsimp only [θs]
      rw [← simPhi_def m xRef, ← simPhi_def m (x (placementOrder 3 j))]
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [← hm]; conv_lhs => rw [hp]
  rw [mul_left_comm, ← Complex.exp_add, show Complex.I * (θs : ℂ) + -Complex.I * (Θ : ℂ) =
      Complex.I * (φ : ℂ) + (q : ℤ) * (2 * Real.pi * Complex.I) by
    have : θs - Θ = φ + 2 * (q : ℝ) * Real.pi := hφ
    rw [show Complex.I * (θs : ℂ) + -Complex.I * (Θ : ℂ) =
      Complex.I * ((θs - Θ : ℝ) : ℂ) by push_cast; ring, this]; push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma simStep_branch_lt {k : ℕ} (hk : k ≤ 1) {x : Fin 3 → ℝ}
    (hx : ∀ j : Fin 3, j.1 ≤ k →
      |x (placementOrder 3 j) - simIdeal (placementOrder 3 j)| ≤ simStepBound j.1)
    (xRef : ℝ) (hxRef : |xRef - 10| ≤ 5 / 1000)
    (hr₀ : 0 < ‖cumulativeApproxChannel simC simFc simNeff simD 0 10
      (placementOrder 3) x (simXTilde 0) (k + 1)‖)
    (hr₁ : 0 < ‖cumulativeApproxChannel simC simFc simNeff simD 0 10
      (placementOrder 3) x (simXTilde 1) (k + 1)‖)
    {Δ₀ Δ₁ : ℝ} (hΔ₀ : (25 / 100) * Real.pi ≤ Δ₀ ∧ Δ₀ ≤ (75 / 100) * Real.pi)
    (hΔ₁ : (25 / 100) * Real.pi ≤ Δ₁ ∧ Δ₁ ≤ (75 / 100) * Real.pi) (q₀ q₁ : ℤ)
    (hbranch : ((∀ j : Fin 3, j.1 ≤ k → x (placementOrder 3 j) < xRef) ∧
        channelPhaseDelay simC simFc simNeff simD 0 xRef (simXTilde 0) - simTheta x k 0 =
          (2 * Real.pi - Δ₀) + 2 * ((-q₀ - 1 : ℤ) : ℝ) * Real.pi ∧
        channelPhaseDelay simC simFc simNeff simD 0 xRef (simXTilde 1) - simTheta x k 1 =
          (2 * Real.pi - Δ₁) + 2 * ((-q₁ - 1 : ℤ) : ℝ) * Real.pi) ∨
      ((∀ j : Fin 3, j.1 ≤ k → xRef < x (placementOrder 3 j)) ∧
        channelPhaseDelay simC simFc simNeff simD 0 xRef (simXTilde 0) - simTheta x k 0 =
          Δ₀ + 2 * ((-q₀ : ℤ) : ℝ) * Real.pi ∧
        channelPhaseDelay simC simFc simNeff simD 0 xRef (simXTilde 1) - simTheta x k 1 =
          Δ₁ + 2 * ((-q₁ : ℤ) : ℝ) * Real.pi)) :
    Δ₀ < Δ₁ := by
  set s := Finset.univ.filter (fun j : Fin 3 ↦ j.1 < k + 1)
  have hs : s.Nonempty := ⟨⟨0, by omega⟩, by simp [s]⟩
  set l₀ := approxPathLoss simC simFc simD 10 (simXTilde 0)
  have hl₀ : 0 < l₀ := by
    have hp := simParams_pos
    exact approxPathLoss_pos hp.1 hp.2.1 hp.2.2.2 10 (simXTilde 0)
  set shift₀ : Fin 3 → ℤ := fun j ↦ ((placementOrder 3 j).1 : ℤ) - 1
  set u : Fin 3 → ℝ := fun j ↦
    simPhi 0 xRef - simPhi 0 (x (placementOrder 3 j)) + 2 * (shift₀ j : ℝ) * Real.pi
  set v : Fin 3 → ℝ := fun j ↦
    simPhi 1 xRef - simPhi 1 (x (placementOrder 3 j)) + 2 * (shift₀ j : ℝ) * Real.pi
  have hs_le : ∀ {j : Fin 3}, j ∈ s → j.1 ≤ k := fun hj ↦ by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
  have hsb : simStepBound k ≤ 2 / 10000 :=
    (simStepBound_mono hk (by omega)).trans_eq simStepBound_one
  have hx_dist : ∀ j : Fin 3, j.1 ≤ k → |x (placementOrder 3 j) - 10| ≤ 7 / 1000 := by
    intro j hj
    have h1 := abs_le.mp (hx j hj); have h2 := simStepBound_mono hj (by omega : k ≤ 2)
    have h3 := simOrder_past_props (by omega : j.1 ≤ 1); dsimp only at h3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hF_xRef : ∀ m : Fin 2, |simF m xRef| ≤ (28 / 1000) * Real.pi := fun m ↦
    (simF_abs_le_of_dist (by norm_num) (by norm_num) hxRef m).trans (by linarith [Real.pi_pos])
  have hF_xj : ∀ j : Fin 3, j.1 ≤ k → ∀ m : Fin 2,
      |simF m (x (placementOrder 3 j))| ≤ (39 / 1000) * Real.pi := fun j hj m ↦
    (simF_abs_le_of_dist (by norm_num) (by norm_num) (hx_dist j hj) m).trans
      (by linarith [Real.pi_pos])
  have hdiff_id : ∀ j : Fin 3, u j - v j =
      (simF 0 xRef - simF 1 xRef) -
        (simF 0 (x (placementOrder 3 j)) - simF 1 (x (placementOrder 3 j))) := by
    intro j; dsimp only [u, v]
    rw [simPhi_eq 0 xRef, simPhi_eq 1 xRef,
      simPhi_eq 0 (x (placementOrder 3 j)), simPhi_eq 1 (x (placementOrder 3 j))]; ring
  have hF_lt_pi : ∀ i ∈ s, ∀ j ∈ s, |(u i - v i + (u j - v j)) / 2| < Real.pi := by
    intro i hi j hj; rw [hdiff_id i, hdiff_id j]
    have hf0i := abs_le.mp (hF_xj i (hs_le hi) 0); have hf1i := abs_le.mp (hF_xj i (hs_le hi) 1)
    have hf0j := abs_le.mp (hF_xj j (hs_le hj) 0); have hf1j := abs_le.mp (hF_xj j (hs_le hj) 1)
    have hf0r := abs_le.mp (hF_xRef 0); have hf1r := abs_le.mp (hF_xRef 1)
    exact abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_uv : ∀ i ∈ s, ∀ j ∈ s, |(u i + v i - (u j + v j)) / 2| ≤ Real.pi / 3 := by
    intro i hi j hj
    have hFi := simF_sum_bounds (x (placementOrder 3 i))
    have hFj := simF_sum_bounds (x (placementOrder 3 j))
    have herri := abs_le.mp ((hx i (hs_le hi)).trans (simStepBound_mono (hs_le hi) (by omega)))
    have herrj := abs_le.mp ((hx j (hs_le hj)).trans (simStepBound_mono (hs_le hj) (by omega)))
    rw [show (u i + v i - (u j + v j)) / 2 =
        300 * Real.pi * ((x (placementOrder 3 j) - simIdeal (placementOrder 3 j)) -
          (x (placementOrder 3 i) - simIdeal (placementOrder 3 i))) +
        ((simF 0 (x (placementOrder 3 j)) + simF 1 (x (placementOrder 3 j))) -
          (simF 0 (x (placementOrder 3 i)) + simF 1 (x (placementOrder 3 i)))) / 2 by
      dsimp only [u, v, shift₀]; rw [simIdeal_def, simIdeal_def]
      rw [simPhi_eq 0 xRef, simPhi_eq 1 xRef, simPhi_eq 0 (x (placementOrder 3 i)),
        simPhi_eq 1 (x (placementOrder 3 i)), simPhi_eq 0 (x (placementOrder 3 j)),
        simPhi_eq 1 (x (placementOrder 3 j))]; push_cast; ring]
    have hsqi : (x (placementOrder 3 i) - 10) ^ 2 ≤ (7 / 1000) ^ 2 := by
      have := abs_le.mp (hx_dist i (hs_le hi)); nlinarith
    have hsqj : (x (placementOrder 3 j) - 10) ^ 2 ≤ (7 / 1000) ^ 2 := by
      have := abs_le.mp (hx_dist j (hs_le hj)); nlinarith
    exact abs_le.mpr ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rcases hbranch with ⟨hx_lt, hφ0, hφ1⟩ | ⟨hx_gt, hφ0, hφ1⟩
  · have hlt := lt_of_im_mul_conj_pos s hs hl₀
      (fun i hi j hj ↦ by
        rw [hdiff_id i, hdiff_id j]
        linarith [simF_diff_strictMono (hx_lt i (hs_le hi)),
          simF_diff_strictMono (hx_lt j (hs_le hj))])
      (fun i hi j hj ↦ (abs_lt.mp (hF_lt_pi i hi j hj)).2)
      hcos_uv hr₀ hr₁
      (sim_exp_I_theta_sub_hPrev x 0 xRef (2 * Real.pi - Δ₀) (-q₀ - 1) hφ0)
      (sim_exp_I_theta_sub_hPrev x 1 xRef (2 * Real.pi - Δ₁) (-q₁ - 1) hφ1)
      (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
    linarith
  · exact lt_of_im_mul_conj_pos s hs hl₀
      (fun i hi j hj ↦ by
        have h1 := simF_diff_strictMono (hx_gt i (hs_le hi))
        have h2 := simF_diff_strictMono (hx_gt j (hs_le hj))
        have hi_d := hdiff_id i; have hj_d := hdiff_id j; linarith)
      (fun i hi j hj ↦ by have := (abs_lt.mp (hF_lt_pi i hi j hj)).1; linarith)
      (fun i hi j hj ↦ by
        have h := hcos_uv j hj i hi
        have heq_neg : (v i + u i - (v j + u j)) / 2 = -((u j + v j - (u i + v i)) / 2) := by ring
        rw [heq_neg, abs_neg]; exact h)
      hr₁ hr₀
      (sim_exp_I_theta_sub_hPrev x 1 xRef Δ₁ (-q₁) hφ1)
      (sim_exp_I_theta_sub_hPrev x 0 xRef Δ₀ (-q₀) hφ0)
      (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])

private lemma simStep_ref_bounds {k : ℕ} (hk : k ≤ 1) {x : Fin 3 → ℝ}
    (hx : ∀ j : Fin 3, j.1 ≤ k →
      |x (placementOrder 3 j) - simIdeal (placementOrder 3 j)| ≤ simStepBound j.1)
    (n : Fin 3) (hn : n.1 ≠ centerIndex 3) (hn_eq : n = placementOrder 3 ⟨k + 1, by omega⟩)
    (xRef : ℝ) (hxRef_eq : xRef = refBoundary (freeSpaceWavelength simC simFc) 3
      (x (inwardNeighborIndex n hn)) n) :
    x ⟨1, by omega⟩ = 10 ∧
    (∀ j : Fin 3, j.1 ≤ k → |x (placementOrder 3 j) - 10| ≤ (if k = 0 then 0 else 7 / 1000)) ∧
    |xRef - 10| ≤ 5 / 1000 ∧
    (k = 0 → decide (centerIndex 3 < n.1) = true ∧ simIdeal n - xRef = 1 / 600 ∧
      ∀ j : Fin 3, j.1 ≤ k → x (placementOrder 3 j) < xRef) ∧
    (k = 1 → decide (centerIndex 3 < n.1) = false ∧ xRef - simIdeal n = 1 / 600 ∧
      ∀ j : Fin 3, j.1 ≤ k → xRef < x (placementOrder 3 j)) := by
  have hx1_eq : x ⟨1, by omega⟩ = 10 := by
    have h0 := abs_le.mp (hx ⟨0, by omega⟩ (Nat.zero_le k))
    rw [simOrder_val, simIdeal_def] at h0; norm_num at h0; exact le_antisymm h0.2 h0.1
  have hx_dist10 : ∀ j : Fin 3, j.1 ≤ k →
      |x (placementOrder 3 j) - 10| ≤ (if k = 0 then 0 else 7 / 1000) := by
    intro j hj
    have h1 := abs_le.mp (hx j hj); have h2 := simStepBound_mono hj (by omega : k ≤ 2)
    have h3 := simOrder_past_props (by omega : j.1 ≤ 1); dsimp only at h3
    have hsb_le : simStepBound k ≤ 2 / 10000 :=
      (simStepBound_mono hk (by omega)).trans_eq simStepBound_one
    by_cases hk0 : k = 0
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (Nat.le_zero.mp (hk0 ▸ hj))
      have hp0 : placementOrder 3 ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
        (simOrder_val ⟨0, by omega⟩).trans rfl
      rw [ite_eq_left hk0, hj0, hp0, hx1_eq]; norm_num
    · rw [ite_eq_right hk0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hprev_eq, hord0, hord1⟩ := simOrder_props hk
  have hxPrev_10 : x (inwardNeighborIndex n hn) = 10 := by
    have hp : inwardNeighborIndex n hn = ⟨1, by omega⟩ := by subst hn_eq; exact hprev_eq
    rw [hp, hx1_eq]
  refine ⟨hx1_eq, hx_dist10, ?_⟩
  by_cases hk0 : k = 0
  · obtain ⟨hgt, hn2, _⟩ := hord0 hk0
    have hgt' : centerIndex 3 < n.1 := by subst hn_eq; exact hgt
    have hn2' : n = ⟨2, by omega⟩ := by subst hn_eq; exact hn2
    have hrb : xRef = 10 + 1 / 200 := by
      rw [hxRef_eq, refBoundary_def, ite_eq_left hgt', hxPrev_10, simLambda_eq]; norm_num
    refine ⟨by rw [hrb]; norm_num, fun _ ↦ ⟨decide_eq_true hgt',
      by rw [hrb, hn2', simIdeal_def]; norm_num, fun j hj ↦ ?_⟩, fun h1 ↦ by omega⟩
    have hj0 := abs_le.mp (hx_dist10 j hj); rw [ite_eq_left hk0] at hj0; linarith
  · obtain ⟨hlt, hn0, _⟩ := hord1 (by omega : k = 1)
    have hlt' : n.1 < centerIndex 3 := by subst hn_eq; exact hlt
    have hn0' : n = ⟨0, by omega⟩ := by subst hn_eq; exact hn0
    have hrb : xRef = 10 - 1 / 200 := by
      rw [hxRef_eq, refBoundary_def, ite_eq_right (not_lt.mpr hlt'.le), hxPrev_10, simLambda_eq]
      norm_num
    refine ⟨by rw [hrb]; norm_num, fun h0 ↦ by omega,
      fun _ ↦ ⟨decide_eq_false (not_lt.mpr hlt'.le),
        by rw [hrb, hn0', simIdeal_def]; norm_num, fun j hj ↦ ?_⟩⟩
    have hj1 := (abs_le.mp (hx j hj)).1; have hj2 := simStepBound_mono hj (by omega : k ≤ 2)
    have hsb_le : simStepBound k ≤ 2 / 10000 :=
      (simStepBound_mono hk (by omega)).trans_eq simStepBound_one
    have hj3 := simOrder_past_props (by omega : j.1 ≤ 1); dsimp only at hj3; linarith

private lemma simStep_polar_angles {k : ℕ} (hk : k ≤ 1) {x : Fin 3 → ℝ}
    (hx : ∀ j : Fin 3, j.1 ≤ k →
      |x (placementOrder 3 j) - simIdeal (placementOrder 3 j)| ≤ simStepBound j.1)
    (n : Fin 3) (_hn_eq : n = placementOrder 3 ⟨k + 1, by omega⟩)
    (hx_dist10 : ∀ j : Fin 3, j.1 ≤ k →
      |x (placementOrder 3 j) - 10| ≤ (if k = 0 then 0 else 7 / 1000)) :
    0 < ‖cumulativeApproxChannel simC simFc simNeff simD 0 10
        (placementOrder 3) x (simXTilde 0) (k + 1)‖ ∧
    0 < ‖cumulativeApproxChannel simC simFc simNeff simD 0 10
        (placementOrder 3) x (simXTilde 1) (k + 1)‖ ∧
    ∃ q₀ q₁ : ℤ,
      let c := simPhi 0 10 + 300 * Real.pi * (simIdeal n - 10)
      let α := 300 * Real.pi * simStepBound k + (if k = 0 then 0 else (39 / 1000) * Real.pi)
      |simTheta x k 0 - c - 2 * (q₀ : ℝ) * Real.pi| ≤ α ∧
      |simTheta x k 1 - c - 2 * (q₁ : ℝ) * Real.pi| ≤ α := by
  have hk_bound : simStepBound k ≤ 2 / 10000 :=
    (simStepBound_mono hk (by omega)).trans_eq simStepBound_one
  have hsb0 : 0 ≤ simStepBound k := by interval_cases k <;> norm_num
  set c : ℝ := simPhi 0 10 + 300 * Real.pi * (simIdeal n - 10)
  set shift : Fin 3 → ℤ := fun j ↦ ((placementOrder 3 j).1 : ℤ) - (n.1 : ℤ)
  set α : ℝ := 300 * Real.pi * simStepBound k + (if k = 0 then 0 else (39 / 1000) * Real.pi)
  have hα0 : 0 ≤ α := by
    have : 0 ≤ 300 * Real.pi * simStepBound k := mul_nonneg (by positivity) hsb0
    dsimp only [α]; split_ifs <;> linarith [Real.pi_pos]
  have hα_lt : α < Real.pi / 2 := by
    have : 300 * Real.pi * simStepBound k ≤ (60 / 1000) * Real.pi := by
      calc 300 * Real.pi * simStepBound k = (300 * simStepBound k) * Real.pi := by ring
        _ ≤ (60 / 1000) * Real.pi := mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
    dsimp only [α]; split_ifs <;> linarith [Real.pi_pos]
  have hnear_m : ∀ m : Fin 2, ∀ j : Fin 3, j.1 ≤ k →
      |simPhi m (x (placementOrder 3 j)) - c - 2 * (shift j : ℝ) * Real.pi| ≤ α := by
    intro m j hj
    rw [show simPhi m (x (placementOrder 3 j)) - c - 2 * (shift j : ℝ) * Real.pi =
        300 * Real.pi * (x (placementOrder 3 j) - simIdeal (placementOrder 3 j)) +
          simF m (x (placementOrder 3 j)) by
      rw [simPhi_eq m]; dsimp only [c, shift]; rw [simIdeal_def, simIdeal_def]; push_cast; ring]
    have hpi_j : |300 * Real.pi * (x (placementOrder 3 j) - simIdeal (placementOrder 3 j))| ≤
        300 * Real.pi * simStepBound k := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left
        ((hx j hj).trans (simStepBound_mono hj (by omega))) (by positivity)
    have hxj := hx_dist10 j hj; dsimp only [α]
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0] at hxj ⊢
      have hFm : |simF m (x (placementOrder 3 j))| ≤ 0 :=
        (simF_abs_le_of_dist le_rfl (by norm_num) hxj m).trans_eq (by ring)
      exact (abs_add_le _ _).trans (by linarith)
    · rw [ite_eq_right hk0] at hxj ⊢
      have hFm := (simF_abs_le_of_dist (by norm_num) (by norm_num) hxj m).trans
        (by linarith [Real.pi_pos] : ((11 / 2) * (7 / 1000)) * Real.pi ≤ (39 / 1000) * Real.pi)
      exact (abs_add_le _ _).trans (add_le_add hpi_j hFm)
  obtain ⟨hr₀, q₀, hq₀⟩ := sim_hPrev_polar_near hk x 0 c α hα0 hα_lt shift (hnear_m 0)
  obtain ⟨hr₁, q₁, hq₁⟩ := sim_hPrev_polar_near hk x 1 c α hα0 hα_lt shift (hnear_m 1)
  exact ⟨hr₀, hr₁, q₀, q₁, hq₀, hq₁⟩

private lemma simStep_Δ_bounds {c s1 b Δ θsm Θm F : ℝ} {q : ℤ} (hb : b ≤ 99 / 1000)
    (hΔ : Δ = -s1 * (θsm - Θm - 2 * ((-q : ℤ) : ℝ) * Real.pi))
    (hθ : θsm - c = 300 * Real.pi * (-s1 / 600) + F) (hF : |F| ≤ (28 / 1000) * Real.pi)
    (hq : |Θm - c - 2 * (q : ℝ) * Real.pi| ≤ b * Real.pi) (hs : s1 = 1 ∨ s1 = -1) :
    ((1 / 2 - 28 / 1000 - b) * Real.pi ≤ Δ ∧ Δ ≤ (1 / 2 + 28 / 1000 + b) * Real.pi) ∧
    ((25 / 100) * Real.pi ≤ Δ ∧ Δ ≤ (75 / 100) * Real.pi) := by
  have h1 := abs_le.mp hF; have h2 := abs_le.mp hq
  rw [hΔ, show -s1 * (θsm - Θm - 2 * ((-q : ℤ) : ℝ) * Real.pi) =
    -s1 * ((θsm - c) - (Θm - c - 2 * (q : ℝ) * Real.pi)) by push_cast; ring, hθ]
  rcases hs with rfl | rfl <;> exact ⟨⟨by linarith, by linarith⟩,
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩⟩

private lemma simStep_close_of_bounds {θ'₀ θ'₁ Δ₀ Δ₁ xRef sgn a₀ a₁ : ℝ}
    (h0_lo : 293 * Real.pi ≤ θ'₀) (h1_lo : 293 * Real.pi ≤ θ'₁)
    (h0_hi : θ'₀ ≤ 307 * Real.pi)
    (hθ'_lt : θ'₁ < θ'₀) (hΔ_lt : Δ₀ < Δ₁) (hΔ₀_lo : (25 / 100) * Real.pi ≤ Δ₀)
    (hΔ₁_hi : Δ₁ ≤ (65 / 100) * Real.pi) (hsgn : sgn = 1 ∨ sgn = -1)
    (ha₀ : a₀ = xRef + sgn * (Δ₀ / θ'₀)) (ha₁ : a₁ = xRef + sgn * (Δ₁ / θ'₁)) :
    0 < sgn * (a₁ - a₀) ∧
    2 * (sgn * (a₁ - a₀)) <
      (2 * Real.pi / θ'₀) - 2 * ((2 * Real.pi / θ'₁) - (2 * Real.pi / θ'₀)) := by
  have hpos0 : 0 < θ'₀ := by linarith [Real.pi_pos]
  have hpos1 : 0 < θ'₁ := by linarith [Real.pi_pos]
  have hd0_pos : 0 < Δ₀ / θ'₀ := div_pos (by linarith [Real.pi_pos]) hpos0
  have hd1_le : Δ₁ / θ'₁ ≤ 26 / 10000 :=
    (div_le_iff₀ hpos1).mpr (hΔ₁_hi.trans (by nlinarith [Real.pi_pos]))
  have hdiv_lt : Δ₀ / θ'₀ < Δ₁ / θ'₁ := by
    rw [div_lt_div_iff₀ hpos0 hpos1]
    exact (mul_lt_mul_of_pos_right hΔ_lt hpos1).trans
      (mul_lt_mul_of_pos_left hθ'_lt (by linarith [Real.pi_pos]))
  have hδ₀_lo : 6 / 1000 < 2 * Real.pi / θ'₀ := (lt_div_iff₀ hpos0).mpr (by linarith [Real.pi_pos])
  have hδ₁_sub : 2 * Real.pi / θ'₁ - 2 * Real.pi / θ'₀ < 4 / 10000 := by
    rw [div_sub_div _ _ hpos1.ne' hpos0.ne', div_lt_iff₀ (mul_pos hpos1 hpos0)]
    have h1 : (293 * Real.pi) * (293 * Real.pi) ≤ θ'₁ * θ'₀ :=
      mul_le_mul h1_lo h0_lo (by positivity) (by positivity)
    have h2 : θ'₀ - θ'₁ ≤ 14 * Real.pi := by linarith
    have h3 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have h4 : 2 * Real.pi * (θ'₀ - θ'₁) ≤ 28 * (Real.pi * Real.pi) := by nlinarith [Real.pi_pos]
    nlinarith [Real.pi_pos]
  rw [ha₀, ha₁]; rcases hsgn with rfl | rfl <;> exact ⟨by linarith, by linarith⟩

private lemma simStep_midpoint_eq {k : ℕ} (hk : k ≤ 1) {x : Fin 3 → ℝ}
    (hx : ∀ j : Fin 3, j.1 ≤ k →
      |x (placementOrder 3 j) - simIdeal (placementOrder 3 j)| ≤ simStepBound j.1)
    (n : Fin 3) (hn : n.1 ≠ centerIndex 3) (hn_eq : n = placementOrder 3 ⟨k + 1, by omega⟩)
    (xRef : ℝ) (hxRef_eq : xRef = refBoundary (freeSpaceWavelength simC simFc) 3
      (x (inwardNeighborIndex n hn)) n)
    (hS : (slidingWindowSelectList (mergeSortWithCount coordLe (taggedCandidates
      (stepCandidateSets 3 simC simFc simNeff simD 0 10 simXTilde
        ⟨k + 1, by omega⟩ (Nat.succ_pos k) x))).1).Nonempty) :
    let θs := fun m : Fin 2 ↦ channelPhaseDelay simC simFc simNeff simD 0 xRef (simXTilde m)
    let θ' := fun m : Fin 2 ↦ phaseDerivApprox simC simFc simNeff simD xRef (simXTilde m)
    let isRight := decide (centerIndex 3 < n.1)
    let a := fun m : Fin 2 ↦
      candidatePosition (simTheta x k m) (θs m) (θ' m) xRef
        (zStart (simTheta x k m) (θs m) isRight)
    midpointOfFinset (slidingWindowSelectList (mergeSortWithCount coordLe (taggedCandidates
        (stepCandidateSets 3 simC simFc simNeff simD 0 10 simXTilde
          ⟨k + 1, by omega⟩ (Nat.succ_pos k) x))).1) hS = (a 0 + a 1) / 2 ∧
      |(a 0 + a 1) / 2 - simIdeal n| ≤ simStepBound (k + 1) := by
  intro θs θ' isRight a
  obtain ⟨_, hx_d10, hxRef_5, hbr0, hbr1⟩ := simStep_ref_bounds hk hx n hn hn_eq xRef hxRef_eq
  obtain ⟨hr₀_pos, hr₁_pos, q₀, q₁, hq₀, hq₁⟩ := simStep_polar_angles hk hx n hn_eq hx_d10
  set c : ℝ := simPhi 0 10 + 300 * Real.pi * (simIdeal n - 10)
  set α : ℝ := 300 * Real.pi * simStepBound k + (if k = 0 then 0 else (39 / 1000) * Real.pi)
  have hxRef_sim : 9979 / 1000 ≤ xRef ∧ xRef ≤ 10028 / 1000 := by
    have := abs_le.mp hxRef_5; exact ⟨by linarith, by linarith⟩
  obtain ⟨_, hθ'_Icc, hθ'_lt⟩ := simThetaDeriv_bounds hxRef_sim.1 hxRef_sim.2
  have hF : ∀ m : Fin 2, |simF m xRef| ≤ (28 / 1000) * Real.pi := fun m ↦
    (simF_abs_le_of_dist (by norm_num) (by norm_num) hxRef_5 m).trans (by linarith [Real.pi_pos])
  set X := stepCandidateSets 3 simC simFc simNeff simD 0 10 simXTilde ⟨k + 1, by omega⟩
    (Nat.succ_pos k) x
  have hX_eq : ∀ m : Fin 2, X m = antennaCandidateSet simC simFc simNeff simD 0 xRef
      (cumulativeApproxChannel simC simFc simNeff simD 0 10 (placementOrder 3) x
        (simXTilde m) (k + 1)) (simXTilde m) 3 isRight := fun m ↦ by
    dsimp only [X]; rw [stepCandidateSets_def]
    have hxRef_eq' : refBoundary (freeSpaceWavelength simC simFc) 3
        (x (inwardNeighborIndex (placementOrder 3 ⟨k + 1, by omega⟩)
          (placementOrder_ne_centerIndex (Nat.succ_pos k))))
        (placementOrder 3 ⟨k + 1, by omega⟩) = xRef := by
      rw [hxRef_eq]; subst hn_eq; rfl
    have hisR : decide (centerIndex 3 < (placementOrder 3 ⟨k + 1, by omega⟩).1) = isRight := by
      dsimp only [isRight]; rw [← hn_eq]
    dsimp only
    rw [hxRef_eq', hisR]
  have hX_mem : ∀ m : Fin 2, ∀ y ∈ X m, ∃ j : Fin 3,
      y = a m + (if isRight = true then (1 : ℝ) else -1) * (j.1 : ℝ) * (2 * Real.pi / θ' m) :=
    fun m y hy ↦ by
      rw [hX_eq m, antennaCandidateSet_mem_iff] at hy
      exact hy
  have ha_mem : ∀ m : Fin 2, a m ∈ X m := fun m ↦ by
    rw [hX_eq m, antennaCandidateSet_mem_iff]
    exact ⟨0, by simp [a, θs, θ', isRight, simTheta]⟩
  have hδ_lt : 2 * Real.pi / θ' 0 < 2 * Real.pi / θ' 1 :=
    div_lt_div_of_pos_left (by positivity) (by linarith [(hθ'_Icc 1).1, Real.pi_pos]) hθ'_lt
  set sgn : ℝ := if isRight = true then 1 else -1
  have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
  set Δ₀ : ℝ := sgn * (-(θs 0 - simTheta x k 0 - 2 * ((-q₀ : ℤ) : ℝ) * Real.pi))
  set Δ₁ : ℝ := sgn * (-(θs 1 - simTheta x k 1 - 2 * ((-q₁ : ℤ) : ℝ) * Real.pi))
  have hθ_eq : ∀ m : Fin 2, θs m - c = 300 * Real.pi * (xRef - simIdeal n) + simF m xRef :=
    fun m ↦ by change simPhi m xRef - c = _; rw [simPhi_eq m xRef]; dsimp only [c]; ring
  have hdiv_b : ∀ (m : Fin 2) (Δ b B : ℝ), 0 ≤ 1 / 600 - B →
      (1 / 2 - 28 / 1000 - b) * Real.pi ≤ Δ → Δ ≤ (1 / 2 + 28 / 1000 + b) * Real.pi →
      (1 / 600 - B) * 307 ≤ 1 / 2 - 28 / 1000 - b →
      1 / 2 + 28 / 1000 + b ≤ (1 / 600 + B) * 293 →
      1 / 600 - B ≤ Δ / θ' m ∧ Δ / θ' m ≤ 1 / 600 + B := by
    intro m Δ b B hnonneg_lo hΔ1 hΔ2 hB1 hB2
    have hm_lo : 293 * Real.pi ≤ θ' m := (hθ'_Icc m).1
    have hm_hi : θ' m ≤ 307 * Real.pi := (hθ'_Icc m).2
    have hm : 0 < θ' m := by linarith [Real.pi_pos]
    exact ⟨(le_div_iff₀ hm).mpr (by nlinarith [Real.pi_pos]),
      (div_le_iff₀ hm).mpr (by nlinarith [Real.pi_pos])⟩
  have ha_eval : ∀ (m : Fin 2) (Δ : ℝ) (q : ℤ), (25 / 100) * Real.pi ≤ Δ →
      Δ ≤ (75 / 100) * Real.pi →
      (isRight = true →
        θs m - simTheta x k m = (2 * Real.pi - Δ) + 2 * ((-q - 1 : ℤ) : ℝ) * Real.pi) →
      (isRight = false → θs m - simTheta x k m = Δ + 2 * ((-q : ℤ) : ℝ) * Real.pi) →
      a m = xRef + sgn * (Δ / θ' m) := by
    intro m Δ q h1 h2 ht hf
    have hΔ0 : 0 < Δ := by linarith [Real.pi_pos]
    have hΔ2 : Δ < 2 * Real.pi := by linarith [Real.pi_pos]
    by_cases hr : isRight = true
    · rw [show a m = candidatePosition _ _ _ _ _ from rfl, hr,
        zStart_right_of_sub (simTheta x k m) (θs m) Δ q hΔ0 hΔ2 (by rw [ht hr]; push_cast; ring)]
      dsimp only [sgn]; rw [ite_eq_left hr, candidatePosition_def]
      rw [show simTheta x k m + 2 * ((-q : ℤ) : ℝ) * Real.pi - θs m = Δ by
        have := ht hr; push_cast at this ⊢; linarith]; ring
    · have hrf : isRight = false := Bool.eq_false_iff.mpr hr
      rw [show a m = candidatePosition _ _ _ _ _ from rfl, hrf,
        zStart_left_of_add (simTheta x k m) (θs m) Δ q hΔ0 hΔ2 (by rw [hf hrf]; push_cast; ring)]
      dsimp only [sgn]; rw [ite_eq_right hr, candidatePosition_def]
      rw [show simTheta x k m + 2 * ((-q : ℤ) : ℝ) * Real.pi - θs m = -Δ by
        have := hf hrf; push_cast at this ⊢; linarith]; ring
  have hΔ_sgn : ∀ (s1 : ℝ), sgn = s1 →
      (Δ₀ = -s1 * (θs 0 - simTheta x k 0 - 2 * ((-q₀ : ℤ) : ℝ) * Real.pi)) ∧
      (Δ₁ = -s1 * (θs 1 - simTheta x k 1 - 2 * ((-q₁ : ℤ) : ℝ) * Real.pi)) := fun s1 hs ↦
    ⟨by dsimp only [Δ₀]; rw [hs]; ring, by dsimp only [Δ₁]; rw [hs]; ring⟩
  have hbranch_res : Δ₀ < Δ₁ ∧ Δ₁ ≤ (65 / 100) * Real.pi ∧
      ((25 / 100) * Real.pi ≤ Δ₀ ∧ Δ₀ ≤ (75 / 100) * Real.pi) ∧
      ((25 / 100) * Real.pi ≤ Δ₁ ∧ Δ₁ ≤ (75 / 100) * Real.pi) ∧
      a 0 = xRef + sgn * (Δ₀ / θ' 0) ∧ a 1 = xRef + sgn * (Δ₁ / θ' 1) ∧
      |(a 0 + a 1) / 2 - simIdeal n| ≤ simStepBound (k + 1) := by
    by_cases hk0 : k = 0
    · obtain ⟨hr_true, hid, hx_lt⟩ := hbr0 hk0
      have hs1 : sgn = 1 := ite_eq_left hr_true
      have hα0_eq : α = 0 * Real.pi := by
        dsimp only [α]; rw [ite_eq_left hk0, hk0, simStepBound_zero]; norm_num
      have hx1 : xRef - simIdeal n = -1 / 600 := by linarith
      obtain ⟨hΔ0_eq, hΔ1_eq⟩ := hΔ_sgn 1 hs1
      obtain ⟨hΔ₀_b, hΔ₀_w⟩ := simStep_Δ_bounds (by norm_num) hΔ0_eq (hx1 ▸ hθ_eq 0) (hF 0)
        (hα0_eq ▸ hq₀) (Or.inl rfl)
      obtain ⟨hΔ₁_b, hΔ₁_w⟩ := simStep_Δ_bounds (by norm_num) hΔ1_eq (hx1 ▸ hθ_eq 1) (hF 1)
        (hα0_eq ▸ hq₁) (Or.inl rfl)
      have ha₀ := ha_eval 0 Δ₀ q₀ hΔ₀_w.1 hΔ₀_w.2
        (fun _ ↦ by rw [hΔ0_eq]; push_cast; ring)
        (fun hf ↦ by dsimp only [isRight] at hf; rw [hr_true] at hf; cases hf)
      have ha₁ := ha_eval 1 Δ₁ q₁ hΔ₁_w.1 hΔ₁_w.2
        (fun _ ↦ by rw [hΔ1_eq]; push_cast; ring)
        (fun hf ↦ by dsimp only [isRight] at hf; rw [hr_true] at hf; cases hf)
      refine ⟨simStep_branch_lt hk hx xRef hxRef_5 hr₀_pos hr₁_pos hΔ₀_w hΔ₁_w q₀ q₁
        (Or.inl ⟨hx_lt, by change θs 0 - _ = _; rw [hΔ0_eq]; push_cast; ring,
          by change θs 1 - _ = _; rw [hΔ1_eq]; push_cast; ring⟩),
        hΔ₁_b.2.trans (by linarith [Real.pi_pos]), hΔ₀_w, hΔ₁_w, ha₀, ha₁, ?_⟩
      have hd0 := hdiv_b 0 Δ₀ 0 (2 / 10000) (by norm_num) hΔ₀_b.1 hΔ₀_b.2
        (by norm_num) (by norm_num)
      have hd1 := hdiv_b 1 Δ₁ 0 (2 / 10000) (by norm_num) hΔ₁_b.1 hΔ₁_b.2
        (by norm_num) (by norm_num)
      rw [ha₀, ha₁, hs1, hk0, simStepBound_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hk1 : k = 1 := by omega
      obtain ⟨hr_false, hid, hx_gt⟩ := hbr1 hk1
      have hs1 : sgn = -1 := by
        dsimp only [sgn]
        exact ite_eq_right (fun ht ↦ by dsimp only [isRight] at ht; rw [hr_false] at ht; cases ht)
      have hα1_eq : α = (99 / 1000) * Real.pi := by
        dsimp only [α]; rw [ite_eq_right hk0, hk1, simStepBound_one]; ring
      obtain ⟨hΔ0_eq, hΔ1_eq⟩ := hΔ_sgn (-1) hs1
      obtain ⟨hΔ₀_b, hΔ₀_w⟩ := simStep_Δ_bounds le_rfl hΔ0_eq
        (by rw [hθ_eq 0, hid]; ring) (hF 0) (hα1_eq ▸ hq₀) (Or.inr rfl)
      obtain ⟨hΔ₁_b, hΔ₁_w⟩ := simStep_Δ_bounds le_rfl hΔ1_eq
        (by rw [hθ_eq 1, hid]; ring) (hF 1) (hα1_eq ▸ hq₁) (Or.inr rfl)
      have ha₀ := ha_eval 0 Δ₀ q₀ hΔ₀_w.1 hΔ₀_w.2
        (fun ht ↦ by dsimp only [isRight] at ht; rw [hr_false] at ht; cases ht)
        (fun _ ↦ by rw [hΔ0_eq]; push_cast; ring)
      have ha₁ := ha_eval 1 Δ₁ q₁ hΔ₁_w.1 hΔ₁_w.2
        (fun ht ↦ by dsimp only [isRight] at ht; rw [hr_false] at ht; cases ht)
        (fun _ ↦ by rw [hΔ1_eq]; push_cast; ring)
      refine ⟨simStep_branch_lt hk hx xRef hxRef_5 hr₀_pos hr₁_pos hΔ₀_w hΔ₁_w q₀ q₁
        (Or.inr ⟨hx_gt, by change θs 0 - _ = _; rw [hΔ0_eq]; push_cast; ring,
          by change θs 1 - _ = _; rw [hΔ1_eq]; push_cast; ring⟩),
        hΔ₁_b.2.trans (by linarith [Real.pi_pos]), hΔ₀_w, hΔ₁_w, ha₀, ha₁, ?_⟩
      have hd0 := hdiv_b 0 Δ₀ (99 / 1000) (5 / 10000) (by norm_num) hΔ₀_b.1 hΔ₀_b.2
        (by norm_num) (by norm_num)
      have hd1 := hdiv_b 1 Δ₁ (99 / 1000) (5 / 10000) (by norm_num) hΔ₁_b.1 hΔ₁_b.2
        (by norm_num) (by norm_num)
      rw [ha₀, ha₁, hs1, hk1, simStepBound_two]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hΔ_lt, hΔ₁_hi, hΔ₀_w, hΔ₁_w, ha₀_eq, ha₁_eq, ha_ideal⟩ := hbranch_res
  obtain ⟨ha_ord, hclose⟩ := simStep_close_of_bounds (hθ'_Icc 0).1 (hθ'_Icc 1).1
    (hθ'_Icc 0).2 hθ'_lt hΔ_lt hΔ₀_w.1 hΔ₁_hi hsgn ha₀_eq ha₁_eq
  exact ⟨selectList_pair_eq_midpoint X (a₀ := a 0) (a₁ := a 1)
    (δ₀ := 2 * Real.pi / θ' 0) (δ₁ := 2 * Real.pi / θ' 1) (sgn := sgn)
    hsgn (div_pos (by positivity) (by linarith [(hθ'_Icc 0).1, Real.pi_pos]))
    hδ_lt (ha_mem 0) (ha_mem 1) (hX_mem 0) (hX_mem 1) ha_ord hclose
    (mergeSortWithCount_coordLe_perm X) (mergeSortWithCount_coordLe_pairwise X) hS, ha_ideal⟩

/-- Sub-millimeter convergence of `twoStagePlacement` on the simulation setup (`N = 3`,
`M = 2`, `Ztilde = 3`, `c = 3e8`, `fc = 30e9`, `neff = 1.5`, `d = 4`, `xf = 0`, `xCenter = 10`,
`xTilde = ![9.9, 10.1]`): every placed pinching antenna lies within `5 / 10000` m (`0.5` mm) of the
ideal guided-wavelength grid `10 + (n - 1) * λ_g`. -/
theorem twoStagePlacement_sim_bound (n : Fin 3) :
    |twoStagePlacement 3 3 (3e8) (3e10) (3 / 2) 4 0 10 ![9.9, 10.1] (3 - 1) n -
      (10 + ((n.1 : ℝ) - 1) * guidedWavelength (3e8) (3e10) (3 / 2))| ≤ 5 / 10000 := by
  let P := twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde
  have hind : ∀ k : ℕ, k ≤ 2 → ∀ j : Fin 3, j.1 ≤ k →
      |P k (placementOrder 3 j) - simIdeal (placementOrder 3 j)| ≤ simStepBound j.1 := by
    intro k hk; induction k with
    | zero =>
      intro j hj; have hj0 : j = ⟨0, by omega⟩ := Fin.ext (Nat.le_zero.mp hj)
      rw [hj0, simOrder_val]; dsimp only [P]; rw [twoStagePlacement_zero, simIdeal_def]
      norm_num
    | succ m ih =>
      intro j hj
      by_cases hjm : j.1 ≤ m
      · have hstep := twoStagePlacement_preserves_prefix 3 3 simC simFc simNeff simD 0 10
          simXTilde (j := j.1) (k := m + 1) (by omega) (by omega)
        have hstep' : P (m + 1) (placementOrder 3 j) = P m (placementOrder 3 j) :=
          hstep.trans (twoStagePlacement_preserves_prefix 3 3 simC simFc simNeff simD 0 10
            simXTilde hjm (by omega : m < 3)).symm
        rw [hstep']; exact ih (by omega) j hjm
      · have hjval : j.1 = m + 1 := by omega
        have hjeq : j = ⟨m + 1, by omega⟩ := Fin.ext hjval; rw [hjeq]
        let X := stepCandidateSets 3 simC simFc simNeff simD 0 10 simXTilde
          ⟨m + 1, by omega⟩ (Nat.succ_pos m) (P m)
        have hS : (slidingWindowSelectList
            (mergeSortWithCount coordLe (taggedCandidates X)).1).Nonempty :=
          slidingWindowSelectList_nonempty (by norm_num : 0 < 2)
            (fun _ ↦ antennaCandidateSet_nonempty _ _ _ _ _ _ _ _ (by norm_num) _)
            (mergeSortWithCount_coordLe_perm X) (mergeSortWithCount_coordLe_pairwise X)
        have hstep : P (m + 1) (placementOrder 3 ⟨m + 1, by omega⟩) =
            midpointOfFinset (slidingWindowSelectList
              (mergeSortWithCount coordLe (taggedCandidates X)).1) hS := by
          dsimp only [P]
          rw [twoStagePlacement_succ_of_lt 3 3 simC simFc simNeff simD 0 10 simXTilde m (by omega)]
          exact twoStageStep_apply_self 3 simC simFc simNeff simD 0 10 simXTilde
            ⟨m + 1, by omega⟩ (Nat.succ_pos m) _ hS
        obtain ⟨hmid, hideal⟩ := simStep_midpoint_eq (by omega : m ≤ 1) (ih (by omega))
          (placementOrder 3 ⟨m + 1, by omega⟩) (placementOrder_ne_centerIndex (Nat.succ_pos m))
          rfl _ rfl hS
        rw [hstep, hmid]; exact hideal
  change |P 2 n - (10 + ((n.1 : ℝ) - 1) * guidedWavelength simC simFc simNeff)| ≤ 5 / 10000
  rw [simLambdaG_eq, ← simIdeal_def n]
  set j := (placementOrderPerm 3).symm n
  rw [← (placementOrderPerm 3).apply_symm_apply n]
  exact (hind 2 le_rfl j (by omega)).trans (simStepBound_mono (by omega : j.1 ≤ 2) le_rfl)

private lemma simPlacement_near (k : Fin 3) (hk : 0 < k.1) (m : Fin 2) :
    let n := placementOrder 3 k
    let xRef := refBoundary (freeSpaceWavelength simC simFc) 3
      (twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde (k.1 - 1)
        (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
    |xRef - simXTilde m| < simD := by
  dsimp only
  rcases k with ⟨kv, hkv⟩
  have hc3 : centerIndex 3 = 1 := by decide
  interval_cases kv
  · have hgt : centerIndex 3 < (placementOrder 3 ⟨1, hkv⟩).1 :=
      ((simOrder_props (k := 0) (by omega)).2.1 rfl).1
    have hx : twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde (1 - 1)
        (inwardNeighborIndex (placementOrder 3 ⟨1, hkv⟩)
          (placementOrder_ne_centerIndex hk)) = 10 := by
      rw [Nat.sub_self, twoStagePlacement_zero]
    rw [refBoundary_of_gt_centerIndex _ hgt, hx, simLambda_eq, simXTilde_def, simD_def]
    fin_cases m <;> norm_num
  · have hprev := (simOrder_props (k := 1) (by omega)).1
    have hlt : (placementOrder 3 ⟨2, hkv⟩).1 < centerIndex 3 :=
      ((simOrder_props (k := 1) (by omega)).2.2 rfl).1
    have hx : twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde (2 - 1)
        (inwardNeighborIndex (placementOrder 3 ⟨2, hkv⟩)
          (placementOrder_ne_centerIndex hk)) = 10 := by
      have hp : inwardNeighborIndex (placementOrder 3 ⟨2, hkv⟩)
          (placementOrder_ne_centerIndex hk) = ⟨centerIndex 3, centerIndex_lt (by omega)⟩ := by
        apply Fin.ext; exact (congrArg Fin.val hprev).trans hc3.symm
      rw [hp, twoStagePlacement_center 3 3 simC simFc simNeff simD 0 10 simXTilde (by omega) 1]
    rw [refBoundary_of_lt_centerIndex _ hlt, hx, simLambda_eq, simXTilde_def, simD_def]
    fin_cases m <;> norm_num

private lemma twoStagePlacement_sim_spread (n : Fin 3) :
    |twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde (3 - 1) n - 10| ≤
      1 / 150 + 5 / 10000 := by
  have hb := twoStagePlacement_sim_bound n
  change |twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde (3 - 1) n -
      (10 + ((n.1 : ℝ) - 1) * guidedWavelength simC simFc simNeff)| ≤ 5 / 10000 at hb
  rw [simLambdaG_eq] at hb
  have h1 := abs_le.mp hb
  fin_cases n <;> norm_num at h1 ⊢ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Step-wise incremental channel-gain loss bound on the simulation configuration (`N = 3`,
`M = 2`, `Ztilde = 3`, `c = 3e8`, `fc = 30e9`, `neff = 1.5`, `d = 4`, `xf = 0`, `xCenter = 10`,
`xTilde = ![9.9, 10.1]`) for every deployment step `k` with `0 < k.1`. -/
theorem twoStagePlacement_sim_step_gain_bound (k : Fin 3) (hk : 0 < k.1) :
    let P := twoStagePlacement 3 3 (3e8) (3e10) (3 / 2) 4 0 10 ![9.9, 10.1]
    let n := placementOrder 3 k
    let xRef := refBoundary (freeSpaceWavelength (3e8) (3e10)) 3
      (P (k.1 - 1) (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
    let hPrev : Fin 2 → ℂ := fun m ↦
      cumulativeApproxChannel (3e8) (3e10) (3 / 2) 4 0 10 (placementOrder 3) (P (k.1 - 1))
        (![9.9, 10.1] m) k.1
    let l : Fin 2 → ℝ := fun m ↦ approxPathLoss (3e8) (3e10) 4 10 (![9.9, 10.1] m)
    let x := P k.1 n
    let S := slidingWindowSelectList (mergeSortWithCount coordLe (taggedCandidates
      (stepCandidateSets 3 (3e8) (3e10) (3 / 2) 4 0 10 ![9.9, 10.1] k hk
        (P (k.1 - 1))))).1
    let δ := finsetSpan S / 2
    ∑ m : Fin 2, (‖hPrev m‖ + l m) ^ 2 -
      totalIncrementalGain hPrev l
        (fun m ↦ channelPhaseDelay (3e8) (3e10) (3 / 2) 4 0 x (![9.9, 10.1] m)) ≤
      ∑ m : Fin 2, ‖hPrev m‖ * l m *
        (|phaseDerivApprox (3e8) (3e10) (3 / 2) 4 xRef (![9.9, 10.1] m)| * δ +
          (Real.pi / (freeSpaceWavelength (3e8) (3e10) * 4)) * (x - xRef) ^ 2 +
          (Real.pi / freeSpaceWavelength (3e8) (3e10)) *
            (|xRef - ![9.9, 10.1] m| ^ 3 / (4 : ℝ) ^ 3) * |x - xRef|) ^ 2 := by
  have hp := simParams_pos
  exact twoStagePlacement_step_incrementalGain_sub_max_le_of_near 3 3 (by norm_num) (by norm_num)
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 0 10 simXTilde k hk (simPlacement_near k hk)

/-- Global `channelNormSq` vs. `totalIncrementalGain` approximation bound on the simulation
configuration (`N = 3`, `M = 2`, `Ztilde = 3`, `c = 3e8`, `fc = 30e9`, `neff = 1.5`, `d = 4`,
`xf = 0`, `xCenter = 10`, `xTilde = ![9.9, 10.1]`) with spread radius `R = 1 / 150 + 5 / 10000`. -/
theorem twoStagePlacement_sim_channelNormSq_bound :
    let x := twoStagePlacement 3 3 (3e8) (3e10) (3 / 2) 4 0 10 ![9.9, 10.1] (3 - 1)
    |channelNormSq (3e8) (3e10) (3 / 2) 4 0 x ![9.9, 10.1] -
      totalIncrementalGain
        (fun m ↦ cumulativeApproxChannel (3e8) (3e10) (3 / 2) 4 0 10 (placementOrder 3) x
          (![9.9, 10.1] m) (3 - 1))
        (fun m ↦ approxPathLoss (3e8) (3e10) 4 10 (![9.9, 10.1] m))
        (fun m ↦ channelPhaseDelay (3e8) (3e10) (3 / 2) 4 0
          (x (placementOrder 3 ⟨3 - 1, by omega⟩)) (![9.9, 10.1] m))| ≤
      2 * (2 : ℝ) * (3 : ℝ) ^ 2 * pathLossConst (3e8) (3e10) *
        (1 / 150 + 5 / 10000) / (4 : ℝ) ^ 3 := by
  have hp := simParams_pos
  exact twoStagePlacement_channelNormSq_sub_totalIncrementalGain_le 3 3 (by omega) hp.1 hp.2.1
    hp.2.2.2 (3 / 2) 0 10 simXTilde twoStagePlacement_sim_spread

/-- Joint intended-domain non-vacuity witness on a multi-antenna pinching-antenna system (`N = 3`,
`M = 2`, `Ztilde = 3`, `c = 3e8`, `fc = 30e9`, `neff = 1.5`, `d = 4`, `xf = 0`, `xe = 20`,
`xCenter = 10`, `xTilde = ![9.9, 10.1]`): the two-stage placement simultaneously satisfies full
waveguide feasibility `IsFeasiblePlacement`, global inverse-path-loss optimality of the central
antenna, sub-millimeter alignment, unified `mergeSortWithCount` + sliding-window complexity,
step-wise incremental gain bounds, and global `channelNormSq` approximation. -/
theorem exists_intended_domain_pas_witness :
    ∃ (N M Ztilde : ℕ) (c fc neff d xf xe xCenter : ℝ) (xTilde : Fin M → ℝ),
      0 < N ∧ 0 < M ∧ 0 < Ztilde ∧ 0 < c ∧ 0 < fc ∧ 1 ≤ neff ∧ 0 < d ∧ xf < xe ∧
      let x := twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1)
      IsFeasiblePlacement (freeSpaceWavelength c fc) xf xe x ∧
      (∃ hN : 0 < N, x ⟨centerIndex N, centerIndex_lt hN⟩ = xCenter ∧
        IsMaxOn (pathLossObjective d xTilde) Set.univ (x ⟨centerIndex N, centerIndex_lt hN⟩)) ∧
      (∀ n : Fin N, |x n - (xCenter + ((n.1 : ℝ) - (centerIndex N : ℝ)) *
        guidedWavelength c fc neff)| ≤ 5 / 10000) ∧
      (∑ j : Fin (N - 1),
        let sorted := mergeSortWithCount coordLe (taggedCandidates
          (stepCandidateSets Ztilde c fc neff d xf xCenter xTilde ⟨j.1 + 1, by omega⟩
            (Nat.succ_pos j.1)
            (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde j.1)))
        sorted.2 + slidingWindowSteps sorted.1) ≤
        (N - 1) * (M * Ztilde * Nat.clog 2 (M * Ztilde) + 2 * M * Ztilde) ∧
      (∀ (k : Fin N) (hk : 0 < k.1),
        let P := twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde
        let n := placementOrder N k
        let xRef := refBoundary (freeSpaceWavelength c fc) N
          (P (k.1 - 1) (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
        let hPrev : Fin M → ℂ := fun m ↦
          cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N) (P (k.1 - 1))
            (xTilde m) k.1
        let l : Fin M → ℝ := fun m ↦ approxPathLoss c fc d xCenter (xTilde m)
        let xk := P k.1 n
        let S := slidingWindowSelectList (mergeSortWithCount coordLe (taggedCandidates
          (stepCandidateSets Ztilde c fc neff d xf xCenter xTilde k hk (P (k.1 - 1))))).1
        let δ := finsetSpan S / 2
        ∑ m : Fin M, (‖hPrev m‖ + l m) ^ 2 -
          totalIncrementalGain hPrev l (fun m ↦ channelPhaseDelay c fc neff d xf xk (xTilde m)) ≤
          ∑ m : Fin M, ‖hPrev m‖ * l m *
            (|phaseDerivApprox c fc neff d xRef (xTilde m)| * δ +
              (Real.pi / (freeSpaceWavelength c fc * d)) * (xk - xRef) ^ 2 +
              (Real.pi / freeSpaceWavelength c fc) * (|xRef - xTilde m| ^ 3 / d ^ 3) *
                |xk - xRef|) ^ 2) ∧
      (∀ hN : 0 < N,
        |channelNormSq c fc neff d xf x xTilde -
          totalIncrementalGain
            (fun m ↦ cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N) x
              (xTilde m) (N - 1))
            (fun m ↦ approxPathLoss c fc d xCenter (xTilde m))
            (fun m ↦ channelPhaseDelay c fc neff d xf
              (x (placementOrder N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)) (xTilde m))| ≤
          2 * (M : ℝ) * (N : ℝ) ^ 2 * pathLossConst c fc *
            (guidedWavelength c fc neff + 5 / 10000) / d ^ 3) := by
  refine ⟨3, 2, 3, 3e8, 3e10, 3 / 2, 4, 0, 20, 10, ![9.9, 10.1],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  dsimp only
  have hb0 := twoStagePlacement_sim_bound ⟨0, by omega⟩
  have hb2 := twoStagePlacement_sim_bound ⟨2, by omega⟩
  change |twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde 2 ⟨0, by omega⟩ -
      (10 + (((0 : ℕ) : ℝ) - 1) * guidedWavelength simC simFc simNeff)| ≤ 5 / 10000 at hb0
  change |twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde 2 ⟨2, by omega⟩ -
      (10 + (((2 : ℕ) : ℝ) - 1) * guidedWavelength simC simFc simNeff)| ≤ 5 / 10000 at hb2
  rw [simLambdaG_eq] at hb0 hb2
  push_cast at hb0 hb2
  have hxf : (0 : ℝ) ≤ twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde
      (3 - 1) ⟨0, by omega⟩ := by
    have h1 := (abs_le.mp hb0).1
    change (0 : ℝ) ≤ twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde 2 0
    linarith
  have hxe : twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde
      (3 - 1) ⟨3 - 1, by omega⟩ ≤ 20 := by
    have h2 := (abs_le.mp hb2).2
    change twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde 2 2 ≤ 20
    linarith
  change IsFeasiblePlacement (freeSpaceWavelength simC simFc) 0 20
    (twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde (3 - 1)) ∧ _
  have hp := simParams_pos
  refine ⟨twoStagePlacement_feasible_of_near 3 3 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    (by norm_num) (by norm_num) (by norm_num) 0 20 10 simXTilde hxf hxe simPlacement_near,
    ⟨by omega,
      twoStagePlacement_center 3 3 simC simFc simNeff simD 0 10 simXTilde (by omega) (3 - 1), ?_⟩,
    fun n ↦ ?_,
    twoStagePlacement_total_complexity 3 3 simC simFc simNeff simD 0 10 simXTilde,
    twoStagePlacement_sim_step_gain_bound, ?_⟩
  · change IsMaxOn (pathLossObjective simD simXTilde) Set.univ
      (twoStagePlacement 3 3 simC simFc simNeff simD 0 10 simXTilde (3 - 1)
        ⟨centerIndex 3, centerIndex_lt (by omega)⟩)
    rw [twoStagePlacement_center 3 3 simC simFc simNeff simD 0 10 simXTilde (by omega) (3 - 1)]
    have hWidth : (101 / 10 : ℝ) - 99 / 10 < simD / Real.sqrt 3 := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : Real.sqrt 3 < 20 :=
        (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
      rw [simD_def]; linarith
    have hprop := simXTilde_props
    exact (isMaxOn_pathLossObjective_center (by norm_num : 0 < 2) hp.2.2.2
      (a := 99 / 10) (b := 101 / 10) (by norm_num) hprop.1 hWidth hprop.2).1
  · have hc3 : (centerIndex 3 : ℝ) = 1 := by rw [centerIndex_def]; norm_num
    rw [hc3]; exact twoStagePlacement_sim_bound n
  · intro _
    rw [show guidedWavelength (3e8) (3e10) (3 / 2) = 1 / 150 from simLambdaG_eq]
    exact twoStagePlacement_sim_channelNormSq_bound

end Papers.arxiv_2509_02166
