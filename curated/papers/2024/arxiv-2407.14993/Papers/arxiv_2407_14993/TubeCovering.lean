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

public import Papers.arxiv_2407_14993.PulseOde

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Ball Invariance, Multi-Pulse Additivity, and Grid Tube Covering

This module proves exact outside-ball linearity, superlinear boundary ball-invariance, multi-pulse
trajectory additivity over pairwise `2r`-separated centers, and uniform codimension-one grid tube
covering of `unitCube d` for single-pulse and multi-pulse ODE flows (`arXiv:2407.14993v1`).

## Main declarations

* `odeFlow_pulse_eq_linear_of_notMem_ball`: exact outside-ball linearity of `pulseField` flows.
* `pulseBallInvConst`, `pulseBallInvConst_pos`, `pulse_mem_ball_iff`: dimension- and
  smoothness-dependent scale constant and exact ball-invariance equivalence via superlinear boundary
  decay of `stdKernel`.
* `odeFlow_pulseSum_sub_eq_sum`: exact multi-pulse trajectory displacement additivity for pairwise
  `2r`-separated centers.
* `pulseGridEquiv`, `pulseCoveringGrid`, `pulseCoveringGrid_def`, `pulseCoveringGrid_ofLp_zero`,
  `deleteCoordProj_pulseCoveringGrid_ofLp`, `card_pulseCoveringGrid_proj_ball_le`: uniform
  codimension-one initial grid on `{-2} × [-2, 3]^{d - 1}` and projected-ball counting bound.
* `exists_grid_tube_covering_pulseSum`, `exists_grid_tube_covering`: multi-pulse and single-pulse
  uniform grid `δ`-tube covering of `unitCube d` (Lemma A.12).

## Source correspondence

* Lemma A.12 (`\label{lem:snake:lower:Covering}`, `sec_app_kernel.tex`) —
  `pulseCoveringGrid`, `exists_grid_tube_covering`.
* Multi-pulse trajectory additivity, projected-ball grid count, and multi-pulse tube covering
  (`sec_app_snake.tex`) — `odeFlow_pulse_eq_linear_of_notMem_ball`, `pulse_mem_ball_iff`,
  `odeFlow_pulseSum_sub_eq_sum`, `card_pulseCoveringGrid_proj_ball_le`,
  `exists_grid_tube_covering_pulseSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

/-! ### Outside-ball linearity, superlinear ball-invariance, and multi-pulse additivity -/

private lemma cast_succAbove_ne {d : ℕ} (hd0 : 0 < d) (i : Fin d) (j : Fin (d - 1)) :
    ((i.cast (Nat.sub_add_cancel hd0).symm).succAbove j).cast (Nat.sub_add_cancel hd0) ≠ i := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_cast] at hv
  exact (Fin.succAbove_ne _ j) (Fin.ext hv)

private lemma deleteCoordProj_zero_linear_drift {d : ℕ} (hd0 : 0 < d)
    (x z : EuclideanSpace ℝ (Fin d)) (b s : ℝ) :
    deleteCoordProj ⟨0, hd0⟩ (x + s • (b • basisVec ⟨0, hd0⟩) - z) =
      deleteCoordProj ⟨0, hd0⟩ (x - z) := by
  have hb0 : deleteCoordProj ⟨0, hd0⟩ (basisVec ⟨0, hd0⟩) = 0 := by
    ext k; rw [deleteCoordProj_ofLp, PiLp.zero_apply, basisVec_ofLp, ite_eq_right_iff]
    exact fun h ↦ False.elim (cast_succAbove_ne hd0 ⟨0, hd0⟩ k h)
  rw [show x + s • (b • basisVec ⟨0, hd0⟩) - z = (x - z) + (s * b) • basisVec ⟨0, hd0⟩ by
    rw [smul_smul]; abel, deleteCoordProj_add, deleteCoordProj_smul, hb0, smul_zero, add_zero]

private lemma linear_drift_norm_sq {d : ℕ} (hd0 : 0 < d) {b : ℝ} (hb : b ≠ 0)
    (x z : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ‖x + s • (b • basisVec ⟨0, hd0⟩) - z‖ ^ 2 =
      b ^ 2 * (s - coordProj ⟨0, hd0⟩ (z - x) / b) ^ 2 +
        ‖deleteCoordProj ⟨0, hd0⟩ (x - z)‖ ^ 2 := by
  rw [norm_sq_eq_coordProj_sq_add_deleteCoordProj_sq ⟨0, hd0⟩,
    deleteCoordProj_zero_linear_drift hd0 x z b s]
  have hc : coordProj ⟨0, hd0⟩ (x + s • (b • basisVec ⟨0, hd0⟩) - z) =
      b * (s - coordProj ⟨0, hd0⟩ (z - x) / b) := by
    simp only [coordProj_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, basisVec_ofLp,
      ↓reduceIte, smul_eq_mul, mul_one]; field_simp [hb]; ring
  rw [hc]; ring

private lemma rpow_inv_mul_rpow_le {β a b r : ℝ} (hβ : 0 < β) (ha : 0 < a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hr_le : r ≤ a ^ (-(1 / β)) * b ^ (1 / β)) : r ^ β ≤ a⁻¹ * b := by
  have h1 := Real.rpow_le_rpow hr hr_le hβ.le
  rwa [Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb _),
    ← Real.rpow_mul ha.le, neg_mul, one_div_mul_cancel hβ.ne', Real.rpow_neg_one,
    ← Real.rpow_mul hb, one_div_mul_cancel hβ.ne', Real.rpow_one] at h1

private lemma disjoint_balls_of_two_mul_le {ι α : Type*} [PseudoMetricSpace α] {r : ℝ}
    {z : ι → α} (hsep : Pairwise fun i j ↦ 2 * r ≤ dist (z i) (z j)) :
    Pairwise fun i j ↦ Disjoint (Metric.ball (z i) r) (Metric.ball (z j) r) :=
  fun i j hij ↦ Set.disjoint_left.mpr fun y hyi hyj ↦ by
    have htri := dist_triangle (z i) y (z j)
    rw [Metric.mem_ball] at hyi hyj; rw [dist_comm] at hyi; linarith [hsep hij]

private lemma prod_rpow_bound_le_one {β K Lβ r b : ℝ} (hβ : 0 < β) (hK : 0 < K) (hLβ : 0 < Lβ)
    (hr : 0 < r) (hb : 0 < b) (hr_le : r ≤ K ^ (-(1 / β)) * (b / Lβ) ^ (1 / β)) :
    Lβ * r ^ β / b * K ≤ 1 := by
  have hrpow := rpow_inv_mul_rpow_le hβ hK (div_pos hb hLβ).le hr.le hr_le
  calc Lβ * r ^ β / b * K = (Lβ / b * K) * r ^ β := by ring
    _ ≤ (Lβ / b * K) * (K⁻¹ * (b / Lβ)) := mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = 1 := by field_simp [hb.ne', hLβ.ne', hK.ne']

/-- Exact outside-ball linearity: if both the initial state `x` and the unperturbed point
`x + t • (b • e_1)` lie outside `Metric.ball z r` (`0 < r`, `0 < b`), then
`odeFlow (pulseField hd β Lβ r b z) x t = x + t • (b • e_1)`. -/
theorem odeFlow_pulse_eq_linear_of_notMem_ball {d : ℕ} (hd : 2 ≤ d) (β Lβ : ℝ)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) {z x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ Metric.ball z r) {t : ℝ}
    (ht : x + t • (b • basisVec ⟨0, by omega⟩) ∉ Metric.ball z r) :
    odeFlow (pulseField hd β Lβ r b z) x t = x + t • (b • basisVec ⟨0, by omega⟩) := by
  let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd; let f := pulseField hd β Lβ r b z
  let L : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x + s • (b • basisVec ⟨0, hd0⟩)
  let tz := coordProj ⟨0, hd0⟩ (z - x) / b; have hL_norm_sq := linear_drift_norm_sq hd0 hb.ne' x z
  have hsame_side {τ : ℝ} (hτ : L τ ∉ Metric.ball z r) (hsign : 0 ≤ (0 - tz) * (τ - tz)) :
      odeFlow f x τ = L τ := by
    rcases exists_lipschitzWith_pulseField hd β Lβ r b z with ⟨K, hK⟩
    have hout_seg : ∀ s ∈ Set.uIcc 0 τ, L s ∉ Metric.ball z r := fun s hs ↦ by
      have hmin_sq : min ((0 - tz) ^ 2) ((τ - tz) ^ 2) ≤ (s - tz) ^ 2 := by
        rcases le_total 0 τ with h0τ | hτ0
        · rw [Set.uIcc_of_le h0τ] at hs; rcases lt_or_ge 0 tz with _ | htz0
          · have hτ_le := sub_nonpos.mp (nonpos_of_mul_nonneg_right hsign (by linarith))
            exact (min_le_right _ _).trans (by nlinarith [hs.1, hs.2, hτ_le])
          · exact (min_le_left _ _).trans (by nlinarith [hs.1, htz0])
        · rw [Set.uIcc_of_ge hτ0] at hs; rcases le_or_gt 0 tz with h0tz | _
          · exact (min_le_left _ _).trans (by nlinarith [hs.2, h0tz])
          · have htz_le := sub_nonneg.mp (nonneg_of_mul_nonneg_right hsign (by linarith))
            exact (min_le_right _ _).trans (by nlinarith [hs.1, hs.2, htz_le])
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx hτ ⊢
      have h0_sq : r ^ 2 ≤ ‖L 0 - z‖ ^ 2 := by
        simp only [L, zero_smul, add_zero]; nlinarith [norm_nonneg (x - z)]
      have hτ_sq : r ^ 2 ≤ ‖L τ - z‖ ^ 2 := by nlinarith [norm_nonneg (L τ - z)]
      have hs_sq : r ^ 2 ≤ ‖L s - z‖ ^ 2 := by
        rw [hL_norm_sq] at h0_sq hτ_sq ⊢
        rcases min_cases ((0 - tz) ^ 2) ((τ - tz) ^ 2) with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;>
          (rw [hEq] at hmin_sq; nlinarith [sq_pos_of_pos hb])
      nlinarith [norm_nonneg (L s - z)]
    have hf_on_L : ∀ s ∈ Set.uIcc 0 τ, f (L s) = b • basisVec ⟨0, hd0⟩ := fun s hs ↦ by
      simp [f, pulseField_apply, pulseProto_eq_zero_of_notMem_ball β hr (hout_seg s hs)]
    have hL_deriv (s : ℝ) : HasDerivAt L (b • basisVec ⟨0, hd0⟩) s := by
      simpa [L] using ((hasDerivAt_id s).smul_const (b • basisVec ⟨0, hd0⟩)).const_add x
    have hL_cont : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    rcases le_total 0 τ with h0τ | hτ0
    · exact ODE_solution_unique (v := fun _ y ↦ f y) (K := K) (f := odeFlow f x) (g := L)
        (a := 0) (b := τ) (fun _ ↦ hK) (continuous_odeFlow_apply f x).continuousOn
        (fun s _ ↦ (hasDerivAt_odeFlow ⟨K, hK⟩ x s).hasDerivWithinAt) hL_cont.continuousOn
        (fun s hs ↦ by rw [hf_on_L s (by rw [Set.uIcc_of_le h0τ]; exact Set.Ico_subset_Icc_self hs)]
                       exact (hL_deriv s).hasDerivWithinAt)
        (by simp [L]) (Set.right_mem_Icc.mpr h0τ)
    · exact ODE_solution_unique_of_mem_Icc_left (v := fun _ y ↦ f y) (s := fun _ ↦ Set.univ)
        (K := K) (f := odeFlow f x) (g := L) (a := τ) (b := 0) (fun _ _ ↦ hK.lipschitzOnWith)
        (continuous_odeFlow_apply f x).continuousOn
        (fun s _ ↦ (hasDerivAt_odeFlow ⟨K, hK⟩ x s).hasDerivWithinAt) (fun _ _ ↦ trivial)
        hL_cont.continuousOn
        (fun s hs ↦ by rw [hf_on_L s (by rw [Set.uIcc_of_ge hτ0]; exact Set.Ioc_subset_Icc_self hs)]
                       exact (hL_deriv s).hasDerivWithinAt)
        (fun _ _ ↦ trivial) (by simp [L]) (Set.left_mem_Icc.mpr hτ0)
  by_cases hsign : 0 ≤ (0 - tz) * (t - tz)
  · exact hsame_side ht hsign
  · let t' := 2 * tz - t
    have ht'_not : L t' ∉ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at ht ⊢
      have hsq : ‖L t' - z‖ ^ 2 = ‖L t - z‖ ^ 2 := by rw [hL_norm_sq, hL_norm_sq]; dsimp [t']; ring
      linarith [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
    have hu_t' := hsame_side ht'_not (by dsimp [t']; nlinarith)
    ext k; by_cases hk0 : k = ⟨0, hd0⟩
    · subst hk0; simp [odeFlow_pulseField_ofLp_zero, basisVec_ofLp, mul_comm]
    · have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      have hsymm := odeFlow_pulseField_symm hd β Lβ r hb.ne' z x (t - tz) hk1
      change (odeFlow f x t).ofLp k = (L t).ofLp k
      rw [show coordProj ⟨0, by omega⟩ (z - x) / b = tz from rfl,
        show tz + (t - tz) = t by ring, show tz - (t - tz) = t' by dsimp [t']; ring, hu_t'] at hsymm
      simpa [L, basisVec_ofLp, hk0] using hsymm

private lemma stdKernel_le_of_one_sub_sq_le {u η : ℝ} (hη : 0 < η) (hu : 1 - u ^ 2 ≤ η) :
    stdKernel u ≤ η := by
  by_cases hmem : u ∈ Set.Ioo (-1 : ℝ) 1
  · rw [stdKernel_eq_ite]; simp only [hmem, ↓reduceIte]
    have ht_pos : 0 < 1 - u ^ 2 := by nlinarith [hmem.1, hmem.2]
    calc Real.exp (-(1 - u ^ 2)⁻¹) = (Real.exp ((1 - u ^ 2)⁻¹))⁻¹ := Real.exp_neg _
      _ ≤ ((1 - u ^ 2)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr ht_pos)
          ((lt_add_one _).le.trans (Real.add_one_le_exp _))
      _ = 1 - u ^ 2 := inv_inv _
      _ ≤ η := hu
  · rw [stdKernel_eq_ite]; simp only [hmem, ↓reduceIte]; exact hη.le

private lemma deriv_pulseKernel_nonneg_of_nonpos (d : ℕ) (β : ℝ) {w : ℝ} (hw : w ≤ 0) :
    0 ≤ deriv (pulseKernel d β) w := by
  rcases eq_or_lt_of_le hw with rfl | hlt
  · have hodd := deriv_pulseKernel_neg d β 0; rw [neg_zero] at hodd; linarith
  · let g : ℝ → ℝ := fun s ↦ pulseKernel d β (min 0 s)
    have hg_mono : Monotone g := fun a b hab ↦ by
      dsimp [g]; rw [← (isSymmetricKernel_pulseKernel d β).apply_neg (min 0 a),
        ← (isSymmetricKernel_pulseKernel d β).apply_neg (min 0 b)]
      exact (isMonotoneKernel_pulseKernel d β).mono (neg_nonneg.mpr (min_le_left 0 b))
        (neg_le_neg (min_le_min (le_refl (0 : ℝ)) hab))
    have hev : pulseKernel d β =ᶠ[𝓝 w] g := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs; dsimp [g]; rw [min_eq_right hs.le]
    rw [hev.deriv_eq]; exact hg_mono.deriv_nonneg

private lemma hasCompactSupport_deriv_pulseKernel (d : ℕ) (β : ℝ) :
    HasCompactSupport (deriv (pulseKernel d β)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) ?_
  intro x hx; rw [Function.mem_support] at hx; by_contra hx_not
  have hev : pulseKernel d β =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx_not] with y hy
    exact by_contra fun hy_ne ↦ hy
      (Set.Ioo_subset_Icc_self ((support_pulseKernel d β) ▸ Function.mem_support.mpr hy_ne))
  exact hx (by rw [hev.deriv_eq, deriv_const])

private def pulseDecayBound (d : ℕ) (β : ℝ) : ℝ :=
  have hcd : ContDiff ℝ ∞ (deriv (pulseKernel d β)) := (contDiff_pulseKernel d β).deriv' (n := ∞)
  let K' := max (Classical.choose
    ((hasCompactSupport_deriv_pulseKernel d β).exists_bound_of_continuous hcd.continuous)) 1
  max (pulseKernel d β 0 / stdKernel 0 * K') 1

private lemma pulseDecayBound_pos (d : ℕ) (β : ℝ) : 0 < pulseDecayBound d β :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ _)

private lemma abs_pulseProto_le_decay_mul {d : ℕ} (β : ℝ) {w : EuclideanSpace ℝ (Fin d)}
    {η : ℝ} (hη : 0 < η) (hw : 1 - ‖w‖ ^ 2 ≤ η) :
    |pulseProto d β w| ≤ pulseDecayBound d β * η := by
  by_cases hd : 0 < d
  · rw [pulseProto_def, dite_eq_left_of_eq_true (eq_true hd), abs_mul]
    have hscale_nn : 0 ≤ pulseKernel d β 0 / stdKernel 0 :=
      div_nonneg ((isNonnegKernel_pulseKernel d β).nonneg 0) stdKernel_zero_pos.le
    have hK_le : |pulseKernel d β ‖w‖| ≤ (pulseKernel d β 0 / stdKernel 0) * η := by
      rw [abs_of_nonneg ((isNonnegKernel_pulseKernel d β).nonneg ‖w‖), pulseKernel_eq_mul_stdKernel]
      exact mul_le_mul_of_nonneg_left (stdKernel_le_of_one_sub_sq_le hη hw) hscale_nn
    have hcd : ContDiff ℝ ∞ (deriv (pulseKernel d β)) := (contDiff_pulseKernel d β).deriv' (n := ∞)
    let K' := max (Classical.choose
      ((hasCompactSupport_deriv_pulseKernel d β).exists_bound_of_continuous hcd.continuous)) 1
    have hK'_le : |deriv (pulseKernel d β) (w.ofLp ⟨0, hd⟩)| ≤ K' := by
      have hb := Classical.choose_spec
        ((hasCompactSupport_deriv_pulseKernel d β).exists_bound_of_continuous hcd.continuous)
        (w.ofLp ⟨0, hd⟩)
      rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)
    calc _ ≤ ((pulseKernel d β 0 / stdKernel 0) * η) * K' :=
          mul_le_mul hK_le hK'_le (abs_nonneg _) (mul_nonneg hscale_nn hη.le)
      _ = (pulseKernel d β 0 / stdKernel 0 * K') * η := by ring
      _ ≤ pulseDecayBound d β * η := mul_le_mul_of_nonneg_right (le_max_left _ _) hη.le
  · rw [pulseProto_def, dite_eq_right_of_eq_false (eq_false hd), abs_zero]
    exact mul_nonneg (pulseDecayBound_pos d β).le hη.le

/-- Dimension- and smoothness-dependent scale constant `c_{d, β} > 0` ensuring exact ball
invariance of `pulseField` when `r ≤ pulseBallInvConst d β * (b / Lβ) ^ (1 / β)`. -/
def pulseBallInvConst (d : ℕ) (β : ℝ) : ℝ := (4 * pulseDecayBound d β) ^ (-(1 / β))

/-- Positivity of `pulseBallInvConst d β`. -/
lemma pulseBallInvConst_pos (d : ℕ) (β : ℝ) : 0 < pulseBallInvConst d β := by
  have hp := pulseDecayBound_pos d β; rw [pulseBallInvConst]; positivity

private lemma pulse_mem_ball_left {d : ℕ} (hd : 2 ≤ d) {β Lβ r b : ℝ}
    (_hβ : 0 < β) (hLβ : 0 < Lβ) (hr : 0 < r) (hb : 0 < b)
    {z x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Metric.ball z r)
    (hcoeff_le : Lβ * r ^ β / b * pulseDecayBound d β ≤ 1 / 4)
    {s : ℝ} (hs_tz : s ≤ coordProj ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ (z - x) / b)
    (hLs_in : x + s • (b • basisVec ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) ∈ Metric.ball z r) :
    odeFlow (pulseField hd β Lβ r b z) x s ∈ Metric.ball z r := by
  let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd; let i0 : Fin d := ⟨0, hd0⟩
  let i1 : Fin d := ⟨1, by omega⟩; have h10 : i1 ≠ i0 := fun h ↦ by cases Fin.mk.inj h
  let f := pulseField hd β Lβ r b z
  let L : ℝ → EuclideanSpace ℝ (Fin d) := fun σ ↦ x + σ • (b • basisVec i0)
  let tz := coordProj i0 (z - x) / b; have hL_norm_sq := linear_drift_norm_sq hd0 hb.ne' x z
  have hLs_norm : ‖L s - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hLs_in
  have hperp_lt : ‖deleteCoordProj i0 (x - z)‖ ^ 2 < r ^ 2 := by
    have hle := norm_deleteCoordProj_le i0 (L s - z)
    rw [deleteCoordProj_zero_linear_drift hd0 x z b s] at hle
    nlinarith [norm_nonneg (deleteCoordProj i0 (x - z)), norm_nonneg (L s - z)]
  let τ₀ := Real.sqrt (r ^ 2 - ‖deleteCoordProj i0 (x - z)‖ ^ 2) / b
  have hτ₀_pos : 0 < τ₀ := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hperp_lt)) hb
  have hτ₀_le : τ₀ ≤ r / b :=
    div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hr.le, sub_le_self _ (sq_nonneg _)⟩) hb.le
  have hbτ_sq : (b * τ₀) ^ 2 = r ^ 2 - ‖deleteCoordProj i0 (x - z)‖ ^ 2 := by
    dsimp [τ₀]; rw [mul_div_cancel₀ _ hb.ne', Real.sq_sqrt (sub_pos.mpr hperp_lt).le]
  let tin := tz - τ₀
  have htin_lt_s : tin < s := by
    have hLs_sq : ‖L s - z‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (L s - z)]
    rw [hL_norm_sq s] at hLs_sq
    have htzs := (mul_lt_mul_iff_right₀ hb).mp
      (lt_of_pow_lt_pow_left₀ 2 (mul_pos hb hτ₀_pos).le (by nlinarith : (b * (tz - s)) ^ 2 < _))
    dsimp [tin]; linarith
  have hL_tin_out : L tin ∉ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm, not_lt]
    have hsq : ‖L tin - z‖ ^ 2 = r ^ 2 := by
      rw [hL_norm_sq tin, show tin - tz = -τ₀ by dsimp [tin]; ring]
      nlinarith [show b ^ 2 * (-τ₀) ^ 2 = (b * τ₀) ^ 2 by ring, hbτ_sq]
    exact ((sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq).ge
  have hu_tin : odeFlow f x tin = L tin :=
    odeFlow_pulse_eq_linear_of_notMem_ball hd β Lβ hr hb hx hL_tin_out
  let w : ℝ → EuclideanSpace ℝ (Fin d) := fun σ ↦ r⁻¹ • (odeFlow f x σ - z)
  let w₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun σ ↦ r⁻¹ • (L σ - z)
  let y₁ : ℝ := r⁻¹ * (x.ofLp i1 - z.ofLp i1)
  have hw₁_tin : (w tin).ofLp i1 = y₁ := by simp [w, hu_tin, L, y₁, basisVec_ofLp, h10]
  have hw₁_deriv (σ : ℝ) : HasDerivAt (fun τ ↦ (w τ).ofLp i1)
      (r⁻¹ * (Lβ * r ^ β * pulseProto d β (w σ))) σ := by
    have hu1_d := (EuclideanSpace.proj (𝕜 := ℝ) i1).hasFDerivAt.comp_hasDerivAt σ
      (hasDerivAt_odeFlow (exists_lipschitzWith_pulseField hd β Lβ r b z) x σ)
    rw [show (EuclideanSpace.proj (𝕜 := ℝ) i1) (f (odeFlow f x σ)) =
        Lβ * r ^ β * pulseProto d β (w σ) by
      change (f (odeFlow f x σ)).ofLp i1 = _; simp [f, w, pulseField_apply, basisVec_ofLp, i1]]
      at hu1_d
    simpa [w] using (hu1_d.sub_const (z.ofLp i1)).const_mul r⁻¹
  have hw₁_mono : MonotoneOn (fun τ ↦ (w τ).ofLp i1) (Set.Iic tz) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic tz)
      (fun τ _ ↦ (hw₁_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hw₁_deriv τ).differentiableAt.differentiableWithinAt) fun τ hτ ↦ ?_
    rw [interior_Iic] at hτ; rw [(hw₁_deriv τ).deriv]
    have hw0_nonpos : (w τ).ofLp i0 ≤ 0 := by
      simp only [w, PiLp.smul_apply, PiLp.sub_apply, f, smul_eq_mul]
      rw [show (odeFlow (pulseField hd β Lβ r b z) x τ).ofLp i0 = x.ofLp i0 + b * τ from
          odeFlow_pulseField_ofLp_zero hd β Lβ r b z x τ,
        show x.ofLp i0 + b * τ - z.ofLp i0 = b * (τ - tz) by
          simp only [tz, coordProj_apply, PiLp.sub_apply]; field_simp [hb.ne']; ring]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hr).le
        (mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith [Set.mem_Iio.mp hτ]))
    have hp_nn : 0 ≤ pulseProto d β (w τ) := by
      rw [pulseProto_def, dite_eq_left_of_eq_true (eq_true hd0)]
      exact mul_nonneg ((isNonnegKernel_pulseKernel d β).nonneg _)
        (deriv_pulseKernel_nonneg_of_nonpos d β hw0_nonpos)
    exact mul_nonneg (inv_pos.mpr hr).le
      (mul_nonneg (mul_pos hLβ (Real.rpow_pos_of_pos hr β)).le hp_nn)
  have hy₁_le_ws : y₁ ≤ (w s).ofLp i1 :=
    hw₁_tin ▸ hw₁_mono (sub_le_self tz hτ₀_pos.le) hs_tz htin_lt_s.le
  have hnorm_w (σ : ℝ) : ‖w σ‖ ^ 2 - ((w σ).ofLp i1) ^ 2 = ‖w₀ σ‖ ^ 2 - y₁ ^ 2 := by
    rw [norm_sq_eq_coordProj_sq_add_deleteCoordProj_sq i1 (w σ),
      norm_sq_eq_coordProj_sq_add_deleteCoordProj_sq i1 (w₀ σ)]
    have hw₀_1 : coordProj i1 (w₀ σ) = y₁ := by
      simp [w₀, L, y₁, coordProj_apply, basisVec_ofLp, h10]
    have hdel_eq : deleteCoordProj i1 (w σ) = deleteCoordProj i1 (w₀ σ) := by
      ext j; rw [deleteCoordProj_ofLp, deleteCoordProj_ofLp]
      let idx : Fin d :=
        ((i1.cast (Nat.sub_add_cancel hd0).symm).succAbove j).cast (Nat.sub_add_cancel hd0)
      change (w σ).ofLp idx = (w₀ σ).ofLp idx
      have hidx_ne1 := cast_succAbove_ne hd0 i1 j; by_cases hidx0 : idx = i0
      · rw [hidx0]; simp [w, w₀, L, f, i0, odeFlow_pulseField_ofLp_zero, basisVec_ofLp, mul_comm]
      · have hge2 : 2 ≤ idx.1 := by
          by_contra hlt; exact (by omega : idx.1 = 0 ∨ idx.1 = 1).elim
            (fun h ↦ hidx0 (Fin.ext h)) (fun h ↦ hidx_ne1 (Fin.ext h))
        simp [w, w₀, L, f, odeFlow_pulseField_ofLp_ge_two hd β Lβ r b z x σ hge2,
          basisVec_ofLp, hidx0]
    rw [coordProj_apply, hw₀_1, hdel_eq]; ring
  have hw₀_mono_rev : ∀ σ ∈ Set.Icc tin s, ‖w₀ s‖ ^ 2 ≤ ‖w₀ σ‖ ^ 2 := fun σ hσ ↦ by
    simp only [w₀, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), mul_pow]
    rw [hL_norm_sq, hL_norm_sq]
    have hsq_le : (s - tz) ^ 2 ≤ (σ - tz) ^ 2 := by nlinarith [hσ.2, (hs_tz : s ≤ tz)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hsq_le (sq_nonneg b)) _) (sq_nonneg _)
  let η := 1 - ‖w₀ s‖ ^ 2
  have hη_pos : 0 < η := by
    have hw₀s_lt : ‖w₀ s‖ < 1 := by
      simp only [w₀, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      rwa [inv_mul_lt_iff₀ hr, mul_one]
    dsimp [η]; nlinarith [norm_nonneg (w₀ s)]
  have hy₁_abs_lt : |y₁| < 1 := by
    have hw₀s_lt : ‖w₀ s‖ < 1 := by nlinarith [norm_nonneg (w₀ s), hη_pos]
    rw [show |y₁| = |coordProj i1 (w₀ s)| by
      congr 1; simp [w₀, L, y₁, coordProj_apply, basisVec_ofLp, h10]]
    exact (abs_coordProj_le i1 (w₀ s)).trans_lt hw₀s_lt
  suffices hws_lt : ‖w s‖ ^ 2 < 1 by
    have hlt1 : ‖w s‖ < 1 := by nlinarith [norm_nonneg (w s)]
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at hlt1
    rw [inv_mul_lt_iff₀ hr, mul_one] at hlt1; simpa [Metric.mem_ball, dist_eq_norm] using hlt1
  by_cases hws_le_abs : (w s).ofLp i1 ≤ |y₁|
  · have habs : |(w s).ofLp i1| ≤ |y₁| :=
      abs_le.mpr ⟨(neg_abs_le y₁).trans hy₁_le_ws, hws_le_abs⟩
    have hsq_le : ((w s).ofLp i1) ^ 2 ≤ y₁ ^ 2 := by
      rwa [← sq_abs, ← sq_abs y₁, sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)]
    linarith [hnorm_w s, hη_pos]
  · have hws_gt_abs : |y₁| < (w s).ofLp i1 := not_le.mp hws_le_abs
    obtain ⟨σ₁, hσ₁_mem, hσ₁_eq⟩ := intermediate_value_Icc htin_lt_s.le
      (fun τ _ ↦ (hw₁_deriv τ).continuousAt.continuousWithinAt)
      ⟨by rw [hw₁_tin]; exact le_abs_self y₁, hws_gt_abs.le⟩
    have hη_bound_on : ∀ σ ∈ Set.Icc σ₁ s, 1 - ‖w σ‖ ^ 2 ≤ η := fun σ hσ ↦ by
      have hwσ_ge : |y₁| ≤ (w σ).ofLp i1 :=
        hσ₁_eq ▸ hw₁_mono (hσ.1.trans (hσ.2.trans hs_tz)) (hσ.2.trans hs_tz) hσ.1
      have hwσ_sq : y₁ ^ 2 ≤ ((w σ).ofLp i1) ^ 2 := by rw [← sq_abs y₁]; nlinarith [abs_nonneg y₁]
      dsimp [η]; linarith [hnorm_w σ, hw₀_mono_rev σ ⟨hσ₁_mem.1.trans hσ.1, hσ.2⟩]
    have hint_cont : Continuous fun τ ↦ r⁻¹ * (Lβ * r ^ β * pulseProto d β (w τ)) :=
      continuous_const.mul (continuous_const.mul ((contDiff_pulseProto d β).continuous.comp
        (((continuous_odeFlow_apply f x).sub continuous_const).const_smul r⁻¹)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hw₁_deriv τ)
      (hint_cont.intervalIntegrable σ₁ s)
    have hδ_le : (w s).ofLp i1 - |y₁| ≤ η / 4 := by
      rw [← hσ₁_eq, ← hftc]
      have hspan_σ : s - σ₁ ≤ r / b := by
        linarith [sub_le_sub (hs_tz : s ≤ tz) hσ₁_mem.1,
          show tz - tin = τ₀ by dsimp [tin]; ring, hτ₀_le]
      calc ∫ τ in σ₁..s, r⁻¹ * (Lβ * r ^ β * pulseProto d β (w τ))
          ≤ ∫ τ in σ₁..s, r⁻¹ * (Lβ * r ^ β * (pulseDecayBound d β * η)) := by
            refine intervalIntegral.integral_mono_on hσ₁_mem.2 (hint_cont.intervalIntegrable σ₁ s)
              intervalIntegrable_const fun τ hτ ↦ mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
                  (abs_pulseProto_le_decay_mul β hη_pos (hη_bound_on τ hτ))) (by positivity))
                (inv_pos.mpr hr).le
        _ = (s - σ₁) * (r⁻¹ * (Lβ * r ^ β * (pulseDecayBound d β * η))) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (r / b) * (r⁻¹ * (Lβ * r ^ β * (pulseDecayBound d β * η))) :=
            mul_le_mul_of_nonneg_right hspan_σ (by have := pulseDecayBound_pos d β; positivity)
        _ = (Lβ * r ^ β / b * pulseDecayBound d β) * η := by field_simp [hr.ne', hb.ne']
        _ ≤ η / 4 := by linarith [mul_le_mul_of_nonneg_right hcoeff_le hη_pos.le]
    let δw := (w s).ofLp i1 - |y₁|; have hδ_pos : 0 < δw := sub_pos.mpr hws_gt_abs
    have hsq_exp : ((w s).ofLp i1) ^ 2 = y₁ ^ 2 + 2 * |y₁| * δw + δw ^ 2 := by
      rw [show (w s).ofLp i1 = |y₁| + δw by dsimp [δw]; ring, ← sq_abs y₁]; ring
    have hnorm_ws : ‖w s‖ ^ 2 = (1 - η) + 2 * |y₁| * δw + δw ^ 2 := by
      have := hnorm_w s; dsimp [η]; linarith
    have hterm1 : 2 * |y₁| * δw < η / 2 := by nlinarith
    have hterm2 : δw ^ 2 ≤ η / 16 := by
      calc δw ^ 2 ≤ (η / 4) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le 2
        _ = η * (η / 16) := by ring
        _ ≤ 1 * (η / 16) := mul_le_mul_of_nonneg_right (sub_le_self 1 (sq_nonneg _)) (by positivity)
        _ = η / 16 := one_mul _
    rw [hnorm_ws]; linarith

/-- Exact ball-invariance equivalence: for `x ∉ Metric.ball z r` and
`r ≤ pulseBallInvConst d β * (b / Lβ) ^ (1 / β)` (`0 < β`, `0 < Lβ`, `0 < r`, `0 < b`), the
trajectory `odeFlow (pulseField hd β Lβ r b z) x t` lies in `Metric.ball z r` if and only if the
unperturbed point `x + t • (b • e_1)` lies in `Metric.ball z r`. -/
theorem pulse_mem_ball_iff {d : ℕ} (hd : 2 ≤ d) {β Lβ r b : ℝ}
    (hβ : 0 < β) (hLβ : 0 < Lβ) (hr : 0 < r) (hb : 0 < b)
    {z x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Metric.ball z r)
    (hr_le : r ≤ pulseBallInvConst d β * (b / Lβ) ^ (1 / β)) (t : ℝ) :
    odeFlow (pulseField hd β Lβ r b z) x t ∈ Metric.ball z r ↔
      x + t • (b • basisVec ⟨0, by omega⟩) ∈ Metric.ball z r := by
  let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd; let f := pulseField hd β Lβ r b z
  let L : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x + s • (b • basisVec ⟨0, hd0⟩)
  constructor
  · intro hu_in; by_contra hL_out
    exact hL_out ((odeFlow_pulse_eq_linear_of_notMem_ball hd β Lβ hr hb hx hL_out) ▸ hu_in)
  · intro hL_in
    have hcoeff_le : Lβ * r ^ β / b * pulseDecayBound d β ≤ 1 / 4 := by
      have h1 := prod_rpow_bound_le_one hβ (by linarith [pulseDecayBound_pos d β]) hLβ hr hb hr_le
      linarith
    let tz := coordProj ⟨0, hd0⟩ (z - x) / b
    rcases le_total t tz with httz | _
    · exact pulse_mem_ball_left hd hβ hLβ hr hb hx hcoeff_le httz hL_in
    · let t' := 2 * tz - t
      have hLt'_in : L t' ∈ Metric.ball z r := by
        have hLs_in : ‖L t - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hL_in
        have hsq_eq : ‖L t' - z‖ ^ 2 = ‖L t - z‖ ^ 2 := by
          rw [linear_drift_norm_sq hd0 hb.ne' x z, linear_drift_norm_sq hd0 hb.ne' x z]
          dsimp [t']; ring
        rwa [Metric.mem_ball, dist_eq_norm, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq]
      have hu_t'_in :=
        pulse_mem_ball_left hd hβ hLβ hr hb hx hcoeff_le (by dsimp [t']; linarith) hLt'_in
      rw [Metric.mem_ball, dist_eq_norm] at hu_t'_in ⊢
      have hsq_u : ‖odeFlow f x t - z‖ ^ 2 = ‖odeFlow f x t' - z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk0 : k = ⟨0, hd0⟩
        · subst hk0; simp only [PiLp.sub_apply, f, odeFlow_pulseField_ofLp_zero, Real.norm_eq_abs,
            sq_abs, t', tz, coordProj_apply]; field_simp [hb.ne']; ring
        · have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
          have hsymm := odeFlow_pulseField_symm hd β Lβ r hb.ne' z x (t - tz) hk1
          rw [show coordProj ⟨0, by omega⟩ (z - x) / b = tz from rfl,
            show tz + (t - tz) = t by ring, show tz - (t - tz) = t' by dsimp [t']; ring] at hsymm
          change ‖(odeFlow f x t).ofLp k - z.ofLp k‖ ^ 2 = ‖(odeFlow f x t').ofLp k - z.ofLp k‖ ^ 2
          rw [hsymm]
      rwa [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_u]

/-- Exact multi-pulse trajectory additivity: for pairwise `2r`-separated centers
`z : Fin J → ℝ^d`, `x ∉ Metric.ball (z j) r` for all `j`, and
`r ≤ pulseBallInvConst d β * (b / Lβ) ^ (1 / β)`, the displacement of `pulseSumField` from the
linear drift `x + t • (b • e_1)` equals the sum of the single-pulse displacements. -/
theorem odeFlow_pulseSum_sub_eq_sum {d J : ℕ} (hd : 2 ≤ d) {β Lβ r b : ℝ}
    (hβ : 0 < β) (hLβ : 0 < Lβ) (hr : 0 < r) (hb : 0 < b)
    {z : Fin J → EuclideanSpace ℝ (Fin d)} (hsep : Pairwise fun i j ↦ 2 * r ≤ dist (z i) (z j))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : Fin J, x ∉ Metric.ball (z j) r)
    (hr_le : r ≤ pulseBallInvConst d β * (b / Lβ) ^ (1 / β)) (t : ℝ) :
    odeFlow (pulseSumField hd β Lβ r b z) x t - (x + t • (b • basisVec ⟨0, by omega⟩)) =
      ∑ j : Fin J,
        (odeFlow (pulseField hd β Lβ r b (z j)) x t - (x + t • (b • basisVec ⟨0, by omega⟩))) := by
  let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd; let v₀ := b • basisVec ⟨0, hd0⟩
  let L : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x + s • v₀
  let u : Fin J → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun j s ↦ odeFlow (pulseField hd β Lβ r b (z j)) x s
  let U : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ L s + ∑ j : Fin J, (u j s - L s)
  have hdisj := disjoint_balls_of_two_mul_le hsep
  have hU_deriv : ∀ s : ℝ, HasDerivAt U (pulseSumField hd β Lβ r b z (U s)) s := fun s ↦ by
    have hL_d : HasDerivAt L v₀ s := by
      simpa [L] using ((hasDerivAt_id s).smul_const v₀).const_add x
    have hsum_d : HasDerivAt (fun τ ↦ ∑ j : Fin J, (u j τ - L τ))
        (∑ j : Fin J, (pulseField hd β Lβ r b (z j) (u j s) - v₀)) s :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_odeFlow (exists_lipschitzWith_pulseField hd β Lβ r b (z j)) x s).sub hL_d
    have hval_eq : v₀ + ∑ j : Fin J, (pulseField hd β Lβ r b (z j) (u j s) - v₀) =
        pulseSumField hd β Lβ r b z (U s) := by
      by_cases hex : ∃ j₀ : Fin J, L s ∈ Metric.ball (z j₀) r
      · rcases hex with ⟨j₀, hj₀⟩
        have hother : ∀ j ≠ j₀, L s ∉ Metric.ball (z j) r := fun j hj ↦
          Set.disjoint_left.mp (hdisj hj.symm) hj₀
        have hu_other : ∀ j ≠ j₀, u j s = L s := fun j hj ↦
          odeFlow_pulse_eq_linear_of_notMem_ball hd β Lβ hr hb (hx j) (hother j hj)
        have hU_eq : U s = u j₀ s := by
          dsimp [U]; rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [hu_other j hj, sub_self])
            (fun h ↦ False.elim (h (Finset.mem_univ j₀))), add_sub_cancel]
        have hu_j₀ := (pulse_mem_ball_iff hd hβ hLβ hr hb (hx j₀) hr_le s).mpr hj₀
        have hlhs : ∑ j : Fin J, (pulseField hd β Lβ r b (z j) (u j s) - v₀) =
            pulseField hd β Lβ r b (z j₀) (u j₀ s) - v₀ :=
          Finset.sum_eq_single j₀ (fun j _ hj ↦ by
            rw [hu_other j hj]
            simp [pulseField_apply, v₀, pulseProto_eq_zero_of_notMem_ball β hr (hother j hj)])
            (fun h ↦ False.elim (h (Finset.mem_univ j₀)))
        have hrhs : ∑ j : Fin J, Lβ * r ^ β * pulseProto d β (r⁻¹ • (u j₀ s - z j)) =
            Lβ * r ^ β * pulseProto d β (r⁻¹ • (u j₀ s - z j₀)) :=
          Finset.sum_eq_single j₀ (fun j _ hj ↦ by
            rw [pulseProto_eq_zero_of_notMem_ball β hr
              (Set.disjoint_left.mp (hdisj hj.symm) hu_j₀), mul_zero])
            (fun h ↦ False.elim (h (Finset.mem_univ j₀)))
        rw [hlhs, add_sub_cancel, hU_eq, pulseSumField_apply, hrhs, pulseField_apply]
      · push Not at hex
        have hu_all : ∀ j : Fin J, u j s = L s := fun j ↦
          odeFlow_pulse_eq_linear_of_notMem_ball hd β Lβ hr hb (hx j) (hex j)
        have hlhs : ∑ j : Fin J, (pulseField hd β Lβ r b (z j) (u j s) - v₀) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [hu_all j]
            simp [pulseField_apply, v₀, pulseProto_eq_zero_of_notMem_ball β hr (hex j)]
        have hrhs : ∑ j : Fin J, Lβ * r ^ β * pulseProto d β (r⁻¹ • (L s - z j)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [pulseProto_eq_zero_of_notMem_ball β hr (hex j), mul_zero]
        rw [hlhs, add_zero, show U s = L s by dsimp [U]; simp [hu_all],
          pulseSumField_apply, hrhs, zero_smul, zero_add]
    rw [← hval_eq]; exact hL_d.add hsum_d
  have heq := eq_odeFlow_of_hasDerivAt (exists_lipschitzWith_pulseSumField hd β Lβ r b z) hU_deriv
  rw [show U 0 = x by simp [U, L, u]] at heq
  have hpt := (congrFun heq t).symm; dsimp [U] at hpt; rw [hpt, add_sub_cancel_left]

/-! ### Uniform grid tube covering (Lemma A.12 — multi-pulse and single-pulse) -/

private def liftCoordZero {d : ℕ} (hd0 : 0 < d) (x₀ : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if hi : i.1 = 0 then x₀ else y.ofLp ⟨i.1 - 1, by omega⟩

private lemma liftCoordZero_ofLp_zero {d : ℕ} (hd0 : 0 < d) (x₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) : (liftCoordZero hd0 x₀ y).ofLp ⟨0, hd0⟩ = x₀ := by
  simp [liftCoordZero]

private lemma deleteCoordProj_liftCoordZero {d : ℕ} (hd0 : 0 < d) (x₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    deleteCoordProj ⟨0, hd0⟩ (liftCoordZero hd0 x₀ y) = y := by
  ext k; rw [deleteCoordProj_ofLp]
  let z0 : Fin (d - 1 + 1) := (⟨0, hd0⟩ : Fin d).cast (Nat.sub_add_cancel hd0).symm
  change (liftCoordZero hd0 x₀ y).ofLp ((z0.succAbove k).cast (Nat.sub_add_cancel hd0)) = y.ofLp k
  rw [show z0 = 0 from Fin.ext rfl, Fin.succAbove_zero]; simp [liftCoordZero]

private lemma norm_liftCoordZero_sub {d : ℕ} (hd0 : 0 < d) (x₀ : ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (d - 1))) :
    ‖liftCoordZero hd0 x₀ y₁ - liftCoordZero hd0 x₀ y₂‖ = ‖y₁ - y₂‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_coordProj_sq_add_deleteCoordProj_sq ⟨0, hd0⟩, coordProj_apply, PiLp.sub_apply,
    liftCoordZero_ofLp_zero, liftCoordZero_ofLp_zero, sub_self, zero_pow two_ne_zero, zero_add,
    deleteCoordProj_sub, deleteCoordProj_liftCoordZero, deleteCoordProj_liftCoordZero]

/-- Canonical equivalence indexing `(N + 1) ^ (d - 1)` grid points by multi-indices
`Fin (d - 1) → Fin (N + 1)`. -/
def pulseGridEquiv (d N : ℕ) : Fin ((N + 1) ^ (d - 1)) ≃ (Fin (d - 1) → Fin (N + 1)) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Uniform codimension-one grid of `(N + 1) ^ (d - 1)` initial conditions on
`{-2} × [-2, 3]^{d - 1}` (`\label{lem:snake:lower:Covering}`, `sec_app_kernel.tex`). -/
def pulseCoveringGrid (d N : ℕ) (j : Fin ((N + 1) ^ (d - 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    if hi : i.1 = 0 then -2 else -2 + 5 * ((pulseGridEquiv d N j ⟨i.1 - 1, by omega⟩ : ℕ) : ℝ) / N

lemma pulseCoveringGrid_def (d N : ℕ) (j : Fin ((N + 1) ^ (d - 1))) :
    pulseCoveringGrid d N j = WithLp.toLp 2 fun i : Fin d ↦
      if hi : i.1 = 0 then -2
      else -2 + 5 * ((pulseGridEquiv d N j ⟨i.1 - 1, by omega⟩ : ℕ) : ℝ) / N := by rfl

/-- Every point of `pulseCoveringGrid d N` has first coordinate `-2`. -/
@[simp, grind =] lemma pulseCoveringGrid_ofLp_zero {d : ℕ} (hd0 : 0 < d) (N : ℕ)
    (j : Fin ((N + 1) ^ (d - 1))) : (pulseCoveringGrid d N j).ofLp ⟨0, hd0⟩ = -2 := by
  simp [pulseCoveringGrid]

/-- Coordinate formula for `deleteCoordProj ⟨0, _⟩ (pulseCoveringGrid d N j)`. -/
lemma deleteCoordProj_pulseCoveringGrid_ofLp {d : ℕ} (hd0 : 0 < d) (N : ℕ)
    (j : Fin ((N + 1) ^ (d - 1))) (k : Fin (d - 1)) :
    (deleteCoordProj ⟨0, hd0⟩ (pulseCoveringGrid d N j)).ofLp k =
      -2 + 5 * ((pulseGridEquiv d N j k : ℕ) : ℝ) / N := by
  have heq : pulseCoveringGrid d N j = liftCoordZero hd0 (-2)
      (WithLp.toLp 2 fun m : Fin (d - 1) ↦ -2 + 5 * ((pulseGridEquiv d N j m : ℕ) : ℝ) / N) := by
    ext i; by_cases hi : i.1 = 0 <;> simp [pulseCoveringGrid, liftCoordZero, hi]
  rw [heq, deleteCoordProj_liftCoordZero]

/-- Projected-ball counting bound for `pulseCoveringGrid d N`: at most
`(2 * r * N / 5 + 2) ^ (d - 1)` grid points project into `Metric.ball (Π_{-1} z) r` (`0 < r`). -/
theorem card_pulseCoveringGrid_proj_ball_le {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ((Finset.univ.filter fun j : Fin ((N + 1) ^ (d - 1)) ↦
        ‖deleteCoordProj ⟨0, by omega⟩ (pulseCoveringGrid d N j - z)‖ < r).card : ℝ) ≤
      (2 * r * (N : ℝ) / 5 + 2) ^ (d - 1) := by
  let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd; let i0 : Fin d := ⟨0, hd0⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · calc ((Finset.univ.filter _).card : ℝ)
        ≤ ((Finset.univ : Finset (Fin ((0 + 1) ^ (d - 1)))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = 1 := by simp
      _ ≤ (2 * r * ((0 : ℕ) : ℝ) / 5 + 2) ^ (d - 1) := by
          simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]; exact one_le_pow₀ (by norm_num)
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let c : Fin (d - 1) → ℝ := fun k ↦ ((deleteCoordProj i0 z).ofLp k + 2) * (N : ℝ) / 5
    let ρ : ℝ := r * (N : ℝ) / 5
    let s : Fin (d - 1) → Finset (Fin (N + 1)) := fun k ↦
      Finset.univ.filter fun m : Fin (N + 1) ↦ (m.1 : ℤ) ∈ Finset.Icc ⌈c k - ρ⌉ ⌊c k + ρ⌋
    let S := Finset.univ.filter fun j : Fin ((N + 1) ^ (d - 1)) ↦
      ‖deleteCoordProj i0 (pulseCoveringGrid d N j - z)‖ < r
    have hmap : S.map (pulseGridEquiv d N).toEmbedding ⊆ Fintype.piFinset s := fun κ hκ ↦ by
      rcases Finset.mem_map.mp hκ with ⟨j, hj, rfl⟩
      refine Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hk_lt : |(deleteCoordProj i0 (pulseCoveringGrid d N j - z)).ofLp k| < r := by
        simpa [coordProj_apply] using (abs_coordProj_le k
          (deleteCoordProj i0 (pulseCoveringGrid d N j - z))).trans_lt (Finset.mem_filter.mp hj).2
      rw [deleteCoordProj_sub, PiLp.sub_apply, deleteCoordProj_pulseCoveringGrid_ofLp] at hk_lt
      have hm_abs : |((pulseGridEquiv d N j k : ℕ) : ℝ) - c k| < ρ := by
        have hEq : (-2 + 5 * ((pulseGridEquiv d N j k : ℕ) : ℝ) / N - (deleteCoordProj i0 z).ofLp k)
            * (N : ℝ) / 5 = ((pulseGridEquiv d N j k : ℕ) : ℝ) - c k := by
          dsimp [c]; field_simp [hN_pos.ne']; ring
        rw [← hEq, abs_div, abs_mul, abs_of_pos hN_pos, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
        dsimp [ρ]; gcongr
      rw [abs_lt] at hm_abs
      have hlo : c k - ρ ≤ (((pulseGridEquiv d N).toEmbedding j k : ℕ) : ℝ) := by
        change c k - ρ ≤ ((pulseGridEquiv d N j k : ℕ) : ℝ); linarith [hm_abs.1]
      have hhi : (((pulseGridEquiv d N).toEmbedding j k : ℕ) : ℝ) ≤ c k + ρ := by
        change ((pulseGridEquiv d N j k : ℕ) : ℝ) ≤ c k + ρ; linarith [hm_abs.2]
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by exact_mod_cast hlo),
        Int.le_floor.mpr (by exact_mod_cast hhi)⟩
    have hsk_le (k : Fin (d - 1)) : ((s k).card : ℝ) ≤ 2 * ρ + 2 := by
      have hsub : (s k).map ⟨fun m : Fin (N + 1) ↦ (m.1 : ℤ),
          fun _ _ h ↦ Fin.ext (Int.ofNat.inj h)⟩ ⊆ Finset.Icc ⌈c k - ρ⌉ ⌊c k + ρ⌋ := fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨m, hm, rfl⟩; exact (Finset.mem_filter.mp hm).2
      have hc_int : (s k).card ≤ (⌊c k + ρ⌋ + 1 - ⌈c k - ρ⌉).toNat := by
        have h1 := Finset.card_le_card hsub; rwa [Finset.card_map, Int.card_Icc] at h1
      by_cases hle_z : ⌈c k - ρ⌉ ≤ ⌊c k + ρ⌋
      · calc ((s k).card : ℝ) ≤ (((⌊c k + ρ⌋ + 1 - ⌈c k - ρ⌉).toNat : ℕ) : ℝ) := by
              exact_mod_cast hc_int
          _ = ((⌊c k + ρ⌋ + 1 - ⌈c k - ρ⌉ : ℤ) : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg (by omega)
          _ = (⌊c k + ρ⌋ : ℝ) + 1 - (⌈c k - ρ⌉ : ℝ) := by push_cast; ring
          _ ≤ 2 * ρ + 2 := by linarith [Int.floor_le (c k + ρ), Int.le_ceil (c k - ρ)]
      · have h0 : (⌊c k + ρ⌋ + 1 - ⌈c k - ρ⌉).toNat = 0 := Int.toNat_of_nonpos (by omega)
        have hsc0 : (s k).card = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hc_int)
        rw [hsc0, Nat.cast_zero]; dsimp [ρ]; positivity
    have hcard_nat : S.card ≤ ∏ k : Fin (d - 1), (s k).card := by
      have hc := Finset.card_le_card hmap; rwa [Finset.card_map, Fintype.card_piFinset] at hc
    change (S.card : ℝ) ≤ (2 * r * (N : ℝ) / 5 + 2) ^ (d - 1)
    calc (S.card : ℝ) ≤ (∏ k : Fin (d - 1), ((s k).card : ℝ)) := by exact_mod_cast hcard_nat
      _ ≤ ∏ _k : Fin (d - 1), (2 * ρ + 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun k _ ↦ hsk_le k)
      _ = (2 * r * (N : ℝ) / 5 + 2) ^ (d - 1) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ρ]; ring_nf

private lemma exists_pulseCoveringGrid_approx {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {y : EuclideanSpace ℝ (Fin (d - 1))} (hy : ∀ k : Fin (d - 1), y.ofLp k ∈ Set.Icc (-2) 3) :
    ∃ j : Fin ((N + 1) ^ (d - 1)),
      ‖pulseCoveringGrid d N j - liftCoordZero (by omega) (-2) y‖ ≤
        5 * Real.sqrt d / (2 * (N : ℝ)) ∧
      ∀ k : Fin (d - 1),
        (deleteCoordProj ⟨0, by omega⟩ (pulseCoveringGrid d N j)).ofLp k ∈ Set.Icc (-2) 3 := by
  let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let κ : Fin (d - 1) → Fin (N + 1) := fun k ↦
    ⟨min N ⌊(y.ofLp k + 2) * (N : ℝ) / 5 + 1 / 2⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩
  let j := (pulseGridEquiv d N).symm κ
  have hj_coord (k : Fin (d - 1)) : (deleteCoordProj ⟨0, hd0⟩ (pulseCoveringGrid d N j)).ofLp k =
      -2 + 5 * ((κ k : ℕ) : ℝ) / N := by
    rw [deleteCoordProj_pulseCoveringGrid_ofLp]; simp [j]
  refine ⟨j, ?_, fun k ↦ ?_⟩
  · have hcoord_err (k : Fin (d - 1)) :
        |-2 + 5 * ((κ k : ℕ) : ℝ) / N - y.ofLp k| ≤ 5 / (2 * (N : ℝ)) := by
      have hyk := hy k; let t := (y.ofLp k + 2) * (N : ℝ) / 5
      have ht_nn : 0 ≤ t := div_nonneg (mul_nonneg (by linarith [hyk.1]) hN_pos.le) (by norm_num)
      have ht_le : t ≤ N :=
        (div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr (by nlinarith [hyk.2, hN_pos])
      have hκ_bounds : |((κ k : ℕ) : ℝ) - t| ≤ 1 / 2 := by
        let m := ⌊t + 1 / 2⌋₊; have hm_le : (m : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
        have hlt_m : t - 1 / 2 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (t + 1 / 2)]
        change |(min N m : ℕ) - t| ≤ 1 / 2
        by_cases hleN : m ≤ N
        · rw [min_eq_right hleN, abs_le]; constructor <;> linarith
        · have hN_lt_m : (N : ℝ) < (m : ℝ) := by exact_mod_cast not_le.mp hleN
          rw [min_eq_left (le_of_not_ge hleN), abs_le]; constructor <;> linarith
      rw [show -2 + 5 * ((κ k : ℕ) : ℝ) / N - y.ofLp k =
          5 / (N : ℝ) * (((κ k : ℕ) : ℝ) - t) by dsimp [t]; field_simp [hN_pos.ne']; ring,
        abs_mul, abs_of_pos (div_pos (by norm_num) hN_pos)]
      exact (mul_le_mul_of_nonneg_left hκ_bounds (by positivity)).trans_eq (by ring)
    have heq_lift : pulseCoveringGrid d N j =
        liftCoordZero hd0 (-2) (deleteCoordProj ⟨0, hd0⟩ (pulseCoveringGrid d N j)) := by
      ext i; by_cases hi : i.1 = 0
      · rw [show i = ⟨0, hd0⟩ from Fin.ext hi]; simp [liftCoordZero]
      · simp only [liftCoordZero, hi, ↓reduceDIte]; rw [hj_coord ⟨i.1 - 1, by omega⟩]
        simp [pulseCoveringGrid, hi, j]
    rw [heq_lift, norm_liftCoordZero_sub]
    have hsq : ‖deleteCoordProj ⟨0, hd0⟩ (pulseCoveringGrid d N j) - y‖ ^ 2 ≤
        (5 * Real.sqrt d / (2 * (N : ℝ))) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin (d - 1), ‖(deleteCoordProj ⟨0, hd0⟩ (pulseCoveringGrid d N j) - y).ofLp k‖ ^ 2
          ≤ ∑ _k : Fin (d - 1), (5 / (2 * (N : ℝ))) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [PiLp.sub_apply, Real.norm_eq_abs, hj_coord k]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_err k) 2
        _ = ((d - 1 : ℕ) : ℝ) * (5 / (2 * (N : ℝ))) ^ 2 := by simp
        _ ≤ (d : ℝ) * (5 / (2 * (N : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1) (sq_nonneg _)
        _ = (5 * Real.sqrt d / (2 * (N : ℝ))) ^ 2 := by
            rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · rw [hj_coord k]
    have hκ_le : ((κ k : ℕ) : ℝ) ≤ N := by exact_mod_cast min_le_left N _
    have hle5 : 5 * ((κ k : ℕ) : ℝ) / N ≤ 5 := (div_le_iff₀ hN_pos).mpr (by linarith)
    exact ⟨by linarith [show 0 ≤ 5 * ((κ k : ℕ) : ℝ) / N by positivity], by linarith⟩

private lemma grid_covers_unitCube_of_disp_lip {d : ℕ} (hd : 2 ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hlip : ∃ K : ℝ≥0, LipschitzWith K F) {b T δ C : ℝ}
    (hb : 0 < b) (hT : 0 < T) (hδ : 0 < δ) (hC5 : 5 ≤ C) (hCd : 4 * Real.sqrt d ≤ C)
    (hbT : C ≤ b * T) (hF0 : ∀ w, (F w).ofLp ⟨0, by omega⟩ = b)
    (hF1 : ∀ w, |(F w).ofLp ⟨1, by omega⟩| ≤ b / 12)
    (hFk : ∀ w, ∀ k : Fin d, 2 ≤ k.1 → (F w).ofLp k = 0)
    (hD_bound : ∀ t ∈ Set.Icc 0 T, ∀ p : EuclideanSpace ℝ (Fin d), p.ofLp ⟨0, by omega⟩ = -2 →
      ‖odeFlow F p t - (p + t • (b • basisVec ⟨0, by omega⟩))‖ ≤ 1)
    (hD_lip : ∀ t ∈ Set.Icc 0 T, ∀ p₁ p₂ : EuclideanSpace ℝ (Fin d),
      p₁.ofLp ⟨0, by omega⟩ = -2 → p₂.ofLp ⟨0, by omega⟩ = -2 →
      ‖(odeFlow F p₁ t - (p₁ + t • (b • basisVec ⟨0, by omega⟩))) -
          (odeFlow F p₂ t - (p₂ + t • (b • basisVec ⟨0, by omega⟩)))‖ ≤ (1 / 2) * ‖p₁ - p₂‖) :
    unitCube d ⊆ ⋃ j : Fin ((⌈C * δ⁻¹⌉₊ + 1) ^ (d - 1)),
      trajectoryTube (odeFlow F (pulseCoveringGrid d ⌈C * δ⁻¹⌉₊ j)) T δ := by
  let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  let i0 : Fin d := ⟨0, hd0⟩; let i1 : Fin d := ⟨1, by omega⟩
  have hi10 : i1 ≠ i0 := fun e ↦ by cases Fin.mk.inj e
  have hF0' : ∀ w, (F w).ofLp i0 = b := hF0
  let N := ⌈C * δ⁻¹⌉₊; have hC_pos : 0 < C := by linarith
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hCδ_le_N : C * δ⁻¹ ≤ (N : ℝ) := Nat.le_ceil _
  intro x hx; rw [mem_unitCube_iff] at hx; rw [Set.mem_iUnion]
  let τ := (x.ofLp i0 + 2) / b
  have hτ_mem : τ ∈ Set.Icc 0 T := ⟨div_nonneg (by linarith [(hx i0).1]) hb.le,
    (div_le_iff₀ hb).mpr (by linarith [(hx i0).2, hC5, hbT])⟩
  let D : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t p ↦ odeFlow F p t - (p + t • (b • basisVec i0))
  let Φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun y ↦ deleteCoordProj i0 (x - D τ (liftCoordZero hd0 (-2) y))
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) Φ :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]; push_cast
      have hsub : Φ y₁ - Φ y₂ =
          deleteCoordProj i0 (D τ (liftCoordZero hd0 (-2) y₂) -
            D τ (liftCoordZero hd0 (-2) y₁)) :=
        by dsimp [Φ]; rw [← deleteCoordProj_sub]; congr 1; abel
      rw [hsub]; refine (norm_deleteCoordProj_le i0 _).trans ?_; rw [norm_sub_rev]
      exact (hD_lip τ hτ_mem _ _ (liftCoordZero_ofLp_zero _ _ _)
        (liftCoordZero_ofLp_zero _ _ _)).trans_eq (by rw [norm_liftCoordZero_sub])⟩
  let y_sol := hΦ_contr.fixedPoint Φ
  have hy_fix : Φ y_sol = y_sol := hΦ_contr.fixedPoint_isFixedPt
  let p_sol := liftCoordZero hd0 (-2) y_sol
  have hp_sol0 : p_sol.ofLp i0 = -2 := liftCoordZero_ofLp_zero _ _ _
  have hu_ofLp0 (p : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
      (odeFlow F p s).ofLp i0 = p.ofLp i0 + b * s := by
    rw [odeFlow_ofLp_eq_integral hlip p s i0]
    simp only [hF0', intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hp_hit : odeFlow F p_sol τ = x := by
    have hdel_hit : deleteCoordProj i0 (odeFlow F p_sol τ - x) = 0 := by
      have h1 : deleteCoordProj i0 (p_sol + τ • (b • basisVec i0)) = y_sol := by
        rw [show p_sol + τ • (b • basisVec i0) = p_sol + τ • (b • basisVec i0) - 0 by abel,
          deleteCoordProj_zero_linear_drift hd0 p_sol 0 b τ, sub_zero,
          deleteCoordProj_liftCoordZero]
      have h2 : deleteCoordProj i0 (odeFlow F p_sol τ - x) = y_sol - Φ y_sol := by
        change deleteCoordProj i0 (odeFlow F p_sol τ - x) =
          y_sol - deleteCoordProj i0 (x - D τ p_sol)
        rw [← h1, ← deleteCoordProj_sub]; congr 1; dsimp [D]; abel
      rw [h2, hy_fix, sub_self]
    have hc0_hit : coordProj i0 (odeFlow F p_sol τ - x) = 0 := by
      rw [coordProj_apply, PiLp.sub_apply, hu_ofLp0, hp_sol0]
      dsimp [τ]; field_simp [hb.ne']; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [norm_sq_eq_coordProj_sq_add_deleteCoordProj_sq i0, hc0_hit, hdel_hit]; simp)))
  have hy_box (k : Fin (d - 1)) : y_sol.ofLp k ∈ Set.Icc (-2) 3 := by
    rw [← hy_fix]; dsimp [Φ]; rw [deleteCoordProj_sub, PiLp.sub_apply]
    have hxk : (deleteCoordProj i0 x).ofLp k ∈ Set.Icc 0 1 := by
      rw [deleteCoordProj_ofLp]; exact hx _
    have hDk : |(deleteCoordProj i0 (D τ p_sol)).ofLp k| ≤ 1 :=
      (by simpa [coordProj_apply] using
        abs_coordProj_le k (deleteCoordProj i0 (D τ p_sol)) :
        _ ≤ ‖deleteCoordProj i0 (D τ p_sol)‖).trans
        ((norm_deleteCoordProj_le i0 _).trans (hD_bound τ hτ_mem p_sol hp_sol0))
    rw [abs_le] at hDk; exact ⟨by linarith [hxk.1, hDk.2], by linarith [hxk.2, hDk.1]⟩
  obtain ⟨j₀, hj₀_dist, hj₀_box⟩ := exists_pulseCoveringGrid_approx hd hN1 hy_box
  refine ⟨j₀, ?_⟩; let x₀ := pulseCoveringGrid d N j₀
  have hx₀_0 : x₀.ofLp i0 = -2 := pulseCoveringGrid_ofLp_zero hd0 N j₀; let u := odeFlow F x₀
  have hu_τ_le : ‖u τ - x‖ ≤ δ := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hgrid_δ : 5 * Real.sqrt d / (2 * (N : ℝ)) ≤ 5 * Real.sqrt d / (2 * C) * δ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos two_pos hN_pos) (mul_pos two_pos hC_pos)]
      have hCδ := (div_le_iff₀ hδ).mp (by simpa [div_eq_mul_inv] using hCδ_le_N)
      nlinarith [Real.sqrt_nonneg d]
    calc ‖u τ - x‖ = ‖(x₀ - p_sol) + (D τ x₀ - D τ p_sol)‖ := by
          rw [← hp_hit]; dsimp [u, D]; congr 1; abel
      _ ≤ ‖x₀ - p_sol‖ + ‖D τ x₀ - D τ p_sol‖ := norm_add_le _ _
      _ ≤ (3 / 2) * ‖x₀ - p_sol‖ := by linarith [hD_lip τ hτ_mem x₀ p_sol hx₀_0 hp_sol0]
      _ ≤ (3 / 2) * (5 * Real.sqrt d / (2 * C) * δ) :=
          mul_le_mul_of_nonneg_left (hj₀_dist.trans hgrid_δ) (by norm_num)
      _ = (15 * Real.sqrt d / (4 * C)) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith [hCd, Real.sqrt_nonneg d])) hδ.le
      _ = δ := one_mul δ
  let η : ℝ → ℝ := fun t ↦ ‖u t - x‖ ^ 2
  have hη_deriv (t : ℝ) : HasDerivAt η (2 * inner ℝ (u t - x) (F (u t))) t :=
    ((hasDerivAt_odeFlow hlip x₀ t).sub_const x).norm_sq
  have hinner_eq (t : ℝ) : inner ℝ (u t - x) (F (u t)) =
      b * (u t - x).ofLp i0 + (F (u t)).ofLp i1 * (u t - x).ofLp i1 := by
    let c1 := (F (u t)).ofLp i1
    have hF_decomp : F (u t) = b • basisVec i0 + c1 • basisVec i1 := by
      ext k; by_cases hk0 : k = i0
      · subst hk0; simp [hF0', basisVec_ofLp, hi10.symm]
      · by_cases hk1 : k = i1
        · subst hk1; simp [c1, basisVec_ofLp, hk0]
        · have hk2 : 2 ≤ k.1 := by
            by_contra hlt; exact (by omega : k.1 = 0 ∨ k.1 = 1).elim
              (fun h0 ↦ hk0 (Fin.ext h0)) (fun h1 ↦ hk1 (Fin.ext h1))
          simp [hFk (u t) k hk2, basisVec_ofLp, hk0, hk1]
    change inner ℝ (u t - x) (F (u t)) = b * (u t - x).ofLp i0 + c1 * (u t - x).ofLp i1
    rw [hF_decomp, inner_add_right, inner_smul_right, inner_smul_right, ← coordProj_eq_inner,
      ← coordProj_eq_inner, coordProj_apply, coordProj_apply]
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le)
    (fun t _ ↦ (hη_deriv t).continuousAt.continuousWithinAt)
  have hx₀_1 : x₀.ofLp i1 ∈ Set.Icc (-2) 3 := by
    have h1 := hj₀_box ⟨0, by omega⟩; rw [deleteCoordProj_ofLp] at h1
    have hidx : (((i0.cast (Nat.sub_add_cancel hd0).symm).succAbove ⟨0, by omega⟩).cast
        (Nat.sub_add_cancel hd0)) = i1 := by
      let z0 : Fin (d - 1 + 1) := i0.cast (Nat.sub_add_cancel hd0).symm
      change (z0.succAbove ⟨0, by omega⟩).cast (Nat.sub_add_cancel hd0) = i1
      rw [show z0 = 0 from Fin.ext rfl, Fin.succAbove_zero]; exact Fin.ext rfl
    rwa [hidx] at h1
  have ht₀_ne0 : t₀ ≠ 0 := fun h0 ↦ by
    subst h0
    have hd0_neg : 2 * inner ℝ (u 0 - x) (F (u 0)) < 0 := by
      rw [hinner_eq 0, show u 0 = x₀ from odeFlow_zero F x₀]
      have h0_le : (x₀ - x).ofLp i0 ≤ -2 := by rw [PiLp.sub_apply, hx₀_0]; linarith [(hx i0).1]
      have h1_abs : |(x₀ - x).ofLp i1| ≤ 3 := abs_le.mpr
        ⟨by rw [PiLp.sub_apply]; linarith [hx₀_1.1, (hx i1).2],
         by rw [PiLp.sub_apply]; linarith [hx₀_1.2, (hx i1).1]⟩
      have hterm1 : |(F x₀).ofLp i1 * (x₀ - x).ofLp i1| ≤ b / 4 := by
        rw [abs_mul]
        exact (mul_le_mul (hF1 x₀) h1_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
      linarith [le_abs_self ((F x₀).ofLp i1 * (x₀ - x).ofLp i1),
        mul_le_mul_of_nonneg_left h0_le hb.le]
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ slope η 0 s := by
      filter_upwards [Ioo_mem_nhdsGT hT] with s hs; rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (ht₀_min ⟨hs.1.le, hs.2.le⟩)) (sub_nonneg.mpr hs.1.le)
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨T, hT⟩
    linarith [ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (hη_deriv 0)).2 hev]
  have ht₀_neT : t₀ ≠ T := fun hTeq ↦ by
    have hdT_pos : 0 < 2 * inner ℝ (u T - x) (F (u T)) := by
      rw [hinner_eq T]
      have h0_ge : 2 ≤ (u T - x).ofLp i0 := by
        rw [PiLp.sub_apply, hu_ofLp0 x₀ T, hx₀_0]; linarith [(hx i0).2, hC5, hbT]
      have h1_abs : |(u T - x).ofLp i1| ≤ 4 := by
        have hDT := hD_bound T ⟨hT.le, le_rfl⟩ x₀ hx₀_0
        have hDT1 : |(D T x₀).ofLp i1| ≤ 1 := by
          have hc := abs_coordProj_le i1 (D T x₀); rw [coordProj_apply] at hc; exact hc.trans hDT
        have huT1 : (u T).ofLp i1 = x₀.ofLp i1 + (D T x₀).ofLp i1 := by
          have h : (D T x₀).ofLp i1 = (u T).ofLp i1 - x₀.ofLp i1 := by
            simp [D, u, basisVec_ofLp, hi10]
          linarith
        rw [PiLp.sub_apply, huT1]; rw [abs_le] at hDT1
        exact abs_le.mpr ⟨by linarith [hx₀_1.1, hDT1.1, (hx i1).2],
          by linarith [hx₀_1.2, hDT1.2, (hx i1).1]⟩
      have hterm1 : |(F (u T)).ofLp i1 * (u T - x).ofLp i1| ≤ b / 3 := by
        rw [abs_mul]
        exact (mul_le_mul (hF1 (u T)) h1_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
      linarith [neg_abs_le ((F (u T)).ofLp i1 * (u T - x).ofLp i1),
        mul_le_mul_of_nonneg_left h0_ge hb.le]
    have hev : ∀ᶠ s in 𝓝[<] T, slope η T s ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT hT] with s hs; rw [slope_def_field, ← hTeq]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ht₀_min ⟨hs.1.le, hs.2.le⟩))
        (sub_nonpos.mpr (hTeq ▸ hs.2.le))
    have : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT⟩
    linarith [le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (hη_deriv T)).1 hev]
  have ht₀_Ioo : t₀ ∈ Set.Ioo 0 T :=
    ⟨lt_of_le_of_ne ht₀_mem.1 ht₀_ne0.symm, lt_of_le_of_ne ht₀_mem.2 ht₀_neT⟩
  have hfermat : 2 * inner ℝ (u t₀ - x) (F (u t₀)) = 0 :=
    (ht₀_min.isLocalMin (Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2)).hasDerivAt_eq_zero (hη_deriv t₀)
  have hderiv_u : deriv u t₀ = F (u t₀) := (hasDerivAt_odeFlow hlip x₀ t₀).deriv
  rw [mem_trajectoryTube_iff]; refine ⟨t₀, ht₀_mem, x - u t₀, ?_, ?_, ?_, by abel⟩
  · rw [hderiv_u]; intro hzero
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i0) hzero
    simp [hF0'] at this; linarith
  · rw [hderiv_u, show x - u t₀ = -(u t₀ - x) by abel, inner_neg_left]; linarith
  · rw [norm_sub_rev]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ht₀_min hτ_mem)).trans hu_τ_le

/-- Multi-pulse and single-pulse uniform grid tube covering on `pulseCoveringGrid`
(**Lemma A.12**, `sec_app_kernel.tex`, and multi-pulse
covering in `sec_app_snake.tex`): there exists `C > 0` depending only on `(d, β)` such that for
`m = (⌈C * δ⁻¹⌉₊ + 1) ^ (d - 1)` and `xInit = pulseCoveringGrid d ⌈C * δ⁻¹⌉₊`, the `δ`-tubes cover
`unitCube d` simultaneously for every single-pulse center `z ∈ ℝ^d` and every `2r`-separated
multi-pulse configuration with balls inside `unitCube d`. -/
theorem exists_grid_tube_covering_pulseSum {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Lβ b T δ : ℝ}, 0 < Lβ → 0 < b → 0 < T → 0 < δ → C ≤ b * T →
      let N := ⌈C * δ⁻¹⌉₊
      let m := (N + 1) ^ (d - 1)
      let xInit := pulseCoveringGrid d N
      0 < m ∧ (∀ j : Fin m, (xInit j).ofLp ⟨0, by omega⟩ = -2) ∧
      ∀ {r : ℝ}, r ∈ Set.Icc 0 (C⁻¹ * min 1 ((b / Lβ) ^ (1 / β))) →
        (∀ z : EuclideanSpace ℝ (Fin d), unitCube d ⊆
          ⋃ j : Fin m, trajectoryTube (odeFlow (pulseField hd β Lβ r b z) (xInit j)) T δ) ∧
        (∀ (J : ℕ) (z : Fin J → EuclideanSpace ℝ (Fin d)),
          (∀ i : Fin J, Metric.ball (z i) r ⊆ unitCube d) →
          (Pairwise fun i k ↦ 2 * r ≤ ‖z i - z k‖) →
          unitCube d ⊆ ⋃ j : Fin m,
            trajectoryTube (odeFlow (pulseSumField hd β Lβ r b z) (xInit j)) T δ) := by
  let M_lip := max (pulseGronwallConst d β) (3 * Real.exp 1 * pulseProtoBound d β)
  let K_scale := max (4 * M_lip) (12 * pulseProtoBound d β)
  let C := max 5 (max (4 * Real.sqrt d) (max (pulseBallInvConst d β)⁻¹ (K_scale ^ (1 / β))))
  have hC5 : 5 ≤ C := le_max_left _ _
  have hCd : 4 * Real.sqrt d ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_inv : (pulseBallInvConst d β)⁻¹ ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC_K : K_scale ^ (1 / β) ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, by linarith, fun {Lβ b T δ} hLβ hb hT hδ hbT ↦ ?_⟩
  let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  let i0 : Fin d := ⟨0, hd0⟩; let i1 : Fin d := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := fun h ↦ by cases Fin.mk.inj h
  have hk_ne {k : Fin d} (hk : 2 ≤ k.1) : k ≠ i0 ∧ k ≠ i1 :=
    ⟨fun h ↦ by have := congrArg Fin.val h; simp [i0] at this; omega,
     fun h ↦ by have := congrArg Fin.val h; simp [i1] at this; omega⟩
  refine ⟨Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero _)),
    pulseCoveringGrid_ofLp_zero hd0 ⌈C * δ⁻¹⌉₊, fun {r} hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · have hcov_const : unitCube d ⊆ ⋃ j : Fin ((⌈C * δ⁻¹⌉₊ + 1) ^ (d - 1)),
        trajectoryTube (odeFlow (fun _ ↦ b • basisVec i0)
          (pulseCoveringGrid d ⌈C * δ⁻¹⌉₊ j)) T δ :=
      grid_covers_unitCube_of_disp_lip hd ⟨0, LipschitzWith.const _⟩ hb hT hδ hC5 hCd hbT
        (fun _ ↦ by simp [i0, basisVec_ofLp])
        (fun _ ↦ by
          rw [PiLp.smul_apply, basisVec_ofLp, ite_eq_right_iff.mpr fun h ↦ False.elim (h10 h),
            smul_eq_mul, mul_zero, abs_zero]; positivity)
        (fun _ k hk ↦ by simp [basisVec_ofLp, (hk_ne hk).1, i0])
        (fun t _ p _ ↦ by simp [odeFlow_const, i0])
        (fun t _ p₁ p₂ _ _ ↦ by simp [odeFlow_const, i0])
    exact ⟨fun z ↦ by
        rw [show pulseField hd β Lβ 0 b z = fun _ ↦ b • basisVec i0 from
          funext (pulseField_zero_radius hd hβ Lβ b z)]; exact hcov_const,
      fun J z _ _ ↦ by
        rw [show pulseSumField hd β Lβ 0 b z = fun _ ↦ b • basisVec i0 from
          funext (pulseSumField_zero_radius hd hβ Lβ b z)]; exact hcov_const⟩
  · have hC_pos : 0 < C := by linarith
    have hr_ball : r ≤ pulseBallInvConst d β * (b / Lβ) ^ (1 / β) := by
      have hcinv : C⁻¹ ≤ pulseBallInvConst d β :=
        (inv_le_comm₀ hC_pos (pulseBallInvConst_pos d β)).mpr hC_inv
      exact hr.2.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_pos.mpr hC_pos).le).trans
        (mul_le_mul_of_nonneg_right hcinv (Real.rpow_nonneg (div_pos hb hLβ).le _)))
    have hK_pos : 0 < K_scale :=
      lt_of_lt_of_le (by linarith [pulseProtoBound_pos d β]) (le_max_right _ _)
    have hr_K : Lβ * r ^ β / b * K_scale ≤ 1 := by
      have hcinv : C⁻¹ ≤ K_scale ^ (-(1 / β)) := by
        rw [Real.rpow_neg hK_pos.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hK_pos _) hC_K
      exact prod_rpow_bound_le_one hβ hK_pos hLβ hr_pos hb
        (hr.2.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_pos.mpr hC_pos).le).trans
          (mul_le_mul_of_nonneg_right hcinv (Real.rpow_nonneg (div_pos hb hLβ).le _))))
    have hsmall : Lβ * r ^ β / b * M_lip ≤ 1 / 4 := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (4 * M_lip) (12 * pulseProtoBound d β))
        (by positivity : 0 ≤ Lβ * r ^ β / b); linarith
    have hamp_b12 : Lβ * r ^ β * pulseProtoBound d β ≤ b / 12 := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_right (4 * M_lip) (12 * pulseProtoBound d β))
        (by positivity : 0 ≤ Lβ * r ^ β / b)
      have h3 := mul_le_mul_of_nonneg_right
        (by linarith : Lβ * r ^ β / b * pulseProtoBound d β ≤ 1 / 12) hb.le
      rwa [show Lβ * r ^ β / b * pulseProtoBound d β * b = Lβ * r ^ β * pulseProtoBound d β by
        field_simp [hb.ne'], show (1 / 12 : ℝ) * b = b / 12 by ring] at h3
    have hr_le_one : r ≤ 1 := by
      have h1 : r ≤ C⁻¹ * 1 :=
        hr.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_pos.mpr hC_pos).le)
      rw [mul_one] at h1; exact h1.trans ((inv_le_one₀ hC_pos).mpr (by linarith))
    refine ⟨fun z ↦ grid_covers_unitCube_of_disp_lip hd
        (exists_lipschitzWith_pulseField hd β Lβ r b z) hb hT hδ hC5 hCd hbT
        (fun _ ↦ by simp [basisVec_ofLp]) (fun w ↦ by
          rw [show (pulseField hd β Lβ r b z w).ofLp i1 =
              Lβ * r ^ β * pulseProto d β (r⁻¹ • (w - z)) by simp [i1, basisVec_ofLp],
            abs_mul, abs_of_pos (mul_pos hLβ (Real.rpow_pos_of_pos hr_pos β))]
          exact (mul_le_mul_of_nonneg_left (abs_pulseProto_le_bound d β _)
            (by positivity)).trans hamp_b12)
        (fun w k hk ↦ by
          have hne := hk_ne hk; change (pulseField hd β Lβ r b z w).ofLp k = 0
          simp only [pulseField_apply, PiLp.add_apply, PiLp.smul_apply, basisVec_ofLp,
            smul_eq_mul, i0, i1] at hne ⊢; simp [hne.1, hne.2])
        (fun t _ p _ ↦ ((single_pulse_disp_lip hd hβ hLβ hr_pos hb hsmall z p p t).2).trans
          (by linarith))
        (fun t _ p₁ p₂ _ _ ↦ ((single_pulse_disp_lip hd hβ hLβ hr_pos hb hsmall z p₁ p₂ t).1).trans
          (by linarith [norm_nonneg (p₁ - p₂)])), fun J z hz_in hz_sep ↦ ?_⟩
    have hz_sep_dist : Pairwise fun i k ↦ 2 * r ≤ dist (z i) (z k) := fun i k hik ↦ by
      simpa [dist_eq_norm] using hz_sep hik
    have hdisj := disjoint_balls_of_two_mul_le hz_sep_dist
    have hp_not_ball {p : EuclideanSpace ℝ (Fin d)} (hp0 : p.ofLp i0 = -2) (i : Fin J) :
        p ∉ Metric.ball (z i) r := fun hp_in ↦ by
      linarith [hp0, (mem_unitCube_iff.mp (hz_in i hp_in) i0).1]
    refine grid_covers_unitCube_of_disp_lip hd (exists_lipschitzWith_pulseSumField hd β Lβ r b z)
      hb hT hδ hC5 hCd hbT (fun _ ↦ by simp [basisVec_ofLp]) (fun w ↦ ?_)
      (fun w k hk ↦ by
        have hne := hk_ne hk; change (pulseSumField hd β Lβ r b z w).ofLp k = 0
        simp only [pulseSumField_apply, PiLp.add_apply, PiLp.smul_apply, basisVec_ofLp,
          smul_eq_mul, i0, i1] at hne ⊢; simp [hne.1, hne.2])
      (fun t _ p hp0 ↦ ?_) (fun t _ p₁ p₂ hp₁ hp₂ ↦ ?_)
    · rw [show (pulseSumField hd β Lβ r b z w).ofLp i1 =
          ∑ i : Fin J, Lβ * r ^ β * pulseProto d β (r⁻¹ • (w - z i)) by simp [i1, basisVec_ofLp]]
      by_cases hex : ∃ i_act : Fin J, w ∈ Metric.ball (z i_act) r
      · rcases hex with ⟨i_act, hi_act⟩
        rw [Finset.sum_eq_single i_act (fun i _ hi ↦ by
          rw [pulseProto_eq_zero_of_notMem_ball β hr_pos
            (Set.disjoint_left.mp (hdisj hi.symm) hi_act), mul_zero])
          (fun h ↦ False.elim (h (Finset.mem_univ _))), abs_mul,
          abs_of_pos (mul_pos hLβ (Real.rpow_pos_of_pos hr_pos β))]
        exact (mul_le_mul_of_nonneg_left (abs_pulseProto_le_bound d β _) (by positivity)).trans
          hamp_b12
      · push Not at hex
        rw [Finset.sum_eq_zero fun i _ ↦ by
          rw [pulseProto_eq_zero_of_notMem_ball β hr_pos (hex i), mul_zero], abs_zero]; positivity
    · rw [odeFlow_pulseSum_sub_eq_sum hd hβ hLβ hr_pos hb hz_sep_dist (hp_not_ball hp0) hr_ball t]
      by_cases hex : ∃ i_act : Fin J, p + t • (b • basisVec i0) ∈ Metric.ball (z i_act) r
      · rcases hex with ⟨i_act, hi_act⟩
        rw [Finset.sum_eq_single i_act (fun i _ hi ↦ by
          rw [odeFlow_pulse_eq_linear_of_notMem_ball hd β Lβ hr_pos hb (hp_not_ball hp0 i)
            (Set.disjoint_left.mp (hdisj hi.symm) hi_act), sub_self])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        exact ((single_pulse_disp_lip hd hβ hLβ hr_pos hb hsmall (z i_act) p p t).2).trans
          (by linarith)
      · push Not at hex
        rw [Finset.sum_eq_zero fun i _ ↦ by
          rw [odeFlow_pulse_eq_linear_of_notMem_ball hd β Lβ hr_pos hb (hp_not_ball hp0 i) (hex i),
            sub_self], norm_zero]; exact zero_le_one
    · rw [odeFlow_pulseSum_sub_eq_sum hd hβ hLβ hr_pos hb hz_sep_dist (hp_not_ball hp₁) hr_ball t,
        odeFlow_pulseSum_sub_eq_sum hd hβ hLβ hr_pos hb hz_sep_dist (hp_not_ball hp₂) hr_ball t,
        ← Finset.sum_sub_distrib]
      classical
      let A₁ := Finset.univ.filter fun i : Fin J ↦ p₁ + t • (b • basisVec i0) ∈ Metric.ball (z i) r
      let A₂ := Finset.univ.filter fun i : Fin J ↦ p₂ + t • (b • basisVec i0) ∈ Metric.ball (z i) r
      have hcard₁ : A₁.card ≤ 1 := Finset.card_le_one.mpr fun i hi k hk ↦ by
        by_contra hik; exact Set.disjoint_left.mp (hdisj hik)
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2
      have hcard₂ : A₂.card ≤ 1 := Finset.card_le_one.mpr fun i hi k hk ↦ by
        by_contra hik; exact Set.disjoint_left.mp (hdisj hik)
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2
      have hcard_union : (A₁ ∪ A₂).card ≤ 2 :=
        (Finset.card_union_le A₁ A₂).trans (add_le_add hcard₁ hcard₂)
      let term : Fin J → EuclideanSpace ℝ (Fin d) := fun i ↦
        (odeFlow (pulseField hd β Lβ r b (z i)) p₁ t - (p₁ + t • (b • basisVec i0))) -
          (odeFlow (pulseField hd β Lβ r b (z i)) p₂ t - (p₂ + t • (b • basisVec i0)))
      have hsum_sub : ∑ i : Fin J, term i = ∑ i ∈ A₁ ∪ A₂, term i := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not ↦ ?_).symm
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hi_not
        push Not at hi_not; dsimp [term]
        rw [odeFlow_pulse_eq_linear_of_notMem_ball hd β Lβ hr_pos hb (hp_not_ball hp₁ i)
          (hi_not.1 (Finset.mem_univ i)),
          odeFlow_pulse_eq_linear_of_notMem_ball hd β Lβ hr_pos hb (hp_not_ball hp₂ i)
          (hi_not.2 (Finset.mem_univ i)), sub_self, sub_self, sub_self]
      change ‖∑ i : Fin J, term i‖ ≤ (1 / 2) * ‖p₁ - p₂‖; rw [hsum_sub]
      calc ‖∑ i ∈ A₁ ∪ A₂, term i‖ ≤ ∑ i ∈ A₁ ∪ A₂, ‖term i‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ A₁ ∪ A₂, (1 / 4) * ‖p₁ - p₂‖ := Finset.sum_le_sum fun i _ ↦
            (single_pulse_disp_lip hd hβ hLβ hr_pos hb hsmall (z i) p₁ p₂ t).1
        _ = ((A₁ ∪ A₂).card : ℝ) * ((1 / 4) * ‖p₁ - p₂‖) := by simp
        _ ≤ 2 * ((1 / 4) * ‖p₁ - p₂‖) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_union) (by positivity)
        _ = (1 / 2) * ‖p₁ - p₂‖ := by ring

/-- **Lemma A.12** (`\label{lem:snake:lower:Covering}`, `sec_app_kernel.tex`): for `2 ≤ d` and
`0 < β`, there exists `C > 0` depending only on `(d, β)` such that for `C ≤ b * T` and
`m = (⌈C * δ⁻¹⌉₊ + 1) ^ (d - 1)`, the uniform grid `xInit = pulseCoveringGrid d ⌈C * δ⁻¹⌉₊`
covers `unitCube d` by `δ`-tubes of `pulseField` trajectories for every `z ∈ ℝ^d` and every
`r ∈ [0, C⁻¹ * min 1 ((b / Lβ) ^ (1 / β))]`. -/
theorem exists_grid_tube_covering {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Lβ b T δ : ℝ}, 0 < Lβ → 0 < b → 0 < T → 0 < δ → C ≤ b * T →
      let m := (⌈C * δ⁻¹⌉₊ + 1) ^ (d - 1)
      ∃ xInit : Fin m → EuclideanSpace ℝ (Fin d),
        0 < m ∧ (∀ j : Fin m, (xInit j).ofLp ⟨0, by omega⟩ = -2) ∧
        ∀ (z : EuclideanSpace ℝ (Fin d)) {r : ℝ},
          r ∈ Set.Icc 0 (C⁻¹ * min 1 ((b / Lβ) ^ (1 / β))) →
          unitCube d ⊆ ⋃ j : Fin m,
            trajectoryTube (odeFlow (pulseField hd β Lβ r b z) (xInit j)) T δ := by
  obtain ⟨C, hC_pos, hcov⟩ := exists_grid_tube_covering_pulseSum hd hβ
  refine ⟨C, hC_pos, fun {Lβ b T δ} hLβ hb hT hδ hbT ↦ ?_⟩
  obtain ⟨hm_pos, hx0, hr_cov⟩ := hcov hLβ hb hT hδ hbT
  exact ⟨pulseCoveringGrid d ⌈C * δ⁻¹⌉₊, hm_pos, hx0, fun z {r} hr ↦ (hr_cov hr).1 z⟩

end

end Papers.arxiv_2407_14993

end
