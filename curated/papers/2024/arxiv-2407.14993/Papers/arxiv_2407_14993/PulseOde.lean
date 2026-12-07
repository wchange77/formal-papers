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

public import Papers.arxiv_2407_14993.Kernels
public import Papers.arxiv_2407_14993.OdeFlow

/-!
# Pulse ODE Vector Fields, Symmetry, and Grönwall Separation Estimates

This module develops the single-pulse and multi-pulse autonomous ODE vector fields for the snake
model, establishing their global Lipschitz continuity, coordinate integral laws, Hölder smoothness
in `odeSmoothClass`, hyperplane time-reflection symmetry, and global additive and exponential
Grönwall trajectory separation bounds (`arXiv:2407.14993v1`).

## Main declarations

* `pulseField`, `pulseSumField`: single-pulse and multi-pulse ODE vector fields on `ℝ^d` (`2 ≤ d`).
* `pulseProtoBound`, `pulseProtoBound_pos`, `abs_pulseProto_le_bound`,
  `abs_pulseProto_sub_le_bound`: uniform amplitude and Lipschitz bounds for `pulseProto`.
* `exists_lipschitzWith_pulseField`, `exists_lipschitzWith_pulseSumField`,
  `odeFlow_pulseField_ofLp_zero`, `odeFlow_pulseField_ofLp_one`, `odeFlow_pulseField_ofLp_ge_two`,
  `odeFlow_pulseSumField_ofLp_zero`, `odeFlow_pulseSumField_ofLp_ge_two`: global Lipschitz bounds
  and coordinate Duhamel formulas for single-pulse and multi-pulse ODE flows.
* `pulseField_mem_odeSmoothClass`, `pulseSumField_mem_odeSmoothClass`, `odeFlow_pulseField_symm`:
  Hölder smoothness and hyperplane reflection symmetry (Lemma A.9).
* `pulseGronwallConst`, `pulseGronwallConst_pos`, `norm_odeFlow_pulseField_sub_le_add`,
  `norm_odeFlow_pulseField_sub_le_mul_exp`, `single_pulse_disp_lip`: global additive and
  exponential Grönwall trajectory separation bounds (Lemma A.11) and single-pulse displacement
  Lipschitz estimate.

## Source correspondence

* Lemma A.9 (`\label{lem:snake:lower:ODEprop}`, `sec_app_kernel.tex`) — `pulseField`,
  `pulseField_mem_odeSmoothClass`, `odeFlow_pulseField_symm`.
* Lemma A.11 (`\label{lem:snake:lower:Gronwall:ODE}`, `sec_app_kernel.tex`) —
  `pulseGronwallConst`, `norm_odeFlow_pulseField_sub_le_add`,
  `norm_odeFlow_pulseField_sub_le_mul_exp`.
* Multi-pulse model (`sec_app_snake.tex`) — `pulseSumField`, `pulseSumField_mem_odeSmoothClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

/-! ### Pulse ODE vector fields, Lipschitz bounds, and coordinate laws -/

private lemma fin_ge_two_of_ne {d : ℕ} (hd : 2 ≤ d) {i : Fin d}
    (h0 : i ≠ ⟨0, by omega⟩) (h1 : i ≠ ⟨1, by omega⟩) : 2 ≤ i.1 := by
  by_contra hlt
  exact (by omega : i.1 = 0 ∨ i.1 = 1).elim (fun e ↦ h0 (Fin.ext e)) (fun e ↦ h1 (Fin.ext e))

private lemma fin_ne_zero_one_of_ge_two {d : ℕ} (hd : 2 ≤ d) {i : Fin d} (hi : 2 ≤ i.1) :
    i ≠ ⟨0, by omega⟩ ∧ i ≠ ⟨1, by omega⟩ :=
  ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
   fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩

/-- Single-pulse ODE vector field `f(x) = (Lβ * r^β * pulseProto d β (r⁻¹ • (x - z))) • e_2 +
b • e_1` on `ℝ^d` (`2 ≤ d`), reducing at `r = 0` (for `0 < β`) to `b • e_1`. -/
def pulseField {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (Lβ * r ^ β * pulseProto d β (r⁻¹ • (x - z))) • basisVec ⟨1, by omega⟩ +
    b • basisVec ⟨0, by omega⟩

lemma pulseField_def {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    pulseField hd β Lβ r b z x = (Lβ * r ^ β * pulseProto d β (r⁻¹ • (x - z))) •
      basisVec ⟨1, by omega⟩ + b • basisVec ⟨0, by omega⟩ := by rfl

@[simp, grind =] lemma pulseField_apply {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) :
    pulseField hd β Lβ r b z x = (Lβ * r ^ β * pulseProto d β (r⁻¹ • (x - z))) •
      basisVec ⟨1, by omega⟩ + b • basisVec ⟨0, by omega⟩ := by rfl

lemma pulseField_zero_radius {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) (Lβ b : ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) :
    pulseField hd β Lβ 0 b z x = b • basisVec ⟨0, by omega⟩ := by simp [Real.zero_rpow hβ.ne']

/-- Multi-pulse ODE vector field
`\tilde f(x) = (∑ j, Lβ * r^β * pulseProto d β (r⁻¹ • (x - z j))) • e_2 + b • e_1` on `ℝ^d`
(`2 ≤ d`). -/
def pulseSumField {d J : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ) (z : Fin J → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∑ j : Fin J, Lβ * r ^ β * pulseProto d β (r⁻¹ • (x - z j))) • basisVec ⟨1, by omega⟩ +
    b • basisVec ⟨0, by omega⟩

lemma pulseSumField_def {d J : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    pulseSumField hd β Lβ r b z x =
      (∑ j : Fin J, Lβ * r ^ β * pulseProto d β (r⁻¹ • (x - z j))) • basisVec ⟨1, by omega⟩ +
        b • basisVec ⟨0, by omega⟩ := by rfl

@[simp, grind =] lemma pulseSumField_apply {d J : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    pulseSumField hd β Lβ r b z x =
      (∑ j : Fin J, Lβ * r ^ β * pulseProto d β (r⁻¹ • (x - z j))) • basisVec ⟨1, by omega⟩ +
        b • basisVec ⟨0, by omega⟩ := by rfl

lemma pulseSumField_zero_radius {d J : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    (Lβ b : ℝ) (z : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    pulseSumField hd β Lβ 0 b z x = b • basisVec ⟨0, by omega⟩ := by simp [Real.zero_rpow hβ.ne']

lemma pulseSumField_fin_zero {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z : Fin 0 → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    pulseSumField hd β Lβ r b z x = b • basisVec ⟨0, by omega⟩ := by simp

lemma pulseSumField_fin_one {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    pulseSumField hd β Lβ r b z = pulseField hd β Lβ r b (z 0) := by ext x i; simp

private lemma hasCompactSupport_pulseProto (d : ℕ) (β : ℝ) : HasCompactSupport (pulseProto d β) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    ((support_pulseProto_subset_ball d β).trans Metric.ball_subset_closedBall)

/-- Positive uniform `C^1` bound `≥ 1` on `pulseProto d β` and its first Fréchet derivative. -/
def pulseProtoBound (d : ℕ) (β : ℝ) : ℝ :=
  max (Classical.choose
    ((hasCompactSupport_pulseProto d β).exists_bound_iteratedFDeriv (contDiff_pulseProto d β) 1)) 1

/-- Positivity of `pulseProtoBound d β`. -/
lemma pulseProtoBound_pos (d : ℕ) (β : ℝ) : 0 < pulseProtoBound d β :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ _)

/-- Uniform pointwise amplitude bound `|pulseProto d β x| ≤ pulseProtoBound d β`. -/
lemma abs_pulseProto_le_bound (d : ℕ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |pulseProto d β x| ≤ pulseProtoBound d β := by
  have h0 := (Classical.choose_spec ((hasCompactSupport_pulseProto d β).exists_bound_iteratedFDeriv
    (contDiff_pulseProto d β) 1)).2 0 (Nat.zero_le 1) x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0; exact h0.trans (le_max_left _ _)

/-- Global Lipschitz bound
`|pulseProto d β x - pulseProto d β y| ≤ pulseProtoBound d β * ‖x - y‖`. -/
lemma abs_pulseProto_sub_le_bound (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    |pulseProto d β x - pulseProto d β y| ≤ pulseProtoBound d β * ‖x - y‖ := by
  have hmem := mem_holderSeminormClass_natCast_of_norm_iteratedFDeriv_le (L := pulseProtoBound d β)
    (isTimesDifferentiable_of_contDiff_top (contDiff_pulseProto d β) 1) fun z ↦
      ((Classical.choose_spec ((hasCompactSupport_pulseProto d β).exists_bound_iteratedFDeriv
        (contDiff_pulseProto d β) 1)).2 1 le_rfl z).trans (le_max_left _ 1)
  rw [Nat.cast_one, mem_holderSeminormClass_one_iff] at hmem; exact hmem x y

/-- Support localization: if `pulseProto d β (r⁻¹ • (y - c)) ≠ 0` (`0 < r`), then
`y ∈ Metric.ball c r`. -/
lemma mem_ball_of_pulseProto_ne_zero {d : ℕ} (β : ℝ) {r : ℝ} (hr : 0 < r)
    {c y : EuclideanSpace ℝ (Fin d)} (hne : pulseProto d β (r⁻¹ • (y - c)) ≠ 0) :
    y ∈ Metric.ball c r := by
  have hball := support_pulseProto_subset_ball d β (Function.mem_support.mpr hne)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    inv_mul_lt_iff₀ hr, mul_one] at hball
  simpa [Metric.mem_ball, dist_eq_norm] using hball

/-- Outside-ball vanishing: `pulseProto d β (r⁻¹ • (y - c)) = 0` whenever `y ∉ Metric.ball c r`
(`0 < r`). -/
lemma pulseProto_eq_zero_of_notMem_ball {d : ℕ} (β : ℝ) {r : ℝ} (hr : 0 < r)
    {c y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ Metric.ball c r) :
    pulseProto d β (r⁻¹ • (y - c)) = 0 :=
  by_contra fun hne ↦ hy (mem_ball_of_pulseProto_ne_zero β hr hne)

private lemma pulseTerm_sub_abs_le {d : ℕ} (β Lβ r : ℝ) (z x y : EuclideanSpace ℝ (Fin d)) :
    |Lβ * r ^ β * pulseProto d β (r⁻¹ • (x - z)) -
        Lβ * r ^ β * pulseProto d β (r⁻¹ • (y - z))| ≤
      (|Lβ * r ^ β| * pulseProtoBound d β * |r⁻¹|) * ‖x - y‖ := by
  rw [← mul_sub, abs_mul]
  have hdiff := abs_pulseProto_sub_le_bound d β (r⁻¹ • (x - z)) (r⁻¹ • (y - z))
  rw [show r⁻¹ • (x - z) - r⁻¹ • (y - z) = r⁻¹ • (x - y) by
    rw [← smul_sub, sub_sub_sub_cancel_right], norm_smul, Real.norm_eq_abs] at hdiff
  exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans_eq (by ring)

/-- Every single-pulse vector field `pulseField hd β Lβ r b z` is globally Lipschitz on `ℝ^d`. -/
theorem exists_lipschitzWith_pulseField {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ∃ K : ℝ≥0, LipschitzWith K (pulseField hd β Lβ r b z) := by
  have hp := (pulseProtoBound_pos d β).le
  refine ⟨⟨|Lβ * r ^ β| * pulseProtoBound d β * |r⁻¹|, by positivity⟩,
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, pulseField_apply, pulseField_apply, add_sub_add_right_eq_sub,
    ← sub_smul, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs]
  exact pulseTerm_sub_abs_le β Lβ r z x y

/-- Every finite multi-pulse vector field `pulseSumField hd β Lβ r b z` is globally Lipschitz on
`ℝ^d`. -/
theorem exists_lipschitzWith_pulseSumField {d J : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z : Fin J → EuclideanSpace ℝ (Fin d)) :
    ∃ K : ℝ≥0, LipschitzWith K (pulseSumField hd β Lβ r b z) := by
  have hp := (pulseProtoBound_pos d β).le
  let c : ℝ := |Lβ * r ^ β| * pulseProtoBound d β * |r⁻¹|
  refine ⟨⟨(J : ℝ) * c, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, pulseSumField_apply, pulseSumField_apply,
    add_sub_add_right_eq_sub, ← sub_smul, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ pulseTerm_sub_abs_le β Lβ r (z j) x y).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ = ((J : ℝ) * c) * ‖x - y‖; dsimp [c]; ring

/-- Coordinate integral representation of `odeFlow f x t` for any globally Lipschitz `f`. -/
lemma odeFlow_ofLp_eq_integral {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : ∃ K : ℝ≥0, LipschitzWith K f)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (k : Fin d) :
    (odeFlow f x t).ofLp k = x.ofLp k + ∫ s in (0 : ℝ)..t, (f (odeFlow f x s)).ofLp k := by
  rw [odeFlow_eq_integral hf x t, PiLp.add_apply]; rcases hf with ⟨K, hK⟩
  simpa using congrArg (x.ofLp k + ·) (((EuclideanSpace.proj (𝕜 := ℝ) k).intervalIntegral_comp_comm
    ((hK.continuous.comp (continuous_odeFlow_apply _ x)).intervalIntegrable 0 t)).symm)

/-- Coordinate `0` of `odeFlow (pulseField hd β Lβ r b z) x t` equals `x_0 + b * t`. -/
lemma odeFlow_pulseField_ofLp_zero {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (odeFlow (pulseField hd β Lβ r b z) x t).ofLp ⟨0, by omega⟩ = x.ofLp ⟨0, by omega⟩ + b * t := by
  rw [odeFlow_ofLp_eq_integral (exists_lipschitzWith_pulseField hd β Lβ r b z) x t ⟨0, by omega⟩]
  simp [mul_comm]

/-- Coordinate `1` Duhamel formula for `odeFlow (pulseField hd β Lβ r b z) x t`. -/
lemma odeFlow_pulseField_ofLp_one {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (odeFlow (pulseField hd β Lβ r b z) x t).ofLp ⟨1, by omega⟩ = x.ofLp ⟨1, by omega⟩ +
      ∫ s in (0 : ℝ)..t,
        Lβ * r ^ β * pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x s - z)) := by
  rw [odeFlow_ofLp_eq_integral (exists_lipschitzWith_pulseField hd β Lβ r b z) x t ⟨1, by omega⟩]
  simp [show (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ from fun h ↦ by cases Fin.mk.inj h]

/-- Coordinates `k ≥ 2` of `odeFlow (pulseField hd β Lβ r b z) x t` are constant. -/
lemma odeFlow_pulseField_ofLp_ge_two {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) (t : ℝ) {k : Fin d} (hk : 2 ≤ k.1) :
    (odeFlow (pulseField hd β Lβ r b z) x t).ofLp k = x.ofLp k := by
  rw [odeFlow_ofLp_eq_integral (exists_lipschitzWith_pulseField hd β Lβ r b z) x t k]
  simp [(fin_ne_zero_one_of_ge_two hd hk).1, (fin_ne_zero_one_of_ge_two hd hk).2]

/-- Coordinate `0` of `odeFlow (pulseSumField hd β Lβ r b z) x t` equals `x_0 + b * t`. -/
lemma odeFlow_pulseSumField_ofLp_zero {d J : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (odeFlow (pulseSumField hd β Lβ r b z) x t).ofLp ⟨0, by omega⟩ =
      x.ofLp ⟨0, by omega⟩ + b * t := by
  rw [odeFlow_ofLp_eq_integral (exists_lipschitzWith_pulseSumField hd β Lβ r b z) x t ⟨0, by omega⟩]
  simp [mul_comm]

/-- Coordinates `k ≥ 2` of `odeFlow (pulseSumField hd β Lβ r b z) x t` are constant. -/
lemma odeFlow_pulseSumField_ofLp_ge_two {d J : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    {k : Fin d} (hk : 2 ≤ k.1) :
    (odeFlow (pulseSumField hd β Lβ r b z) x t).ofLp k = x.ofLp k := by
  rw [odeFlow_ofLp_eq_integral (exists_lipschitzWith_pulseSumField hd β Lβ r b z) x t k]
  simp [(fin_ne_zero_one_of_ge_two hd hk).1, (fin_ne_zero_one_of_ge_two hd hk).2]

/-! ### Smoothness and reflection symmetry (Lemma A.9) -/

private lemma pulseField_ofLp_zero {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) :
    (pulseField hd β Lβ r b z x).ofLp ⟨0, by omega⟩ = b := by simp

private lemma pulseSumField_ofLp_zero {d J : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (pulseSumField hd β Lβ r b z x).ofLp ⟨0, by omega⟩ = b := by simp

/-- **Lemma A.9(i)**: for `0 < β`, `0 < L 0`,
`0 ≤ L k`, `0 < Lβ`, `|b| ≤ L 0`, and `r ∈ (0, rmaxScale β L Lβ 0 M]`, the vector field
`pulseField hd β Lβ r b z` belongs to `odeSmoothClass d β L Lβ`. -/
theorem pulseField_mem_odeSmoothClass {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    {L M : Fin (strictFloorNat β + 1) → ℝ} {Lβ r b : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hL0 : 0 < L 0) (hLk : ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 → 0 ≤ L k)
    (hLβ : 0 < Lβ) (hr : 0 < r) (hb : |b| ≤ L 0) (hM_pos : ∀ k, 0 < M k)
    (hM0 : ∀ x, |pulseProto d β x| ≤ M 0)
    (hMk : ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 →
      ∀ x, ‖iteratedFDeriv ℝ k.1 (pulseProto d β) x‖ ≤ M k)
    (hr_le : r ≤ rmaxScale β L Lβ 0 M) : pulseField hd β Lβ r b z ∈ odeSmoothClass d β L Lβ := by
  have hL_nn : ∀ k, 0 ≤ L k := fun k ↦ if hk : k = 0 then hk ▸ hL0.le else hLk k hk
  rw [mem_odeSmoothClass_iff]; intro j; by_cases hj0 : j = ⟨0, by omega⟩
  · subst hj0; simpa only [pulseField_ofLp_zero] using
      const_mem_holderClassScalar hβ hb hL_nn hLβ.le
  · by_cases hj1 : j = ⟨1, by omega⟩
    · subst hj1; rw [show (fun x ↦ (pulseField hd β Lβ r b z x).ofLp ⟨1, by omega⟩) =
          scaledShift β Lβ r 0 z (pulseProto d β) by ext x; simp [hj0]]
      exact scaledShift_mem_holderClassScalar_of_le_rmaxScale hβ
        (pulseProto_mem_holderSeminormClass d β)
        (isTimesDifferentiable_of_contDiff_top (contDiff_pulseProto d β) _)
        hLβ hr (by simpa using hL0) hLk hM_pos hM0 hMk hr_le
    · rw [show (fun x ↦ (pulseField hd β Lβ r b z x).ofLp j) = fun _ ↦ 0 by ext x; simp [hj0, hj1]]
      exact const_mem_holderClassScalar hβ (by simpa using hL0.le) hL_nn hLβ.le

/-- Multi-pulse smoothness: for
`0 ≤ r ≤ rmaxScale β L Lβ 0 (fun _ ↦ 2 * 3 ^ (strictFloorNat β + 1))`
and pairwise `2r`-separated centers `z : Fin J → ℝ^d`, `pulseSumField hd β Lβ r b z` belongs to
`odeSmoothClass d β L Lβ` whenever `|b| ≤ L 0`. -/
theorem pulseSumField_mem_odeSmoothClass {d J : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ r b : ℝ} {z : Fin J → EuclideanSpace ℝ (Fin d)}
    (hL0 : 0 < L 0) (hLk : ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 → 0 ≤ L k)
    (hLβ : 0 < Lβ) (hr : 0 ≤ r) (hb : |b| ≤ L 0)
    (hsep : Pairwise fun i j ↦ 2 * r ≤ dist (z i) (z j))
    (hr_le : r ≤ rmaxScale β L Lβ 0 (fun _ ↦ 2 * (3 : ℝ) ^ (strictFloorNat β + 1))) :
    pulseSumField hd β Lβ r b z ∈ odeSmoothClass d β L Lβ := by
  have hL_nn : ∀ k, 0 ≤ L k := fun k ↦ if hk : k = 0 then hk ▸ hL0.le else hLk k hk
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [funext (pulseSumField_zero_radius hd hβ Lβ b z)]
    refine const_mem_odeSmoothClass hβ (fun j ↦ ?_) hL_nn hLβ.le
    by_cases hj : j = ⟨0, by omega⟩
    · subst hj; simpa [basisVec_ofLp] using hb
    · simp [basisVec_ofLp, hj, hL0.le]
  · rw [mem_odeSmoothClass_iff]; intro j; by_cases hj0 : j = ⟨0, by omega⟩
    · subst hj0
      simpa only [pulseSumField_ofLp_zero] using const_mem_holderClassScalar hβ hb hL_nn hLβ.le
    · by_cases hj1 : j = ⟨1, by omega⟩
      · subst hj1
        let M : Fin (strictFloorNat β + 1) → ℝ := fun _ ↦ 2 * (3 : ℝ) ^ (strictFloorNat β + 1)
        have h3 := norm_iteratedFDeriv_le_three_pow_of_support_ball (by omega : 0 < d) hβ
          (pulseProto_mem_holderSeminormClass d β) ((contDiff_pulseProto d β).of_le (by simp))
          (support_pulseProto_subset_ball d β)
        have h2 : (fun x ↦ 2 * pulseProto d β x) ∈ holderSeminormClass d β 1 := by
          have hhalf := pulseProto_mem_holderSeminormClass_half d β; by_cases hβ1 : β ≤ 1
          · rw [mem_holderSeminormClass_of_mem_Ioc ⟨hβ, hβ1⟩] at hhalf ⊢
            exact fun x y ↦ by rw [← mul_sub, abs_mul, abs_of_pos two_pos]; linarith [hhalf x y]
          · rw [mem_holderSeminormClass_of_one_lt (not_le.mp hβ1)] at hhalf ⊢
            refine ⟨isTimesDifferentiable_of_contDiff_top
              (contDiff_const.mul (contDiff_pulseProto d β)) _, fun x y ↦ ?_⟩
            have hd2 (w : EuclideanSpace ℝ (Fin d)) :
                iteratedFDeriv ℝ (strictFloorNat β) ((2 : ℝ) • pulseProto d β) w =
                  (2 : ℝ) • iteratedFDeriv ℝ (strictFloorNat β) (pulseProto d β) w :=
              iteratedFDeriv_const_smul_apply ((contDiff_pulseProto d β).contDiffAt.of_le (by simp))
            change ‖iteratedFDeriv ℝ (strictFloorNat β) ((2 : ℝ) • pulseProto d β) x -
              iteratedFDeriv ℝ (strictFloorNat β) ((2 : ℝ) • pulseProto d β) y‖ ≤ _
            rw [hd2 x, hd2 y, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
            linarith [hhalf.2 x y]
        have hrmax_half : r ≤ rmaxScale β (fun k ↦ L k / 2) (Lβ / 2) 0 M := by
          refine le_trans hr_le ?_; rw [rmaxScale_def, rmaxScale_def, Finset.le_inf'_iff]
          intro k _; refine (Finset.inf'_le _ (Finset.mem_univ k)).trans_eq ?_
          by_cases hk : k = 0 <;> simp [hk, M] <;> field_simp
        let g : Fin J → EuclideanSpace ℝ (Fin d) → ℝ :=
          fun i x ↦ Lβ * r ^ β * pulseProto d β (r⁻¹ • (x - z i))
        have hg_mem (i : Fin J) : g i ∈ holderClassScalar d β (fun k ↦ L k / 2) (Lβ / 2) := by
          rw [show g i = scaledShift β (Lβ / 2) r 0 (z i) (fun x ↦ 2 * pulseProto d β x) by
            ext x; simp [g]; ring]
          refine scaledShift_mem_holderClassScalar_of_le_rmaxScale hβ h2
            (isTimesDifferentiable_of_contDiff_top (contDiff_const.mul (contDiff_pulseProto d β)) _)
            (half_pos hLβ) hr_pos (by simpa using half_pos hL0)
            (fun k hk ↦ div_nonneg (hLk k hk) zero_le_two) (fun _ ↦ by dsimp [M]; positivity)
            (fun x ↦ ?_) (fun k _ x ↦ ?_) hrmax_half
          · have h0 := h3 0 (Nat.zero_le _) x; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
            rw [abs_mul, abs_of_pos two_pos]; dsimp [M]; linarith
          · change ‖iteratedFDeriv ℝ k.1 ((2 : ℝ) • pulseProto d β) x‖ ≤ M k
            rw [iteratedFDeriv_const_smul_apply
              ((contDiff_pulseProto d β).contDiffAt.of_le (by simp)),
              norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
            exact mul_le_mul_of_nonneg_left (h3 k.1 (Nat.lt_succ_iff.mp k.2) x) zero_le_two
        have hg_deriv (k : Fin (strictFloorNat β + 1)) (i : Fin J)
            (x : EuclideanSpace ℝ (Fin d)) : ‖iteratedFDeriv ℝ k.1 (g i) x‖ ≤ L k / 2 := by
          have hk_mem := (mem_holderClassScalar_iff.mp (hg_mem i)).2 k
          rcases eq_or_ne k 0 with rfl | hk
          · rw [Fin.val_zero, Nat.cast_zero, mem_holderSeminormClass_zero_iff] at hk_mem
            rw [Fin.val_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hk_mem x
          · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
            rw [mem_holderSeminormClass_natCast_iff] at hk_mem
            simp only [hk_pos.ne', ↓reduceIte] at hk_mem
            have hlip := norm_fderiv_le_of_lip' (𝕜 := ℝ) (div_nonneg (hL_nn k) zero_le_two)
              (Filter.Eventually.of_forall fun y ↦ hk_mem.2 y x)
            rwa [norm_fderiv_iteratedFDeriv, Nat.sub_add_cancel hk_pos] at hlip
        have htsum := add_tsum_mem_holderClassScalar_of_disjoint_balls (by omega : 0 < d) hβ
          (fun i j hij ↦ hsep hij) (fun i x hx ↦ mem_ball_of_pulseProto_ne_zero β hr_pos
            (right_ne_zero_of_mul (Function.mem_support.mp hx)))
          (fun i ↦ contDiff_const.mul ((contDiff_pulseProto d β).comp
            ((contDiff_id.sub contDiff_const).const_smul r⁻¹)))
          (fun _ ↦ ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩) (L_pert := L) (Lβ_pert := Lβ)
          hLβ.le (fun i ↦ (mem_holderClassScalar_iff.mp (hg_mem i)).1) hg_deriv (c := 0)
          (L := L) (Lβ := Lβ) (by simp; linarith) (fun k _ ↦ half_le_self (hL_nn k)) le_rfl hL_nn
        rwa [show (fun x ↦ (pulseSumField hd β Lβ r b z x).ofLp ⟨1, by omega⟩) =
          fun x ↦ (0 : ℝ) + ∑' i : Fin J, g i x by
            ext x; rw [zero_add, tsum_fintype]; simp [hj0, g]]
      · rw [show (fun x ↦ (pulseSumField hd β Lβ r b z x).ofLp j) = fun _ ↦ 0 by
          ext x; simp [hj0, hj1]]
        exact const_mem_holderClassScalar hβ (by simpa using hL0.le) hL_nn hLβ.le

private def reflectCoordZero {d : ℕ} (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
    (2 : ℝ) • ((EuclideanSpace.proj ⟨0, hd⟩).smulRight (basisVec ⟨0, hd⟩))

private lemma reflectCoordZero_ofLp_zero {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) :
    (reflectCoordZero hd v).ofLp ⟨0, hd⟩ = -v.ofLp ⟨0, hd⟩ := by simp [reflectCoordZero]; ring

private lemma reflectCoordZero_ofLp_ne {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d))
    {k : Fin d} (hk : k ≠ ⟨0, hd⟩) : (reflectCoordZero hd v).ofLp k = v.ofLp k := by
  simp [reflectCoordZero, hk]

private lemma norm_reflectCoordZero {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖reflectCoordZero hd v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_coordProj_sq_add_deleteCoordProj_sq ⟨0, hd⟩,
    norm_sq_eq_coordProj_sq_add_deleteCoordProj_sq ⟨0, hd⟩]
  have hdel : deleteCoordProj ⟨0, hd⟩ (reflectCoordZero hd v) = deleteCoordProj ⟨0, hd⟩ v := by
    ext i; rw [deleteCoordProj_ofLp, deleteCoordProj_ofLp, reflectCoordZero_ofLp_ne hd v]
    intro h
    have hv : ((Fin.cast (Nat.sub_add_cancel hd).symm ⟨0, hd⟩).succAbove i).val = 0 := by
      simpa using congrArg Fin.val h
    exact Fin.succAbove_ne (Fin.cast (Nat.sub_add_cancel hd).symm ⟨0, hd⟩) i (Fin.ext hv)
  rw [coordProj_apply, reflectCoordZero_ofLp_zero, coordProj_apply, hdel]; ring

private lemma pulseField_conj_reflect {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z w : EuclideanSpace ℝ (Fin d)) :
    -(reflectCoordZero (by omega) (pulseField hd β Lβ r b z w)) =
      pulseField hd β Lβ r b (reflectCoordZero (by omega) z) (reflectCoordZero (by omega) w) := by
  let hd0 : 0 < d := by omega
  let R := reflectCoordZero hd0
  ext i; by_cases hi0 : i = ⟨0, hd0⟩
  · subst hi0; rw [PiLp.neg_apply, reflectCoordZero_ofLp_zero hd0]; simp
  · by_cases hi1 : i = ⟨1, by omega⟩
    · subst hi1; rw [PiLp.neg_apply, reflectCoordZero_ofLp_ne hd0 _ hi0,
        show (pulseField hd β Lβ r b z w).ofLp ⟨1, by omega⟩ =
          Lβ * r ^ β * pulseProto d β (r⁻¹ • (w - z)) by simp [hi0],
        show (pulseField hd β Lβ r b (R z) (R w)).ofLp ⟨1, by omega⟩ =
          Lβ * r ^ β * pulseProto d β (r⁻¹ • (R w - R z)) by simp [hi0],
        show r⁻¹ • (R w - R z) = R (r⁻¹ • (w - z)) by rw [← R.map_sub, R.map_smul],
        pulseProto_def, pulseProto_def, dite_eq_left_of_eq_true (eq_true hd0),
        dite_eq_left_of_eq_true (eq_true hd0), norm_reflectCoordZero hd0,
        reflectCoordZero_ofLp_zero hd0, deriv_pulseKernel_neg]; ring
    · rw [PiLp.neg_apply, reflectCoordZero_ofLp_ne hd0 _ hi0]; simp [hi0, hi1]

private lemma odeFlow_pulseField_neg_eq_reflect {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    reflectCoordZero (by omega) (odeFlow (pulseField hd β Lβ r b z) x (-t)) =
      odeFlow (pulseField hd β Lβ r b (reflectCoordZero (by omega) z))
        (reflectCoordZero (by omega) x) t := by
  let R := reflectCoordZero (by omega : 0 < d); let f := pulseField hd β Lβ r b z
  have hγ : ∀ s, HasDerivAt (fun τ ↦ R (odeFlow f x (-τ)))
      (pulseField hd β Lβ r b (R z) (R (odeFlow f x (-s)))) s := fun s ↦ by
    have hsc := (hasDerivAt_odeFlow (exists_lipschitzWith_pulseField hd β Lβ r b z) x (-s)).scomp
      s (hasDerivAt_id s).neg
    rw [neg_one_smul] at hsc; have h2 := R.hasFDerivAt.comp_hasDerivAt s hsc
    rwa [R.map_neg, pulseField_conj_reflect] at h2
  have heq := eq_odeFlow_of_hasDerivAt (exists_lipschitzWith_pulseField hd β Lβ r b (R z)) hγ
  simp only [neg_zero, odeFlow_zero] at heq; exact congrFun heq t

/-- **Lemma A.9(ii)**: for `b ≠ 0`, `x ∈ ℝ^d`, and
`tz = coordProj ⟨0, _⟩ (z - x) / b`, every coordinate `k` with `1 ≤ k.1` of the trajectory
`odeFlow (pulseField hd β Lβ r b z) x` is symmetric around `tz`:
`(U(f, x, tz + t))_k = (U(f, x, tz - t))_k` for all `t ∈ ℝ`. -/
theorem odeFlow_pulseField_symm {d : ℕ} (hd : 2 ≤ d) (β Lβ r : ℝ) {b : ℝ} (hb : b ≠ 0)
    (z x : EuclideanSpace ℝ (Fin d)) (t : ℝ) {k : Fin d} (hk : 1 ≤ k.1) :
    (odeFlow (pulseField hd β Lβ r b z) x (coordProj ⟨0, by omega⟩ (z - x) / b + t)).ofLp k =
      (odeFlow (pulseField hd β Lβ r b z) x (coordProj ⟨0, by omega⟩ (z - x) / b - t)).ofLp k := by
  let hd0 : 0 < d := by omega
  let R := reflectCoordZero hd0
  let f := pulseField hd β Lβ r b z; let tz := coordProj ⟨0, hd0⟩ (z - x) / b
  have hlip := exists_lipschitzWith_pulseField hd β Lβ r b z
  have hR_fix : R (odeFlow f x tz - z) = odeFlow f x tz - z := by
    ext i; by_cases hi : i = ⟨0, hd0⟩
    · subst hi; rw [reflectCoordZero_ofLp_zero, PiLp.sub_apply, odeFlow_pulseField_ofLp_zero]
      simp only [tz, coordProj_apply, PiLp.sub_apply]; rw [mul_div_cancel₀ _ hb]; ring
    · exact reflectCoordZero_ofLp_ne hd0 _ hi
  have htrans (s : ℝ) : odeFlow (pulseField hd β Lβ r b 0) (odeFlow f x tz - z) s =
      odeFlow f (odeFlow f x tz) s - z := by
    have hγ : ∀ τ, HasDerivAt (fun τ ↦ odeFlow f (odeFlow f x tz) τ - z)
        (pulseField hd β Lβ r b 0 (odeFlow f (odeFlow f x tz) τ - z)) τ := fun τ ↦ by
      rw [show pulseField hd β Lβ r b 0 (odeFlow f (odeFlow f x tz) τ - z) =
          f (odeFlow f (odeFlow f x tz) τ) by simp [f]]
      exact (hasDerivAt_odeFlow hlip _ τ).sub_const z
    have heq := eq_odeFlow_of_hasDerivAt (exists_lipschitzWith_pulseField hd β Lβ r b 0) hγ
    simp only [odeFlow_zero] at heq; exact (congrFun heq s).symm
  have hconj := odeFlow_pulseField_neg_eq_reflect hd β Lβ r b 0 (odeFlow f x tz - z) t
  rw [map_zero, hR_fix, htrans t, htrans (-t)] at hconj
  have hk_ne : k ≠ ⟨0, hd0⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have hpt := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp k) hconj.symm
  rw [reflectCoordZero_ofLp_ne hd0 _ hk_ne, PiLp.sub_apply, PiLp.sub_apply, sub_left_inj] at hpt
  rwa [← odeFlow_semigroup hlip x tz t, sub_eq_add_neg, ← odeFlow_semigroup hlip x tz (-t)]

/-! ### Global additive and exponential Grönwall bounds (Lemma A.11) -/

/-- Dimension- and smoothness-dependent constant `c_{d, β} > 0` in Lemma A.11. -/
def pulseGronwallConst (d : ℕ) (β : ℝ) : ℝ := 4 * pulseProtoBound d β

lemma pulseGronwallConst_def (d : ℕ) (β : ℝ) :
    pulseGronwallConst d β = 4 * pulseProtoBound d β := by rfl

/-- Positivity of `pulseGronwallConst d β`. -/
lemma pulseGronwallConst_pos (d : ℕ) (β : ℝ) : 0 < pulseGronwallConst d β := by
  change 0 < 4 * pulseProtoBound d β; linarith [pulseProtoBound_pos d β]

private lemma continuous_pulseProto_flow {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun s ↦ pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x s - z)) :=
  (contDiff_pulseProto d β).continuous.comp
    (((continuous_odeFlow_apply _ x).sub continuous_const).const_smul r⁻¹)

private lemma pulseProto_diff_abs_le {d : ℕ} (β : ℝ) {r : ℝ} (hr : 0 < r)
    (z u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    |pulseProto d β (r⁻¹ • (u₁ - z)) - pulseProto d β (r⁻¹ • (u₂ - z))| ≤
      pulseProtoBound d β * r⁻¹ * ‖u₁ - u₂‖ := by
  have h := abs_pulseProto_sub_le_bound d β (r⁻¹ • (u₁ - z)) (r⁻¹ • (u₂ - z))
  rw [show r⁻¹ • (u₁ - z) - r⁻¹ • (u₂ - z) = r⁻¹ • (u₁ - u₂) by
    rw [← smul_sub, sub_sub_sub_cancel_right], norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), ← mul_assoc] at h
  exact h

/-- Duhamel difference formula for two trajectories of `pulseField`. -/
lemma pulseField_diff_eq_add_smul {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z x₁ x₂ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    odeFlow (pulseField hd β Lβ r b z) x₁ t - odeFlow (pulseField hd β Lβ r b z) x₂ t =
      (x₁ - x₂) + (∫ s in (0 : ℝ)..t, Lβ * r ^ β *
        (pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x₁ s - z)) -
          pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x₂ s - z)))) •
        basisVec ⟨1, by omega⟩ := by
  ext i; by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0; simp [odeFlow_pulseField_ofLp_zero]
  · by_cases hi1 : i = ⟨1, by omega⟩
    · subst hi1; rw [PiLp.sub_apply, odeFlow_pulseField_ofLp_one, odeFlow_pulseField_ofLp_one,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, basisVec_ofLp, smul_eq_mul]
      simp only [↓reduceIte, mul_one]
      have hsub := intervalIntegral.integral_sub
        (((continuous_const (y := Lβ * r ^ β)).mul
          (continuous_pulseProto_flow hd β Lβ r b z x₁)).intervalIntegrable (μ := volume) 0 t)
        (((continuous_const (y := Lβ * r ^ β)).mul
          (continuous_pulseProto_flow hd β Lβ r b z x₂)).intervalIntegrable (μ := volume) 0 t)
      have hm : (∫ s in (0 : ℝ)..t, Lβ * r ^ β *
          (pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x₁ s - z)) -
            pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x₂ s - z)))) =
          (∫ s in (0 : ℝ)..t, Lβ * r ^ β *
            pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x₁ s - z))) -
          ∫ s in (0 : ℝ)..t, Lβ * r ^ β *
            pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x₂ s - z)) :=
        (intervalIntegral.integral_congr fun s _ ↦ mul_sub _ _ _).trans hsub
      linarith [hm]
    · simp [odeFlow_pulseField_ofLp_ge_two hd β Lβ r b z _ t (fin_ge_two_of_ne hd hi0 hi1),
        basisVec_ofLp, hi1]

private lemma pulseField_diff_eq_add_smul_interval {d : ℕ} (hd : 2 ≤ d) (β Lβ r b : ℝ)
    (z x₁ x₂ : EuclideanSpace ℝ (Fin d)) (u v : ℝ) :
    odeFlow (pulseField hd β Lβ r b z) x₁ v - odeFlow (pulseField hd β Lβ r b z) x₂ v =
      (odeFlow (pulseField hd β Lβ r b z) x₁ u - odeFlow (pulseField hd β Lβ r b z) x₂ u) +
        (∫ s in u..v, Lβ * r ^ β *
          (pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x₁ s - z)) -
            pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x₂ s - z)))) •
          basisVec ⟨1, by omega⟩ := by
  let f := pulseField hd β Lβ r b z; have hlip := exists_lipschitzWith_pulseField hd β Lβ r b z
  rw [show odeFlow f x₁ v = odeFlow f (odeFlow f x₁ u) (v - u) by
        rw [odeFlow_semigroup hlip, add_sub_cancel],
      show odeFlow f x₂ v = odeFlow f (odeFlow f x₂ u) (v - u) by
        rw [odeFlow_semigroup hlip, add_sub_cancel], pulseField_diff_eq_add_smul]; congr 2
  have hcomp := intervalIntegral.integral_comp_add_right (fun s ↦ Lβ * r ^ β *
    (pulseProto d β (r⁻¹ • (odeFlow f x₁ s - z)) -
      pulseProto d β (r⁻¹ • (odeFlow f x₂ s - z)))) u (a := 0) (b := v - u)
  rw [zero_add, sub_add_cancel] at hcomp; rw [← hcomp]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change Lβ * r ^ β * (pulseProto d β (r⁻¹ • (odeFlow f (odeFlow f x₁ u) s - z)) -
    pulseProto d β (r⁻¹ • (odeFlow f (odeFlow f x₂ u) s - z))) = _
  rw [odeFlow_semigroup hlip, odeFlow_semigroup hlip, add_comm u s]

/-- Support localization in time: `pulseProto` along a `pulseField` trajectory vanishes outside
the first-coordinate transit slab `((z_0 - x_0 - r) / b, (z_0 - x_0 + r) / b)`. -/
lemma pulseProto_trajectory_zero_outside_slab {d : ℕ} (hd : 2 ≤ d) (β Lβ : ℝ)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (z x : EuclideanSpace ℝ (Fin d)) {s : ℝ}
    (hs : s ∉ Set.Ioo ((z.ofLp ⟨0, by omega⟩ - x.ofLp ⟨0, by omega⟩ - r) / b)
      ((z.ofLp ⟨0, by omega⟩ - x.ofLp ⟨0, by omega⟩ + r) / b)) :
    pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x s - z)) = 0 := by
  by_contra hne
  have hball := mem_ball_of_pulseProto_ne_zero β hr hne; rw [Metric.mem_ball, dist_eq_norm] at hball
  have hcoord : |(odeFlow (pulseField hd β Lβ r b z) x s - z).ofLp ⟨0, by omega⟩| < r := by
    simpa [coordProj_apply] using
      (abs_coordProj_le ⟨0, by omega⟩ (odeFlow (pulseField hd β Lβ r b z) x s - z)).trans_lt hball
  rw [PiLp.sub_apply, odeFlow_pulseField_ofLp_zero, abs_lt] at hcoord
  exact hs ⟨(div_lt_iff₀ hb).mpr (by linarith [hcoord.1]),
    (lt_div_iff₀ hb).mpr (by linarith [hcoord.2])⟩

private lemma abs_integral_le_of_indicator {g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hg : ∀ s, |g s| ≤ Set.indicator (Set.Icc a b) (fun _ ↦ C) s) (t : ℝ) :
    |∫ s in (0 : ℝ)..t, g s| ≤ C * (b - a) := by
  have hint : Integrable (Set.indicator (Set.Icc a b) fun _ ↦ C) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hstep {u v : ℝ} (huv : u ≤ v) : |∫ s in u..v, g s| ≤ C * (b - a) :=
    calc |∫ s in u..v, g s| ≤ ∫ s in u..v, |g s| :=
          intervalIntegral.abs_integral_le_integral_abs huv
      _ = ∫ s in Set.Ioc u v, |g s| := intervalIntegral.integral_of_le huv
      _ ≤ ∫ s in Set.Ioc u v, Set.indicator (Set.Icc a b) (fun _ ↦ C) s :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hint.integrableOn
            (ae_of_all _ hg)
      _ ≤ ∫ s, Set.indicator (Set.Icc a b) (fun _ ↦ C) s :=
          setIntegral_le_integral hint (ae_of_all _ fun s ↦ Set.indicator_nonneg (fun _ _ ↦ hC) s)
      _ = C * (b - a) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const,
            Real.volume_real_Icc_of_le hab]; ring
  exact (le_total 0 t).elim hstep fun ht ↦ by
    rw [intervalIntegral.integral_symm, abs_neg]; exact hstep ht

/-- Uniform integral bound `|∫_0^t pulseProto((u(s) - z) / r) ds| ≤ pulseProtoBound d β * (2r / b)`
along any `pulseField` trajectory. -/
lemma abs_integral_pulseProto_trajectory_le {d : ℕ} (hd : 2 ≤ d) (β Lβ : ℝ)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (z x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    |∫ s in (0 : ℝ)..t, pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x s - z))| ≤
      pulseProtoBound d β * (2 * r / b) := by
  let a₁ := (z.ofLp ⟨0, by omega⟩ - x.ofLp ⟨0, by omega⟩ - r) / b
  let b₁ := (z.ofLp ⟨0, by omega⟩ - x.ofLp ⟨0, by omega⟩ + r) / b
  have hle := abs_integral_le_of_indicator (a := a₁) (b := b₁)
    (div_le_div_of_nonneg_right (by linarith) hb.le) (pulseProtoBound_pos d β).le (g := fun s ↦
      pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x s - z))) (fun s ↦ by
    by_cases hs : s ∈ Set.Icc a₁ b₁
    · rw [Set.indicator_of_mem hs]; exact abs_pulseProto_le_bound _ _ _
    · rw [Set.indicator_of_notMem hs, pulseProto_trajectory_zero_outside_slab hd β Lβ hr hb z x
        (fun h ↦ hs (Set.Ioo_subset_Icc_self h)), abs_zero]) t
  exact hle.trans_eq (by congr 1; dsimp [a₁, b₁]; field_simp [hb.ne']; ring)

/-- **Lemma A.11(i)**: additive trajectory separation
bound `‖u_1(t) - u_2(t)‖ ≤ ‖x_1 - x_2‖ + c_{d, β} * Lβ * b⁻¹ * r ^ (β + 1)` for all `t ∈ ℝ`. -/
theorem norm_odeFlow_pulseField_sub_le_add {d : ℕ} (hd : 2 ≤ d) {β Lβ r b : ℝ}
    (_hβ : 0 < β) (hLβ : 0 < Lβ) (hr : 0 < r) (hb : 0 < b)
    (z x₁ x₂ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖odeFlow (pulseField hd β Lβ r b z) x₁ t - odeFlow (pulseField hd β Lβ r b z) x₂ t‖ ≤
      ‖x₁ - x₂‖ + pulseGronwallConst d β * Lβ * b⁻¹ * r ^ (β + 1) := by
  let f := pulseField hd β Lβ r b z; rw [pulseField_diff_eq_add_smul]
  have hint_split : (∫ s in (0 : ℝ)..t, Lβ * r ^ β *
      (pulseProto d β (r⁻¹ • (odeFlow f x₁ s - z)) -
        pulseProto d β (r⁻¹ • (odeFlow f x₂ s - z)))) =
      Lβ * r ^ β * ((∫ s in (0 : ℝ)..t, pulseProto d β (r⁻¹ • (odeFlow f x₁ s - z))) -
        ∫ s in (0 : ℝ)..t, pulseProto d β (r⁻¹ • (odeFlow f x₂ s - z))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((continuous_pulseProto_flow hd β Lβ r b z x₁).intervalIntegrable 0 t)
      ((continuous_pulseProto_flow hd β Lβ r b z x₂).intervalIntegrable 0 t)]
  calc _ ≤ ‖x₁ - x₂‖ + Lβ * r ^ β * |(∫ s in (0 : ℝ)..t,
          pulseProto d β (r⁻¹ • (odeFlow f x₁ s - z))) -
          ∫ s in (0 : ℝ)..t, pulseProto d β (r⁻¹ • (odeFlow f x₂ s - z))| :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs,
          hint_split, abs_mul, abs_of_pos (mul_pos hLβ (Real.rpow_pos_of_pos hr β))])
    _ ≤ ‖x₁ - x₂‖ + Lβ * r ^ β * (pulseProtoBound d β * (2 * r / b) +
          pulseProtoBound d β * (2 * r / b)) := by
        gcongr; exact (abs_sub _ _).trans (add_le_add
          (abs_integral_pulseProto_trajectory_le hd β Lβ hr hb z x₁ t)
          (abs_integral_pulseProto_trajectory_le hd β Lβ hr hb z x₂ t))
    _ = ‖x₁ - x₂‖ + pulseGronwallConst d β * Lβ * b⁻¹ * r ^ (β + 1) := by
        rw [Real.rpow_add hr, Real.rpow_one, div_eq_mul_inv]
        change _ = _ + (4 * _) * _ * _ * _; ring

/-- Width bound `≤ 3 * r / b` for the union of transit slabs of two trajectories separated
initially by `‖p₁ - p₂‖ < r`. -/
lemma slab_union_width_le {d : ℕ} (hd : 0 < d) {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (z : EuclideanSpace ℝ (Fin d)) {p₁ p₂ : EuclideanSpace ℝ (Fin d)} (hlt : ‖p₁ - p₂‖ < r) :
    min ((z.ofLp ⟨0, hd⟩ - p₁.ofLp ⟨0, hd⟩ - r) / b)
        ((z.ofLp ⟨0, hd⟩ - p₂.ofLp ⟨0, hd⟩ - r) / b) ≤
      max ((z.ofLp ⟨0, hd⟩ - p₁.ofLp ⟨0, hd⟩ + r) / b)
        ((z.ofLp ⟨0, hd⟩ - p₂.ofLp ⟨0, hd⟩ + r) / b) ∧
    max ((z.ofLp ⟨0, hd⟩ - p₁.ofLp ⟨0, hd⟩ + r) / b)
        ((z.ofLp ⟨0, hd⟩ - p₂.ofLp ⟨0, hd⟩ + r) / b) -
      min ((z.ofLp ⟨0, hd⟩ - p₁.ofLp ⟨0, hd⟩ - r) / b)
        ((z.ofLp ⟨0, hd⟩ - p₂.ofLp ⟨0, hd⟩ - r) / b) ≤ 3 * r / b := by
  let i0 : Fin d := ⟨0, hd⟩
  refine ⟨(min_le_left _ _).trans
    ((div_le_div_of_nonneg_right (by linarith) hb.le).trans (le_max_left _ _)), ?_⟩
  have hcoord : |p₁.ofLp i0 - p₂.ofLp i0| ≤ r := by
    simpa [coordProj_apply] using (abs_coordProj_le i0 (p₁ - p₂)).trans hlt.le
  rw [abs_le] at hcoord
  have hmin : (z.ofLp i0 - max (p₁.ofLp i0) (p₂.ofLp i0) - r) / b ≤
      min ((z.ofLp i0 - p₁.ofLp i0 - r) / b) ((z.ofLp i0 - p₂.ofLp i0 - r) / b) :=
    le_min (div_le_div_of_nonneg_right (by linarith [le_max_left (p₁.ofLp i0) (p₂.ofLp i0)]) hb.le)
      (div_le_div_of_nonneg_right (by linarith [le_max_right (p₁.ofLp i0) (p₂.ofLp i0)]) hb.le)
  have hmax : max ((z.ofLp i0 - p₁.ofLp i0 + r) / b) ((z.ofLp i0 - p₂.ofLp i0 + r) / b) ≤
      (z.ofLp i0 - min (p₁.ofLp i0) (p₂.ofLp i0) + r) / b :=
    max_le (div_le_div_of_nonneg_right (by linarith [min_le_left (p₁.ofLp i0) (p₂.ofLp i0)]) hb.le)
      (div_le_div_of_nonneg_right (by linarith [min_le_right (p₁.ofLp i0) (p₂.ofLp i0)]) hb.le)
  have hdiff_mm : max (p₁.ofLp i0) (p₂.ofLp i0) - min (p₁.ofLp i0) (p₂.ofLp i0) ≤ r := by
    rcases le_total (p₁.ofLp i0) (p₂.ofLp i0) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]; linarith
    · rw [max_eq_left hle, min_eq_right hle]; linarith
  calc _ ≤ (z.ofLp i0 - min (p₁.ofLp i0) (p₂.ofLp i0) + r) / b -
          (z.ofLp i0 - max (p₁.ofLp i0) (p₂.ofLp i0) - r) / b := sub_le_sub hmax hmin
    _ = (max (p₁.ofLp i0) (p₂.ofLp i0) - min (p₁.ofLp i0) (p₂.ofLp i0) + 2 * r) / b := by ring
    _ ≤ (r + 2 * r) / b := div_le_div_of_nonneg_right (by linarith) hb.le
    _ = 3 * r / b := by ring

private lemma pulseProto_diff_outside_slab_union {d : ℕ} (hd : 2 ≤ d) (β Lβ : ℝ)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (z x₁ x₂ : EuclideanSpace ℝ (Fin d)) {s : ℝ}
    (hs : s ∉ Set.Ioo
      (min ((z.ofLp ⟨0, by omega⟩ - x₁.ofLp ⟨0, by omega⟩ - r) / b)
        ((z.ofLp ⟨0, by omega⟩ - x₂.ofLp ⟨0, by omega⟩ - r) / b))
      (max ((z.ofLp ⟨0, by omega⟩ - x₁.ofLp ⟨0, by omega⟩ + r) / b)
        ((z.ofLp ⟨0, by omega⟩ - x₂.ofLp ⟨0, by omega⟩ + r) / b))) :
    Lβ * r ^ β * (pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x₁ s - z)) -
      pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r b z) x₂ s - z))) = 0 := by
  rw [pulseProto_trajectory_zero_outside_slab hd β Lβ hr hb z x₁ fun hm ↦
      hs ⟨(min_le_left _ _).trans_lt hm.1, hm.2.trans_le (le_max_left _ _)⟩,
    pulseProto_trajectory_zero_outside_slab hd β Lβ hr hb z x₂ fun hm ↦
      hs ⟨(min_le_right _ _).trans_lt hm.1, hm.2.trans_le (le_max_right _ _)⟩,
    sub_self, mul_zero]

private lemma norm_odeFlow_pulseField_sub_le_mul_exp_nonneg {d : ℕ} (hd : 2 ≤ d) {β Lβ r b : ℝ}
    (hβ : 0 < β) (hLβ : 0 < Lβ) (hr : 0 < r) (hb : 0 < b)
    (z x₁ x₂ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    ‖odeFlow (pulseField hd β Lβ r b z) x₁ t - odeFlow (pulseField hd β Lβ r b z) x₂ t‖ ≤
      ‖x₁ - x₂‖ * Real.exp (pulseGronwallConst d β * Lβ * b⁻¹ * r ^ β) := by
  have hK_nn : 0 ≤ pulseGronwallConst d β * Lβ * b⁻¹ * r ^ β := by
    have := pulseGronwallConst_pos d β; positivity
  by_cases hdist : r ≤ ‖x₁ - x₂‖
  · have hadd := norm_odeFlow_pulseField_sub_le_add hd hβ hLβ hr hb z x₁ x₂ t
    rw [Real.rpow_add hr, Real.rpow_one] at hadd
    calc _ ≤ ‖x₁ - x₂‖ + (pulseGronwallConst d β * Lβ * b⁻¹ * r ^ β) * r := by linarith
      _ ≤ ‖x₁ - x₂‖ * (pulseGronwallConst d β * Lβ * b⁻¹ * r ^ β + 1) := by
          nlinarith [mul_le_mul_of_nonneg_left hdist hK_nn]
      _ ≤ ‖x₁ - x₂‖ * Real.exp (pulseGronwallConst d β * Lβ * b⁻¹ * r ^ β) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (norm_nonneg _)
  · let i0 : Fin d := ⟨0, by omega⟩; let f := pulseField hd β Lβ r b z
    let φ : ℝ → ℝ := fun s ↦ ‖odeFlow f x₁ s - odeFlow f x₂ s‖
    have hφ_cont : Continuous φ :=
      ((continuous_odeFlow_apply f x₁).sub (continuous_odeFlow_apply f x₂)).norm
    let a_star := min ((z.ofLp i0 - x₁.ofLp i0 - r) / b) ((z.ofLp i0 - x₂.ofLp i0 - r) / b)
    let b_star := max ((z.ofLp i0 - x₁.ofLp i0 + r) / b) ((z.ofLp i0 - x₂.ofLp i0 + r) / b)
    rcases slab_union_width_le (by omega) hr hb z (not_le.mp hdist) with ⟨hab_le, hspan⟩
    have hconst_out {u v : ℝ} (huv : u ≤ v) (hout : v ≤ a_star ∨ b_star ≤ u) : φ v = φ u := by
      have h0 : (∫ s in u..v, Lβ * r ^ β * (pulseProto d β (r⁻¹ • (odeFlow f x₁ s - z)) -
          pulseProto d β (r⁻¹ • (odeFlow f x₂ s - z)))) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le huv] at hs
        exact pulseProto_diff_outside_slab_union hd β Lβ hr hb z x₁ x₂ fun hm ↦
          hout.elim (fun hl ↦ by linarith [hs.1, hs.2, hm.1, hl])
            (fun hr' ↦ by linarith [hs.1, hs.2, hm.2, hr'])
      dsimp [φ]; rw [pulseField_diff_eq_add_smul_interval hd β Lβ r b z x₁ x₂ u v, h0, zero_smul,
        add_zero]
    change φ t ≤ ‖x₁ - x₂‖ * Real.exp (pulseGronwallConst d β * Lβ * b⁻¹ * r ^ β)
    by_cases htrivial : t ≤ a_star ∨ b_star ≤ 0
    · rw [htrivial.elim (fun h ↦ hconst_out ht (Or.inl h)) (fun h ↦ hconst_out ht (Or.inr h))]
      simp only [φ, odeFlow_zero]
      simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp hK_nn) (norm_nonneg (x₁ - x₂))
    · push Not at htrivial; let α := max 0 a_star; let β' := min t b_star
      have hα0 : φ α = ‖x₁ - x₂‖ := (le_total 0 a_star).elim
        (fun h ↦ by
          rw [show α = a_star from max_eq_right h, hconst_out h (Or.inl le_rfl)]; simp [φ])
        (fun h ↦ by rw [show α = 0 from max_eq_left h]; simp [φ])
      have hβ't : φ t = φ β' := (le_total t b_star).elim
        (fun h ↦ by rw [show β' = t from min_eq_left h])
        (fun h ↦ by rw [show β' = b_star from min_eq_right h]; exact hconst_out h (Or.inr le_rfl))
      let B := pulseProtoBound d β * Lβ * r ^ (β - 1)
      have hB_pos : 0 < B := by have := pulseProtoBound_pos d β; dsimp [B]; positivity
      have hgron_hyp : ∀ s ∈ Set.Icc α β', φ s ≤ ‖x₁ - x₂‖ + B * ∫ σ in α..s, φ σ := fun s hs ↦ by
        have h1 : φ s ≤ ‖x₁ - x₂‖ + |∫ σ in α..s, Lβ * r ^ β *
            (pulseProto d β (r⁻¹ • (odeFlow f x₁ σ - z)) -
              pulseProto d β (r⁻¹ • (odeFlow f x₂ σ - z)))| := by
          dsimp [φ]; rw [pulseField_diff_eq_add_smul_interval hd β Lβ r b z x₁ x₂ α s, ← hα0]
          exact (norm_add_le _ _).trans_eq
            (by rw [norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs])
        have hr_pow : Lβ * r ^ β * (pulseProtoBound d β * r⁻¹) = B := by
          dsimp [B]; rw [Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv]; ring
        have hint_le : |∫ σ in α..s, Lβ * r ^ β *
            (pulseProto d β (r⁻¹ • (odeFlow f x₁ σ - z)) -
              pulseProto d β (r⁻¹ • (odeFlow f x₂ σ - z)))| ≤ B * ∫ σ in α..s, φ σ :=
          (intervalIntegral.abs_integral_le_integral_abs hs.1).trans
            ((intervalIntegral.integral_mono_on hs.1
              (((continuous_const (y := Lβ * r ^ β)).mul
                ((continuous_pulseProto_flow hd β Lβ r b z x₁).sub
                  (continuous_pulseProto_flow hd β Lβ r b z x₂))).abs.intervalIntegrable α s)
              ((hφ_cont.const_mul B).intervalIntegrable α s) fun σ _ ↦ by
                change |Lβ * r ^ β * _| ≤ B * φ σ
                rw [abs_mul, abs_of_pos (mul_pos hLβ (Real.rpow_pos_of_pos hr β))]
                exact (mul_le_mul_of_nonneg_left (pulseProto_diff_abs_le β hr z _ _)
                  (by positivity)).trans_eq (by rw [← hr_pow]; ring)).trans_eq
              (intervalIntegral.integral_const_mul B _))
        linarith
      have hgron := gronwall_integral_Icc hφ_cont.continuousOn hB_pos hgron_hyp β'
        ⟨max_le (le_min ht htrivial.2.le) (le_min htrivial.1.le hab_le), le_rfl⟩
      have hexp_le : B * (β' - α) ≤ pulseGronwallConst d β * Lβ * b⁻¹ * r ^ β := by
        have hr_pow : r ^ (β - 1) * r = r ^ β := by
          rw [Real.rpow_sub hr, Real.rpow_one, div_mul_cancel₀ _ hr.ne']
        calc B * (β' - α) ≤ B * (3 * r / b) := mul_le_mul_of_nonneg_left
              ((sub_le_sub (min_le_right t b_star) (le_max_right 0 a_star)).trans hspan) hB_pos.le
          _ = 3 * pulseProtoBound d β * Lβ * b⁻¹ * r ^ β := by
              dsimp [B]; rw [div_eq_mul_inv, ← hr_pow]; ring
          _ ≤ (4 * pulseProtoBound d β) * Lβ * b⁻¹ * r ^ β := by
              nlinarith [(pulseProtoBound_pos d β).le,
                mul_nonneg (mul_nonneg hLβ.le (inv_pos.mpr hb).le) (Real.rpow_pos_of_pos hr β).le]
      exact hβ't ▸ hgron.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (norm_nonneg _))

/-- **Lemma A.11(ii)**: exponential Grönwall trajectory
separation bound `‖u_1(t) - u_2(t)‖ ≤ ‖x_1 - x_2‖ * Real.exp (c_{d, β} * Lβ * b⁻¹ * r ^ β)` for all
`t ∈ ℝ`. -/
theorem norm_odeFlow_pulseField_sub_le_mul_exp {d : ℕ} (hd : 2 ≤ d) {β Lβ r b : ℝ}
    (hβ : 0 < β) (hLβ : 0 < Lβ) (hr : 0 < r) (hb : 0 < b)
    (z x₁ x₂ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖odeFlow (pulseField hd β Lβ r b z) x₁ t - odeFlow (pulseField hd β Lβ r b z) x₂ t‖ ≤
      ‖x₁ - x₂‖ * Real.exp (pulseGronwallConst d β * Lβ * b⁻¹ * r ^ β) := by
  rcases le_total 0 t with ht | ht
  · exact norm_odeFlow_pulseField_sub_le_mul_exp_nonneg hd hβ hLβ hr hb z x₁ x₂ ht
  · let R := reflectCoordZero (by omega : 0 < d)
    have h1 := odeFlow_pulseField_neg_eq_reflect hd β Lβ r b z x₁ (-t)
    have h2 := odeFlow_pulseField_neg_eq_reflect hd β Lβ r b z x₂ (-t)
    rw [neg_neg] at h1 h2
    rw [show ‖odeFlow (pulseField hd β Lβ r b z) x₁ t - odeFlow (pulseField hd β Lβ r b z) x₂ t‖ =
        ‖odeFlow (pulseField hd β Lβ r b (R z)) (R x₁) (-t) -
          odeFlow (pulseField hd β Lβ r b (R z)) (R x₂) (-t)‖ by
          rw [← h1, ← h2, ← R.map_sub, norm_reflectCoordZero],
      ← show ‖R x₁ - R x₂‖ = ‖x₁ - x₂‖ by rw [← R.map_sub, norm_reflectCoordZero]]
    exact norm_odeFlow_pulseField_sub_le_mul_exp_nonneg hd hβ hLβ hr hb (R z) (R x₁) (R x₂)
      (neg_nonneg.mpr ht)

/-- Single-pulse displacement Lipschitz bound: under
`Lβ * r ^ β / b * max (pulseGronwallConst d β) (3 * exp 1 * pulseProtoBound d β) ≤ 1 / 4`, the
nonlinear displacement `D(p) = odeFlow (pulseField hd β Lβ r b z) p τ - (p + τ • (b • e_1))`
satisfies `‖D(p₁) - D(p₂)‖ ≤ (1 / 4) * ‖p₁ - p₂‖` and `‖D(p₁)‖ ≤ (1 / 8) * r`. -/
lemma single_pulse_disp_lip {d : ℕ} (hd : 2 ≤ d) {β Lβ r b : ℝ}
    (hβ : 0 < β) (hLβ : 0 < Lβ) (hr : 0 < r) (hb : 0 < b)
    (hsmall : Lβ * r ^ β / b *
      (max (pulseGronwallConst d β) (3 * Real.exp 1 * pulseProtoBound d β)) ≤ 1 / 4)
    (z p₁ p₂ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ‖(odeFlow (pulseField hd β Lβ r b z) p₁ τ - (p₁ + τ • (b • basisVec ⟨0, by omega⟩))) -
        (odeFlow (pulseField hd β Lβ r b z) p₂ τ - (p₂ + τ • (b • basisVec ⟨0, by omega⟩)))‖ ≤
      (1 / 4) * ‖p₁ - p₂‖ ∧
      ‖odeFlow (pulseField hd β Lβ r b z) p₁ τ - (p₁ + τ • (b • basisVec ⟨0, by omega⟩))‖ ≤
        (1 / 8) * r := by
  let i0 : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
  let f := pulseField hd β Lβ r b z; let v₀ : EuclideanSpace ℝ (Fin d) := b • basisVec i0
  have hG_le : Lβ * r ^ β / b * pulseGronwallConst d β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hsmall
  have hM_le : Lβ * r ^ β / b * (3 * Real.exp 1 * pulseProtoBound d β) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hsmall
  have hdisp_bound (p : EuclideanSpace ℝ (Fin d)) :
      ‖odeFlow f p τ - (p + τ • v₀)‖ ≤ (1 / 8) * r := by
    have h1 : odeFlow f p τ - (p + τ • v₀) =
        (∫ s in (0 : ℝ)..τ, Lβ * r ^ β * pulseProto d β (r⁻¹ • (odeFlow f p s - z))) •
          basisVec ⟨1, by omega⟩ := by
      ext i; by_cases hi0 : i = i0
      · subst hi0; simp [f, v₀, i0, odeFlow_pulseField_ofLp_zero, mul_comm]
      · by_cases hi1 : i = ⟨1, by omega⟩
        · subst hi1; simp [f, v₀, i0, odeFlow_pulseField_ofLp_one, basisVec_ofLp, hi0]
        · simp [f, v₀, odeFlow_pulseField_ofLp_ge_two hd β Lβ r b z p τ
            (fin_ge_two_of_ne hd hi0 hi1), basisVec_ofLp, hi0, hi1]
    rw [h1, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs,
      intervalIntegral.integral_const_mul, abs_mul,
      abs_of_pos (mul_pos hLβ (Real.rpow_pos_of_pos hr β))]
    calc _ ≤ Lβ * r ^ β * (pulseProtoBound d β * (2 * r / b)) := by
          gcongr; exact abs_integral_pulseProto_trajectory_le hd β Lβ hr hb z p τ
      _ = (1 / 2) * (Lβ * r ^ β / b * pulseGronwallConst d β) * r := by
          rw [pulseGronwallConst_def]; ring
      _ ≤ (1 / 2) * (1 / 4) * r := by gcongr
      _ = (1 / 8) * r := by ring
  refine ⟨?_, hdisp_bound p₁⟩; by_cases hdist : r ≤ ‖p₁ - p₂‖
  · exact ((norm_sub_le _ _).trans (add_le_add (hdisp_bound p₁) (hdisp_bound p₂))).trans
      (by linarith)
  · rw [show (odeFlow f p₁ τ - (p₁ + τ • v₀)) - (odeFlow f p₂ τ - (p₂ + τ • v₀)) =
        (∫ s in (0 : ℝ)..τ, Lβ * r ^ β * (pulseProto d β (r⁻¹ • (odeFlow f p₁ s - z)) -
          pulseProto d β (r⁻¹ • (odeFlow f p₂ s - z)))) • basisVec ⟨1, by omega⟩ by
      rw [show (odeFlow f p₁ τ - (p₁ + τ • v₀)) - (odeFlow f p₂ τ - (p₂ + τ • v₀)) =
        (odeFlow f p₁ τ - odeFlow f p₂ τ) - (p₁ - p₂) by abel,
        pulseField_diff_eq_add_smul, add_sub_cancel_left],
      norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs]
    rcases slab_union_width_le (by omega) hr hb z (not_le.mp hdist) with ⟨hab_le, hspan⟩
    let C_ind := Lβ * r ^ β * (pulseProtoBound d β * r⁻¹ * (Real.exp 1 * ‖p₁ - p₂‖))
    have hC_nn : 0 ≤ C_ind := by have := pulseProtoBound_pos d β; dsimp [C_ind]; positivity
    have hstep := abs_integral_le_of_indicator hab_le hC_nn (g := fun s ↦ Lβ * r ^ β *
      (pulseProto d β (r⁻¹ • (odeFlow f p₁ s - z)) - pulseProto d β (r⁻¹ • (odeFlow f p₂ s - z))))
      (fun s ↦ by
        by_cases hs : s ∈ Set.Icc (min ((z.ofLp i0 - p₁.ofLp i0 - r) / b)
            ((z.ofLp i0 - p₂.ofLp i0 - r) / b))
            (max ((z.ofLp i0 - p₁.ofLp i0 + r) / b) ((z.ofLp i0 - p₂.ofLp i0 + r) / b))
        · rw [Set.indicator_of_mem hs, abs_mul,
            abs_of_pos (mul_pos hLβ (Real.rpow_pos_of_pos hr β))]
          have hexp1 : Real.exp (pulseGronwallConst d β * Lβ * b⁻¹ * r ^ β) ≤ Real.exp 1 :=
            Real.exp_le_exp.mpr (by
              linarith [show pulseGronwallConst d β * Lβ * b⁻¹ * r ^ β =
                Lβ * r ^ β / b * pulseGronwallConst d β by rw [div_eq_mul_inv]; ring, hG_le])
          have hu_le : ‖odeFlow f p₁ s - odeFlow f p₂ s‖ ≤ Real.exp 1 * ‖p₁ - p₂‖ :=
            (norm_odeFlow_pulseField_sub_le_mul_exp hd hβ hLβ hr hb z p₁ p₂ s).trans
              (mul_le_mul_of_nonneg_left hexp1 (norm_nonneg _)) |>.trans_eq (by ring)
          have := pulseProtoBound_pos d β
          exact (mul_le_mul_of_nonneg_left ((pulseProto_diff_abs_le β hr z _ _).trans
            (mul_le_mul_of_nonneg_left hu_le (by positivity)))
            (mul_pos hLβ (Real.rpow_pos_of_pos hr β)).le).trans_eq (by dsimp [C_ind])
        · rw [Set.indicator_of_notMem hs,
            pulseProto_diff_outside_slab_union hd β Lβ hr hb z p₁ p₂
              (fun hm ↦ hs (Set.Ioo_subset_Icc_self hm)), abs_zero]) τ
    calc |∫ s in (0 : ℝ)..τ, _| ≤ C_ind * _ := hstep
      _ ≤ C_ind * (3 * r / b) := mul_le_mul_of_nonneg_left hspan hC_nn
      _ = (Lβ * r ^ β / b * (3 * Real.exp 1 * pulseProtoBound d β)) * ‖p₁ - p₂‖ := by
          dsimp [C_ind]; field_simp [hr.ne', hb.ne']
      _ ≤ (1 / 4) * ‖p₁ - p₂‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)

end

end Papers.arxiv_2407_14993

end
