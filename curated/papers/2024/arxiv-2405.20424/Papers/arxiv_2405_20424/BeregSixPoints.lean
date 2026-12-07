module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Euclidean Maximum Matchings in the Plane---Local to Global", arXiv:2405.20424,
   https://arxiv.org/abs/2405.20424. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20424.Defs

import Papers.arxiv_2405_20424.TwoLocal
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Theorem 2 (Bereg et al.) and Theorem 4 (`1 / √2` Bound for 3-Local Maximum Matchings)

Formalizes Section 4 (`main.tex:166-212`) of Biniaz, Maheshwari, and Smid (`arXiv:2405.20424`):

* **Theorem 2**: For any maximum Euclidean matching of six points in the
  plane, the diametral disks of its three edges have a nonempty common intersection.
* **Theorem 4**: Every `3`-local Euclidean maximum matching is a
  `(1 / √2)`-approximation of a global Euclidean maximum matching.

## Main results

* `Papers.arxiv_2405_20424.bereg_three_edges_diametralDisks_inter`
* `Papers.arxiv_2405_20424.bereg_six_points_diametral_disks`
* `Papers.arxiv_2405_20424.three_local_max_approx_inv_sqrt_two`
-/

public section

namespace Papers.arxiv_2405_20424

section BeregHelpers

/-- Unit vector `(cos θ, sin θ)` in `Plane`. -/
private noncomputable def unitVec (θ : ℝ) : Plane :=
  mkPt (Real.cos θ) (Real.sin θ)

private lemma unitVec_zero (θ : ℝ) : unitVec θ 0 = Real.cos θ := mkPt_zero _ _

private lemma unitVec_one (θ : ℝ) : unitVec θ 1 = Real.sin θ := mkPt_one _ _

private lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have hsq : ‖unitVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_eq, unitVec_zero, unitVec_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitVec θ)]

private lemma inner_unitVec (α β : ℝ) : inner ℝ (unitVec α) (unitVec β) = Real.cos (α - β) := by
  rw [inner_eq, unitVec_zero, unitVec_zero, unitVec_one, unitVec_one, Real.cos_sub]

private lemma unitVec_add_two_pi (θ : ℝ) : unitVec (θ + 2 * Real.pi) = unitVec θ := by
  simp [unitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma unitVec_sub_two_pi (θ : ℝ) : unitVec (θ - 2 * Real.pi) = unitVec θ := by
  simp [unitVec, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

private lemma unitVec_add_pi (θ : ℝ) : unitVec (θ + Real.pi) = -unitVec θ := by
  ext i; fin_cases i
  · change unitVec (θ + Real.pi) 0 = -unitVec θ 0
    rw [unitVec_zero, unitVec_zero, Real.cos_add_pi]
  · change unitVec (θ + Real.pi) 1 = -unitVec θ 1
    rw [unitVec_one, unitVec_one, Real.sin_add_pi]

private lemma exists_unitVec_eq {v : Plane} (hv : v ≠ 0) :
    ∃ θ : ℝ, -Real.pi < θ ∧ θ ≤ Real.pi ∧ v = ‖v‖ • unitVec θ := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hz : z ≠ 0 := by
    intro h; apply hv; ext i; fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  have hznorm : ‖z‖ = ‖v‖ := by
    have h1 : ‖z‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z]; ring
    have h2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := norm_sq_eq v
    nlinarith [norm_nonneg z, norm_nonneg v]
  refine ⟨z.arg, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, ?_⟩
  have hcos := Complex.cos_arg hz
  have hsin := Complex.sin_arg z
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  ext i; fin_cases i
  · change v 0 = ‖v‖ * unitVec z.arg 0
    rw [unitVec_zero, hcos, hznorm, mul_div_cancel₀ _ hvpos.ne']
  · change v 1 = ‖v‖ * unitVec z.arg 1
    rw [unitVec_one, hsin, hznorm, mul_div_cancel₀ _ hvpos.ne']

/-- **Signed-`β` Projection Lemma (non-strict)**. -/
private lemma dist_ge_mul_sin_add {r s θ₁ θ₂ β₁ β₂ : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hβ₁ : -(Real.pi / 2) ≤ β₁ ∧ β₁ ≤ Real.pi / 2)
    (hβ₂ : -(Real.pi / 2) ≤ β₂ ∧ β₂ ≤ Real.pi / 2)
    (hΔ0 : 0 ≤ θ₂ - θ₁) (hΔ2 : θ₂ - θ₁ ≤ 2 * Real.pi)
    (h1 : β₁ + β₂ ≤ θ₂ - θ₁) (h2 : β₁ + β₂ ≤ 2 * Real.pi - (θ₂ - θ₁)) :
    r * Real.sin β₁ + s * Real.sin β₂ ≤ dist (r • unitVec θ₁) (s • unitVec θ₂) := by
  have hcore : ∀ {r' s' α₁ α₂ γ₁ γ₂ : ℝ},
      0 ≤ r' → 0 ≤ s' →
      -(Real.pi / 2) ≤ γ₁ → γ₁ ≤ Real.pi / 2 →
      -(Real.pi / 2) ≤ γ₂ → γ₂ ≤ Real.pi / 2 →
      0 ≤ α₂ - α₁ → α₂ - α₁ ≤ Real.pi →
      γ₁ + γ₂ ≤ α₂ - α₁ →
      r' * Real.sin γ₁ + s' * Real.sin γ₂ ≤ dist (r' • unitVec α₁) (s' • unitVec α₂) := by
    intro r' s' α₁ α₂ γ₁ γ₂ hr' hs' hγ₁l hγ₁u hγ₂l hγ₂u h0 hpi hsum
    have hproj : ∀ φ : ℝ,
        r' * Real.cos (α₁ - φ) - s' * Real.cos (α₂ - φ) ≤
          dist (r' • unitVec α₁) (s' • unitVec α₂) := by
      intro φ
      rw [dist_eq_norm]
      have hcs := real_inner_le_norm (r' • unitVec α₁ - s' • unitVec α₂) (unitVec φ)
      rw [norm_unitVec, mul_one, inner_sub_left, inner_smul_left, inner_smul_left,
        inner_unitVec, inner_unitVec] at hcs
      simpa using hcs
    by_cases hcase : (α₂ - α₁) - γ₁ ≤ Real.pi / 2
    · let φ := α₁ - (Real.pi / 2 - γ₁)
      have hc1 : Real.cos (α₁ - φ) = Real.sin γ₁ := by
        have hrew : α₁ - φ = Real.pi / 2 - γ₁ := by dsimp [φ]; ring
        rw [hrew, Real.cos_pi_div_two_sub]
      have hc2 : -Real.cos (α₂ - φ) = Real.sin ((α₂ - α₁) - γ₁) := by
        have hrew : α₂ - φ = ((α₂ - α₁) - γ₁) + Real.pi / 2 := by dsimp [φ]; ring
        rw [hrew, Real.cos_add_pi_div_two, neg_neg]
      have hsin_le : Real.sin γ₂ ≤ Real.sin ((α₂ - α₁) - γ₁) :=
        Real.strictMonoOn_sin.monotoneOn ⟨hγ₂l, hγ₂u⟩ ⟨by linarith, hcase⟩ (by linarith)
      have hp := hproj φ; rw [hc1] at hp; nlinarith
    · push Not at hcase
      let φ := α₂ + Real.pi
      have hc1 : Real.cos (α₁ - φ) = Real.sin ((α₂ - α₁) - Real.pi / 2) := by
        have hrew : α₁ - φ = -((α₂ - α₁) + Real.pi) := by dsimp [φ]; ring
        rw [hrew, Real.cos_neg, Real.cos_add_pi]
        have hrew2 : (α₂ - α₁) - Real.pi / 2 = -(Real.pi / 2 - (α₂ - α₁)) := by ring
        rw [hrew2, Real.sin_neg, Real.sin_pi_div_two_sub]
      have hc2 : -Real.cos (α₂ - φ) = 1 := by
        have hrew : α₂ - φ = -Real.pi := by dsimp [φ]; ring
        rw [hrew, Real.cos_neg, Real.cos_pi]; norm_num
      have hsin1 : Real.sin γ₁ ≤ Real.sin ((α₂ - α₁) - Real.pi / 2) :=
        Real.strictMonoOn_sin.monotoneOn ⟨hγ₁l, hγ₁u⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hsin2 : Real.sin γ₂ ≤ 1 := Real.sin_le_one γ₂
      have hp := hproj φ; rw [hc1] at hp; nlinarith
  by_cases hpi : θ₂ - θ₁ ≤ Real.pi
  · exact hcore hr hs hβ₁.1 hβ₁.2 hβ₂.1 hβ₂.2 hΔ0 hpi h1
  · push Not at hpi
    have hrew : dist (r • unitVec θ₁) (s • unitVec θ₂) =
        dist (s • unitVec θ₂) (r • unitVec (θ₁ + 2 * Real.pi)) := by
      rw [unitVec_add_two_pi, dist_comm]
    rw [hrew, add_comm]
    exact hcore hs hr hβ₂.1 hβ₂.2 hβ₁.1 hβ₁.2 (by linarith) (by linarith) (by linarith)

/-- **Signed-`β` Projection Lemma (strict)**. -/
private lemma dist_gt_mul_sin_add {r s θ₁ θ₂ β₁ β₂ : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hβ₁ : -(Real.pi / 2) ≤ β₁ ∧ β₁ ≤ Real.pi / 2)
    (hβ₂ : -(Real.pi / 2) ≤ β₂ ∧ β₂ ≤ Real.pi / 2)
    (hΔ0 : 0 ≤ θ₂ - θ₁) (hΔ2 : θ₂ - θ₁ ≤ 2 * Real.pi)
    (h1 : β₁ + β₂ < θ₂ - θ₁) (h2 : β₁ + β₂ < 2 * Real.pi - (θ₂ - θ₁)) :
    r * Real.sin β₁ + s * Real.sin β₂ < dist (r • unitVec θ₁) (s • unitVec θ₂) := by
  let gap := min (θ₂ - θ₁ - (β₁ + β₂)) (2 * Real.pi - (θ₂ - θ₁) - (β₁ + β₂))
  have hgap_pos : 0 < gap := lt_min (by linarith) (by linarith)
  have hgap1 : gap ≤ θ₂ - θ₁ - (β₁ + β₂) := min_le_left _ _
  have hgap2 : gap ≤ 2 * Real.pi - (θ₂ - θ₁) - (β₁ + β₂) := min_le_right _ _
  by_cases hlt1 : β₁ < Real.pi / 2
  · let δ := min (Real.pi / 2 - β₁) gap
    have hδ_pos : 0 < δ := lt_min (by linarith) hgap_pos
    have hδ1 : δ ≤ Real.pi / 2 - β₁ := min_le_left _ _
    have hδg : δ ≤ gap := min_le_right _ _
    have hle := dist_ge_mul_sin_add (r := r) (s := s) (θ₁ := θ₁) (θ₂ := θ₂)
      (β₁ := β₁ + δ) (β₂ := β₂) hr.le hs.le ⟨by linarith, by linarith⟩ hβ₂ hΔ0 hΔ2
      (by linarith) (by linarith)
    have hsin_lt : Real.sin β₁ < Real.sin (β₁ + δ) :=
      Real.strictMonoOn_sin hβ₁ ⟨by linarith, by linarith⟩ (by linarith)
    nlinarith
  · have hβ₂_lt : β₂ < Real.pi / 2 := by linarith
    let δ := min (Real.pi / 2 - β₂) gap
    have hδ_pos : 0 < δ := lt_min (by linarith) hgap_pos
    have hδ2 : δ ≤ Real.pi / 2 - β₂ := min_le_left _ _
    have hδg : δ ≤ gap := min_le_right _ _
    have hle := dist_ge_mul_sin_add (r := r) (s := s) (θ₁ := θ₁) (θ₂ := θ₂)
      (β₁ := β₁) (β₂ := β₂ + δ) hr.le hs.le hβ₁ ⟨by linarith, by linarith⟩ hΔ0 hΔ2
      (by linarith) (by linarith)
    have hsin_lt : Real.sin β₂ < Real.sin (β₂ + δ) :=
      Real.strictMonoOn_sin hβ₂ ⟨by linarith, by linarith⟩ (by linarith)
    nlinarith

private lemma norm_smul_add_smul_lt {u v : Plane} {δ₁ δ₂ : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hne : u ≠ v) :
    ‖δ₁ • u + δ₂ • v‖ < δ₁ + δ₂ := by
  have hinner_lt : inner ℝ u v < 1 := by
    by_contra hge
    push Not at hge
    have hle : inner ℝ u v ≤ 1 := by
      have h := real_inner_le_norm u v; rw [hu, hv, mul_one] at h; exact h
    have heq : inner ℝ u v = 1 := le_antisymm hle hge
    have hsub : ‖u - v‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu, hv, heq]; ring
    have hz : u - v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u - v)])
    exact hne (sub_eq_zero.mp hz)
  have hsq : ‖δ₁ • u + δ₂ • v‖ ^ 2 < (δ₁ + δ₂) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hδ₁.le,
      Real.norm_of_nonneg hδ₂.le, hu, hv, mul_one, mul_one, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hprod : 0 < δ₁ * δ₂ := mul_pos hδ₁ hδ₂
    nlinarith
  nlinarith [norm_nonneg (δ₁ • u + δ₂ • v)]

private lemma norm_add_smul_lt_of_not_ray {x w : Plane} {c : ℝ}
    (hw : ‖w‖ = 1) (hc : 0 < c) (hray : x ≠ ‖x‖ • w) :
    ‖x + c • w‖ < ‖x‖ + c := by
  have hinner_lt : inner ℝ x w < ‖x‖ := by
    by_contra hge
    push Not at hge
    have hle : inner ℝ x w ≤ ‖x‖ := by
      have h := real_inner_le_norm x w; rw [hw, mul_one] at h; exact h
    have heq : inner ℝ x w = ‖x‖ := le_antisymm hle hge
    have hsub : ‖x - ‖x‖ • w‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg x), hw, mul_one,
        inner_smul_right, heq]
      ring
    have hz : x - ‖x‖ • w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (x - ‖x‖ • w)])
    exact hray (sub_eq_zero.mp hz)
  have hsq : ‖x + c • w‖ ^ 2 < (‖x‖ + c) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hc.le, hw, mul_one, inner_smul_right]
    nlinarith
  nlinarith [norm_nonneg (x + c • w), norm_nonneg x]

private lemma ext_add_eq (R φ α : ℝ) :
    R • unitVec φ + R • unitVec (φ - 2 * α) =
      (2 * R * Real.cos α) • unitVec (φ - α) := by
  ext i; fin_cases i
  · change R * unitVec φ 0 + R * unitVec (φ - 2 * α) 0 =
      (2 * R * Real.cos α) * unitVec (φ - α) 0
    rw [unitVec_zero, unitVec_zero, unitVec_zero]
    have h1 : Real.cos φ = Real.cos ((φ - α) + α) := congrArg Real.cos (by ring)
    have h2 : Real.cos (φ - 2 * α) = Real.cos ((φ - α) - α) := congrArg Real.cos (by ring)
    rw [h1, h2, Real.cos_add (φ - α) α, Real.cos_sub (φ - α) α]; ring
  · change R * unitVec φ 1 + R * unitVec (φ - 2 * α) 1 =
      (2 * R * Real.cos α) * unitVec (φ - α) 1
    rw [unitVec_one, unitVec_one, unitVec_one]
    have h1 : Real.sin φ = Real.sin ((φ - α) + α) := congrArg Real.sin (by ring)
    have h2 : Real.sin (φ - 2 * α) = Real.sin ((φ - α) - α) := congrArg Real.sin (by ring)
    rw [h1, h2, Real.sin_add (φ - α) α, Real.sin_sub (φ - α) α]; ring

private lemma ext_sub_eq (R φ α : ℝ) :
    R • unitVec φ - R • unitVec (φ - 2 * α) =
      (2 * R * Real.sin α) • unitVec (φ + Real.pi / 2 - α) := by
  ext i; fin_cases i
  · change R * unitVec φ 0 - R * unitVec (φ - 2 * α) 0 =
      (2 * R * Real.sin α) * unitVec (φ + Real.pi / 2 - α) 0
    rw [unitVec_zero, unitVec_zero, unitVec_zero]
    have h1 : Real.cos φ = Real.cos ((φ - α) + α) := congrArg Real.cos (by ring)
    have h2 : Real.cos (φ - 2 * α) = Real.cos ((φ - α) - α) := congrArg Real.cos (by ring)
    have h3 : Real.cos (φ + Real.pi / 2 - α) = -Real.sin (φ - α) := by
      have hrew : φ + Real.pi / 2 - α = (φ - α) + Real.pi / 2 := by ring
      rw [hrew, Real.cos_add_pi_div_two]
    rw [h1, h2, h3, Real.cos_add (φ - α) α, Real.cos_sub (φ - α) α]; ring
  · change R * unitVec φ 1 - R * unitVec (φ - 2 * α) 1 =
      (2 * R * Real.sin α) * unitVec (φ + Real.pi / 2 - α) 1
    rw [unitVec_one, unitVec_one, unitVec_one]
    have h1 : Real.sin φ = Real.sin ((φ - α) + α) := congrArg Real.sin (by ring)
    have h2 : Real.sin (φ - 2 * α) = Real.sin ((φ - α) - α) := congrArg Real.sin (by ring)
    have h3 : Real.sin (φ + Real.pi / 2 - α) = Real.cos (φ - α) := by
      have hrew : φ + Real.pi / 2 - α = (φ - α) + Real.pi / 2 := by ring
      rw [hrew, Real.sin_add_pi_div_two]
    rw [h1, h2, h3, Real.sin_add (φ - α) α, Real.sin_sub (φ - α) α]; ring

private lemma bereg_minimax_config (a b : Fin 3 → Plane)
    (hpair : ∀ i j : Fin 3, (diametralDisk (a i) (b i) ∩ diametralDisk (a j) (b j)).Nonempty)
    (hempty : diametralDisk (a 0) (b 0) ∩ diametralDisk (a 1) (b 1) ∩
      diametralDisk (a 2) (b 2) = ∅) :
    ∃ (O : Plane) (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → ℝ),
      (∀ i : Fin 3,
        0 < ‖midpoint ℝ (a (σ i) - O) (b (σ i) - O)‖ ∧
        dist (a (σ i) - O) (b (σ i) - O) / 2 < ‖midpoint ℝ (a (σ i) - O) (b (σ i) - O)‖ ∧
        midpoint ℝ (a (σ i) - O) (b (σ i) - O) =
          ‖midpoint ℝ (a (σ i) - O) (b (σ i) - O)‖ • unitVec (φ i)) ∧
      (0 < φ 1 - φ 0 ∧ φ 1 - φ 0 < Real.pi) ∧
      (0 < φ 2 - φ 1 ∧ φ 2 - φ 1 < Real.pi) ∧
      (0 < φ 0 + 2 * Real.pi - φ 2 ∧ φ 0 + 2 * Real.pi - φ 2 < Real.pi) := by
  let m0 : Fin 3 → Plane := fun i ↦ midpoint ℝ (a i) (b i)
  let r0 : Fin 3 → ℝ := fun i ↦ dist (a i) (b i) / 2
  let g : Fin 3 → Plane → ℝ := fun i x ↦ ‖x - m0 i‖ ^ 2 - r0 i ^ 2
  let H : Plane → ℝ := fun x ↦ max (g 0 x) (max (g 1 x) (g 2 x))
  have hg_cont : ∀ i, Continuous (g i) := fun i ↦ by unfold g; fun_prop
  have hH_cont : Continuous H := (hg_cont 0).max ((hg_cont 1).max (hg_cont 2))
  let B : ℝ := Real.sqrt (max 0 (H (m0 0) + r0 0 ^ 2)) + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  obtain ⟨O, _, hO_min_ball⟩ := (isCompact_closedBall (m0 0) B).exists_isMinOn
    ⟨m0 0, Metric.mem_closedBall_self hB_pos.le⟩ hH_cont.continuousOn
  have hO_min : ∀ x : Plane, H O ≤ H x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (m0 0) B
    · exact hO_min_ball hx
    · have hgt : B < ‖x - m0 0‖ := by rw [Metric.mem_closedBall, dist_eq_norm] at hx; linarith
      have hsq : H (m0 0) + r0 0 ^ 2 < ‖x - m0 0‖ ^ 2 := by
        have h1 : Real.sqrt (max 0 (H (m0 0) + r0 0 ^ 2)) < ‖x - m0 0‖ := by linarith
        have h2 : max 0 (H (m0 0) + r0 0 ^ 2) < ‖x - m0 0‖ ^ 2 := by
          have := Real.sq_sqrt (le_max_left 0 (H (m0 0) + r0 0 ^ 2))
          nlinarith [Real.sqrt_nonneg (max 0 (H (m0 0) + r0 0 ^ 2))]
        linarith [le_max_right 0 (H (m0 0) + r0 0 ^ 2)]
      have hO_le : H O ≤ H (m0 0) := hO_min_ball (Metric.mem_closedBall_self hB_pos.le)
      have hx_ge : g 0 x ≤ H x := le_max_left _ _
      dsimp [g] at hx_ge; linarith
  have hHO_pos : 0 < H O := by
    by_contra hle; push Not at hle
    have hmem : ∀ i : Fin 3, O ∈ diametralDisk (a i) (b i) := by
      intro i
      rw [diametralDisk_eq, Metric.mem_closedBall, dist_eq_norm]
      have hgi : g i O ≤ H O := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      dsimp [g, m0, r0] at hgi
      have hrnn : 0 ≤ dist (a i) (b i) / 2 := by positivity
      nlinarith [norm_nonneg (O - midpoint ℝ (a i) (b i))]
    have hO_in : O ∈ diametralDisk (a 0) (b 0) ∩ diametralDisk (a 1) (b 1) ∩
        diametralDisk (a 2) (b 2) := ⟨⟨hmem 0, hmem 1⟩, hmem 2⟩
    rw [hempty] at hO_in; exact hO_in
  let mv : Fin 3 → Plane := fun i ↦ m0 i - O
  have hmv_eq : ∀ i, midpoint ℝ (a i - O) (b i - O) = mv i := fun i ↦ by
    dsimp [mv, m0]
    rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]
    ext k; simp; ring
  have hgi_shift : ∀ (i : Fin 3) (v : Plane) (t : ℝ),
      g i (O + t • v) = g i O - 2 * t * inner ℝ (mv i) v + t ^ 2 * ‖v‖ ^ 2 := by
    intro i v t
    dsimp [g, mv]
    have hrew : O + t • v - m0 i = t • v - (m0 i - O) := by abel
    rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left,
      real_inner_comm]
    simp only [conj_trivial]
    have hnorm_neg : ‖O - m0 i‖ = ‖m0 i - O‖ := by rw [← norm_neg]; congr 1; abel
    rw [hnorm_neg]; ring
  have hno_dir : ∀ v : Plane, ∃ i : Fin 3, g i O = H O ∧ inner ℝ (mv i) v ≤ 0 := by
    intro v
    by_contra hall; push Not at hall
    have hgi_le : ∀ i : Fin 3, g i O ≤ H O := fun i ↦ by
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hex_t : ∀ i : Fin 3, ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, 0 < s → s ≤ t → g i (O + s • v) < H O := by
      intro i
      by_cases hact : g i O = H O
      · have hip : 0 < inner ℝ (mv i) v := hall i hact
        by_cases hv0 : v = 0
        · rw [hv0, inner_zero_right] at hip; linarith
        · have hvsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
          refine ⟨inner ℝ (mv i) v / ‖v‖ ^ 2, by positivity, fun s hs0 hsle ↦ ?_⟩
          rw [hgi_shift, hact]
          have hmul : s * ‖v‖ ^ 2 ≤ inner ℝ (mv i) v := (le_div_iff₀ hvsq).mp hsle
          nlinarith
      · have hlt : g i O < H O := lt_of_le_of_ne (hgi_le i) hact
        let gap := H O - g i O
        have hgap : 0 < gap := by dsimp [gap]; linarith
        let M := 2 * |inner ℝ (mv i) v| + ‖v‖ ^ 2 + 1
        have hM : 0 < M := by dsimp [M]; positivity
        refine ⟨min 1 (gap / (2 * M)), lt_min one_pos (by positivity), fun s hs0 hsle ↦ ?_⟩
        rw [hgi_shift]
        have hs1 : s ≤ 1 := le_trans hsle (min_le_left _ _)
        have hs2 : s ≤ gap / (2 * M) := le_trans hsle (min_le_right _ _)
        have hmul : s * (2 * M) ≤ gap := (le_div_iff₀ (by positivity)).mp hs2
        have hsq_le : s ^ 2 ≤ s := by nlinarith
        have habs : -inner ℝ (mv i) v ≤ |inner ℝ (mv i) v| := neg_le_abs _
        nlinarith [sq_nonneg ‖v‖]
    obtain ⟨t0, ht0, h0⟩ := hex_t 0
    obtain ⟨t1, ht1, h1⟩ := hex_t 1
    obtain ⟨t2, ht2, h2⟩ := hex_t 2
    let t := min t0 (min t1 t2)
    have ht : 0 < t := lt_min ht0 (lt_min ht1 ht2)
    have hltH : H (O + t • v) < H O := max_lt
      (h0 t ht (min_le_left _ _))
      (max_lt (h1 t ht (le_trans (min_le_right _ _) (min_le_left _ _)))
        (h2 t ht (le_trans (min_le_right _ _) (min_le_right _ _))))
    linarith [hO_min (O + t • v)]
  have hact_norm : ∀ i : Fin 3, g i O = H O → r0 i < ‖mv i‖ := by
    intro i hact
    have hnorm_eq : ‖O - m0 i‖ = ‖mv i‖ := by dsimp [mv]; rw [← norm_neg]; congr 1; abel
    have hsq : r0 i ^ 2 < ‖mv i‖ ^ 2 := by
      have : g i O = ‖mv i‖ ^ 2 - r0 i ^ 2 := by dsimp [g]; rw [hnorm_eq]
      linarith
    have hrnn : 0 ≤ r0 i := by dsimp [r0]; positivity
    nlinarith [norm_nonneg (mv i)]
  have hact_not_opp : ∀ i j : Fin 3, g i O = H O → g j O = H O →
      -(‖mv i‖ * ‖mv j‖) < inner ℝ (mv i) (mv j) := by
    intro i j hi hj
    obtain ⟨x, hxi, hxj⟩ := hpair i j
    rw [diametralDisk_eq, Metric.mem_closedBall] at hxi hxj
    have hdist_le : dist (m0 i) (m0 j) ≤ r0 i + r0 j := by
      calc dist (m0 i) (m0 j) ≤ dist (m0 i) x + dist x (m0 j) := dist_triangle _ _ _
        _ = dist x (m0 i) + dist x (m0 j) := by rw [dist_comm (m0 i) x]
        _ ≤ r0 i + r0 j := add_le_add hxi hxj
    have hri := hact_norm i hi; have hrj := hact_norm j hj
    have hdist_lt : ‖mv i - mv j‖ < ‖mv i‖ + ‖mv j‖ := by
      have hrew : mv i - mv j = m0 i - m0 j := by dsimp [mv]; abel
      rw [hrew, ← dist_eq_norm]; linarith
    have hsq_lt : ‖mv i - mv j‖ ^ 2 < (‖mv i‖ + ‖mv j‖) ^ 2 := by
      nlinarith [norm_nonneg (mv i - mv j), norm_nonneg (mv i), norm_nonneg (mv j)]
    rw [norm_sub_sq_real] at hsq_lt; linarith
  have hall_active : ∀ i : Fin 3, g i O = H O := by
    by_contra hnot; push Not at hnot; obtain ⟨k, hk⟩ := hnot
    let i : Fin 3 := ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩
    let j : Fin 3 := ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩
    have hcover : ∀ x : Fin 3, x = k ∨ x = i ∨ x = j := by
      intro x; fin_cases k <;> fin_cases x <;> decide
    by_cases hi : g i O = H O
    · by_cases hj : g j O = H O
      · let v := ‖mv j‖ • mv i + ‖mv i‖ • mv j
        have hni : 0 < ‖mv i‖ := lt_of_le_of_lt (by dsimp [r0]; positivity) (hact_norm i hi)
        have hnj : 0 < ‖mv j‖ := lt_of_le_of_lt (by dsimp [r0]; positivity) (hact_norm j hj)
        have hopp := hact_not_opp i j hi hj
        have hiv : 0 < inner ℝ (mv i) v := by
          dsimp [v]
          rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
          nlinarith
        have hjv : 0 < inner ℝ (mv j) v := by
          dsimp [v]
          rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
            real_inner_comm]
          nlinarith
        obtain ⟨x, hxact, hxle⟩ := hno_dir v
        rcases hcover x with rfl | rfl | rfl
        · exact hk hxact
        · linarith
        · linarith
      · have hni : 0 < ‖mv i‖ := lt_of_le_of_lt (by dsimp [r0]; positivity) (hact_norm i hi)
        obtain ⟨x, hxact, hxle⟩ := hno_dir (mv i)
        rcases hcover x with rfl | rfl | rfl
        · exact hk hxact
        · rw [real_inner_self_eq_norm_sq] at hxle; nlinarith
        · exact hj hxact
    · by_cases hj : g j O = H O
      · have hnj : 0 < ‖mv j‖ := lt_of_le_of_lt (by dsimp [r0]; positivity) (hact_norm j hj)
        obtain ⟨x, hxact, hxle⟩ := hno_dir (mv j)
        rcases hcover x with rfl | rfl | rfl
        · exact hk hxact
        · exact hi hxact
        · rw [real_inner_self_eq_norm_sq] at hxle; nlinarith
      · obtain ⟨x, hxact, _⟩ := hno_dir 0
        rcases hcover x with rfl | rfl | rfl
        · exact hk hxact
        · exact hi hxact
        · exact hj hxact
  have hmv_pos : ∀ i : Fin 3, 0 < ‖mv i‖ := fun i ↦
    lt_of_le_of_lt (by dsimp [r0]; positivity) (hact_norm i (hall_active i))
  choose θraw hθl hθu hθeq using fun i : Fin 3 ↦ exists_unitVec_eq (norm_pos_iff.mp (hmv_pos i))
  have hsort : ∃ σ : Equiv.Perm (Fin 3),
      θraw (σ 0) ≤ θraw (σ 1) ∧ θraw (σ 1) ≤ θraw (σ 2) := by
    by_cases h01 : θraw 0 ≤ θraw 1
    · by_cases h12 : θraw 1 ≤ θraw 2
      · exact ⟨1, h01, h12⟩
      · by_cases h02 : θraw 0 ≤ θraw 2
        · exact ⟨Equiv.swap 1 2, by simp [Equiv.swap_apply_def]; linarith, by simp; linarith⟩
        · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by simp [Equiv.swap_apply_def]; linarith,
            by simp [Equiv.swap_apply_def]; linarith⟩
    · by_cases h02 : θraw 0 ≤ θraw 2
      · exact ⟨Equiv.swap 0 1, by simp; linarith, by simp [Equiv.swap_apply_def]; linarith⟩
      · by_cases h12 : θraw 1 ≤ θraw 2
        · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by simp [Equiv.swap_apply_def]; linarith,
            by simp [Equiv.swap_apply_def]; linarith⟩
        · exact ⟨Equiv.swap 0 2, by simp [Equiv.swap_apply_def]; linarith,
            by simp [Equiv.swap_apply_def]; linarith⟩
  obtain ⟨σ, hs01, hs12⟩ := hsort
  let φ : Fin 3 → ℝ := fun i ↦ θraw (σ i)
  have hno_u : ∀ v : Plane, ∃ i : Fin 3, inner ℝ (unitVec (φ i)) v ≤ 0 := by
    intro v
    obtain ⟨j, _, hjle⟩ := hno_dir v
    refine ⟨σ.symm j, ?_⟩
    have h1 : mv j = ‖mv j‖ • unitVec (φ (σ.symm j)) := by
      dsimp [φ]; rw [Equiv.apply_symm_apply]; exact hθeq j
    rw [h1, inner_smul_left] at hjle; simp only [conj_trivial] at hjle
    exact nonpos_of_mul_nonpos_right hjle (hmv_pos j)
  have hcos_gt : ∀ i j : Fin 3, -1 < Real.cos (φ i - φ j) := by
    intro i j
    have hopp := hact_not_opp (σ i) (σ j) (hall_active (σ i)) (hall_active (σ j))
    have hi_eq : inner ℝ (mv (σ i)) (mv (σ j)) =
        ‖mv (σ i)‖ * ‖mv (σ j)‖ * Real.cos (φ i - φ j) := by
      conv_lhs => rw [hθeq (σ i), hθeq (σ j)]
      rw [inner_smul_left, inner_smul_right, inner_unitVec]
      simp only [conj_trivial]; dsimp [φ]; ring
    rw [hi_eq] at hopp
    have hprod : 0 < ‖mv (σ i)‖ * ‖mv (σ j)‖ := mul_pos (hmv_pos (σ i)) (hmv_pos (σ j))
    nlinarith
  have hnot_sub_pi : ∀ i j : Fin 3, φ i - φ j ≠ Real.pi := fun i j heq ↦ by
    have h1 := hcos_gt i j; rw [heq, Real.cos_pi] at h1; linarith
  have hnot_lt_pi_span : ∀ x y z : ℝ,
      (∀ v : Plane, inner ℝ (unitVec x) v ≤ 0 ∨ inner ℝ (unitVec y) v ≤ 0 ∨
        inner ℝ (unitVec z) v ≤ 0) →
      x ≤ y → y ≤ z → z - x < Real.pi → False := by
    intro x y z hno hxy hyz hzx
    let v := unitVec ((x + z) / 2)
    have hpos : ∀ t : ℝ, x ≤ t → t ≤ z → 0 < inner ℝ (unitVec t) v := fun t hxt htz ↦ by
      dsimp [v]; rw [inner_unitVec]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rcases hno v with h | h | h
    · linarith [hpos x le_rfl (le_trans hxy hyz)]
    · linarith [hpos y hxy hyz]
    · linarith [hpos z (le_trans hxy hyz) le_rfl]
  have hno_triple : ∀ v : Plane, inner ℝ (unitVec (φ 0)) v ≤ 0 ∨
      inner ℝ (unitVec (φ 1)) v ≤ 0 ∨ inner ℝ (unitVec (φ 2)) v ≤ 0 := fun v ↦ by
    obtain ⟨i, hi⟩ := hno_u v
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  have hφ02_lt : φ 2 - φ 0 < 2 * Real.pi := by linarith [hθl (σ 0), hθu (σ 2)]
  have hgap2_lt : φ 0 + 2 * Real.pi - φ 2 < Real.pi := by
    by_contra hge; push Not at hge
    by_cases heq : φ 2 - φ 0 = Real.pi
    · exact hnot_sub_pi 2 0 heq
    · exact hnot_lt_pi_span (φ 0) (φ 1) (φ 2) hno_triple hs01 hs12
        (lt_of_le_of_ne (by linarith) heq)
  have hgap0_lt : φ 1 - φ 0 < Real.pi := by
    by_contra hge; push Not at hge
    by_cases heq : φ 1 - φ 0 = Real.pi
    · exact hnot_sub_pi 1 0 heq
    · refine hnot_lt_pi_span (φ 1) (φ 2) (φ 0 + 2 * Real.pi) (fun v ↦ ?_) hs12 (by linarith)
        (by linarith [lt_of_le_of_ne hge (Ne.symm heq)])
      rw [unitVec_add_two_pi]
      rcases hno_triple v with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hgap1_lt : φ 2 - φ 1 < Real.pi := by
    by_contra hge; push Not at hge
    by_cases heq : φ 2 - φ 1 = Real.pi
    · exact hnot_sub_pi 2 1 heq
    · refine hnot_lt_pi_span (φ 2) (φ 0 + 2 * Real.pi) (φ 1 + 2 * Real.pi) (fun v ↦ ?_)
        (by linarith) (by linarith) (by linarith [lt_of_le_of_ne hge (Ne.symm heq)])
      rw [unitVec_add_two_pi, unitVec_add_two_pi]
      rcases hno_triple v with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  refine ⟨O, σ, φ, fun i ↦ ?_, ⟨by linarith, hgap0_lt⟩, ⟨by linarith, hgap1_lt⟩,
    ⟨by linarith, hgap2_lt⟩⟩
  rw [hmv_eq (σ i), dist_sub_right]
  exact ⟨hmv_pos (σ i), hact_norm (σ i) (hall_active (σ i)), hθeq (σ i)⟩

private lemma exists_half_angle_in_Icc (φ ψ : ℝ) :
    ∃ (flip : Bool) (α : ℝ), 0 ≤ α ∧ α ≤ Real.pi / 2 ∧
      (if flip then -unitVec ψ else unitVec ψ) = unitVec (φ - 2 * α) := by
  have hv : unitVec (ψ - φ) ≠ 0 := by
    intro h; have := norm_unitVec (ψ - φ); rw [h, norm_zero] at this; norm_num at this
  obtain ⟨θ, hθl, hθu, hθeq⟩ := exists_unitVec_eq hv
  rw [norm_unitVec, one_smul] at hθeq
  have hrot : ∀ x y : ℝ, unitVec x = unitVec y → unitVec (x + φ) = unitVec (y + φ) := by
    intro x y hxy
    have hc : Real.cos x = Real.cos y := by
      have := congrArg (fun p : Plane ↦ p 0) hxy; rwa [unitVec_zero, unitVec_zero] at this
    have hs : Real.sin x = Real.sin y := by
      have := congrArg (fun p : Plane ↦ p 1) hxy; rwa [unitVec_one, unitVec_one] at this
    ext i; fin_cases i
    · change unitVec (x + φ) 0 = unitVec (y + φ) 0
      rw [unitVec_zero, unitVec_zero, Real.cos_add, Real.cos_add, hc, hs]
    · change unitVec (x + φ) 1 = unitVec (y + φ) 1
      rw [unitVec_one, unitVec_one, Real.sin_add, Real.sin_add, hc, hs]
  have hψ_eq : unitVec ψ = unitVec (φ + θ) := by
    have h1 := hrot (ψ - φ) θ hθeq
    have h2 : ψ - φ + φ = ψ := by ring
    have h3 : θ + φ = φ + θ := by ring
    rwa [h2, h3] at h1
  by_cases hle : θ ≤ 0
  · refine ⟨false, -θ / 2, by linarith, by linarith, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, hψ_eq]; congr 1; ring
  · push Not at hle
    refine ⟨true, (Real.pi - θ) / 2, by linarith, by linarith, ?_⟩
    simp only [↓reduceIte, hψ_eq, ← unitVec_add_pi]
    have hrew : φ + θ + Real.pi = (φ - 2 * ((Real.pi - θ) / 2)) + 2 * Real.pi := by ring
    rw [hrew, unitVec_add_two_pi]

/-- Helper for Bereg Case 1 (3-cycle): evaluates the signed-`β` lower bound on one extended edge
`(Ae_i, Be_j)` with gap `γ ∈ (0, π)`, both non-strict and strict (when both endpoints are nonzero
and `γ + 2 α_i > 2 α_j`). -/
private lemma bereg_ab_edge_ge {R₁ R₂ φ₁ α₁ α₂ γ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ Real.pi / 2)
    (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ Real.pi / 2) (hγ0 : 0 < γ) (hγpi : γ < Real.pi)
    (hc : γ + 2 * α₁ ≥ 2 * α₂) :
    2 * R₁ * Real.cos α₁ * Real.sin (Real.pi / 2 - α₁) +
      2 * R₂ * Real.sin α₂ * Real.sin α₂ ≤
      dist ((2 * R₁ * Real.cos α₁) • unitVec (φ₁ - α₁))
        ((2 * R₂ * Real.sin α₂) • unitVec (φ₁ + γ + Real.pi / 2 - α₂)) :=
  dist_ge_mul_sin_add
    (by have := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα₁1⟩; positivity)
    (by have := Real.sin_nonneg_of_nonneg_of_le_pi hα₂0 (by linarith); positivity)
    ⟨by linarith, by linarith⟩ ⟨by linarith, hα₂1⟩
    (by linarith) (by linarith) (by linarith) (by linarith)

private lemma bereg_ab_edge_gt {R₁ R₂ φ₁ α₁ α₂ γ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ Real.pi / 2)
    (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ Real.pi / 2) (hγ0 : 0 < γ) (hγpi : γ < Real.pi)
    (hcos : 0 < Real.cos α₁) (hsin : 0 < Real.sin α₂) (hc : γ + 2 * α₁ > 2 * α₂) :
    2 * R₁ * Real.cos α₁ * Real.sin (Real.pi / 2 - α₁) +
      2 * R₂ * Real.sin α₂ * Real.sin α₂ <
      dist ((2 * R₁ * Real.cos α₁) • unitVec (φ₁ - α₁))
        ((2 * R₂ * Real.sin α₂) • unitVec (φ₁ + γ + Real.pi / 2 - α₂)) :=
  dist_gt_mul_sin_add (by positivity) (by positivity)
    ⟨by linarith, by linarith⟩ ⟨by linarith, hα₂1⟩
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- Pure trig contradiction for Bereg Case 1 when all three `u i` are equal and
`γ_i + 2 α_i ≥ 2 α_{i+1}`. -/
private lemma bereg_case1_strict_all_u_eq {R φ α : Fin 3 → ℝ}
    (hR : ∀ i, 0 < R i) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i ≤ Real.pi / 2)
    (hγ0 : 0 < φ 1 - φ 0 ∧ φ 1 - φ 0 < Real.pi)
    (hγ1 : 0 < φ 2 - φ 1 ∧ φ 2 - φ 1 < Real.pi)
    (hγ2 : 0 < φ 0 + 2 * Real.pi - φ 2 ∧ φ 0 + 2 * Real.pi - φ 2 < Real.pi)
    (hc0 : (φ 1 - φ 0) + 2 * α 0 ≥ 2 * α 1)
    (hc1 : (φ 2 - φ 1) + 2 * α 1 ≥ 2 * α 2)
    (hc2 : (φ 0 + 2 * Real.pi - φ 2) + 2 * α 2 ≥ 2 * α 0)
    (hdeg : ∀ i j : Fin 3, i ≠ j →
      (α i = 0 ∨ α i = Real.pi / 2) → (α j = 0 ∨ α j = Real.pi / 2) → False) :
    2 * R 0 + 2 * R 1 + 2 * R 2 <
      dist ((2 * R 0 * Real.cos (α 0)) • unitVec (φ 0 - α 0))
        ((2 * R 1 * Real.sin (α 1)) • unitVec (φ 1 + Real.pi / 2 - α 1)) +
      dist ((2 * R 1 * Real.cos (α 1)) • unitVec (φ 1 - α 1))
        ((2 * R 2 * Real.sin (α 2)) • unitVec (φ 2 + Real.pi / 2 - α 2)) +
      dist ((2 * R 2 * Real.cos (α 2)) • unitVec (φ 2 - α 2))
        ((2 * R 0 * Real.sin (α 0)) • unitVec (φ 0 + Real.pi / 2 - α 0)) := by
  let γ0 := φ 1 - φ 0; let γ1 := φ 2 - φ 1; let γ2 := φ 0 + 2 * Real.pi - φ 2
  have hpyth : ∀ i : Fin 3,
      2 * R i * Real.cos (α i) * Real.sin (Real.pi / 2 - α i) +
        2 * R i * Real.sin (α i) * Real.sin (α i) = 2 * R i := fun i ↦ by
    rw [Real.sin_pi_div_two_sub]
    linear_combination 2 * R i * Real.cos_sq_add_sin_sq (α i)
  have hsh0 : φ 1 + Real.pi / 2 - α 1 = φ 0 + γ0 + Real.pi / 2 - α 1 := by dsimp [γ0]; ring
  have hsh1 : φ 2 + Real.pi / 2 - α 2 = φ 1 + γ1 + Real.pi / 2 - α 2 := by dsimp [γ1]; ring
  have hsh2 : unitVec (φ 0 + Real.pi / 2 - α 0) =
      unitVec (φ 2 + γ2 + Real.pi / 2 - α 0) := by
    have h : φ 2 + γ2 + Real.pi / 2 - α 0 = (φ 0 + Real.pi / 2 - α 0) + 2 * Real.pi := by
      dsimp [γ2]; ring
    rw [h, unitVec_add_two_pi]
  rw [hsh0, hsh1, hsh2]
  have hle0 := bereg_ab_edge_ge (φ₁ := φ 0) (hR 0) (hR 1) (hα0 0) (hα1 0) (hα0 1) (hα1 1)
    hγ0.1 hγ0.2 hc0
  have hle1 := bereg_ab_edge_ge (φ₁ := φ 1) (hR 1) (hR 2) (hα0 1) (hα1 1) (hα0 2) (hα1 2)
    hγ1.1 hγ1.2 hc1
  have hle2 := bereg_ab_edge_ge (φ₁ := φ 2) (hR 2) (hR 0) (hα0 2) (hα1 2) (hα0 0) (hα1 0)
    hγ2.1 hγ2.2 hc2
  have hpos_of_ne : ∀ i : Fin 3, ¬(α i = 0 ∨ α i = Real.pi / 2) →
      0 < Real.cos (α i) ∧ 0 < Real.sin (α i) := fun i hne ↦ by
    push Not at hne
    have h0 : 0 < α i := lt_of_le_of_ne (hα0 i) (Ne.symm hne.1)
    have h1 : α i < Real.pi / 2 := lt_of_le_of_ne (hα1 i) hne.2
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩,
      Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)⟩
  -- Prove at least one of the 3 edges has both endpoints nonzero and strict `>`!
  have hex : (0 < Real.cos (α 0) ∧ 0 < Real.sin (α 1) ∧ γ0 + 2 * α 0 > 2 * α 1) ∨
      (0 < Real.cos (α 1) ∧ 0 < Real.sin (α 2) ∧ γ1 + 2 * α 1 > 2 * α 2) ∨
      (0 < Real.cos (α 2) ∧ 0 < Real.sin (α 0) ∧ γ2 + 2 * α 2 > 2 * α 0) := by
    have hsum : γ0 + γ1 + γ2 = 2 * Real.pi := by dsimp [γ0, γ1, γ2]; ring
    by_cases h0 : α 0 = 0 ∨ α 0 = Real.pi / 2
    · have p1 := hpos_of_ne 1 fun h ↦ hdeg 0 1 (by decide) h0 h
      have p2 := hpos_of_ne 2 fun h ↦ hdeg 0 2 (by decide) h0 h
      by_cases hs1 : γ1 + 2 * α 1 > 2 * α 2
      · exact Or.inr (Or.inl ⟨p1.1, p2.2, hs1⟩)
      · rcases h0 with h0z | h0p
        · exact Or.inl ⟨by rw [h0z, Real.cos_zero]; norm_num, p1.2, by linarith [hα1 2]⟩
        · exact Or.inr (Or.inr
            ⟨p2.1, by rw [h0p, Real.sin_pi_div_two]; norm_num, by linarith [hα0 1]⟩)
    · have p0 := hpos_of_ne 0 h0
      by_cases h1 : α 1 = 0 ∨ α 1 = Real.pi / 2
      · have p2 := hpos_of_ne 2 fun h ↦ hdeg 1 2 (by decide) h1 h
        by_cases hs2 : γ2 + 2 * α 2 > 2 * α 0
        · exact Or.inr (Or.inr ⟨p2.1, p0.2, hs2⟩)
        · rcases h1 with h1z | h1p
          · exact Or.inr (Or.inl
              ⟨by rw [h1z, Real.cos_zero]; norm_num, p2.2, by linarith [hα1 0]⟩)
          · exact Or.inl ⟨p0.1, by rw [h1p, Real.sin_pi_div_two]; norm_num, by linarith [hα0 2]⟩
      · have p1 := hpos_of_ne 1 h1
        by_cases hs0 : γ0 + 2 * α 0 > 2 * α 1
        · exact Or.inl ⟨p0.1, p1.2, hs0⟩
        · by_cases h2 : α 2 = 0 ∨ α 2 = Real.pi / 2
          · rcases h2 with h2z | h2p
            · exact Or.inr (Or.inr
                ⟨by rw [h2z, Real.cos_zero]; norm_num, p0.2, by linarith [hα1 1]⟩)
            · exact Or.inr (Or.inl
                ⟨p1.1, by rw [h2p, Real.sin_pi_div_two]; norm_num, by linarith [hα0 0]⟩)
          · have p2 := hpos_of_ne 2 h2
            by_cases hs1 : γ1 + 2 * α 1 > 2 * α 2
            · exact Or.inr (Or.inl ⟨p1.1, p2.2, hs1⟩)
            · exact Or.inr (Or.inr ⟨p2.1, p0.2, by linarith⟩)
  rcases hex with ⟨hc, hs, hgt⟩ | ⟨hc, hs, hgt⟩ | ⟨hc, hs, hgt⟩
  · have hlt := bereg_ab_edge_gt (φ₁ := φ 0) (hR 0) (hR 1) (hα0 0) (hα1 0) (hα0 1) (hα1 1)
      hγ0.1 hγ0.2 hc hs hgt
    linarith [hpyth 0, hpyth 1, hpyth 2]
  · have hlt := bereg_ab_edge_gt (φ₁ := φ 1) (hR 1) (hR 2) (hα0 1) (hα1 1) (hα0 2) (hα1 2)
      hγ1.1 hγ1.2 hc hs hgt
    linarith [hpyth 0, hpyth 1, hpyth 2]
  · have hlt := bereg_ab_edge_gt (φ₁ := φ 2) (hR 2) (hR 0) (hα0 2) (hα1 2) (hα0 0) (hα1 0)
      hγ2.1 hγ2.2 hc hs hgt
    linarith [hpyth 0, hpyth 1, hpyth 2]

/-- Helper for Bereg Case 2 (2-swap on pair `(i, j)` with gap `γ ∈ (0, π)`). -/
private lemma bereg_case2_contra {R r φ α : Fin 3 → ℝ} {A B u : Fin 3 → Plane} {i j : Fin 3}
    {γ : ℝ} (hR : ∀ k, 0 < R k) (hr : ∀ k, r k < R k)
    (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k ≤ Real.pi / 2)
    (hu : ∀ k, u k = unitVec (φ k - 2 * α k))
    (hAe : ∀ k, A k + (R k - r k) • u k = (2 * R k * Real.cos (α k)) • unitVec (φ k - α k))
    (hBe : ∀ k, B k - (R k - r k) • u k =
      (2 * R k * Real.sin (α k)) • unitVec (φ k + Real.pi / 2 - α k))
    (hmax : dist (A i) (A j) + dist (B i) (B j) ≤ 2 * r i + 2 * r j)
    (hγ0 : 0 < γ) (hγpi : γ < Real.pi)
    (huj_a : unitVec (φ j - α j) = unitVec (φ i + γ - α j))
    (huj_b : unitVec (φ j + Real.pi / 2 - α j) = unitVec (φ i + γ + Real.pi / 2 - α j))
    (hgt : γ + 2 * α i > Real.pi) (hge : γ ≥ 2 * α j) : False := by
  let δ : Fin 3 → ℝ := fun k ↦ R k - r k
  have hδ : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; linarith [hr k]
  let Ae : Fin 3 → Plane := fun k ↦ A k + δ k • u k
  let Be : Fin 3 → Plane := fun k ↦ B k - δ k • u k
  have hpyth : ∀ k, 2 * R k * Real.cos (α k) * Real.sin (Real.pi / 2 - α k) +
      2 * R k * Real.sin (α k) * Real.sin (α k) = 2 * R k := fun k ↦ by
    rw [Real.sin_pi_div_two_sub]
    linear_combination 2 * R k * Real.cos_sq_add_sin_sq (α k)
  have hcos_nn : ∀ k, 0 ≤ Real.cos (α k) := fun k ↦
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα0 k], hα1 k⟩
  have hsin_nn : ∀ k, 0 ≤ Real.sin (α k) := fun k ↦
    Real.sin_nonneg_of_nonneg_of_le_pi (hα0 k) (by linarith [hα1 k])
  have hle_aa : 2 * R i * Real.cos (α i) * Real.sin (Real.pi / 2 - α i) +
      2 * R j * Real.cos (α j) * Real.sin (Real.pi / 2 - α j) ≤ dist (Ae i) (Ae j) := by
    dsimp [Ae]; rw [hAe i, hAe j, huj_a]
    exact dist_ge_mul_sin_add (by have := hR i; have := hcos_nn i; positivity)
      (by have := hR j; have := hcos_nn j; positivity)
      ⟨by linarith [hα1 i], by linarith [hα0 i]⟩ ⟨by linarith [hα1 j], by linarith [hα0 j]⟩
      (by linarith [hα0 i, hα1 i, hα0 j, hα1 j]) (by linarith [hα0 i, hα1 i, hα0 j, hα1 j])
      (by linarith) (by linarith [hα0 j])
  have hle_bb : 2 * R i * Real.sin (α i) * Real.sin (α i) +
      2 * R j * Real.sin (α j) * Real.sin (α j) ≤ dist (Be i) (Be j) := by
    dsimp [Be]; rw [hBe i, hBe j, huj_b]
    exact dist_ge_mul_sin_add (by have := hR i; have := hsin_nn i; positivity)
      (by have := hR j; have := hsin_nn j; positivity)
      ⟨by linarith [hα0 i], hα1 i⟩ ⟨by linarith [hα0 j], hα1 j⟩
      (by linarith [hα0 i, hα1 i, hα0 j, hα1 j]) (by linarith [hα0 i, hα1 i, hα0 j, hα1 j])
      (by linarith) (by linarith [hα1 i])
  have hnorm_u : ∀ k, ‖u k‖ = 1 := fun k ↦ by rw [hu k]; exact norm_unitVec _
  have htri_aa : dist (Ae i) (Ae j) ≤ dist (A i) (A j) + δ i + δ j := by
    dsimp [Ae]; rw [dist_eq_norm, dist_eq_norm]
    have hrew : A i + δ i • u i - (A j + δ j • u j) =
        (A i - A j) + (δ i • u i + δ j • (-u j)) := by module
    rw [hrew]
    have h1 := norm_add_le (A i - A j) (δ i • u i + δ j • (-u j))
    have h2 := norm_add_le (δ i • u i) (δ j • (-u j))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hδ i).le, Real.norm_of_nonneg (hδ j).le,
      norm_neg, hnorm_u i, hnorm_u j, mul_one, mul_one] at h2
    linarith
  have htri_bb : dist (Be i) (Be j) ≤ dist (B i) (B j) + δ i + δ j := by
    dsimp [Be]; rw [dist_eq_norm, dist_eq_norm]
    have hrew : B i - δ i • u i - (B j - δ j • u j) =
        (B i - B j) + (δ i • (-u i) + δ j • u j) := by module
    rw [hrew]
    have h1 := norm_add_le (B i - B j) (δ i • (-u i) + δ j • u j)
    have h2 := norm_add_le (δ i • (-u i)) (δ j • u j)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hδ i).le, Real.norm_of_nonneg (hδ j).le,
      norm_neg, hnorm_u i, hnorm_u j, mul_one, mul_one] at h2
    linarith
  have hαj_lt : α j < Real.pi / 2 := by linarith
  have hcos_j_pos : 0 < Real.cos (α j) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα0 j], hαj_lt⟩
  by_cases hαi_lt : α i < Real.pi / 2
  · have hcos_i_pos : 0 < Real.cos (α i) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα0 i], hαi_lt⟩
    have hlt_aa : 2 * R i * Real.cos (α i) * Real.sin (Real.pi / 2 - α i) +
        2 * R j * Real.cos (α j) * Real.sin (Real.pi / 2 - α j) < dist (Ae i) (Ae j) := by
      dsimp [Ae]; rw [hAe i, hAe j, huj_a]
      exact dist_gt_mul_sin_add (by have := hR i; positivity) (by have := hR j; positivity)
        ⟨by linarith [hα1 i], by linarith [hα0 i]⟩ ⟨by linarith [hα1 j], by linarith [hα0 j]⟩
        (by linarith [hα0 i, hα1 i, hα0 j, hα1 j]) (by linarith [hα0 i, hα1 i, hα0 j, hα1 j])
        (by linarith) (by linarith [hα0 j])
    dsimp [δ] at htri_aa htri_bb
    linarith [hpyth i, hpyth j]
  · have hαi_eq : α i = Real.pi / 2 := le_antisymm (hα1 i) (le_of_not_gt hαi_lt)
    have hAe_i_zero : Ae i = 0 := by dsimp [Ae]; rw [hAe i, hαi_eq, Real.cos_pi_div_two]; simp
    have hlt_tri : dist (Ae i) (Ae j) < dist (A i) (A j) + δ i + δ j := by
      dsimp [Ae]; rw [dist_eq_norm, dist_eq_norm]
      have hrew : A i + δ i • u i - (A j + δ j • u j) =
          (A i - A j) + (δ i • u i + δ j • (-u j)) := by module
      rw [hrew]
      by_cases hu_opp : u i = -u j
      · have hcomb : δ i • u i + δ j • (-u j) = (δ i + δ j) • u i := by rw [← hu_opp]; module
        rw [hcomb]
        have hnot_ray : A i - A j ≠ ‖A i - A j‖ • u i := by
          intro hray
          have hneg_Aej : -Ae j = (‖A i - A j‖ + δ i + δ j) • u i := by
            have h1 : Ae i - Ae j = (A i - A j) + (δ i + δ j) • u i := by
              dsimp [Ae]; rw [← hcomb]; module
            rw [hAe_i_zero, zero_sub, hray] at h1; rw [h1]; module
          have hui_eq : u i = -unitVec (φ i) := by
            rw [hu i, hαi_eq]
            have hrew2 : φ i - 2 * (Real.pi / 2) = (φ i + Real.pi) - 2 * Real.pi := by ring
            rw [hrew2, unitVec_sub_two_pi, unitVec_add_pi]
          have hAej_eq : Ae j = (‖A i - A j‖ + δ i + δ j) • unitVec (φ i) := by
            have h1 := congrArg Neg.neg hneg_Aej
            simp only [neg_neg, hui_eq, smul_neg] at h1; exact h1
          have hpos1 : 0 < 2 * R j * Real.cos (α j) := by have := hR j; positivity
          have hpos2 : 0 < ‖A i - A j‖ + δ i + δ j := by
            have := norm_nonneg (A i - A j); have := hδ i; have := hδ j; linarith
          have hnorm_eq : 2 * R j * Real.cos (α j) = ‖A i - A j‖ + δ i + δ j := by
            have h1 := congrArg norm (show Ae j = _ from hAe j)
            have h2 := congrArg norm hAej_eq
            rw [norm_smul, Real.norm_of_nonneg hpos1.le, norm_unitVec, mul_one] at h1
            rw [norm_smul, Real.norm_of_nonneg hpos2.le, norm_unitVec, mul_one] at h2
            linarith
          have hu_eq : unitVec (φ i + γ - α j) = unitVec (φ i) := by
            have h1 : (2 * R j * Real.cos (α j)) • unitVec (φ i + γ - α j) =
                (2 * R j * Real.cos (α j)) • unitVec (φ i) := by
              rw [← huj_a, ← hAe j]; exact hAej_eq.trans (by rw [← hnorm_eq])
            exact smul_right_injective Plane hpos1.ne' h1
          have hcos1 : Real.cos (γ - α j) = 1 := by
            have h1 := congrArg (fun p ↦ inner ℝ p (unitVec (φ i))) hu_eq
            rw [inner_unitVec, inner_unitVec, sub_self, Real.cos_zero] at h1
            have hrew2 : φ i + γ - α j - φ i = γ - α j := by ring
            rwa [hrew2] at h1
          have hlt1 : Real.cos (γ - α j) < 1 := by
            have hpos_d : 0 < γ - α j := by linarith [hα0 j]
            have hlt_pi : γ - α j < Real.pi := by linarith [hα0 j]
            have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos_d.le, hlt_pi.le⟩ hpos_d
            simpa [Real.cos_zero] using this
          linarith
        have hlt := norm_add_smul_lt_of_not_ray (by rw [hu i, norm_unitVec])
          (add_pos (hδ i) (hδ j)) hnot_ray
        linarith
      · have h1 := norm_add_le (A i - A j) (δ i • u i + δ j • (-u j))
        have h2 := norm_smul_add_smul_lt (by rw [hu i, norm_unitVec])
          (by rw [norm_neg, hu j, norm_unitVec]) (hδ i) (hδ j) hu_opp
        linarith
    dsimp [δ] at hlt_tri htri_bb
    linarith [hpyth i, hpyth j]

end BeregHelpers

/-- **Theorem 2 (`\label{Bereg-thr}`, `main.tex:171-174`, three-edge form)**: If
`{(a 0, b 0), (a 1, b 1), (a 2, b 2)}` beats every 2-swap and 3-cycle matching on those six points,
then the three diametral disks `diametralDisk (a i) (b i)` have a nonempty common intersection. -/
theorem bereg_three_edges_diametralDisks_inter (a b : Fin 3 → Plane)
    (h2swap_aa : ∀ i j : Fin 3, i ≠ j →
      dist (a i) (a j) + dist (b i) (b j) ≤ dist (a i) (b i) + dist (a j) (b j))
    (h2swap_ab : ∀ i j : Fin 3, i ≠ j →
      dist (a i) (b j) + dist (b i) (a j) ≤ dist (a i) (b i) + dist (a j) (b j))
    (h3cyc : ∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
      let p : Fin 3 → Bool → Plane := fun i c ↦ if c then b i else a i
      dist (p (σ 0) (s 0)) (p (σ 1) (!(s 1))) +
        dist (p (σ 1) (s 1)) (p (σ 2) (!(s 2))) +
        dist (p (σ 2) (s 2)) (p (σ 0) (!(s 0))) ≤
        dist (a 0) (b 0) + dist (a 1) (b 1) + dist (a 2) (b 2)) :
    (diametralDisk (a 0) (b 0) ∩ diametralDisk (a 1) (b 1) ∩
      diametralDisk (a 2) (b 2)).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hpair : ∀ i j : Fin 3,
      (diametralDisk (a i) (b i) ∩ diametralDisk (a j) (b j)).Nonempty := by
    intro i j
    rcases eq_or_ne i j with rfl | hne
    · exact ⟨a i, left_mem_diametralDisk _ _, left_mem_diametralDisk _ _⟩
    · exact two_edges_diametralDisks_inter (h2swap_aa i j hne)
  obtain ⟨O, σ, φ, hcfg, hγ0, hγ1, hγ2⟩ := bereg_minimax_config a b hpair hempty
  let a1 : Fin 3 → Plane := fun i ↦ a (σ i) - O
  let b1 : Fin 3 → Plane := fun i ↦ b (σ i) - O
  let m : Fin 3 → Plane := fun i ↦ midpoint ℝ (a1 i) (b1 i)
  let r : Fin 3 → ℝ := fun i ↦ dist (a1 i) (b1 i) / 2
  let R : Fin 3 → ℝ := fun i ↦ ‖m i‖
  have hR_pos : ∀ i, 0 < R i := fun i ↦ (hcfg i).1
  have hr_lt_R : ∀ i, r i < R i := fun i ↦ (hcfg i).2.1
  have hm_eq : ∀ i, m i = R i • unitVec (φ i) := fun i ↦ (hcfg i).2.2
  have horient : ∀ i : Fin 3, ∃ (sw : Bool) (α : ℝ),
      0 ≤ α ∧ α ≤ Real.pi / 2 ∧
      let ai := if sw then b1 i else a1 i
      let bi := if sw then a1 i else b1 i
      ai = m i + r i • unitVec (φ i - 2 * α) ∧
      bi = m i - r i • unitVec (φ i - 2 * α) := by
    intro i
    by_cases hzero : a1 i - m i = 0
    · refine ⟨false, 0, le_rfl, by positivity, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ha_eq : a1 i = m i := sub_eq_zero.mp hzero
      have hb_eq : b1 i = m i := by
        have hmid : m i = (2 : ℝ)⁻¹ • (a1 i + b1 i) := by
          dsimp [m]; rw [midpoint_eq_smul_add, invOf_eq_inv]
        rw [ha_eq] at hmid
        ext k
        have hk := congrArg (fun p : Plane ↦ p k) hmid
        simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hk
        linarith
      have hr0 : r i = 0 := by dsimp [r]; rw [ha_eq, hb_eq, dist_self]; norm_num
      rw [ha_eq, hb_eq, hr0, zero_smul, add_zero, sub_zero]; exact ⟨rfl, rfl⟩
    · obtain ⟨ψ, _, _, hψ⟩ := exists_unitVec_eq hzero
      obtain ⟨sw, α, hα0, hα1, hsw⟩ := exists_half_angle_in_Icc (φ i) ψ
      refine ⟨sw, α, hα0, hα1, ?_⟩
      have hnorm_am : ‖a1 i - m i‖ = r i := by
        dsimp [m, r]
        rw [midpoint_eq_smul_add, invOf_eq_inv, dist_eq_norm]
        have hrew : a1 i - (2 : ℝ)⁻¹ • (a1 i + b1 i) = (2 : ℝ)⁻¹ • (a1 i - b1 i) := by module
        rw [hrew, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]; ring
      have hbm : b1 i - m i = -(a1 i - m i) := by
        dsimp [m]; rw [midpoint_eq_smul_add, invOf_eq_inv]; module
      rw [hnorm_am] at hψ
      cases sw
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsw ⊢
        rw [hsw] at hψ
        have hbm' : b1 i = m i - (a1 i - m i) := by
          rw [← sub_eq_zero,
            show b1 i - (m i - (a1 i - m i)) = (b1 i - m i) + (a1 i - m i) by abel,
            hbm, neg_add_cancel]
        exact ⟨by rw [← hψ]; abel, by rw [hbm', hψ]⟩
      · simp only [↓reduceIte] at hsw ⊢
        have hbm_eq : b1 i - m i = r i • unitVec (φ i - 2 * α) := by
          rw [hbm, hψ, ← smul_neg, hsw]
        exact ⟨by rw [← hbm_eq]; abel, by rw [← hbm_eq, hbm]; abel⟩
  choose sw α hα0 hα1 hab_eq using horient
  let A : Fin 3 → Plane := fun i ↦ if sw i then b1 i else a1 i
  let B : Fin 3 → Plane := fun i ↦ if sw i then a1 i else b1 i
  let u : Fin 3 → Plane := fun i ↦ unitVec (φ i - 2 * α i)
  let δ : Fin 3 → ℝ := fun i ↦ R i - r i
  have hδ_pos : ∀ i, 0 < δ i := fun i ↦ by dsimp [δ]; linarith [hr_lt_R i]
  have hAe_polar : ∀ i, A i + δ i • u i = (2 * R i * Real.cos (α i)) • unitVec (φ i - α i) := by
    intro i
    have h1 : A i + δ i • u i = m i + R i • u i := by
      dsimp only [A, δ, u]; rw [(hab_eq i).1]; module
    rw [h1, hm_eq i]; exact ext_add_eq (R i) (φ i) (α i)
  have hBe_polar : ∀ i, B i - δ i • u i =
      (2 * R i * Real.sin (α i)) • unitVec (φ i + Real.pi / 2 - α i) := by
    intro i
    have h1 : B i - δ i • u i = m i - R i • u i := by
      dsimp only [B, δ, u]; rw [(hab_eq i).2]; module
    rw [h1, hm_eq i]; exact ext_sub_eq (R i) (φ i) (α i)
  have hmax_2swap_aa : ∀ i j : Fin 3, i ≠ j →
      dist (A i) (A j) + dist (B i) (B j) ≤ 2 * r i + 2 * r j := by
    intro i j hne
    have hrew : 2 * r i + 2 * r j = dist (a (σ i)) (b (σ i)) + dist (a (σ j)) (b (σ j)) := by
      dsimp [r, a1, b1]; rw [dist_sub_right, dist_sub_right]; ring
    rw [hrew]; dsimp [A, B, a1, b1]
    have hσne : σ i ≠ σ j := fun h ↦ hne (σ.injective h)
    cases sw i <;> cases sw j <;> simp only [Bool.false_eq_true, ↓reduceIte, dist_sub_right]
    · exact h2swap_aa (σ i) (σ j) hσne
    · exact h2swap_ab (σ i) (σ j) hσne
    · have h := h2swap_ab (σ j) (σ i) hσne.symm
      rw [dist_comm (b (σ i)) (a (σ j)), dist_comm (a (σ i)) (b (σ j))]; linarith
    · rw [add_comm]; exact h2swap_aa (σ i) (σ j) hσne
  have hmax_3cyc_ab :
      dist (A 0) (B 1) + dist (A 1) (B 2) + dist (A 2) (B 0) ≤
        2 * r 0 + 2 * r 1 + 2 * r 2 := by
    have hsum_eq : dist (a (σ 0)) (b (σ 0)) + dist (a (σ 1)) (b (σ 1)) +
        dist (a (σ 2)) (b (σ 2)) =
        dist (a 0) (b 0) + dist (a 1) (b 1) + dist (a 2) (b 2) := by
      have h := Equiv.sum_comp σ (fun k : Fin 3 ↦ dist (a k) (b k))
      simp only [Fin.sum_univ_three] at h; exact h
    have hrew : 2 * r 0 + 2 * r 1 + 2 * r 2 =
        dist (a 0) (b 0) + dist (a 1) (b 1) + dist (a 2) (b 2) := by
      rw [← hsum_eq]; dsimp [r, a1, b1]
      rw [dist_sub_right, dist_sub_right, dist_sub_right]; ring
    rw [hrew]
    have h3 := h3cyc σ sw; dsimp only at h3
    have hpt : ∀ i j : Fin 3, dist (A i) (B j) =
        dist (if sw i then b (σ i) else a (σ i))
             (if !(sw j) then b (σ j) else a (σ j)) := fun i j ↦ by
      dsimp [A, B, a1, b1]; cases sw i <;> cases sw j <;> simp
    rw [hpt 0 1, hpt 1 2, hpt 2 0]; exact h3
  let γ0 : ℝ := φ 1 - φ 0
  let γ1 : ℝ := φ 2 - φ 1
  let γ2 : ℝ := φ 0 + 2 * Real.pi - φ 2
  by_cases hC1 : γ0 + 2 * α 0 ≥ 2 * α 1 ∧ γ1 + 2 * α 1 ≥ 2 * α 2 ∧ γ2 + 2 * α 2 ≥ 2 * α 0
  · obtain ⟨hc0, hc1, hc2⟩ := hC1
    have htri_ab : ∀ i j : Fin 3,
        dist (A i + δ i • u i) (B j - δ j • u j) ≤ dist (A i) (B j) + δ i + δ j := fun i j ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hrew : A i + δ i • u i - (B j - δ j • u j) =
          (A i - B j) + (δ i • u i + δ j • u j) := by abel
      rw [hrew]
      have h1 := norm_add_le (A i - B j) (δ i • u i + δ j • u j)
      have h2 := norm_add_le (δ i • u i) (δ j • u j)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hδ_pos i).le,
        Real.norm_of_nonneg (hδ_pos j).le, norm_unitVec, norm_unitVec, mul_one, mul_one] at h2
      linarith
    have htri_ab_strict : ∀ i j : Fin 3, u i ≠ u j →
        dist (A i + δ i • u i) (B j - δ j • u j) < dist (A i) (B j) + δ i + δ j := fun i j hne ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hrew : A i + δ i • u i - (B j - δ j • u j) =
          (A i - B j) + (δ i • u i + δ j • u j) := by abel
      rw [hrew]
      have h1 := norm_add_le (A i - B j) (δ i • u i + δ j • u j)
      have h2 := norm_smul_add_smul_lt (norm_unitVec _) (norm_unitVec _) (hδ_pos i) (hδ_pos j) hne
      linarith
    by_cases hall_u : u 0 = u 1 ∧ u 1 = u 2
    · have hdistinct_pm : ∀ i j : Fin 3, i ≠ j →
          unitVec (φ i) ≠ unitVec (φ j) ∧ unitVec (φ i) ≠ -unitVec (φ j) := by
        intro i j hne
        have hcos_bounds : ∀ x y : ℝ, 0 < y - x → y - x < Real.pi →
            -1 < Real.cos (y - x) ∧ Real.cos (y - x) < 1 := fun x y h0 hpi ↦ by
          constructor
          · have := Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
            simpa [Real.cos_pi] using this
          · have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
            simpa [Real.cos_zero] using this
        have hcos_ne : Real.cos (φ i - φ j) ≠ 1 ∧ Real.cos (φ i - φ j) ≠ -1 := by
          fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          all_goals try exact absurd rfl hne
          · have := hcos_bounds (φ 0) (φ 1) hγ0.1 hγ0.2
            rw [show Real.cos (φ 0 - φ 1) = Real.cos (φ 1 - φ 0) by
              rw [← Real.cos_neg]; congr 1; ring]
            exact ⟨by linarith, by linarith⟩
          · have := hcos_bounds (φ 2) (φ 0 + 2 * Real.pi) hγ2.1 hγ2.2
            rw [show Real.cos (φ 0 + 2 * Real.pi - φ 2) = Real.cos (φ 0 - φ 2) by
              rw [show φ 0 + 2 * Real.pi - φ 2 = (φ 0 - φ 2) + 2 * Real.pi by ring,
                Real.cos_add_two_pi]] at this
            exact ⟨by linarith, by linarith⟩
          · have := hcos_bounds (φ 0) (φ 1) hγ0.1 hγ0.2; exact ⟨by linarith, by linarith⟩
          · have := hcos_bounds (φ 1) (φ 2) hγ1.1 hγ1.2
            rw [show Real.cos (φ 1 - φ 2) = Real.cos (φ 2 - φ 1) by
              rw [← Real.cos_neg]; congr 1; ring]
            exact ⟨by linarith, by linarith⟩
          · have := hcos_bounds (φ 2) (φ 0 + 2 * Real.pi) hγ2.1 hγ2.2
            rw [show Real.cos (φ 0 + 2 * Real.pi - φ 2) = Real.cos (φ 2 - φ 0) by
              rw [show φ 0 + 2 * Real.pi - φ 2 = -(φ 2 - φ 0) + 2 * Real.pi by ring,
                Real.cos_add_two_pi, Real.cos_neg]] at this
            exact ⟨by linarith, by linarith⟩
          · have := hcos_bounds (φ 1) (φ 2) hγ1.1 hγ1.2; exact ⟨by linarith, by linarith⟩
        constructor
        · intro heq
          have h1 := congrArg (fun p ↦ inner ℝ p (unitVec (φ j))) heq
          rw [inner_unitVec, inner_unitVec, sub_self, Real.cos_zero] at h1; exact hcos_ne.1 h1
        · intro heq
          have h1 := congrArg (fun p ↦ inner ℝ p (unitVec (φ j))) heq
          rw [inner_unitVec, inner_neg_left, inner_unitVec, sub_self, Real.cos_zero] at h1
          exact hcos_ne.2 h1
      have hdeg : ∀ i j : Fin 3, i ≠ j →
          (α i = 0 ∨ α i = Real.pi / 2) → (α j = 0 ∨ α j = Real.pi / 2) → False := by
        intro i j hne hi hj
        have hui_eq : u i = u j := by
          obtain ⟨h01, h12⟩ := hall_u
          have h02 : u 0 = u 2 := h01.trans h12
          fin_cases i <;> fin_cases j <;>
            first | rfl | exact h01 | exact h01.symm | exact h12 | exact h12.symm |
              exact h02 | exact h02.symm
        have hpm : ∀ k, (α k = 0 ∨ α k = Real.pi / 2) →
            u k = unitVec (φ k) ∨ u k = -unitVec (φ k) := fun k hk ↦ by
          rcases hk with h | h
          · left; dsimp [u]; rw [h]; ring_nf
          · right; dsimp [u]; rw [h]
            have hrew : φ k - 2 * (Real.pi / 2) = (φ k + Real.pi) - 2 * Real.pi := by ring
            rw [hrew, unitVec_sub_two_pi, unitVec_add_pi]
        have hd := hdistinct_pm i j hne
        rcases hpm i hi with h1 | h1 <;> rcases hpm j hj with h2 | h2
        · exact hd.1 (h1.symm.trans (hui_eq.trans h2))
        · exact hd.2 (h1.symm.trans (hui_eq.trans h2))
        · exact hd.2 (by rw [← neg_inj, neg_neg]; exact h1.symm.trans (hui_eq.trans h2))
        · exact hd.1 (neg_inj.mp (h1.symm.trans (hui_eq.trans h2)))
      have hlt := bereg_case1_strict_all_u_eq hR_pos hα0 hα1 hγ0 hγ1 hγ2 hc0 hc1 hc2 hdeg
      rw [← hAe_polar 0, ← hBe_polar 1, ← hAe_polar 1, ← hBe_polar 2, ← hAe_polar 2,
        ← hBe_polar 0] at hlt
      have ht0 := htri_ab 0 1; have ht1 := htri_ab 1 2; have ht2 := htri_ab 2 0
      dsimp [δ] at ht0 ht1 ht2; linarith
    · have hpyth : ∀ i : Fin 3,
          2 * R i * Real.cos (α i) * Real.sin (Real.pi / 2 - α i) +
            2 * R i * Real.sin (α i) * Real.sin (α i) = 2 * R i := fun i ↦ by
        rw [Real.sin_pi_div_two_sub]
        linear_combination 2 * R i * Real.cos_sq_add_sin_sq (α i)
      have hle0 : 2 * R 0 * Real.cos (α 0) * Real.sin (Real.pi / 2 - α 0) +
          2 * R 1 * Real.sin (α 1) * Real.sin (α 1) ≤ dist (A 0 + δ 0 • u 0) (B 1 - δ 1 • u 1) := by
        rw [hAe_polar 0, hBe_polar 1]
        have h := bereg_ab_edge_ge (φ₁ := φ 0) (hR_pos 0) (hR_pos 1) (hα0 0) (hα1 0)
          (hα0 1) (hα1 1) hγ0.1 hγ0.2 hc0
        have hrew : φ 0 + γ0 + Real.pi / 2 - α 1 = φ 1 + Real.pi / 2 - α 1 := by dsimp [γ0]; ring
        rwa [hrew] at h
      have hle1 : 2 * R 1 * Real.cos (α 1) * Real.sin (Real.pi / 2 - α 1) +
          2 * R 2 * Real.sin (α 2) * Real.sin (α 2) ≤ dist (A 1 + δ 1 • u 1) (B 2 - δ 2 • u 2) := by
        rw [hAe_polar 1, hBe_polar 2]
        have h := bereg_ab_edge_ge (φ₁ := φ 1) (hR_pos 1) (hR_pos 2) (hα0 1) (hα1 1)
          (hα0 2) (hα1 2) hγ1.1 hγ1.2 hc1
        have hrew : φ 1 + γ1 + Real.pi / 2 - α 2 = φ 2 + Real.pi / 2 - α 2 := by dsimp [γ1]; ring
        rwa [hrew] at h
      have hle2 : 2 * R 2 * Real.cos (α 2) * Real.sin (Real.pi / 2 - α 2) +
          2 * R 0 * Real.sin (α 0) * Real.sin (α 0) ≤ dist (A 2 + δ 2 • u 2) (B 0 - δ 0 • u 0) := by
        rw [hAe_polar 2, hBe_polar 0]
        have h := bereg_ab_edge_ge (φ₁ := φ 2) (hR_pos 2) (hR_pos 0) (hα0 2) (hα1 2)
          (hα0 0) (hα1 0) hγ2.1 hγ2.2 hc2
        have hrew : unitVec (φ 2 + γ2 + Real.pi / 2 - α 0) =
            unitVec (φ 0 + Real.pi / 2 - α 0) := by
          have h1 : φ 2 + γ2 + Real.pi / 2 - α 0 = (φ 0 + Real.pi / 2 - α 0) + 2 * Real.pi := by
            dsimp [γ2]; ring
          rw [h1, unitVec_add_two_pi]
        rwa [hrew] at h
      have hsum_ext : 2 * R 0 + 2 * R 1 + 2 * R 2 ≤
          dist (A 0 + δ 0 • u 0) (B 1 - δ 1 • u 1) + dist (A 1 + δ 1 • u 1) (B 2 - δ 2 • u 2) +
            dist (A 2 + δ 2 • u 2) (B 0 - δ 0 • u 0) := by
        linarith [hpyth 0, hpyth 1, hpyth 2]
      by_cases h01 : u 0 ≠ u 1
      · have ht0 := htri_ab_strict 0 1 h01; have ht1 := htri_ab 1 2; have ht2 := htri_ab 2 0
        dsimp [δ] at ht0 ht1 ht2; linarith
      · push Not at h01
        have h12 : u 1 ≠ u 2 := fun h ↦ hall_u ⟨h01, h⟩
        have ht0 := htri_ab 0 1; have ht1 := htri_ab_strict 1 2 h12; have ht2 := htri_ab 2 0
        dsimp [δ] at ht0 ht1 ht2; linarith
  · have hfail : γ0 + 2 * α 0 < 2 * α 1 ∨ γ1 + 2 * α 1 < 2 * α 2 ∨ γ2 + 2 * α 2 < 2 * α 0 := by
      by_contra hnot; push Not at hnot; exact hC1 ⟨hnot.1, hnot.2.1, hnot.2.2⟩
    have hγ_sum : γ0 + γ1 + γ2 = 2 * Real.pi := by dsimp [γ0, γ1, γ2]; ring
    have hsh01 : unitVec (φ 1 - α 1) = unitVec (φ 0 + γ0 - α 1) ∧
        unitVec (φ 1 + Real.pi / 2 - α 1) = unitVec (φ 0 + γ0 + Real.pi / 2 - α 1) := by
      dsimp [γ0]; constructor <;> (congr 1; ring)
    have hsh12 : unitVec (φ 2 - α 2) = unitVec (φ 1 + γ1 - α 2) ∧
        unitVec (φ 2 + Real.pi / 2 - α 2) = unitVec (φ 1 + γ1 + Real.pi / 2 - α 2) := by
      dsimp [γ1]; constructor <;> (congr 1; ring)
    have hsh20 : unitVec (φ 0 - α 0) = unitVec (φ 2 + γ2 - α 0) ∧
        unitVec (φ 0 + Real.pi / 2 - α 0) = unitVec (φ 2 + γ2 + Real.pi / 2 - α 0) := by
      dsimp [γ2]
      constructor
      · have h1 : φ 2 + (φ 0 + 2 * Real.pi - φ 2) - α 0 = (φ 0 - α 0) + 2 * Real.pi := by ring
        rw [h1, unitVec_add_two_pi]
      · have h1 : φ 2 + (φ 0 + 2 * Real.pi - φ 2) + Real.pi / 2 - α 0 =
            (φ 0 + Real.pi / 2 - α 0) + 2 * Real.pi := by ring
        rw [h1, unitVec_add_two_pi]
    let go {i j : Fin 3} {γ : ℝ} :=
      @bereg_case2_contra R r φ α A B u i j γ hR_pos hr_lt_R hα0 hα1 (fun _ ↦ rfl)
        hAe_polar hBe_polar
    rcases hfail with hf0 | hf1 | hf2
    · by_cases hsub : γ1 ≥ 2 * α 2
      · exact go (hmax_2swap_aa 1 2 (by decide)) hγ1.1 hγ1.2 hsh12.1 hsh12.2
          (by linarith [hγ2.2, hα0 0]) hsub
      · exact go (hmax_2swap_aa 2 0 (by decide)) hγ2.1 hγ2.2 hsh20.1 hsh20.2
          (by linarith [hγ0.2, hγ1.2, hα1 1]) (by linarith [hγ1.2, hα1 1])
    · by_cases hsub : γ2 ≥ 2 * α 0
      · exact go (hmax_2swap_aa 2 0 (by decide)) hγ2.1 hγ2.2 hsh20.1 hsh20.2
          (by linarith [hγ0.2, hα0 1]) hsub
      · exact go (hmax_2swap_aa 0 1 (by decide)) hγ0.1 hγ0.2 hsh01.1 hsh01.2
          (by linarith [hγ1.2, hγ2.2, hα1 2]) (by linarith [hγ2.2, hα1 2])
    · by_cases hsub : γ0 ≥ 2 * α 1
      · exact go (hmax_2swap_aa 0 1 (by decide)) hγ0.1 hγ0.2 hsh01.1 hsh01.2
          (by linarith [hγ1.2, hα0 2]) hsub
      · exact go (hmax_2swap_aa 1 2 (by decide)) hγ1.1 hγ1.2 hsh12.1 hsh12.2
          (by linarith [hγ2.2, hγ0.2, hα1 0]) (by linarith [hγ0.2, hα1 0])

/-- Given a 6-element point set `P` and a global maximum matching `M`, extract three ordered edges
`(a i, b i)` satisfying every 2-swap and 3-cycle maximality inequality. -/
theorem six_point_max_matching_edges {P : Finset Plane} (hP : P.card = 6)
    {M : TauCeti.PerfectMatching P} (hM : IsGlobalMaxMatching (euclideanWeight P) M) :
    ∃ a b : Fin 3 → P,
      (∀ i, M.val (a i) = b i) ∧
      (∀ p : P, ∃ i : Fin 3, p = a i ∨ p = b i) ∧
      (∀ i j : Fin 3, i ≠ j →
        dist (a i).1 (a j).1 + dist (b i).1 (b j).1 ≤
          dist (a i).1 (b i).1 + dist (a j).1 (b j).1) ∧
      (∀ i j : Fin 3, i ≠ j →
        dist (a i).1 (b j).1 + dist (b i).1 (a j).1 ≤
          dist (a i).1 (b i).1 + dist (a j).1 (b j).1) ∧
      (∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
        let pt : Fin 3 → Bool → Plane := fun i c ↦ if c then (b i).1 else (a i).1
        dist (pt (σ 0) (s 0)) (pt (σ 1) (!(s 1))) +
          dist (pt (σ 1) (s 1)) (pt (σ 2) (!(s 2))) +
          dist (pt (σ 2) (s 2)) (pt (σ 0) (!(s 0))) ≤
          dist (a 0).1 (b 0).1 + dist (a 1).1 (b 1).1 + dist (a 2).1 (b 2).1) := by
  classical
  have hcard : Fintype.card P = 6 := by rw [Fintype.card_coe, hP]
  obtain ⟨a0⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card P by omega)
  have hex_notMem : ∀ T : Finset P, T.card < 6 → ∃ x : P, x ∉ T := fun T hT ↦ by
    by_contra h; push Not at h
    have := Finset.card_le_card (show (Finset.univ : Finset P) ⊆ T from fun x _ ↦ h x)
    rw [Finset.card_univ, hcard] at this; omega
  obtain ⟨a1, ha1⟩ := hex_notMem {a0, M.val a0} (by
    have := Finset.card_insert_le a0 {M.val a0}; rw [Finset.card_singleton] at this; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha1
  obtain ⟨ha1_ne0, ha1_neM0⟩ := ha1
  obtain ⟨a2, ha2⟩ := hex_notMem {a0, M.val a0, a1, M.val a1} (by
    have c1 := Finset.card_insert_le a0 {M.val a0, a1, M.val a1}
    have c2 := Finset.card_insert_le (M.val a0) {a1, M.val a1}
    have c3 := Finset.card_insert_le a1 {M.val a1}; rw [Finset.card_singleton] at c3; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha2
  obtain ⟨ha2_ne0, ha2_neM0, ha2_ne1, ha2_neM1⟩ := ha2
  let a : Fin 3 → P := fun | 0 => a0 | 1 => a1 | 2 => a2
  let b : Fin 3 → P := fun i ↦ M.val (a i)
  let f : Fin 6 → P := fun
    | 0 => a 0 | 1 => b 0 | 2 => a 1 | 3 => b 1 | 4 => a 2 | 5 => b 2
  have hf_inj : Function.Injective f := by
    have hMa0 := M.apply_ne a0; have hMa1 := M.apply_ne a1; have hMa2 := M.apply_ne a2
    have hMa1_ne0 : M.val a1 ≠ a0 := fun h ↦
      ha1_neM0 (by simpa [M.apply_apply] using congrArg M.val h)
    have hMa1_neM0 : M.val a1 ≠ M.val a0 := fun h ↦ ha1_ne0 (M.val.injective h)
    have hMa2_ne0 : M.val a2 ≠ a0 := fun h ↦
      ha2_neM0 (by simpa [M.apply_apply] using congrArg M.val h)
    have hMa2_neM0 : M.val a2 ≠ M.val a0 := fun h ↦ ha2_ne0 (M.val.injective h)
    have hMa2_ne1 : M.val a2 ≠ a1 := fun h ↦
      ha2_neM1 (by simpa [M.apply_apply] using congrArg M.val h)
    have hMa2_neM1 : M.val a2 ≠ M.val a1 := fun h ↦ ha2_ne1 (M.val.injective h)
    intro i j hij
    rcases eq_or_ne i j with rfl | hne
    · rfl
    · exfalso
      fin_cases i <;> fin_cases j <;> dsimp [f, a, b] at hij
      all_goals
        first
        | exact hne rfl | exact hMa0 hij | exact hMa0 hij.symm
        | exact hMa1 hij | exact hMa1 hij.symm | exact hMa2 hij | exact hMa2 hij.symm
        | exact ha1_ne0 hij | exact ha1_ne0 hij.symm | exact ha1_neM0 hij | exact ha1_neM0 hij.symm
        | exact hMa1_ne0 hij | exact hMa1_ne0 hij.symm
        | exact hMa1_neM0 hij | exact hMa1_neM0 hij.symm
        | exact ha2_ne0 hij | exact ha2_ne0 hij.symm | exact ha2_neM0 hij | exact ha2_neM0 hij.symm
        | exact ha2_ne1 hij | exact ha2_ne1 hij.symm | exact ha2_neM1 hij | exact ha2_neM1 hij.symm
        | exact hMa2_ne0 hij | exact hMa2_ne0 hij.symm
        | exact hMa2_neM0 hij | exact hMa2_neM0 hij.symm
        | exact hMa2_ne1 hij | exact hMa2_ne1 hij.symm
        | exact hMa2_neM1 hij | exact hMa2_neM1 hij.symm
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard]⟩
  let e : Fin 6 ≃ P := Equiv.ofBijective f hf_bij
  have hsumM : ∑ p : P, dist p.1 (M.val p).1 =
      2 * (dist (a 0).1 (b 0).1 + dist (a 1).1 (b 1).1 + dist (a 2).1 (b 2).1) := by
    rw [← Fintype.sum_equiv e (fun i ↦ dist (f i).1 (M.val (f i)).1) _ (fun _ ↦ rfl)]
    rw [Fin.sum_univ_six]; dsimp [f, b]
    rw [M.apply_apply, M.apply_apply, M.apply_apply, dist_comm (M.val (a 0)).1,
      dist_comm (M.val (a 1)).1, dist_comm (M.val (a 2)).1]
    ring
  have hbound_inv : ∀ (g : Fin 6 → Fin 6), Function.Involutive g → (∀ i, g i ≠ i) →
      ∑ i : Fin 6, dist (f i).1 (f (g i)).1 ≤
        2 * (dist (a 0).1 (b 0).1 + dist (a 1).1 (b 1).1 + dist (a 2).1 (b 2).1) := by
    intro g hg_inv hg_ne
    let N : TauCeti.PerfectMatching P :=
      TauCeti.PerfectMatching.ofInvolutive (f := fun p ↦ e (g (e.symm p)))
        (fun p ↦ by simp [hg_inv (e.symm p)])
        (fun p h ↦ hg_ne (e.symm p) (e.injective (by simpa using h)))
    have hNval : ∀ i : Fin 6, N.val (e i) = e (g i) := fun i ↦ by
      have h := TauCeti.PerfectMatching.ofInvolutive_apply (f := fun p ↦ e (g (e.symm p)))
        (fun p ↦ by simp [hg_inv (e.symm p)])
        (fun p h ↦ hg_ne (e.symm p) (e.injective (by simpa using h))) (e i)
      simpa [N] using h
    have hle := (isGlobalMaxMatching_iff.mp hM) N
    rw [matchingWeight_eq, matchingWeight_eq] at hle; simp only [euclideanWeight_eq] at hle
    have hsumN : ∑ p : P, dist p.1 (N.val p).1 = ∑ i : Fin 6, dist (f i).1 (f (g i)).1 := by
      rw [← Fintype.sum_equiv e (fun i ↦ dist (f i).1 (f (g i)).1) _ (fun i ↦ by rw [hNval]; rfl)]
    linarith
  have hperm : ∀ σ : Equiv.Perm (Fin 6),
      dist (f (σ 0)).1 (f (σ 1)).1 + dist (f (σ 2)).1 (f (σ 3)).1 +
        dist (f (σ 4)).1 (f (σ 5)).1 ≤
      dist (a 0).1 (b 0).1 + dist (a 1).1 (b 1).1 + dist (a 2).1 (b 2).1 := by
    intro σ
    let m0 : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5
    have hm0_vals : m0 0 = 1 ∧ m0 1 = 0 ∧ m0 2 = 3 ∧ m0 3 = 2 ∧ m0 4 = 5 ∧ m0 5 = 4 := by
      simp [m0, Equiv.swap_apply_def]
    have hm0_inv : Function.Involutive m0 := fun i ↦ by fin_cases i <;> simp [hm0_vals]
    have hm0_ne : ∀ i : Fin 6, m0 i ≠ i := fun i ↦ by fin_cases i <;> simp [hm0_vals]
    let g : Fin 6 → Fin 6 := fun i ↦ σ (m0 (σ.symm i))
    have hb := hbound_inv g (fun i ↦ by simp [g, hm0_inv (σ.symm i)])
      (fun i h ↦ hm0_ne (σ.symm i) (σ.injective (by simpa [g] using h)))
    have hsum : ∑ i : Fin 6, dist (f i).1 (f (g i)).1 =
        2 * (dist (f (σ 0)).1 (f (σ 1)).1 + dist (f (σ 2)).1 (f (σ 3)).1 +
          dist (f (σ 4)).1 (f (σ 5)).1) := by
      rw [← Equiv.sum_comp σ (fun i ↦ dist (f i).1 (f (g i)).1)]
      simp only [Fin.sum_univ_six, g, Equiv.symm_apply_apply, hm0_vals]
      rw [dist_comm (f (σ 1)).1, dist_comm (f (σ 3)).1, dist_comm (f (σ 5)).1]; ring
    linarith
  have hperm6 : ∀ (u0 v0 u1 v1 u2 v2 : Fin 6),
      Function.Bijective (fun i : Fin 6 ↦ match i with
        | 0 => u0 | 1 => v0 | 2 => u1 | 3 => v1 | 4 => u2 | 5 => v2) →
      dist (f u0).1 (f v0).1 + dist (f u1).1 (f v1).1 + dist (f u2).1 (f v2).1 ≤
      dist (a 0).1 (b 0).1 + dist (a 1).1 (b 1).1 + dist (a 2).1 (b 2).1 :=
    fun _ _ _ _ _ _ hb ↦ hperm (Equiv.ofBijective _ hb)
  refine ⟨a, b, fun _ ↦ rfl, fun p ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hf_bij.2 p
    fin_cases k
    · exact ⟨0, Or.inl hk.symm⟩
    · exact ⟨0, Or.inr hk.symm⟩
    · exact ⟨1, Or.inl hk.symm⟩
    · exact ⟨1, Or.inr hk.symm⟩
    · exact ⟨2, Or.inl hk.symm⟩
    · exact ⟨2, Or.inr hk.symm⟩
  · intro i j hne
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hne
    · have := hperm6 0 2 1 3 4 5 (by decide); dsimp [f] at this; linarith
    · have := hperm6 0 4 1 5 2 3 (by decide); dsimp [f] at this; linarith
    · have := hperm6 2 0 3 1 4 5 (by decide); dsimp [f] at this; linarith
    · have := hperm6 2 4 3 5 0 1 (by decide); dsimp [f] at this; linarith
    · have := hperm6 4 0 5 1 2 3 (by decide); dsimp [f] at this; linarith
    · have := hperm6 4 2 5 3 0 1 (by decide); dsimp [f] at this; linarith
  · intro i j hne
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hne
    · have := hperm6 0 3 1 2 4 5 (by decide); dsimp [f] at this; linarith
    · have := hperm6 0 5 1 4 2 3 (by decide); dsimp [f] at this; linarith
    · have := hperm6 2 1 3 0 4 5 (by decide); dsimp [f] at this; linarith
    · have := hperm6 2 5 3 4 0 1 (by decide); dsimp [f] at this; linarith
    · have := hperm6 4 1 5 0 2 3 (by decide); dsimp [f] at this; linarith
    · have := hperm6 4 3 5 2 0 1 (by decide); dsimp [f] at this; linarith
  · intro σ s
    let idx (i : Fin 3) (c : Bool) : Fin 6 :=
      ⟨2 * i.1 + if c then 1 else 0, by cases c <;> simp <;> omega⟩
    have h01 : σ 0 ≠ σ 1 := fun h ↦ by have := σ.injective h; omega
    have h12 : σ 1 ≠ σ 2 := fun h ↦ by have := σ.injective h; omega
    have h20 : σ 2 ≠ σ 0 := fun h ↦ by have := σ.injective h; omega
    have hne_idx : ∀ i j : Fin 3, ∀ c1 c2 : Bool, (i ≠ j ∨ c1 ≠ c2) → idx i c1 ≠ idx j c2 := by
      intro i j c1 c2 h heq
      have hv := congrArg Fin.val heq; dsimp [idx] at hv
      cases c1 <;> cases c2 <;> simp at hv <;> rcases h with hij | hc
      all_goals first | exact hij (Fin.ext (by omega)) | exact hc rfl | omega
    have hf_idx : ∀ i : Fin 3, ∀ c : Bool, (f (idx i c)).1 = if c then (b i).1 else (a i).1 := by
      intro i c; fin_cases i <;> cases c <;> rfl
    let seq : Fin 6 → Fin 6 := fun k ↦ match k with
      | 0 => idx (σ 0) (s 0) | 1 => idx (σ 1) (!(s 1))
      | 2 => idx (σ 1) (s 1) | 3 => idx (σ 2) (!(s 2))
      | 4 => idx (σ 2) (s 2) | 5 => idx (σ 0) (!(s 0))
    have hbool : ∀ b : Bool, b ≠ !b := fun b ↦ by cases b <;> decide
    have hseq_inj : Function.Injective seq := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | (exfalso; dsimp [seq] at hij; exact hne_idx _ _ _ _ (Or.inl h01) hij)
        | (exfalso; dsimp [seq] at hij; exact hne_idx _ _ _ _ (Or.inl h01.symm) hij)
        | (exfalso; dsimp [seq] at hij; exact hne_idx _ _ _ _ (Or.inl h12) hij)
        | (exfalso; dsimp [seq] at hij; exact hne_idx _ _ _ _ (Or.inl h12.symm) hij)
        | (exfalso; dsimp [seq] at hij; exact hne_idx _ _ _ _ (Or.inl h20) hij)
        | (exfalso; dsimp [seq] at hij; exact hne_idx _ _ _ _ (Or.inl h20.symm) hij)
        | (exfalso; dsimp [seq] at hij; exact hne_idx _ _ _ _ (Or.inr (hbool _)) hij)
        | (exfalso; dsimp [seq] at hij; exact hne_idx _ _ _ _ (Or.inr (hbool _).symm) hij)
    have hb := hperm (Equiv.ofBijective seq (Finite.injective_iff_bijective.mp hseq_inj))
    simpa only [Equiv.ofBijective_apply, seq, hf_idx] using hb

/-- **Theorem 2 (`\label{Bereg-thr}`, `main.tex:171-174`)**: For any maximum Euclidean matching `M`
of any 6-point planar set `P`, the diametral disks of all edges of `M` have a nonempty common
intersection. -/
theorem bereg_six_points_diametral_disks {P : Finset Plane} (hP : P.card = 6)
    {M : TauCeti.PerfectMatching P} (hM : IsGlobalMaxMatching (euclideanWeight P) M) :
    (⋂ p : P, diametralDisk p.1 (M.val p).1).Nonempty := by
  obtain ⟨a, b, hMab, hcov, h2aa, h2ab, h3cyc⟩ := six_point_max_matching_edges hP hM
  obtain ⟨c, ⟨hc0, hc1⟩, hc2⟩ := bereg_three_edges_diametralDisks_inter
    (fun i ↦ (a i).1) (fun i ↦ (b i).1) h2aa h2ab h3cyc
  refine ⟨c, Set.mem_iInter.mpr fun p ↦ ?_⟩
  obtain ⟨i, rfl | rfl⟩ := hcov p
  · rw [hMab i]; fin_cases i <;> first | exact hc0 | exact hc1 | exact hc2
  · have hMba : M.val (b i) = a i := by rw [← hMab i, M.apply_apply]
    rw [hMba, diametralDisk_comm]; fin_cases i <;> first | exact hc0 | exact hc1 | exact hc2

/-- In any `M`-invariant finite point set `P` with `6 ≤ Fintype.card P`, any three points
`p, q, r : P` lie in an `M`-invariant 6-element subset `S ⊆ P`. -/
theorem exists_six_invariant_superset {P : Finset Plane} {M : TauCeti.PerfectMatching P}
    (hcard : 6 ≤ Fintype.card P) (p q r : P) :
    ∃ S : Finset P, IsMatchingInvariant M S ∧ S.card = 6 ∧ p ∈ S ∧ q ∈ S ∧ r ∈ S := by
  classical
  have hstep : ∀ T : Finset P, IsMatchingInvariant M T → T.card < 6 →
      ∃ T' : Finset P, IsMatchingInvariant M T' ∧ T ⊆ T' ∧ T'.card = T.card + 2 := by
    intro T hT hTlt
    have hex : ∃ x : P, x ∉ T := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (show (Finset.univ : Finset P) ⊆ T from fun x _ ↦ hall x)
      rw [Finset.card_univ] at hle; omega
    obtain ⟨x, hx⟩ := hex
    have hMx : M.val x ∉ T := fun h ↦
      hx (by simpa [M.apply_apply] using (isMatchingInvariant_iff.mp hT) _ h)
    refine ⟨insert x (insert (M.val x) T), ?_, ?_, ?_⟩
    · rw [isMatchingInvariant_iff]
      intro y hy
      simp only [Finset.mem_insert] at hy ⊢
      rcases hy with rfl | rfl | hyT
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (M.apply_apply x)
      · exact Or.inr (Or.inr ((isMatchingInvariant_iff.mp hT) y hyT))
    · intro y hy; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)
    · rw [Finset.card_insert_of_notMem (by simp [hx, (M.apply_ne x).symm]),
        Finset.card_insert_of_notMem hMx]
  let S0 : Finset P := {p, M.val p, q, M.val q, r, M.val r}
  have hS0_inv : IsMatchingInvariant M S0 := by
    rw [isMatchingInvariant_iff]
    intro y hy
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [M.apply_apply]
  have hS0_mem : p ∈ S0 ∧ q ∈ S0 ∧ r ∈ S0 := by simp [S0]
  have hS0_even : Even S0.card := even_card_of_isMatchingInvariant M hS0_inv
  have hS0_le : S0.card ≤ 6 := by
    dsimp [S0]
    have h1 := Finset.card_insert_le p {M.val p, q, M.val q, r, M.val r}
    have h2 := Finset.card_insert_le (M.val p) {q, M.val q, r, M.val r}
    have h3 := Finset.card_insert_le q {M.val q, r, M.val r}
    have h4 := Finset.card_insert_le (M.val q) {r, M.val r}
    have h5 := Finset.card_insert_le r {M.val r}
    rw [Finset.card_singleton] at h5; omega
  have hS0_ge : 2 ≤ S0.card := by
    have hsub : ({p, M.val p} : Finset P) ⊆ S0 := by
      intro x hx; simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (M.apply_ne p).symm] at hle; exact hle
  obtain ⟨m, hm⟩ := hS0_even
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · obtain ⟨S1, hS1_inv, h01, hS1_card⟩ := hstep S0 hS0_inv (by omega)
    obtain ⟨S2, hS2_inv, h12, hS2_card⟩ := hstep S1 hS1_inv (by omega)
    exact ⟨S2, hS2_inv, by omega, h12 (h01 hS0_mem.1), h12 (h01 hS0_mem.2.1), h12 (h01 hS0_mem.2.2)⟩
  · obtain ⟨S1, hS1_inv, h01, hS1_card⟩ := hstep S0 hS0_inv (by omega)
    exact ⟨S1, hS1_inv, by omega, h01 hS0_mem.1, h01 hS0_mem.2.1, h01 hS0_mem.2.2⟩
  · exact ⟨S0, hS0_inv, by omega, hS0_mem.1, hS0_mem.2.1, hS0_mem.2.2⟩

/-- Transport a globally maximum matching on an `M`-invariant 6-element subset `S ⊆ P` to a
standalone 6-point planar set `Q : Finset Plane`. -/
theorem transport_six_invariant_subset {P : Finset Plane} {M : TauCeti.PerfectMatching P}
    {S : Finset P} (hS : IsMatchingInvariant M S) (hScard : S.card = 6)
    (hmax : IsGlobalMaxMatching
      (fun x y : S ↦ euclideanWeight P x.1 y.1) (restrictMatching M S hS)) :
    ∃ (Q : Finset Plane) (MQ : TauCeti.PerfectMatching Q),
      Q.card = 6 ∧ IsGlobalMaxMatching (euclideanWeight Q) MQ ∧
      ∀ x : S, ∃ q : Q, q.1 = x.1.1 ∧ (MQ.val q).1 = (M.val x.1).1 := by
  classical
  let Q : Finset Plane := S.image (fun x : P ↦ x.1)
  have hQcard : Q.card = 6 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hScard]
  let e : S ≃ Q :=
    Equiv.ofBijective (fun x ↦ ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩)
      ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : Q → Plane) h)),
       fun ⟨p, hp⟩ ↦ by
         obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hp
         exact ⟨⟨x, hxS⟩, rfl⟩⟩
  let MQ : TauCeti.PerfectMatching Q :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun q ↦ e ((restrictMatching M S hS).val (e.symm q)))
      (fun q ↦ by simp)
      (fun q h ↦ (restrictMatching M S hS).apply_ne (e.symm q)
        (e.injective (by simpa using h)))
  have hMQval : ∀ x : S, MQ.val (e x) = e ((restrictMatching M S hS).val x) := fun x ↦ by
    have h := TauCeti.PerfectMatching.ofInvolutive_apply
      (f := fun q ↦ e ((restrictMatching M S hS).val (e.symm q)))
      (fun q ↦ by simp)
      (fun q h ↦ (restrictMatching M S hS).apply_ne (e.symm q)
        (e.injective (by simpa using h))) (e x)
    simpa [MQ] using h
  refine ⟨Q, MQ, hQcard, ?_, fun x ↦ ⟨e x, rfl, ?_⟩⟩
  · rw [isGlobalMaxMatching_iff]
    intro NQ
    let NS : TauCeti.PerfectMatching S :=
      TauCeti.PerfectMatching.ofInvolutive (f := fun x ↦ e.symm (NQ.val (e x)))
        (fun x ↦ by simp)
        (fun x h ↦ NQ.apply_ne (e x) (e.symm.injective (h.trans (e.symm_apply_apply x).symm)))
    have hNSval : ∀ x : S, NS.val x = e.symm (NQ.val (e x)) := fun x ↦
      TauCeti.PerfectMatching.ofInvolutive_apply _ _ x
    have hle := (isGlobalMaxMatching_iff.mp hmax) NS
    rw [matchingWeight_eq, matchingWeight_eq] at hle ⊢
    have hsum1 : ∑ q : Q, euclideanWeight Q q (NQ.val q) =
        ∑ x : S, euclideanWeight P x.1 (NS.val x).1 := by
      symm
      refine Fintype.sum_equiv e _ _ fun x ↦ ?_
      rw [euclideanWeight_eq, euclideanWeight_eq, hNSval x]
      have h1 : (e x).1 = x.1.1 := rfl
      have h2 : (e.symm (NQ.val (e x))).1.1 = (NQ.val (e x)).1 :=
        congrArg Subtype.val (e.apply_symm_apply (NQ.val (e x)))
      rw [h1, h2]
    have hsum2 : ∑ q : Q, euclideanWeight Q q (MQ.val q) =
        ∑ x : S, euclideanWeight P x.1 ((restrictMatching M S hS).val x).1 := by
      symm
      refine Fintype.sum_equiv e _ _ fun x ↦ ?_
      rw [euclideanWeight_eq, euclideanWeight_eq, hMQval x]; rfl
    rw [hsum1, hsum2]; exact hle
  · rw [hMQval x]
    change ((restrictMatching M S hS).val x).1.1 = (M.val x.1).1
    rw [restrictMatching_val]

/-- **Theorem 4 (`\label{local3-thr}`, `main.tex:190-193`)**: Every `3`-local Euclidean maximum
matching is a `1 / √2`-approximation of any global Euclidean maximum matching (in fact, of any
perfect matching on the same point set). -/
theorem three_local_max_approx_inv_sqrt_two {P : Finset Plane}
    {M Mstar : TauCeti.PerfectMatching P}
    (hM : IsKLocalMaxMatching (euclideanWeight P) 3 M) :
    (1 / Real.sqrt 2) * euclideanMatchingWeight Mstar ≤ euclideanMatchingWeight M := by
  have hM' := isKLocalMaxMatching_iff.mp hM
  have htriple : ∀ p q r : P,
      (diametralDisk p.1 (M.val p).1 ∩ diametralDisk q.1 (M.val q).1 ∩
        diametralDisk r.1 (M.val r).1).Nonempty := by
    intro p q r
    obtain ⟨S, hSinv, hScard, hpS, hqS, hrS⟩ :=
      exists_six_invariant_superset (M := M) (by omega) p q r
    have hmaxS := hM'.2 S hSinv hScard
    obtain ⟨Q, MQ, hQcard, hMQmax, hmatch⟩ := transport_six_invariant_subset hSinv hScard hmaxS
    obtain ⟨c, hc⟩ := bereg_six_points_diametral_disks hQcard hMQmax
    obtain ⟨qp, hqp1, hqp2⟩ := hmatch ⟨p, hpS⟩
    obtain ⟨qq, hqq1, hqq2⟩ := hmatch ⟨q, hqS⟩
    obtain ⟨qr, hqr1, hqr2⟩ := hmatch ⟨r, hrS⟩
    refine ⟨c, ⟨?_, ?_⟩, ?_⟩
    · have h := Set.mem_iInter.mp hc qp; rwa [hqp1, hqp2] at h
    · have h := Set.mem_iInter.mp hc qq; rwa [hqq1, hqq2] at h
    · have h := Set.mem_iInter.mp hc qr; rwa [hqr1, hqr2] at h
  have hconv : ∀ p : P, Convex ℝ (diametralDisk p.1 (M.val p).1) := fun p ↦ by
    rw [diametralDisk_eq]; exact convex_closedBall _ _
  obtain ⟨c, hc⟩ := helly_plane_triples (s := (Finset.univ : Finset P))
    (fun p _ ↦ hconv p) (fun p _ q _ r _ ↦ htriple p q r)
  have hbound : ∀ p : P, dist c p.1 + dist c (M.val p).1 ≤ Real.sqrt 2 * dist p.1 (M.val p).1 := by
    intro p
    have hmem : c ∈ diametralDisk p.1 (M.val p).1 := Set.mem_iInter₂.mp hc p (Finset.mem_univ p)
    rw [diametralDisk_eq, Metric.mem_closedBall] at hmem
    have h1 := endpoint_dist_sum_le (r := 1) p.1 (M.val p).1 c (by linarith)
    have hsq : (1 : ℝ) ^ 2 + 1 = 2 := by norm_num
    rwa [hsq] at h1
  have hres := approx_of_common_center_bound (Mstar := Mstar) (α := Real.sqrt 2)
    (by positivity) hbound
  simpa [one_div] using hres

end Papers.arxiv_2405_20424
