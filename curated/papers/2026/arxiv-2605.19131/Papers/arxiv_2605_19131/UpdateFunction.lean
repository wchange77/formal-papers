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

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2605_19131.Defs

/-!
# Analytical Properties of Majority-Type Update Functions

This module develops the analytical, differential, convexity, fixed-point, and iterated-map theory
of majority-type update functions `f : ℝ → ℝ` from Julian Becker and
Konstantinos Panagiotou, *Limit Laws for Consensus Protocols on the Complete Graph*
(`arXiv:2605.19131v2`).

## Main declarations

* `Papers.arxiv_2605_19131.IsMajorityTypeWith.apply_zero`, `apply_half`, `apply_one`,
  `hasDerivWithinAt_zero`, `hasDerivAt_half`, `unique_m`, `unique_beta`, `unique_gamma`: boundary
  values, endpoint/midpoint derivatives, and parameter uniqueness for `(m, β, γ)`.
* `Papers.arxiv_2605_19131.IsMajorityTypeWith.concaveOn`, `deriv_pos`, `deriv_le_gamma`,
  `strictMonoOn`, `abs_sub_le`: concavity on `[1/2, 1]`, derivative positivity and upper bound `γ`,
  strict monotonicity on `[0, 1]`, and the `γ`-Lipschitz estimate.
* `Papers.arxiv_2605_19131.IsMajorityTypeWith.apply_lt_self`, `self_lt_apply`,
  `tendsto_iterate_zero`, `tendsto_iterate_one`: strict contraction toward `0` on `(0, 1/2)` and
  toward `1` on `(1/2, 1)`, invariant subintervals, and iterate limits.
* `Papers.arxiv_2605_19131.IsMajorityTypeWith.exists_monomial_sandwich`,
  `exists_deriv_approx_zero`, `exists_derivWithin_le_pow`, `iterate_half_add_le`,
  `exists_quadratic_lower_bound_iterate`, `exists_iterate_monomial_bounds`: sharp monomial,
  derivative, and multi-step iterate bounds near `0` and `1/2`.

## Source correspondence

* Section 1.1 (`\label{def: majority-type}`, lines 152–166): `apply_zero`, `apply_half`,
  `apply_one`, `hasDerivWithinAt_zero`, `hasDerivAt_half`, `unique_m`, `unique_beta`,
  `unique_gamma`.
* Section 2 (`\label{inequ: lem1.5 1}`, lines 867–875): `concaveOn`, `deriv_pos`, `deriv_le_gamma`,
  `strictMonoOn`, `abs_sub_le`.
* Section 2 (`\label{subsec: Proof of T_2}`, lines 902–938):
  `iterate_half_add_le`, `iterate_half_sub_ge`, `exists_lipschitz_derivWithin`,
  `exists_quadratic_lower_bound_iterate`.
* Section 2 (`\label{inequ: End Phases2}`, lines 1075–1086, 1120, 1179–1184):
  `exists_iterate_monomial_bounds`, `exists_monomial_sandwich`, `exists_deriv_approx_zero`,
  `exists_derivWithin_le_pow`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter Function Set
open scoped Asymptotics ContDiff Topology

namespace IsMajorityTypeWith

variable {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}

/-- Smoothness order `1 ≤ m` for a majority-type update function. -/
theorem one_le_m (hf : IsMajorityTypeWith f m β γ) : 1 ≤ m := Nat.one_le_of_lt hf.two_le_m

/-- Positivity `0 < m` of the boundary degree. -/
theorem m_pos (hf : IsMajorityTypeWith f m β γ) : 0 < m := Nat.zero_lt_of_lt hf.two_le_m

/-- Positivity `0 < γ` of the midpoint slope. -/
theorem gamma_pos (hf : IsMajorityTypeWith f m β γ) : 0 < γ := zero_lt_one.trans hf.gamma_gt_one

/-- Rewritten symmetry relation `f(1 - x) = 1 - f(x)` on `[0, 1]`. -/
theorem symm_apply (hf : IsMajorityTypeWith f m β γ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    f (1 - x) = 1 - f x := by linarith [hf.symm x hx]

/-- Continuity of a majority-type update function on `[0, 1]`. -/
theorem continuousOn (hf : IsMajorityTypeWith f m β γ) : ContinuousOn f (Icc (0 : ℝ) 1) :=
  hf.contDiffOn.continuousOn

/-- Explicit local polynomial bound `|f x - β x^m| ≤ C x^{m+1}` near `0` in `[0, 1]`. -/
theorem exists_abs_sub_monomial_le (hf : IsMajorityTypeWith f m β γ) :
    ∃ C > 0, ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ x ∈ Icc (0 : ℝ) δ,
      |f x - β * x ^ m| ≤ C * x ^ (m + 1) := by
  obtain ⟨c, hc⟩ := hf.isBigO_zero.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hc
  obtain ⟨ε, hε, hball⟩ := hc
  refine ⟨max c 1, by positivity, min (ε / 2) (1 / 4), ⟨by positivity,
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun x hx ↦ ?_⟩
  have hdist : dist x 0 < ε := by
    rw [Real.dist_0_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.trans_lt (by linarith [min_le_left (ε / 2) (1 / 4)])
  have h1 := hball hdist ⟨hx.1, hx.2.trans (by linarith [min_le_right (ε / 2) (1 / 4)])⟩
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (pow_nonneg hx.1 _))

/-- Boundary fixed point `f(0) = 0`. -/
theorem apply_zero (hf : IsMajorityTypeWith f m β γ) : f 0 = 0 := by
  obtain ⟨_, _, δ, hδ, hbound⟩ := hf.exists_abs_sub_monomial_le
  have h0 := hbound 0 ⟨le_rfl, hδ.1.le⟩
  simpa only [zero_pow hf.m_pos.ne', zero_pow (Nat.succ_ne_zero m), mul_zero, sub_zero,
    abs_nonpos_iff] using h0

/-- Symmetric fixed point `f(1/2) = 1/2`. -/
theorem apply_half (hf : IsMajorityTypeWith f m β γ) : f (1 / 2) = 1 / 2 := by
  have h := hf.symm (1 / 2) ⟨by norm_num, by norm_num⟩; norm_num at h; linarith

/-- Upper boundary fixed point `f(1) = 1`. -/
theorem apply_one (hf : IsMajorityTypeWith f m β γ) : f 1 = 1 := by
  simpa [hf.apply_zero] using hf.symm_apply (x := 0) ⟨le_rfl, zero_le_one⟩

/-- Right-hand limit `f(x) / x^m → β` as `x → 0⁺`. -/
theorem tendsto_div_pow_zero (hf : IsMajorityTypeWith f m β γ) :
    Tendsto (fun x : ℝ ↦ f x / x ^ m) (𝓝[>] (0 : ℝ)) (𝓝 β) := by
  obtain ⟨C, hC, δ, hδ, hbound⟩ := hf.exists_abs_sub_monomial_le
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ.1 (by positivity : 0 < ε / (C + 1)))] with x hx
  have hxm : 0 < x ^ m := pow_pos hx.1 m
  rw [Real.dist_eq, show f x / x ^ m - β = (f x - β * x ^ m) / x ^ m by field_simp,
    abs_div, abs_of_pos hxm]
  have hb := hbound x ⟨hx.1.le, hx.2.le.trans (min_le_left _ _)⟩
  have hdiv : |f x - β * x ^ m| / x ^ m ≤ C * x := by
    rw [div_le_iff₀ hxm]; simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hb
  have hlt : x * (C + 1) < ε :=
    (lt_div_iff₀ (by positivity : 0 < C + 1)).mp (hx.2.trans_le (min_le_right _ _))
  exact hdiv.trans_lt (by nlinarith [hx.1])

/-- Right-sided derivative `f'(0) = 0` within `[0, 1]`. -/
theorem hasDerivWithinAt_zero (hf : IsMajorityTypeWith f m β γ) :
    HasDerivWithinAt f 0 (Icc (0 : ℝ) 1) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO]
  simp only [hf.apply_zero, sub_zero, smul_zero]
  rw [Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨C, hC, δ, hδ, hbound⟩ := hf.exists_abs_sub_monomial_le
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  have hδpos : 0 < δ := hδ.1
  have hβC : 0 < β + C + 1 := by linarith [hf.beta_pos]
  refine ⟨min δ (min 1 (c / (β + C + 1))), by positivity, fun x hxdist hxIcc ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg hxIcc.1] at hxdist
  have hxδ : x ≤ δ := hxdist.le.trans (min_le_left _ _)
  have hx1 : x ≤ 1 := hxdist.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxc : x ≤ c / (β + C + 1) := hxdist.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  simp only [Real.norm_eq_abs, abs_of_nonneg hxIcc.1]
  rcases eq_or_lt_of_le hxIcc.1 with rfl | hxpos
  · simp [hf.apply_zero]
  · have hb := hbound x ⟨hxpos.le, hxδ⟩
    have htri : |f x| ≤ |f x - β * x ^ m| + |β * x ^ m| := by
      simpa using abs_add_le (f x - β * x ^ m) (β * x ^ m)
    have habs : |β * x ^ m| = β * x ^ m := abs_of_pos (mul_pos hf.beta_pos (pow_pos hxpos m))
    have hpowm : x ^ m ≤ x ^ 2 := pow_le_pow_of_le_one hxpos.le hx1 hf.two_le_m
    have hpowm1 : x ^ (m + 1) ≤ x ^ 2 :=
      pow_le_pow_of_le_one hxpos.le hx1 (by have := hf.two_le_m; omega)
    have hstep1 : |f x| ≤ (β + C) * x ^ 2 := by nlinarith [hf.beta_pos]
    have hstep2 : (β + C) * x ≤ c := by have := (le_div_iff₀ hβC).mp hxc; nlinarith [hxpos]
    nlinarith [mul_le_mul_of_nonneg_right hstep2 hxpos.le]

/-- Value `derivWithin f [0, 1] 0 = 0`. -/
theorem derivWithin_zero (hf : IsMajorityTypeWith f m β γ) :
    derivWithin f (Icc (0 : ℝ) 1) 0 = 0 :=
  hf.hasDerivWithinAt_zero.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)

/-- Two-sided derivative `f'(1/2) = γ` at the symmetric fixed point `1/2`. -/
theorem hasDerivAt_half (hf : IsMajorityTypeWith f m β γ) : HasDerivAt f γ (1 / 2) := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hsq : (fun h : ℝ ↦ h ^ 2) =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [mem_ball_zero_iff] at hh
    simpa [sq, norm_mul] using mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  refine (hf.isBigO_half.trans_isLittleO hsq).congr' (Eventually.of_forall fun h ↦ ?_) .rfl
  dsimp only; rw [hf.apply_half, smul_eq_mul]; ring

/-- Derivative value `deriv f (1/2) = γ`. -/
theorem deriv_half (hf : IsMajorityTypeWith f m β γ) : deriv f (1 / 2) = γ :=
  hf.hasDerivAt_half.deriv

/-- Restricted derivative value `derivWithin f [0, 1] (1/2) = γ`. -/
theorem derivWithin_half (hf : IsMajorityTypeWith f m β γ) :
    derivWithin f (Icc (0 : ℝ) 1) (1 / 2) = γ :=
  hf.hasDerivAt_half.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one (1 / 2) ⟨by norm_num, by norm_num⟩)

private lemma not_lt_m {m₁ m₂ : ℕ} {β₁ γ₁ β₂ γ₂ : ℝ}
    (hf₁ : IsMajorityTypeWith f m₁ β₁ γ₁) (hf₂ : IsMajorityTypeWith f m₂ β₂ γ₂) : ¬ m₁ < m₂ := by
  intro hlt
  have hpow0 : Tendsto (fun x : ℝ ↦ x ^ (m₂ - m₁)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmpos : m₂ - m₁ ≠ 0 := by omega
    have hc : Continuous (fun x : ℝ ↦ x ^ (m₂ - m₁)) := continuous_pow (m₂ - m₁)
    simpa [zero_pow hmpos] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hcongr : (fun x : ℝ ↦ (f x / x ^ m₂) * x ^ (m₂ - m₁)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun x : ℝ ↦ f x / x ^ m₁ := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hxm2 : x ^ m₂ = x ^ m₁ * x ^ (m₂ - m₁) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
    have hxne : x ^ (m₂ - m₁) ≠ 0 := pow_ne_zero _ hx.ne'
    have hxm1 : x ^ m₁ ≠ 0 := pow_ne_zero _ hx.ne'
    rw [hxm2]; field_simp
  have hlim0 : Tendsto (fun x : ℝ ↦ f x / x ^ m₁) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hf₂.tendsto_div_pow_zero.mul hpow0).congr' hcongr
  linarith [hf₁.beta_pos, tendsto_nhds_unique hf₁.tendsto_div_pow_zero hlim0]

/-- Uniqueness of the smoothness/decay exponent `m` of a majority-type update function. -/
theorem unique_m {m₁ m₂ : ℕ} {β₁ γ₁ β₂ γ₂ : ℝ}
    (hf₁ : IsMajorityTypeWith f m₁ β₁ γ₁) (hf₂ : IsMajorityTypeWith f m₂ β₂ γ₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact False.elim (not_lt_m hf₁ hf₂ hlt)
  · rfl
  · exact False.elim (not_lt_m hf₂ hf₁ hgt)

/-- Uniqueness of the leading monomial coefficient `β` at `0`. -/
theorem unique_beta {m₁ m₂ : ℕ} {β₁ γ₁ β₂ γ₂ : ℝ}
    (hf₁ : IsMajorityTypeWith f m₁ β₁ γ₁) (hf₂ : IsMajorityTypeWith f m₂ β₂ γ₂) : β₁ = β₂ := by
  obtain rfl : m₁ = m₂ := hf₁.unique_m hf₂
  exact tendsto_nhds_unique hf₁.tendsto_div_pow_zero hf₂.tendsto_div_pow_zero

/-- Uniqueness of the midpoint slope `γ = f'(1/2)`. -/
theorem unique_gamma {m₁ m₂ : ℕ} {β₁ γ₁ β₂ γ₂ : ℝ}
    (hf₁ : IsMajorityTypeWith f m₁ β₁ γ₁) (hf₂ : IsMajorityTypeWith f m₂ β₂ γ₂) : γ₁ = γ₂ :=
  hf₁.deriv_half.symm.trans hf₂.deriv_half

/-- Concavity of a majority-type update function on `[1/2, 1]` by symmetry from `[0, 1/2]`. -/
theorem concaveOn (hf : IsMajorityTypeWith f m β γ) : ConcaveOn ℝ (Icc (1 / 2 : ℝ) 1) f := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : 1 - x ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hxy : a * x + b * y ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hx.1, hy.1], by
    have := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    linarith⟩
  have hconv := hf.convexOn.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  rw [show a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) by linear_combination hab,
    hf.symm_apply hxy, hf.symm_apply ⟨by linarith [hx.1], hx.2⟩,
    hf.symm_apply ⟨by linarith [hy.1], hy.2⟩] at hconv
  linarith

/-- Differentiability of `f` within `[0, 1]` everywhere on `[0, 1]`. -/
theorem differentiableOn (hf : IsMajorityTypeWith f m β γ) :
    DifferentiableOn ℝ f (Icc (0 : ℝ) 1) :=
  hf.contDiffOn.differentiableOn (by exact_mod_cast Nat.succ_ne_zero m)

/-- Smoothness `C^{m+1}` of `f` on the open unit interval `(0, 1)`. -/
theorem contDiffOn_Ioo (hf : IsMajorityTypeWith f m β γ) :
    ContDiffOn ℝ (m + 1 : ℕ) f (Ioo (0 : ℝ) 1) :=
  hf.contDiffOn.mono Ioo_subset_Icc_self

/-- Differentiability of `f` at every interior point `x ∈ (0, 1)`. -/
theorem differentiableAt (hf : IsMajorityTypeWith f m β γ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ f x :=
  (hf.differentiableOn x (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)

/-- Agreement `derivWithin f [0, 1] x = deriv f x` on `(0, 1)`. -/
private theorem derivWithin_eq_deriv (_hf : IsMajorityTypeWith f m β γ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : derivWithin f (Icc (0 : ℝ) 1) x = deriv f x :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

/-- Continuity of `derivWithin f [0, 1]` across `[0, 1]`. -/
theorem continuousOn_derivWithin (hf : IsMajorityTypeWith f m β γ) :
    ContinuousOn (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
  hf.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
    (by exact_mod_cast Nat.le_add_left 1 m)

/-- Smoothness `C^m` of `derivWithin f [0, 1]` on `[0, 1]`. -/
theorem contDiffOn_derivWithin (hf : IsMajorityTypeWith f m β γ) :
    ContDiffOn ℝ (m : ℕ) (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
  hf.contDiffOn.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_cast)

/-- Symmetry `f'(1 - x) = f'(x)` of `derivWithin f [0, 1]` across `[0, 1]`. -/
theorem derivWithin_one_sub (hf : IsMajorityTypeWith f m β γ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin f (Icc (0 : ℝ) 1) (1 - x) = derivWithin f (Icc (0 : ℝ) 1) x := by
  have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsub : HasDerivWithinAt (fun y : ℝ ↦ 1 - y) (-1) (Icc (0 : ℝ) 1) x :=
    ((hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (1 : ℝ)).sub
      (hasDerivWithinAt_id x (Icc (0 : ℝ) 1))).congr_deriv (by ring)
  have hcomp := ((hf.differentiableOn (1 - x) hx').hasDerivWithinAt).comp x hsub
    (fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hcongr := hcomp.congr (fun y hy ↦ (hf.symm_apply hy).symm) (hf.symm_apply hx).symm
  have hrhs : HasDerivWithinAt (fun y : ℝ ↦ 1 - f y)
      (0 - derivWithin f (Icc (0 : ℝ) 1) x) (Icc (0 : ℝ) 1) x :=
    (hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (1 : ℝ)).sub
      (hf.differentiableOn x hx).hasDerivWithinAt
  have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) x := uniqueDiffOn_Icc zero_lt_one x hx
  have heq : derivWithin f (Icc (0 : ℝ) 1) (1 - x) * (-1) =
      0 - derivWithin f (Icc (0 : ℝ) 1) x := by
    rw [← hcongr.derivWithin hud, hrhs.derivWithin hud]
  linarith

/-- Upper endpoint derivative `derivWithin f [0, 1] 1 = 0`. -/
theorem derivWithin_one (hf : IsMajorityTypeWith f m β γ) :
    derivWithin f (Icc (0 : ℝ) 1) 1 = 0 := by
  simpa [hf.derivWithin_zero] using hf.derivWithin_one_sub (x := 0) ⟨le_rfl, zero_le_one⟩

/-- Left-sided derivative `HasDerivWithinAt f 0 [0, 1] 1` at `1`. -/
theorem hasDerivWithinAt_one (hf : IsMajorityTypeWith f m β γ) :
    HasDerivWithinAt f 0 (Icc (0 : ℝ) 1) 1 := by
  have hd := (hf.differentiableOn 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt
  rwa [hf.derivWithin_one] at hd

/-- Symmetry `deriv f (1 - x) = deriv f x` on `(0, 1)`. -/
theorem deriv_one_sub (hf : IsMajorityTypeWith f m β γ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv f (1 - x) = deriv f x := by
  have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [← hf.derivWithin_eq_deriv hx', ← hf.derivWithin_eq_deriv hx]
  exact hf.derivWithin_one_sub (Ioo_subset_Icc_self hx)

/-- Monotonicity of `derivWithin f [0, 1]` on `[0, 1/2]` by convexity. -/
theorem monotoneOn_derivWithin_half (hf : IsMajorityTypeWith f m β γ) :
    MonotoneOn (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  · have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by norm_num)
    have hfx := ((hf.differentiableOn x (hsub hx)).hasDerivWithinAt).mono hsub
    have hfy := ((hf.differentiableOn y (hsub hy)).hasDerivWithinAt).mono hsub
    exact (hf.convexOn.le_slope_of_hasDerivWithinAt hx hy hlt hfx).trans
      (hf.convexOn.slope_le_of_hasDerivWithinAt hx hy hlt hfy)

private lemma derivWithin_pos_of_mem_Ioc_half (hf : IsMajorityTypeWith f m β γ) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) : 0 < derivWithin f (Icc (0 : ℝ) 1) x := by
  have hpos_ev := hf.tendsto_div_pow_zero.eventually (Ioi_mem_nhds hf.beta_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
  obtain ⟨ε, hε, hball⟩ := hpos_ev
  set u := min (x / 2) (ε / 2)
  have hu0 : 0 < u := lt_min (by linarith [hx.1]) (by positivity)
  have hux : u < x := (min_le_left _ _).trans_lt (by linarith [hx.1])
  have huε : dist u 0 < ε := by
    rw [Real.dist_0_eq_abs, abs_of_pos hu0]; exact (min_le_right _ _).trans_lt (by linarith)
  have hfu : 0 < f u := (div_pos_iff_of_pos_right (pow_pos hu0 m)).mp (hball huε hu0)
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by norm_num)
  have huIcc : u ∈ Icc (0 : ℝ) (1 / 2) := ⟨hu0.le, hux.le.trans hx.2⟩
  have hslope := hf.convexOn.slope_le_of_hasDerivWithinAt ⟨le_rfl, by norm_num⟩ huIcc hu0
    (((hf.differentiableOn u (hsub huIcc)).hasDerivWithinAt).mono hsub)
  have hslopepos : 0 < slope f 0 u := by
    rw [slope_def_field, hf.apply_zero, sub_zero, sub_zero]; exact div_pos hfu hu0
  exact (hslopepos.trans_le hslope).trans_le
    (hf.monotoneOn_derivWithin_half huIcc ⟨hx.1.le, hx.2⟩ hux.le)

/-- Strict positivity `0 < deriv f x` across the open unit interval `(0, 1)`. -/
theorem deriv_pos (hf : IsMajorityTypeWith f m β γ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv f x := by
  rw [← hf.derivWithin_eq_deriv hx]
  rcases le_total x (1 / 2) with hle | hge
  · exact hf.derivWithin_pos_of_mem_Ioc_half ⟨hx.1, hle⟩
  · rw [← hf.derivWithin_one_sub (Ioo_subset_Icc_self hx)]
    exact hf.derivWithin_pos_of_mem_Ioc_half ⟨by linarith [hx.2], by linarith⟩

/-- Nonnegativity `0 ≤ derivWithin f [0, 1] x` on `[0, 1]`. -/
theorem derivWithin_nonneg (hf : IsMajorityTypeWith f m β γ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ derivWithin f (Icc (0 : ℝ) 1) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [hf.derivWithin_zero]
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp [hf.derivWithin_one]
    · rw [hf.derivWithin_eq_deriv ⟨hx0, hx1⟩]; exact (hf.deriv_pos ⟨hx0, hx1⟩).le

/-- Global derivative upper bound `derivWithin f [0, 1] x ≤ γ` across `[0, 1]`. -/
theorem derivWithin_le_gamma (hf : IsMajorityTypeWith f m β γ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : derivWithin f (Icc (0 : ℝ) 1) x ≤ γ := by
  rcases le_total x (1 / 2) with hle | hge
  · rw [← hf.derivWithin_half]
    exact hf.monotoneOn_derivWithin_half ⟨hx.1, hle⟩ ⟨by norm_num, by norm_num⟩ hle
  · rw [← hf.derivWithin_one_sub hx, ← hf.derivWithin_half]
    exact hf.monotoneOn_derivWithin_half ⟨by linarith [hx.2], by linarith⟩
      ⟨by norm_num, by norm_num⟩ (by linarith)

/-- Global derivative upper bound `deriv f x ≤ γ` on `(0, 1)`. -/
theorem deriv_le_gamma (hf : IsMajorityTypeWith f m β γ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv f x ≤ γ :=
  (hf.derivWithin_eq_deriv hx).symm ▸ hf.derivWithin_le_gamma (Ioo_subset_Icc_self hx)

/-- Strict monotonicity of `f` on `[0, 1]`. -/
theorem strictMonoOn (hf : IsMajorityTypeWith f m β γ) : StrictMonoOn f (Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf.continuousOn ?_
  rw [interior_Icc]; exact fun x hx ↦ hf.deriv_pos hx

/-- Monotonicity of `f` on `[0, 1]`. -/
theorem monotoneOn (hf : IsMajorityTypeWith f m β γ) : MonotoneOn f (Icc (0 : ℝ) 1) :=
  hf.strictMonoOn.monotoneOn

/-- Global `γ`-Lipschitz estimate `|f(x) - f(y)| ≤ γ |x - y|` on `[0, 1]`. -/
theorem abs_sub_le (hf : IsMajorityTypeWith f m β γ) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) : |f x - f y| ≤ γ * |x - y| := by
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ v → f v - f u ≤ γ * (v - u) := by
    intro u hu v hv huv
    refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 1) hf.continuousOn
      (hf.differentiableOn.mono interior_subset) ?_ u hu v hv huv
    rw [interior_Icc]; exact fun z hz ↦ hf.deriv_le_gamma hz
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hf.monotoneOn hx hy hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle x hx y hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (hf.monotoneOn hy hx hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle y hy x hx hyx

/-- Strict positivity `0 < f(x)` for `x ∈ (0, 1]`. -/
theorem apply_pos (hf : IsMajorityTypeWith f m β γ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 < f x := by
  rw [← hf.apply_zero]; exact hf.strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2⟩ hx.1

/-- Strict upper bound `f(x) < 1` for `x ∈ [0, 1)`. -/
theorem apply_lt_one (hf : IsMajorityTypeWith f m β γ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    f x < 1 := by
  rw [← hf.apply_one]; exact hf.strictMonoOn ⟨hx.1, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩ hx.2

/-- Strict contraction `f(x) < x` toward `0` on `(0, 1/2)`. -/
theorem apply_lt_self (hf : IsMajorityTypeWith f m β γ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) : f x < x := by
  have hderiv : HasDerivWithinAt f γ (Iio (1 / 2)) (1 / 2) := hf.hasDerivAt_half.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio] at hderiv
  have hev : ∀ᶠ u in 𝓝[<] (1 / 2 : ℝ), 1 < slope f u (1 / 2) := by
    filter_upwards [hderiv (Ioi_mem_nhds hf.gamma_gt_one)] with u hu; rwa [slope_comm]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set u := max ((x + 1 / 2) / 2) (1 / 2 - min (ε / 2) (1 / 4))
  have hxu : x < u := lt_of_lt_of_le (by linarith [hx.2]) (le_max_left _ _)
  have hu_half : u < 1 / 2 := max_lt (by linarith [hx.2])
    (by have : 0 < min (ε / 2) (1 / 4) := lt_min (by positivity) (by norm_num); linarith)
  have hu0 : 0 < u := hx.1.trans hxu
  have hudist : dist u (1 / 2) < ε := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [le_max_right ((x + 1 / 2) / 2) (1 / 2 - min (ε / 2) (1 / 4)),
      min_le_left (ε / 2) (1 / 4)]
  have hslope : 1 < slope f u (1 / 2) := hball hudist hu_half
  rw [slope_def_field, hf.apply_half, lt_div_iff₀ (by linarith)] at hslope
  have hconv := @hf.convexOn.2 0 ⟨le_rfl, by norm_num⟩ u ⟨hu0.le, hu_half.le⟩
    (1 - x / u) (x / u) (sub_nonneg.mpr ((div_le_one hu0).mpr hxu.le))
    (div_nonneg hx.1.le hu0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hu0.ne', hf.apply_zero] at hconv
  refine hconv.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ hu0]
  exact mul_lt_mul_of_pos_left (by linarith) hx.1

/-- Strict contraction `0 < f(x) < x` on `(0, 1/2)`. -/
theorem mem_Ioo_and_lt_self (hf : IsMajorityTypeWith f m β γ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) : 0 < f x ∧ f x < x :=
  ⟨hf.apply_pos ⟨hx.1, by linarith [hx.2]⟩, hf.apply_lt_self hx⟩

/-- Strict expansion `x < f(x)` toward `1` on `(1/2, 1)`. -/
theorem self_lt_apply (hf : IsMajorityTypeWith f m β γ) {x : ℝ}
    (hx : x ∈ Ioo (1 / 2 : ℝ) 1) : x < f x := by
  have hlt := hf.apply_lt_self (x := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [hf.symm_apply ⟨by linarith [hx.1], hx.2.le⟩] at hlt; linarith

/-- Strict expansion `x < f(x) < 1` on `(1/2, 1)`. -/
theorem self_lt_and_lt_one (hf : IsMajorityTypeWith f m β γ) {x : ℝ}
    (hx : x ∈ Ioo (1 / 2 : ℝ) 1) : x < f x ∧ f x < 1 :=
  ⟨hf.self_lt_apply hx, hf.apply_lt_one ⟨by linarith [hx.1], hx.2⟩⟩

/-- Invariance of `[0, 1]` under all iterates `f^[t]`. -/
theorem mapsTo_iterate (hf : IsMajorityTypeWith f m β γ) (t : ℕ) :
    MapsTo (f^[t]) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := hf.mapsTo.iterate t

/-- Invariance of `[0, 1/2]` under all iterates `f^[t]`. -/
theorem mapsTo_iterate_Icc_half (hf : IsMajorityTypeWith f m β γ) (t : ℕ) :
    MapsTo (f^[t]) (Icc (0 : ℝ) (1 / 2)) (Icc (0 : ℝ) (1 / 2)) := by
  have hstep : MapsTo f (Icc (0 : ℝ) (1 / 2)) (Icc (0 : ℝ) (1 / 2)) := fun x hx ↦
    ⟨hf.apply_zero ▸ hf.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨hx.1, by linarith [hx.2]⟩ hx.1,
      hf.apply_half ▸ hf.monotoneOn ⟨hx.1, by linarith [hx.2]⟩ ⟨by norm_num, by norm_num⟩ hx.2⟩
  exact hstep.iterate t

/-- Invariance of `[1/2, 1]` under all iterates `f^[t]`. -/
theorem mapsTo_iterate_Icc_half_one (hf : IsMajorityTypeWith f m β γ) (t : ℕ) :
    MapsTo (f^[t]) (Icc (1 / 2 : ℝ) 1) (Icc (1 / 2 : ℝ) 1) := by
  have hstep : MapsTo f (Icc (1 / 2 : ℝ) 1) (Icc (1 / 2 : ℝ) 1) := fun x hx ↦
    ⟨hf.apply_half ▸ hf.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx.1], hx.2⟩ hx.1,
      hf.apply_one ▸ hf.monotoneOn ⟨by linarith [hx.1], hx.2⟩ ⟨zero_le_one, le_rfl⟩ hx.2⟩
  exact hstep.iterate t

/-- Invariance of `(0, 1/2)` under all iterates `f^[t]`. -/
theorem mapsTo_iterate_Ioo_half (hf : IsMajorityTypeWith f m β γ) (t : ℕ) :
    MapsTo (f^[t]) (Ioo (0 : ℝ) (1 / 2)) (Ioo (0 : ℝ) (1 / 2)) := by
  have hstep : MapsTo f (Ioo (0 : ℝ) (1 / 2)) (Ioo (0 : ℝ) (1 / 2)) := fun _ hx ↦
    ⟨(hf.mem_Ioo_and_lt_self hx).1, (hf.mem_Ioo_and_lt_self hx).2.trans hx.2⟩
  exact hstep.iterate t

/-- Invariance of `(1/2, 1)` under all iterates `f^[t]`. -/
theorem mapsTo_iterate_Ioo_half_one (hf : IsMajorityTypeWith f m β γ) (t : ℕ) :
    MapsTo (f^[t]) (Ioo (1 / 2 : ℝ) 1) (Ioo (1 / 2 : ℝ) 1) := by
  have hstep : MapsTo f (Ioo (1 / 2 : ℝ) 1) (Ioo (1 / 2 : ℝ) 1) := fun _ hx ↦
    ⟨hx.1.trans (hf.self_lt_and_lt_one hx).1, (hf.self_lt_and_lt_one hx).2⟩
  exact hstep.iterate t

/-- Strict monotonicity of every iterate `f^[t]` on `[0, 1]`. -/
theorem strictMonoOn_iterate (hf : IsMajorityTypeWith f m β γ) (t : ℕ) :
    StrictMonoOn (f^[t]) (Icc (0 : ℝ) 1) := by
  induction t with
  | zero => exact fun _ _ _ _ h ↦ h
  | succ t ih =>
    intro x hx y hy hxy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hf.strictMonoOn (hf.mapsTo_iterate t hx) (hf.mapsTo_iterate t hy) (ih hx hy hxy)

/-- Continuity of every iterate `f^[t]` on `[0, 1]`. -/
theorem continuousOn_iterate (hf : IsMajorityTypeWith f m β γ) (t : ℕ) :
    ContinuousOn (f^[t]) (Icc (0 : ℝ) 1) := by
  induction t with
  | zero => exact continuousOn_id
  | succ t ih =>
    rw [Function.iterate_succ']; exact hf.continuousOn.comp ih (hf.mapsTo_iterate t)

/-- Fixed point `f^[t](0) = 0` for all `t`. -/
theorem iterate_zero (hf : IsMajorityTypeWith f m β γ) (t : ℕ) : f^[t] 0 = 0 :=
  Function.iterate_fixed hf.apply_zero t

/-- Fixed point `f^[t](1) = 1` for all `t`. -/
theorem iterate_one (hf : IsMajorityTypeWith f m β γ) (t : ℕ) : f^[t] 1 = 1 :=
  Function.iterate_fixed hf.apply_one t

/-- Fixed point `f^[t](1/2) = 1/2` for all `t`. -/
theorem iterate_half (hf : IsMajorityTypeWith f m β γ) (t : ℕ) : f^[t] (1 / 2) = 1 / 2 :=
  Function.iterate_fixed hf.apply_half t

/-- Symmetry `f^[t](1 - x) = 1 - f^[t](x)` of all iterates on `[0, 1]`. -/
theorem symm_iterate (hf : IsMajorityTypeWith f m β γ) (t : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : f^[t] (1 - x) = 1 - f^[t] x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      hf.symm_apply (hf.mapsTo_iterate t hx)]

/-- Convergence `f^[t](x) → 0` as `t → ∞` for every `x ∈ [0, 1/2)`. -/
theorem tendsto_iterate_zero (hf : IsMajorityTypeWith f m β γ) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (1 / 2)) : Tendsto (fun t : ℕ ↦ f^[t] x) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simp [hf.iterate_zero]
  · have hxIoo : x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hxpos, hx.2⟩
    have hant : Antitone fun t : ℕ ↦ f^[t] x := antitone_nat_of_succ_le fun t ↦ by
      rw [Function.iterate_succ_apply']
      exact (hf.apply_lt_self (hf.mapsTo_iterate_Ioo_half t hxIoo)).le
    have hbdd : BddBelow (range fun t : ℕ ↦ f^[t] x) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact (hf.mapsTo_iterate_Ioo_half t hxIoo).1.le⟩
    set L := ⨅ t : ℕ, f^[t] x
    have htend : Tendsto (fun t : ℕ ↦ f^[t] x) atTop (𝓝 L) := tendsto_atTop_ciInf hant hbdd
    have hL0 : 0 ≤ L := le_ciInf fun t ↦ (hf.mapsTo_iterate_Ioo_half t hxIoo).1.le
    have hLx : L ≤ x := ciInf_le hbdd 0
    have htendIcc := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Eventually.of_forall fun t ↦ hf.mapsTo_iterate t ⟨hxpos.le, by linarith [hx.2]⟩)
    have hfL := (hf.continuousOn L ⟨hL0, hLx.trans (by linarith [hx.2])⟩).tendsto.comp htendIcc
    have hsucc : Tendsto (fun t : ℕ ↦ f (f^[t] x)) atTop (𝓝 L) :=
      (htend.comp (tendsto_add_atTop_nat 1)).congr fun t ↦ Function.iterate_succ_apply' f t x
    have hfix : f L = L := tendsto_nhds_unique hfL hsucc
    rcases eq_or_lt_of_le hL0 with hL_eq | hL_pos
    · rwa [hL_eq]
    · exact False.elim ((hf.apply_lt_self ⟨hL_pos, hLx.trans_lt hx.2⟩).ne hfix)

/-- Convergence `f^[t](x) → 1` as `t → ∞` for every `x ∈ (1/2, 1]`. -/
theorem tendsto_iterate_one (hf : IsMajorityTypeWith f m β γ) {x : ℝ}
    (hx : x ∈ Ioc (1 / 2 : ℝ) 1) : Tendsto (fun t : ℕ ↦ f^[t] x) atTop (𝓝 1) := by
  have hsub : Tendsto (fun t : ℕ ↦ 1 - f^[t] (1 - x)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (hf.tendsto_iterate_zero (x := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  simpa [hf.symm_iterate _ (x := x) ⟨by linarith [hx.1], hx.2⟩] using hsub

/-- Global monomial sandwich `c_l x^m ≤ f(x) ≤ c_u x^m` on `[0, 1]` with `c_l, c_u > 0`. -/
theorem exists_monomial_sandwich (hf : IsMajorityTypeWith f m β γ) :
    ∃ c_l > 0, ∃ c_u > 0, ∀ x ∈ Icc (0 : ℝ) 1, c_l * x ^ m ≤ f x ∧ f x ≤ c_u * x ^ m := by
  classical
  let φ : ℝ → ℝ := fun x ↦ if x = 0 then β else f x / x ^ m
  have hφ_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < φ x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp [φ, hf.beta_pos]
    · simp only [φ, hxpos.ne', ↓reduceIte]
      exact div_pos (hf.apply_pos ⟨hxpos, hx.2⟩) (pow_pos hxpos m)
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf.tendsto_div_pow_zero ε hε
      refine ⟨δ, hδ, fun y hyIcc hydist ↦ ?_⟩
      rcases eq_or_lt_of_le hyIcc.1 with rfl | hypos
      · simpa [φ] using hε
      · simpa [φ, hypos.ne'] using hball hypos hydist
    · refine ((hf.continuousOn x hx).div ((continuous_pow m).continuousWithinAt)
        (pow_ne_zero m hxpos.ne')).congr_of_eventuallyEq ?_ (by simp [φ, hxpos.ne'])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hxpos)] with y (hy : 0 < y)
      simp [φ, hy.ne']
  obtain ⟨x_min, hmin_m, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ hφ_cont
  obtain ⟨x_max, hmax_m, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hφ_cont
  refine ⟨φ x_min, hφ_pos x_min hmin_m, φ x_max, hφ_pos x_max hmax_m, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simp [hf.apply_zero, zero_pow hf.m_pos.ne']
  · have hxm : 0 < x ^ m := pow_pos hxpos m
    exact ⟨(le_div_iff₀ hxm).mp (by simpa [φ, hxpos.ne'] using hmin hx),
      (div_le_iff₀ hxm).mp (by simpa [φ, hxpos.ne'] using hmax hx)⟩

private lemma pow_sub_pow_le_mul_pow_sub {k : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ k - a ^ k ≤ (k : ℝ) * b ^ (k - 1) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rcases k with _ | k
    · simp
    · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (k + 1))
        (fun u ↦ ((k + 1 : ℕ) : ℝ) * u ^ k) hlt (continuous_pow (k + 1)).continuousOn
        (fun u _ ↦ by simpa using hasDerivAt_pow (k + 1) u)
      have hba : 0 < b - a := sub_pos.mpr hlt
      rw [((eq_div_iff hba.ne').mp hderiv).symm, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (ha.trans hc.1.le) hc.2.le k) (Nat.cast_nonneg _)) hba.le

/-- Derivative asymptotic `|f'(x) - β m x^{m-1}| ≤ C x^{m-1} √x` near `0` obtained from `ConvexOn`
secants and `f(x) = β x^m + O(x^{m+1})`. -/
theorem exists_deriv_approx_zero (hf : IsMajorityTypeWith f m β γ) :
    ∃ C > 0, ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ x ∈ Ioo (0 : ℝ) δ,
      |deriv f x - β * (m : ℝ) * x ^ (m - 1)| ≤ C * x ^ (m - 1) * √x := by
  obtain ⟨C₀, hC₀, δ₀, hδ₀, hbound⟩ := hf.exists_abs_sub_monomial_le
  set δ := min (δ₀ / 2) (1 / 9)
  have hδ₀_pos : 0 < δ₀ := hδ₀.1
  have hβ_pos : 0 < β := hf.beta_pos
  set C := β * (m : ℝ) ^ 2 * 2 ^ (m - 2) + C₀ * (2 ^ (m + 1) + 2)
  refine ⟨C, by positivity, δ, ⟨lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hx.1
  have hx19 : x < 1 / 9 := hx.2.trans_le (min_le_right _ _)
  have hxδ0 : 2 * x ≤ δ₀ := by linarith [hx.2.le.trans (min_le_left (δ₀ / 2) (1 / 9))]
  have hsqrt_pos : 0 < √x := Real.sqrt_pos.mpr hx0
  have hsqrt_lt : √x < 1 / 3 := by
    rw [show (1 / 3 : ℝ) = √(1 / 9) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]; norm_num]
    exact Real.sqrt_lt_sqrt hx0.le hx19
  set h := x * √x
  have hh_pos : 0 < h := mul_pos hx0 hsqrt_pos
  have hh_lt_half : h < x / 2 := by nlinarith
  have hxh_pos : 0 < x - h := by linarith
  have hxph_le : x + h ≤ 2 * x := by linarith
  have hxph_δ0 : x + h ≤ δ₀ := hxph_le.trans hxδ0
  have hsub_half : δ₀ ≤ 1 / 2 := hδ₀.2.le
  have hdiff : DifferentiableAt ℝ f x := hf.differentiableAt ⟨hx0, by linarith⟩
  have hlo_sec : (f x - f (x - h)) / h ≤ deriv f x := by
    simpa [slope_def_field] using hf.convexOn.slope_le_deriv
      ⟨hxh_pos.le, by linarith⟩ ⟨hx0.le, by linarith⟩ (by linarith) hdiff
  have hhi_sec : deriv f x ≤ (f (x + h) - f x) / h := by
    simpa [slope_def_field] using hf.convexOn.deriv_le_slope
      ⟨hx0.le, by linarith⟩ ⟨by linarith, hxph_δ0.trans hsub_half⟩ (by linarith) hdiff
  have hb_p := hbound (x + h) ⟨by linarith, hxph_δ0⟩
  have hb_0 := hbound x ⟨hx0.le, by linarith⟩
  have hb_m := hbound (x - h) ⟨hxh_pos.le, by linarith⟩
  have hxm1_eq : x ^ (m - 2) * h = x ^ (m - 1) * √x := by
    have hm2 : m - 2 + 1 = m - 1 := by have := hf.two_le_m; omega
    calc x ^ (m - 2) * (x * √x) = (x ^ (m - 2) * x) * √x := by ring
      _ = x ^ (m - 1) * √x := by rw [← pow_succ, hm2]
  have hxm1_h : x ^ (m - 1) * √x * h = x ^ (m + 1) := by
    have hm1 : m - 1 + 2 = m + 1 := by have := hf.two_le_m; omega
    calc x ^ (m - 1) * √x * (x * √x) = x ^ (m - 1) * x * (√x * √x) := by ring
      _ = x ^ (m - 1) * x * x := by rw [Real.mul_self_sqrt hx0.le]
      _ = x ^ (m + 1) := by rw [← pow_succ, ← pow_succ, hm1]
  have hmvt_step : ∀ u v : ℝ, 0 ≤ u → u < v → v - u = h → v ≤ 2 * x → x ∈ Icc u v →
      |v ^ m - u ^ m - (m : ℝ) * x ^ (m - 1) * h| ≤
        (m : ℝ) ^ 2 * 2 ^ (m - 2) * x ^ (m - 1) * √x * h := by
    intro u v hu0 huv hsub hv2x hxuv
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ m)
      (fun z ↦ (m : ℝ) * z ^ (m - 1)) huv (continuous_pow m).continuousOn
      (fun z _ ↦ hasDerivAt_pow m z)
    rw [hsub] at hmvt
    have heq : v ^ m - u ^ m = (m : ℝ) * ξ ^ (m - 1) * h := ((eq_div_iff hh_pos.ne').mp hmvt).symm
    have hxi0 : 0 ≤ ξ := hu0.trans hξ.1.le
    have hcast : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hpow_diff : |ξ ^ (m - 1) - x ^ (m - 1)| ≤ (m : ℝ) * (2 ^ (m - 2) * x ^ (m - 2)) * h := by
      rw [← mul_pow 2 x (m - 2)]
      rcases le_total x ξ with hxξ | hξx
      · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx0.le hxξ _))]
        refine (pow_sub_pow_le_mul_pow_sub hx0.le hxξ).trans ?_
        exact mul_le_mul (mul_le_mul hcast (pow_le_pow_left₀ hxi0 (hξ.2.le.trans hv2x) _)
          (pow_nonneg hxi0 _) (Nat.cast_nonneg m)) (by linarith [hξ.2, hxuv.1])
          (sub_nonneg.mpr hxξ) (by positivity)
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hxi0 hξx _))]
        refine (pow_sub_pow_le_mul_pow_sub hxi0 hξx).trans ?_
        exact mul_le_mul (mul_le_mul hcast (pow_le_pow_left₀ hx0.le (by linarith) _)
          (by positivity) (Nat.cast_nonneg m)) (by linarith [hξ.1, hxuv.2])
          (sub_nonneg.mpr hξx) (by positivity)
    rw [heq, show (m : ℝ) * ξ ^ (m - 1) * h - (m : ℝ) * x ^ (m - 1) * h =
      (m : ℝ) * (ξ ^ (m - 1) - x ^ (m - 1)) * h by ring, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg m), abs_of_pos hh_pos]
    calc (m : ℝ) * |ξ ^ (m - 1) - x ^ (m - 1)| * h
        ≤ (m : ℝ) * ((m : ℝ) * (2 ^ (m - 2) * x ^ (m - 2)) * h) * h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_diff (Nat.cast_nonneg m))
            hh_pos.le
      _ = (m : ℝ) ^ 2 * 2 ^ (m - 2) * (x ^ (m - 2) * h) * h := by ring
      _ = (m : ℝ) ^ 2 * 2 ^ (m - 2) * x ^ (m - 1) * √x * h := by rw [hxm1_eq]; ring
  have hpow_hi := (abs_le.mp (hmvt_step x (x + h) hx0.le (by linarith) (by ring) hxph_le
    ⟨le_rfl, by linarith⟩)).2
  have hpow_lo := (abs_le.mp (hmvt_step (x - h) x hxh_pos.le (by linarith) (by ring) (by linarith)
    ⟨by linarith, le_rfl⟩)).1
  have hrem_p : |f (x + h) - β * (x + h) ^ m| ≤ C₀ * 2 ^ (m + 1) * x ^ (m + 1) := by
    refine hb_p.trans ?_; rw [mul_assoc, ← mul_pow 2 x (m + 1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hxph_le (m + 1)) hC₀.le
  have hrem_m : |f (x - h) - β * (x - h) ^ m| ≤ C₀ * x ^ (m + 1) :=
    hb_m.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hxh_pos.le (by linarith) (m + 1)) hC₀.le)
  have hCh : C * x ^ (m - 1) * √x * h =
      β * ((m : ℝ) ^ 2 * 2 ^ (m - 2) * x ^ (m - 1) * √x * h) +
        C₀ * (2 ^ (m + 1) + 2) * x ^ (m + 1) := by
    rw [← hxm1_h]; ring
  rw [abs_le]; constructor
  · have hmul : (-(C * x ^ (m - 1) * √x)) * h ≤
        f x - f (x - h) - β * (m : ℝ) * x ^ (m - 1) * h := by
      have hbeta_lo := mul_le_mul_of_nonneg_left hpow_lo hβ_pos.le
      have hnonneg : 0 ≤ C₀ * 2 ^ (m + 1) * x ^ (m + 1) := by positivity
      linarith [(abs_le.mp hb_0).1, (abs_le.mp hrem_m).2]
    have hdiv : -(C * x ^ (m - 1) * √x) ≤ (f x - f (x - h)) / h - β * (m : ℝ) * x ^ (m - 1) := by
      rw [le_sub_iff_add_le, le_div_iff₀ hh_pos]; linarith
    linarith [hlo_sec]
  · have hmul : f (x + h) - f x - β * (m : ℝ) * x ^ (m - 1) * h ≤ C * x ^ (m - 1) * √x * h := by
      have hbeta_hi := mul_le_mul_of_nonneg_left hpow_hi hβ_pos.le
      have hnonneg : 0 ≤ C₀ * x ^ (m + 1) := by positivity
      linarith [(abs_le.mp hrem_p).2, (abs_le.mp hb_0).1]
    have hdiv : (f (x + h) - f x) / h - β * (m : ℝ) * x ^ (m - 1) ≤ C * x ^ (m - 1) * √x := by
      rw [sub_le_iff_le_add, div_le_iff₀ hh_pos]; linarith
    linarith [hhi_sec]

/-- Global polynomial upper bound `derivWithin f [0, 1] x ≤ c_bar x^{m-1}` across `[0, 1]`. -/
theorem exists_derivWithin_le_pow (hf : IsMajorityTypeWith f m β γ) :
    ∃ c_bar > 0, ∀ x ∈ Icc (0 : ℝ) 1, derivWithin f (Icc (0 : ℝ) 1) x ≤ c_bar * x ^ (m - 1) := by
  obtain ⟨C, hC, δ, hδ, happrox⟩ := hf.exists_deriv_approx_zero
  have hδm : 0 < δ ^ (m - 1) := pow_pos hδ.1 (m - 1)
  have hβ_pos : 0 < β := hf.beta_pos
  set c_bar := max (β * (m : ℝ) + C) (γ / δ ^ (m - 1))
  refine ⟨c_bar, lt_max_of_lt_left (by positivity), fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simp [hf.derivWithin_zero, zero_pow (by have := hf.two_le_m; omega : m - 1 ≠ 0)]
  · rcases lt_or_ge x δ with hlt | hge
    · rw [hf.derivWithin_eq_deriv ⟨hxpos, hlt.trans (hδ.2.trans (by norm_num))⟩]
      have hap := (abs_le.mp (happrox x ⟨hxpos, hlt⟩)).2
      have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hx.2)
        (by positivity : 0 ≤ C * x ^ (m - 1))
      exact (by linarith : deriv f x ≤ (β * (m : ℝ) + C) * x ^ (m - 1)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hxpos.le _))
    · have h2 : γ ≤ γ / δ ^ (m - 1) * x ^ (m - 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.1.le hge (m - 1)) hf.gamma_pos.le
      exact ((hf.derivWithin_le_gamma hx).trans h2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hxpos.le _))

/-- Global polynomial upper bound `deriv f x ≤ c_bar x^{m-1}` on `(0, 1)`. -/
theorem exists_deriv_le_pow (hf : IsMajorityTypeWith f m β γ) :
    ∃ c_bar > 0, ∀ x ∈ Ioo (0 : ℝ) 1, deriv f x ≤ c_bar * x ^ (m - 1) := by
  obtain ⟨c_bar, hc, hb⟩ := hf.exists_derivWithin_le_pow
  exact ⟨c_bar, hc, fun x hx ↦ (hf.derivWithin_eq_deriv hx).symm ▸ hb x (Ioo_subset_Icc_self hx)⟩

/-- Tangent upper bound `f^[t](1/2 + x) ≤ 1/2 + γ^t x` on `[0, 1/2]`
(`\label{subsec: Proof of T_2}`, line 903). -/
theorem iterate_half_add_le (hf : IsMajorityTypeWith f m β γ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (t : ℕ) : f^[t] (1 / 2 + x) ≤ 1 / 2 + γ ^ t * x := by
  have hone_step : ∀ y ∈ Icc (0 : ℝ) (1 / 2), f (1 / 2 + y) ≤ 1 / 2 + γ * y := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with rfl | hypos
    · rw [add_zero, mul_zero, add_zero, hf.apply_half]
    · have hslope := hf.convexOn.slope_le_of_hasDerivWithinAt
        (x := 1 / 2 - y) ⟨by linarith [hy.2], by linarith⟩ ⟨by norm_num, by norm_num⟩
        (by linarith) hf.hasDerivAt_half.hasDerivWithinAt
      rw [slope_def_field, hf.apply_half, show (1 / 2 : ℝ) - (1 / 2 - y) = y by ring,
        div_le_iff₀ hypos] at hslope
      have h1 := hf.symm_apply (x := 1 / 2 - y) ⟨by linarith [hy.2], by linarith⟩
      rw [show 1 - (1 / 2 - y) = 1 / 2 + y by ring] at h1; linarith
  induction t with
  | zero => simp
  | succ t ih =>
    have hx_mem : 1 / 2 + x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    by_cases hle : γ ^ t * x ≤ 1 / 2
    · have hnonneg : 0 ≤ γ ^ t * x := mul_nonneg (pow_nonneg hf.gamma_pos.le t) hx.1
      have h1 := hf.monotoneOn (hf.mapsTo_iterate t hx_mem) ⟨by linarith, by linarith⟩ ih
      have h2 := hone_step (γ ^ t * x) ⟨hnonneg, hle⟩
      rw [Function.iterate_succ_apply', pow_succ']; linarith
    · push Not at hle
      have h1 := (hf.mapsTo_iterate (t + 1) hx_mem).2
      have hgt : γ ^ t * x ≤ γ ^ (t + 1) * x := by
        rw [pow_succ']; nlinarith [hf.gamma_gt_one, pow_nonneg hf.gamma_pos.le t, hx.1]
      linarith

/-- Tangent lower bound `1/2 - γ^t x ≤ f^[t](1/2 - x)` on `[0, 1/2]`. -/
theorem iterate_half_sub_ge (hf : IsMajorityTypeWith f m β γ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (t : ℕ) : 1 / 2 - γ ^ t * x ≤ f^[t] (1 / 2 - x) := by
  have h1 := hf.symm_iterate t (x := 1 / 2 + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [show 1 - (1 / 2 + x) = 1 / 2 - x by ring] at h1
  linarith [hf.iterate_half_add_le hx t]

/-- Global Lipschitz bound on `derivWithin f [0, 1]` across `[0, 1]` from `C^2` regularity. -/
theorem exists_lipschitz_derivWithin (hf : IsMajorityTypeWith f m β γ) :
    ∃ M₂ > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |derivWithin f (Icc (0 : ℝ) 1) x - derivWithin f (Icc (0 : ℝ) 1) y| ≤ M₂ * |x - y| := by
  set f' := derivWithin f (Icc (0 : ℝ) 1)
  have hf'_cd : ContDiffOn ℝ (m : ℕ) f' (Icc (0 : ℝ) 1) := hf.contDiffOn_derivWithin
  have hf'_diff : DifferentiableOn ℝ f' (Icc (0 : ℝ) 1) :=
    hf'_cd.differentiableOn (by exact_mod_cast hf.m_pos.ne')
  have hf''_cont : ContinuousOn (derivWithin f' (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hf'_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
      (by exact_mod_cast hf.one_le_m)
  obtain ⟨u₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩
    (continuous_norm.comp_continuousOn hf''_cont)
  set M₂ := max ‖derivWithin f' (Icc (0 : ℝ) 1) u₀‖ 1
  refine ⟨M₂, lt_max_of_lt_right zero_lt_one, fun x hx y hy ↦ ?_⟩
  have hseg : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → ‖f' b - f' a‖ ≤ M₂ * (b - a) :=
    fun a ha b hb hab ↦ norm_image_sub_le_of_norm_deriv_le_segment'
      (f' := derivWithin f' (Icc (0 : ℝ) 1))
      (fun z hz ↦ ((hf'_diff z (Icc_subset_Icc ha.1 hb.2 hz)).hasDerivWithinAt).mono
        (Icc_subset_Icc ha.1 hb.2))
      (fun z hz ↦ (hmax (Icc_subset_Icc ha.1 hb.2 (Ico_subset_Icc_self hz))).trans
        (le_max_left _ _)) b ⟨hab, le_rfl⟩
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, ← Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hseg x hx y hy hxy
  · rw [← Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hseg y hy x hx hyx

/-- Local Lipschitz bound `|deriv f x - γ| ≤ M₂ |x - 1/2|` on `(0, 1)`. -/
theorem exists_deriv_sub_gamma_le (hf : IsMajorityTypeWith f m β γ) :
    ∃ M₂ > 0, ∀ x ∈ Ioo (0 : ℝ) 1, |deriv f x - γ| ≤ M₂ * |x - 1 / 2| := by
  obtain ⟨M₂, hM₂, hlip⟩ := hf.exists_lipschitz_derivWithin
  refine ⟨M₂, hM₂, fun x hx ↦ ?_⟩
  rw [← hf.derivWithin_eq_deriv hx, ← hf.derivWithin_half]
  exact hlip x (Ioo_subset_Icc_self hx) (1 / 2) ⟨by norm_num, by norm_num⟩

private lemma prod_one_sub_ge_one_sub_sum {t : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j ∈ Finset.range t, a j ∈ Icc (0 : ℝ) 1) :
    1 - ∑ j ∈ Finset.range t, a j ≤ ∏ j ∈ Finset.range t, (1 - a j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hat : a t ∈ Icc (0 : ℝ) 1 := ha t (Finset.mem_range.mpr (Nat.lt_succ_self t))
    have ih' := ih fun j hj ↦
      ha j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hmul := mul_le_mul_of_nonneg_right ih' (sub_nonneg.mpr hat.2)
    have hsum : 0 ≤ ∑ j ∈ Finset.range t, a j := Finset.sum_nonneg fun j hj ↦
      (ha j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))).1
    nlinarith [hat.1]

/-- Iterated quadratic lower bound `1/2 + γ^t x (1 - c γ^t x) ≤ f^[t](1/2 + x)` near `1/2`. -/
theorem exists_quadratic_lower_bound_iterate (hf : IsMajorityTypeWith f m β γ) :
    ∃ c > 0, ∀ (t : ℕ), ∀ x ∈ Icc (0 : ℝ) (1 / 2), γ ^ t * x ≤ (2 * c + 2)⁻¹ →
      1 / 2 + γ ^ t * x * (1 - c * γ ^ t * x) ≤ f^[t] (1 / 2 + x) := by
  obtain ⟨M₂, hM₂, hlip⟩ := hf.exists_deriv_sub_gamma_le
  set w₂ := M₂ / 2
  have hw₂ : 0 < w₂ := by positivity
  have hγ_pos : 0 < γ := hf.gamma_pos
  have hone : ∀ y ∈ Icc (0 : ℝ) (1 / 2),
      1 / 2 + γ * y * (1 - γ⁻¹ * w₂ * y) ≤ f (1 / 2 + y) := fun y hy ↦ by
    let φ : ℝ → ℝ := fun u ↦ f (1 / 2 + u) - (1 / 2 + γ * u) + w₂ * u ^ 2
    have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) (1 / 2)) := by
      have h1 : ContinuousOn (fun u : ℝ ↦ f (1 / 2 + u)) (Icc (0 : ℝ) (1 / 2)) :=
        hf.continuousOn.comp ((continuous_const.add continuous_id).continuousOn)
          (fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      exact (h1.sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id))).add
        (continuousOn_const.mul (continuousOn_id.pow 2))
    have hφ_mono : MonotoneOn φ (Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2)) hφ_cont
        (f' := fun u ↦ deriv f (1 / 2 + u) - γ + 2 * w₂ * u) ?_ ?_
      · rw [interior_Icc]; intro u hu
        have hu_mem : 1 / 2 + u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hdf : HasDerivAt (fun z : ℝ ↦ f (1 / 2 + z)) (deriv f (1 / 2 + u)) u := by
          simpa only [Function.comp_def, mul_one] using
            (hf.differentiableAt hu_mem).hasDerivAt.comp u ((hasDerivAt_id u).const_add (1 / 2 : ℝ))
        have hlin : HasDerivAt (fun z : ℝ ↦ 1 / 2 + γ * z) γ u :=
          ((hasDerivAt_const u (1 / 2 : ℝ)).add
            ((hasDerivAt_id u).const_mul γ)).congr_deriv (by ring)
        have hquad : HasDerivAt (fun z : ℝ ↦ w₂ * z ^ 2) (2 * w₂ * u) u :=
          ((hasDerivAt_pow 2 u).const_mul w₂).congr_deriv (by simp; ring)
        exact ((hdf.sub hlin).add hquad).hasDerivWithinAt
      · rw [interior_Icc]; intro u hu
        have hb := (abs_le.mp (hlip (1 / 2 + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩)).1
        rw [show (1 / 2 + u) - 1 / 2 = u by ring, abs_of_pos hu.1] at hb
        have hw2_eq : 2 * w₂ = M₂ := by simp only [w₂]; ring
        rw [hw2_eq]; linarith
    have h0 : φ 0 ≤ φ y := hφ_mono ⟨le_rfl, by norm_num⟩ hy hy.1
    simp only [φ, add_zero, hf.apply_half, mul_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h0
    have hrew : γ * y * (1 - γ⁻¹ * w₂ * y) = γ * y - w₂ * y ^ 2 := by
      calc γ * y * (1 - γ⁻¹ * w₂ * y) = γ * y - (γ * γ⁻¹) * w₂ * y ^ 2 := by ring
        _ = γ * y - w₂ * y ^ 2 := by rw [mul_inv_cancel₀ hγ_pos.ne', one_mul]
    linarith
  set c := w₂ / (γ - 1)
  have hc_pos : 0 < c := div_pos hw₂ (sub_pos.mpr hf.gamma_gt_one)
  refine ⟨c, hc_pos, fun t x hx hbound_t ↦ ?_⟩
  have hx0 : 0 ≤ x := hx.1
  have hfac_t : ∀ j ∈ Finset.range t, γ⁻¹ * w₂ * γ ^ j * x ∈ Icc (0 : ℝ) 1 := fun j hj ↦ by
    have hgj : γ ^ j * x ≤ γ ^ t * x := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hf.gamma_gt_one.le (Nat.le_of_lt (Finset.mem_range.mp hj))) hx0
    have hw2_eq : w₂ = c * (γ - 1) := by
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hf.gamma_gt_one.ne')]
    have hγinv : γ⁻¹ * (γ - 1) ≤ 1 := by rw [inv_mul_le_iff₀ hγ_pos]; linarith
    have hcgt : c * (γ ^ t * x) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hbound_t hc_pos.le).trans
      (le_of_lt (by rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]; linarith))
    refine ⟨by positivity, ?_⟩
    calc γ⁻¹ * w₂ * γ ^ j * x = (γ⁻¹ * (γ - 1)) * (c * (γ ^ j * x)) := by rw [hw2_eq]; ring
      _ ≤ 1 * (c * (γ ^ t * x)) := mul_le_mul hγinv (mul_le_mul_of_nonneg_left hgj hc_pos.le)
          (by positivity) zero_le_one
      _ ≤ 1 := by linarith
  have hprod : ∀ s ≤ t, 1 / 2 + γ ^ s * x * ∏ j ∈ Finset.range s, (1 - γ⁻¹ * w₂ * γ ^ j * x) ≤
      f^[s] (1 / 2 + x) := fun s hs ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      have hs_lt : s < t := Nat.lt_of_succ_le hs
      have hgs_le : γ ^ s * x ≤ γ ^ t * x :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hf.gamma_gt_one.le hs_lt.le) hx0
      have h2c : (2 * c + 2)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      set P := ∏ j ∈ Finset.range s, (1 - γ⁻¹ * w₂ * γ ^ j * x)
      have hmem_s : ∀ j ∈ Finset.range s, γ⁻¹ * w₂ * γ ^ j * x ∈ Icc (0 : ℝ) 1 :=
        fun j hj ↦ hfac_t j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans hs_lt))
      have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hmem_s j hj).2
      have hP_le1 : P ≤ 1 := Finset.prod_le_one₀
        (fun j hj ↦ sub_nonneg.mpr (hmem_s j hj).2) (fun j hj ↦ sub_le_self _ (hmem_s j hj).1)
      set y_s := γ ^ s * x * P
      have hys_nonneg : 0 ≤ y_s := mul_nonneg (mul_nonneg (pow_nonneg hγ_pos.le s) hx0) hP_nonneg
      have hys_le_gs : y_s ≤ γ ^ s * x :=
        mul_le_of_le_one_right (mul_nonneg (pow_nonneg hγ_pos.le s) hx0) hP_le1
      have hys_half : y_s ≤ 1 / 2 := hys_le_gs.trans (hgs_le.trans (hbound_t.trans h2c))
      have hstep := (hone y_s ⟨hys_nonneg, hys_half⟩).trans (hf.monotoneOn
        ⟨by linarith, by linarith⟩ (hf.mapsTo_iterate s ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (ih (Nat.le_of_lt hs_lt)))
      have hfac_s : 1 - γ⁻¹ * w₂ * (γ ^ s * x) ≤ 1 - γ⁻¹ * w₂ * y_s := by
        linarith [mul_le_mul_of_nonneg_left hys_le_gs (by positivity : 0 ≤ γ⁻¹ * w₂)]
      have hmul_step : γ ^ (s + 1) * x * ∏ j ∈ Finset.range (s + 1), (1 - γ⁻¹ * w₂ * γ ^ j * x) ≤
          γ * y_s * (1 - γ⁻¹ * w₂ * y_s) := by
        rw [Finset.prod_range_succ, show γ ^ (s + 1) * x * (P * (1 - γ⁻¹ * w₂ * γ ^ s * x)) =
          (γ * y_s) * (1 - γ⁻¹ * w₂ * (γ ^ s * x)) by simp [y_s, pow_succ']; ring]
        exact mul_le_mul_of_nonneg_left hfac_s (mul_nonneg hγ_pos.le hys_nonneg)
      rw [Function.iterate_succ_apply']; linarith
  have hsum_le : ∑ j ∈ Finset.range t, (γ⁻¹ * w₂ * γ ^ j * x) ≤ c * γ ^ t * x := by
    rw [show ∑ j ∈ Finset.range t, (γ⁻¹ * w₂ * γ ^ j * x) =
      γ⁻¹ * w₂ * x * ∑ j ∈ Finset.range t, γ ^ j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      geom_sum_eq hf.gamma_gt_one.ne']
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hf.gamma_gt_one
    calc γ⁻¹ * w₂ * x * ((γ ^ t - 1) / (γ - 1))
        ≤ 1 * w₂ * x * (γ ^ t / (γ - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hf.gamma_gt_one.le) hw₂.le) hx0)
            (div_le_div_of_nonneg_right (by linarith) hγ1.le)
            (div_nonneg (sub_nonneg.mpr (one_le_pow₀ hf.gamma_gt_one.le)) hγ1.le) (by positivity)
      _ = c * γ ^ t * x := by simp [c]; ring
  have hprod_ge := (sub_le_sub_left hsum_le 1).trans (prod_one_sub_ge_one_sub_sum hfac_t)
  linarith [hprod t le_rfl, mul_le_mul_of_nonneg_left hprod_ge
    (mul_nonneg (pow_nonneg hγ_pos.le t) hx0)]

/-- Multi-step monomial iterate sandwich near `0` (`\label{inequ: End Phases2}`, line 1078):
`x^{m^t} (β - r x)^{(m^t - 1)/(m - 1)} ≤ f^[t](x) ≤ x^{m^t} (β + r x)^{(m^t - 1)/(m - 1)}`. -/
theorem exists_iterate_monomial_bounds (hf : IsMajorityTypeWith f m β γ) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∃ r ≥ 0, ∀ x ∈ Ioc (0 : ℝ) δ, 0 < β - r * x ∧
      ∀ t : ℕ,
        x ^ (m ^ t) * (β - r * x) ^ (((m : ℝ) ^ t - 1) / ((m : ℝ) - 1)) ≤ f^[t] x ∧
          f^[t] x ≤ x ^ (m ^ t) * (β + r * x) ^ (((m : ℝ) ^ t - 1) / ((m : ℝ) - 1)) := by
  obtain ⟨r, hr_pos, δ₁, hδ₁, hbound⟩ := hf.exists_abs_sub_monomial_le
  set δ := min δ₁ (β / (2 * (r + 1)))
  have hδ_pos : 0 < δ := lt_min hδ₁.1 (by have := hf.beta_pos; positivity)
  have hδ_lt_half : δ < 1 / 2 := (min_le_left _ _).trans_lt hδ₁.2
  refine ⟨δ, hδ_pos, hδ_lt_half.le, r, hr_pos.le, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := hx.1
  have hrx : r * x < β := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * (r + 1))).mp (hx.2.trans (min_le_right _ _))
    nlinarith [hf.beta_pos, hx_pos]
  have hβ_sub : 0 < β - r * x := sub_pos.mpr hrx
  have hβ_add : 0 < β + r * x := by linarith [hf.beta_pos, mul_nonneg hr_pos.le hx_pos.le]
  refine ⟨hβ_sub, fun t ↦ ?_⟩
  let S : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range k, m ^ j
  have hiter_le_x : ∀ k : ℕ, f^[k] x ∈ Ioo (0 : ℝ) (1 / 2) ∧ f^[k] x ≤ x := fun k ↦ by
    induction k with
    | zero => exact ⟨⟨hx_pos, hx.2.trans_lt hδ_lt_half⟩, le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hf.mapsTo_iterate_Ioo_half 1 ih.1, (hf.apply_lt_self ih.1).le.trans ih.2⟩
  have hnat : ∀ k : ℕ, x ^ (m ^ k) * (β - r * x) ^ S k ≤ f^[k] x ∧
      f^[k] x ≤ x ^ (m ^ k) * (β + r * x) ^ S k := fun k ↦ by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      set y := f^[k] x
      have hy_pos : 0 < y := (hiter_le_x k).1.1
      have hy_le_x : y ≤ x := (hiter_le_x k).2
      have hb := abs_le.mp (hbound y ⟨hy_pos.le, hy_le_x.trans (hx.2.trans (min_le_left _ _))⟩)
      have hy_lo : y ^ m * (β - r * x) ≤ f y := by
        have h1 : y ^ m * (β - r * y) ≤ f y := by
          have : y ^ m * (β - r * y) = β * y ^ m - r * y ^ (m + 1) := by rw [pow_succ]; ring
          linarith [hb.1]
        exact (mul_le_mul_of_nonneg_left
          (by linarith [mul_le_mul_of_nonneg_left hy_le_x hr_pos.le])
          (pow_nonneg hy_pos.le m)).trans h1
      have hy_hi : f y ≤ y ^ m * (β + r * x) := by
        have h1 : f y ≤ y ^ m * (β + r * y) := by
          have : y ^ m * (β + r * y) = β * y ^ m + r * y ^ (m + 1) := by rw [pow_succ]; ring
          linarith [hb.2]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (by linarith [mul_le_mul_of_nonneg_left hy_le_x hr_pos.le]) (pow_nonneg hy_pos.le m))
      have hS_succ : S k * m + 1 = S (k + 1) := by
        dsimp only [S]; rw [Finset.sum_mul, Finset.sum_range_succ', pow_zero]; simp only [pow_succ]
      have hpow_lo := pow_le_pow_left₀ (by positivity : 0 ≤ x ^ (m ^ k) * (β - r * x) ^ S k) ih.1 m
      have hpow_hi := pow_le_pow_left₀ hy_pos.le ih.2 m
      rw [Function.iterate_succ_apply']; constructor
      · calc x ^ (m ^ (k + 1)) * (β - r * x) ^ S (k + 1)
            = (x ^ (m ^ k) * (β - r * x) ^ S k) ^ m * (β - r * x) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_succ, ← pow_succ, hS_succ]
          _ ≤ y ^ m * (β - r * x) := mul_le_mul_of_nonneg_right hpow_lo hβ_sub.le
          _ ≤ f y := hy_lo
      · calc f y ≤ y ^ m * (β + r * x) := hy_hi
          _ ≤ (x ^ (m ^ k) * (β + r * x) ^ S k) ^ m * (β + r * x) :=
            mul_le_mul_of_nonneg_right hpow_hi hβ_add.le
          _ = x ^ (m ^ (k + 1)) * (β + r * x) ^ S (k + 1) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_succ, ← pow_succ, hS_succ]
  have hm_ne : (m : ℝ) ≠ 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hf.two_le_m
    linarith
  have hS_eq : ((S t : ℕ) : ℝ) = ((m : ℝ) ^ t - 1) / ((m : ℝ) - 1) := by
    simp only [S, Nat.cast_sum, Nat.cast_pow]; exact geom_sum_eq hm_ne t
  rw [← hS_eq, Real.rpow_natCast, Real.rpow_natCast]
  exact hnat t

end IsMajorityTypeWith

end Papers.arxiv_2605_19131
