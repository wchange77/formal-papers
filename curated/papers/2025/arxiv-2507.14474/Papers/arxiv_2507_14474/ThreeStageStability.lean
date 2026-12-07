module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipra Mahata, Samala Rathan, "Explicit
   Runge-Kutta Methods with Multiquadric and Inverse Multiquadric Radial Basis Functions",
   arXiv:2507.14474, https://arxiv.org/abs/2507.14474. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14474.Stability

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Complex.Sqrt

/-!
# Three-Stage MQ-RBF and IMQ-RBF Complex Stability Functions and Stability Regions

Formalization of the three-stage RBF linear stability analysis from Section 5 of
`IJCMmanuscript.tex` (`arXiv:2507.14474v2`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`): complex `ℂ → ℂ` linear stability functions
for general and specialized MQ-RK3 (Cases I–III) and IMQ-RK3 (Cases I–IV) schemes, domain-guarded
real linear-ODE identities, optimal linear-ODE shape parameter evaluations, $\mathcal{O}(\|z\|^5)$
complex Maclaurin expansions, uniform `Dahlquist.stabilityRegion` real intervals, positive-real and
negative-real instability proofs, and the Figure 1(d) counterexample showing `MQ-RK3 Case II` is
stable at `z = -3` while classical `RK3` is unstable.

## Source correspondence

- `IJCMmanuscript.tex` (`arXiv:2507.14474v2`, Section 5,
  lines 995–1094 and Figures 1(c)–(d)).
-/

public section

namespace Papers.arxiv_2507_14474

/-! ### General Three-Stage Complex Stability Functions & Linear-ODE Identities -/

section ThreeStageGeneral

/-- Complex linear stability function `ℂ → ℂ` for the three-stage MQ-RBF Runge–Kutta method. -/
noncomputable def mqRK3StabilityFunction (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ s₂ s₃ z : ℂ) : ℂ :=
  1 + z * (b₁ + b₂ * (1 + z * a₂₁) * s₂ +
    b₃ * (1 + z * (a₃₁ + a₃₂ * (1 + z * a₂₁) * s₂)) * s₃)
/-- Evaluation formula for `mqRK3StabilityFunction`. -/
@[grind =] lemma mqRK3StabilityFunction_apply (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ s₂ s₃ z : ℂ) :
    mqRK3StabilityFunction a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ s₂ s₃ z =
      1 + z * (b₁ + b₂ * (1 + z * a₂₁) * s₂ +
        b₃ * (1 + z * (a₃₁ + a₃₂ * (1 + z * a₂₁) * s₂)) * s₃) := by
  rw [mqRK3StabilityFunction]

/-- Guarded three-stage MQ-RK3 step applied to `u' = λ u` with `z = λ * h` (`hs₂`, `hs₃` prevent
negative-radicand totalizations). -/
theorem mqRK3Step_linear_eq (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ)
    {σ₂ σ₃ lam h : ℝ} (hs₂ : 0 < 1 + σ₂ * c₂ ^ 2 * h ^ 2)
    (hs₃ : 0 < 1 + σ₃ * c₃ ^ 2 * h ^ 2) (t v : ℝ) :
    (mqRK3Step (fun _ u ↦ lam * u) a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v : ℂ) =
      mqRK3StabilityFunction a₂₁ a₃₁ a₃₂ b₁ b₂ b₃
        (Complex.sqrt (1 + (σ₂ : ℂ) * c₂ ^ 2 * h ^ 2))
        (Complex.sqrt (1 + (σ₃ : ℂ) * c₃ ^ 2 * h ^ 2)) ((lam * h : ℝ) : ℂ) * v := by
  have hc₂ : Complex.sqrt (1 + (σ₂ : ℂ) * c₂ ^ 2 * h ^ 2) =
      ((mqRadialFactor σ₂ c₂ h : ℝ) : ℂ) := by
    rw [mqRadialFactor_def, show (1 : ℂ) + (σ₂ : ℂ) * c₂ ^ 2 * h ^ 2 =
      ((1 + σ₂ * c₂ ^ 2 * h ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hs₂.le)]
    rfl
  have hc₃ : Complex.sqrt (1 + (σ₃ : ℂ) * c₃ ^ 2 * h ^ 2) =
      ((mqRadialFactor σ₃ c₃ h : ℝ) : ℂ) := by
    rw [mqRadialFactor_def, show (1 : ℂ) + (σ₃ : ℂ) * c₃ ^ 2 * h ^ 2 =
      ((1 + σ₃ * c₃ ^ 2 * h ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hs₃.le)]
    rfl
  rw [hc₂, hc₃, mqRK3Step_apply, mqRK3StabilityFunction_apply]
  push_cast; ring

/-- Complex linear stability function `ℂ → ℂ` for the three-stage IMQ-RBF Runge–Kutta method. -/
noncomputable def imqRK3StabilityFunction (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ s₂ s₃ z : ℂ) : ℂ :=
  1 + z * (b₁ + b₂ * (s₂ * z * a₂₁ + 1 / s₂) +
    b₃ * (s₃ * z * (a₃₁ + a₃₂ * (s₂ * z * a₂₁ + 1 / s₂)) + 1 / s₃))
/-- Evaluation formula for `imqRK3StabilityFunction`. -/
@[grind =] lemma imqRK3StabilityFunction_apply (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ s₂ s₃ z : ℂ) :
    imqRK3StabilityFunction a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ s₂ s₃ z =
      1 + z * (b₁ + b₂ * (s₂ * z * a₂₁ + 1 / s₂) +
        b₃ * (s₃ * z * (a₃₁ + a₃₂ * (s₂ * z * a₂₁ + 1 / s₂)) + 1 / s₃)) := by
  rw [imqRK3StabilityFunction]

/-- Guarded three-stage IMQ-RK3 step applied to `u' = λ u` with `z = λ * h` (`hs₂`, `hs₃` prevent
zero-radicand totalizations and `1 / 0`). -/
theorem imqRK3Step_linear_eq (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ)
    {σ₂ σ₃ lam h : ℝ} (hs₂ : 0 < 1 + σ₂ * c₂ ^ 2 * h ^ 2)
    (hs₃ : 0 < 1 + σ₃ * c₃ ^ 2 * h ^ 2) (t v : ℝ) :
    (imqRK3Step (fun _ u ↦ lam * u) a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v : ℂ) =
      imqRK3StabilityFunction a₂₁ a₃₁ a₃₂ b₁ b₂ b₃
        (Complex.sqrt (1 + (σ₂ : ℂ) * c₂ ^ 2 * h ^ 2))
        (Complex.sqrt (1 + (σ₃ : ℂ) * c₃ ^ 2 * h ^ 2)) ((lam * h : ℝ) : ℂ) * v := by
  have hc₂ : Complex.sqrt (1 + (σ₂ : ℂ) * c₂ ^ 2 * h ^ 2) =
      ((mqRadialFactor σ₂ c₂ h : ℝ) : ℂ) := by
    rw [mqRadialFactor_def, show (1 : ℂ) + (σ₂ : ℂ) * c₂ ^ 2 * h ^ 2 =
      ((1 + σ₂ * c₂ ^ 2 * h ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hs₂.le)]
    rfl
  have hc₃ : Complex.sqrt (1 + (σ₃ : ℂ) * c₃ ^ 2 * h ^ 2) =
      ((mqRadialFactor σ₃ c₃ h : ℝ) : ℂ) := by
    rw [mqRadialFactor_def, show (1 : ℂ) + (σ₃ : ℂ) * c₃ ^ 2 * h ^ 2 =
      ((1 + σ₃ * c₃ ^ 2 * h ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hs₃.le)]
    rfl
  rw [hc₂, hc₃, imqRK3Step_apply, imqRK3StabilityFunction_apply]
  push_cast; ring

end ThreeStageGeneral

/-! ### Optimal Linear-ODE Shape Parameters (Cases I–III / I–IV) -/

section OptimalLinearShapes

/-- Optimal MQ-RK3 Case I shape parameter on `u' = λ u` (`λ, u ≠ 0`). -/
theorem mqRK3OptimalShapeI_linear {lam u : ℝ} (hlam : lam ≠ 0) (hu : u ≠ 0) :
    mqRK3OptimalShapeI (lam * u) 0 lam 0 0 0 u = 3 * lam ^ 2 := by
  rw [mqRK3OptimalShapeI_def, show u * (lam * u) * 0 - 2 * u * lam ^ 2 + u * 0 + lam * u * lam =
    -(u * lam ^ 2) by ring]; field_simp [hlam, hu]; ring
/-- Optimal MQ-RK3 Case II shape parameter on `u' = λ u` (`λ, u ≠ 0`). -/
theorem mqRK3OptimalShapeII_linear {lam u : ℝ} (hlam : lam ≠ 0) (hu : u ≠ 0) :
    mqRK3OptimalShapeII (lam * u) 0 lam 0 0 0 u = lam ^ 2 / 3 := by
  rw [mqRK3OptimalShapeII_def, show u * (lam * u) * 0 + 2 * u * lam ^ 2 + u * 0 + lam * u * lam =
    3 * u * lam ^ 2 by ring]; field_simp [hlam, hu]; ring
/-- Optimal MQ-RK3 Case III shape parameter on `u' = λ u` (`λ, u ≠ 0`). -/
theorem mqRK3OptimalShapeIII_linear {lam u : ℝ} (hlam : lam ≠ 0) (hu : u ≠ 0) :
    mqRK3OptimalShapeIII (lam * u) 0 lam 0 0 0 0 0 0 u = 4 * lam ^ 2 / 3 := by
  rw [mqRK3OptimalShapeIII_def, show u * (lam * u) * 0 - 4 * u * lam ^ 2 + u * 0 + lam * u * lam =
    -(3 * u * lam ^ 2) by ring]; field_simp [hlam, hu]; ring
/-- Optimal IMQ-RK3 Case I shape parameter on `u' = λ u` (`λ, u ≠ 0`). -/
theorem imqRK3OptimalShapeI_linear {lam u : ℝ} (hlam : lam ≠ 0) (hu : u ≠ 0) :
    imqRK3OptimalShapeI (lam * u) 0 lam 0 0 u = -(lam ^ 2) / 2 := by
  rw [imqRK3OptimalShapeI_def, show u * (lam * u) * 0 - u * lam ^ 2 + u * 0 - lam * u * lam =
    -(2 * u * lam ^ 2) by ring]; field_simp [hlam, hu]; ring
/-- Optimal IMQ-RK3 Case II shape parameter on `u' = λ u` (`λ, u ≠ 0`). -/
theorem imqRK3OptimalShapeII_linear {lam u : ℝ} (hlam : lam ≠ 0) (hu : u ≠ 0) :
    imqRK3OptimalShapeII (lam * u) 0 lam 0 0 0 u = -(lam ^ 2) := by
  rw [imqRK3OptimalShapeII_def, show u * (lam * u) * 0 - 2 * u * lam ^ 2 + u * 0 - lam * u * lam =
    -(3 * u * lam ^ 2) by ring]; field_simp [hlam, hu]; ring
/-- Optimal IMQ-RK3 Case III shape parameter on `u' = λ u` (`λ, u ≠ 0`). -/
theorem imqRK3OptimalShapeIII_linear {lam u : ℝ} (hlam : lam ≠ 0) (hu : u ≠ 0) :
    imqRK3OptimalShapeIII (lam * u) 0 lam 0 0 0 u = -(lam ^ 2) := by
  rw [imqRK3OptimalShapeIII_def, show u * (lam * u) * 0 + 2 * u * lam ^ 2 + u * 0 - lam * u * lam =
    u * lam ^ 2 by ring]; field_simp [hlam, hu]; ring
/-- Optimal IMQ-RK3 Case IV shape parameter on `u' = λ u` (`λ, u ≠ 0`). -/
theorem imqRK3OptimalShapeIV_linear {lam u : ℝ} (hlam : lam ≠ 0) (hu : u ≠ 0) :
    imqRK3OptimalShapeIV (lam * u) 0 lam 0 0 0 0 0 0 u = -(4 * lam ^ 2) / 5 := by
  rw [imqRK3OptimalShapeIV_def, show u * (lam * u) * 0 - 4 * u * lam ^ 2 + u * 0 - lam * u * lam =
    -(5 * u * lam ^ 2) by ring]; field_simp [hlam, hu]; ring

end OptimalLinearShapes

/-! ### Private Complex Asymptotic and Real-Interval Helpers -/

section ThreeStagePrivateHelpers

private lemma norm_complexSqrt_one_add_sub_le' {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.sqrt (1 + w) - (1 + w / 2)‖ ≤ ‖w‖ ^ 2 / 3 := by
  set s := Complex.sqrt (1 + w)
  set p := 1 + w / 2
  have hprod : (s - p) * (s + p) = -(w ^ 2 / 4) := by
    have hs2 : s ^ 2 = 1 + w := Complex.sq_sqrt (1 + w)
    dsimp only [p]; linear_combination hs2
  have hs_re : 0 ≤ s.re := Complex.sqrt_re_nonneg (1 + w)
  have hw_re : -(1 / 2 : ℝ) ≤ w.re := by
    linarith [(abs_le.mp ((Complex.abs_re_le_norm w).trans hw)).1]
  have hsp_re : 3 / 4 ≤ (s + p).re := by
    rw [Complex.add_re]; dsimp only [p]
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re]; linarith
  have hsp_norm : 3 / 4 ≤ ‖s + p‖ :=
    hsp_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (s + p)))
  have hmul : ‖s - p‖ * (3 / 4) ≤ ‖w‖ ^ 2 / 4 := by
    calc ‖s - p‖ * (3 / 4) ≤ ‖s - p‖ * ‖s + p‖ := mul_le_mul_of_nonneg_left hsp_norm (norm_nonneg _)
      _ = ‖-(w ^ 2 / 4)‖ := by rw [← norm_mul, hprod]
      _ = ‖w‖ ^ 2 / 4 := by simp [norm_neg, norm_pow]
  linarith

private lemma norm_inv_complexSqrt_one_add_sub_le' {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖1 / Complex.sqrt (1 + w) - (1 - w / 2)‖ ≤ 2 * ‖w‖ ^ 2 := by
  set s := Complex.sqrt (1 + w)
  set p := 1 + w / 2
  have h1w : 1 / 2 ≤ ‖1 + w‖ := by
    have htr : ‖(1 : ℂ)‖ ≤ ‖1 + w‖ + ‖-w‖ := by simpa using norm_add_le (1 + w) (-w)
    rw [norm_one, norm_neg] at htr; linarith
  have hs_norm : 1 / 2 ≤ ‖s‖ := by
    have hsq : 1 / 2 ≤ ‖s‖ ^ 2 := by rw [← norm_pow, Complex.sq_sqrt]; exact h1w
    nlinarith [norm_nonneg s]
  have hs_ne : s ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have heq : 1 / s - (1 - w / 2) = (w ^ 2 / 4 + (p - s) * (1 - w / 2)) / s := by
    field_simp [hs_ne]; dsimp only [p]; ring
  have hsp : ‖p - s‖ ≤ ‖w‖ ^ 2 / 3 := by
    rw [norm_sub_rev]; exact norm_complexSqrt_one_add_sub_le' hw
  have h1w2 : ‖1 - w / 2‖ ≤ 5 / 4 := by
    calc ‖(1 : ℂ) - w / 2‖ ≤ ‖(1 : ℂ)‖ + ‖w / 2‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ / 2 := by simp
      _ ≤ 5 / 4 := by linarith
  have hnum : ‖w ^ 2 / 4 + (p - s) * (1 - w / 2)‖ ≤ 2 / 3 * ‖w‖ ^ 2 := by
    calc ‖w ^ 2 / 4 + (p - s) * (1 - w / 2)‖
        ≤ ‖w ^ 2 / 4‖ + ‖(p - s) * (1 - w / 2)‖ := norm_add_le _ _
      _ ≤ ‖w‖ ^ 2 / 4 + ‖w‖ ^ 2 / 3 * (5 / 4) := by
          rw [norm_div, norm_pow, Complex.norm_ofNat, norm_mul]; gcongr
      _ = 2 / 3 * ‖w‖ ^ 2 := by ring
  rw [heq, norm_div]
  calc ‖w ^ 2 / 4 + (p - s) * (1 - w / 2)‖ / ‖s‖
      ≤ (2 / 3 * ‖w‖ ^ 2) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hs_norm
    _ ≤ 2 * ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w‖]

private lemma eventually_norm_mul_sq_le_half' (α : ℂ) :
    ∀ᶠ z : ℂ in nhds 0, ‖α * z ^ 2‖ ≤ 1 / 2 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min one_pos (by positivity) :
    0 < min 1 (1 / (2 * (‖α‖ + 1))))] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz1 : ‖z‖ ≤ 1 := hz.le.trans (min_le_left _ _)
  have hsq : ‖z‖ ^ 2 ≤ 1 / (2 * (‖α‖ + 1)) :=
    (by nlinarith [norm_nonneg z] : ‖z‖ ^ 2 ≤ ‖z‖).trans (hz.le.trans (min_le_right _ _))
  rw [norm_mul, norm_pow]
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) hsq (by positivity)
    (by positivity)).trans_eq (by field_simp)

private lemma isBigO_one_of_continuous {g : ℂ → ℂ} (hg : Continuous g) :
    g =O[nhds (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (‖g 0‖ + 1) ?_
  filter_upwards [hg.continuousAt.eventually (Metric.ball_mem_nhds (g 0) one_pos)] with z hz
  rw [dist_eq_norm] at hz; rw [norm_one, mul_one]
  linarith [norm_add_le (g z - g 0) (g 0), show ‖(g z - g 0) + g 0‖ = ‖g z‖ by ring_nf]

private lemma isBigO_one_complexSqrt (α : ℂ) :
    (fun z : ℂ ↦ Complex.sqrt (1 + α * z ^ 2)) =O[nhds (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [eventually_norm_mul_sq_le_half' α] with z hbd
  rw [norm_one, mul_one]
  have hsq : ‖Complex.sqrt (1 + α * z ^ 2)‖ ^ 2 ≤ 4 := by
    rw [← norm_pow, Complex.sq_sqrt]
    exact (norm_add_le 1 (α * z ^ 2)).trans (by rw [norm_one]; linarith)
  nlinarith [norm_nonneg (Complex.sqrt (1 + α * z ^ 2))]

private lemma isBigO_complexSqrt_one_add_sq' (α : ℂ) :
    (fun z : ℂ ↦ Complex.sqrt (1 + α * z ^ 2) - (1 + α * z ^ 2 / 2))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 4 := by
  refine Asymptotics.IsBigO.of_bound (‖α‖ ^ 2 / 3) ?_
  filter_upwards [eventually_norm_mul_sq_le_half' α] with z hbd
  have hnorm : ‖Complex.sqrt (1 + α * z ^ 2) - (1 + α * z ^ 2 / 2)‖ ≤ ‖α * z ^ 2‖ ^ 2 / 3 :=
    norm_complexSqrt_one_add_sub_le' hbd
  rw [norm_mul, norm_pow] at hnorm
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) 4)]
  exact hnorm.trans_eq (by ring)

private lemma isBigO_inv_complexSqrt_one_add_sq' (α : ℂ) :
    (fun z : ℂ ↦ 1 / Complex.sqrt (1 + α * z ^ 2) - (1 - α * z ^ 2 / 2))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 4 := by
  refine Asymptotics.IsBigO.of_bound (2 * ‖α‖ ^ 2) ?_
  filter_upwards [eventually_norm_mul_sq_le_half' α] with z hbd
  have hnorm : ‖1 / Complex.sqrt (1 + α * z ^ 2) - (1 - α * z ^ 2 / 2)‖ ≤
      2 * ‖α * z ^ 2‖ ^ 2 :=
    norm_inv_complexSqrt_one_add_sub_le' hbd
  rw [norm_mul, norm_pow] at hnorm
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) 4)]
  exact hnorm.trans_eq (by ring)

private lemma isBigO_id_mul_of_norm4' {f : ℂ → ℂ}
    (hf : f =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 4) :
    (fun z : ℂ ↦ z * f z) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 := by
  have hz : (fun z : ℂ ↦ z) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun _ ↦ by simp)
  simpa [pow_succ'] using hz.mul hf

private lemma isBigO_pow5_self_complex :
    (fun z : ℂ ↦ z ^ 5) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 :=
  Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma isBigO_mqRK3_of_conds (f : ℂ → ℂ) (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ α β : ℂ)
    (hf : ∀ z : ℂ, f z = mqRK3StabilityFunction a₂₁ a₃₁ a₃₂ b₁ b₂ b₃
      (Complex.sqrt (1 + α * z ^ 2)) (Complex.sqrt (1 + β * z ^ 2)) z)
    (hcond : b₁ + b₂ + b₃ = 1 ∧ b₂ * a₂₁ + b₃ * (a₃₁ + a₃₂) = 1 / 2 ∧
      b₂ * α / 2 + b₃ * (a₃₂ * a₂₁ + β / 2) = 1 / 6 ∧
      b₂ * a₂₁ * α / 2 + b₃ * (a₃₂ * α / 2 + (a₃₁ + a₃₂) * β / 2) = 1 / 24) :
    (fun z : ℂ ↦ f z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 := by
  rcases hcond with ⟨h1, h2, h3, h4⟩
  let s₂ : ℂ → ℂ := fun z ↦ Complex.sqrt (1 + α * z ^ 2)
  let s₃ : ℂ → ℂ := fun z ↦ Complex.sqrt (1 + β * z ^ 2)
  let p₂ : ℂ → ℂ := fun z ↦ 1 + α * z ^ 2 / 2; let p₃ : ℂ → ℂ := fun z ↦ 1 + β * z ^ 2 / 2
  let c₂ : ℂ → ℂ := fun z ↦ b₂ * (1 + z * a₂₁) + b₃ * a₃₂ * z * (1 + z * a₂₁) * s₃ z
  let c₃ : ℂ → ℂ := fun z ↦ b₃ * (1 + z * (a₃₁ + a₃₂ * (1 + z * a₂₁) * p₂ z))
  have hc₂ : c₂ =O[nhds (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
    have hA := isBigO_one_of_continuous (by fun_prop : Continuous fun z ↦ b₂ * (1 + z * a₂₁))
    have hB := isBigO_one_of_continuous
      (by fun_prop : Continuous fun z ↦ b₃ * a₃₂ * z * (1 + z * a₂₁))
    have hC : (fun z ↦ b₃ * a₃₂ * z * (1 + z * a₂₁) * s₃ z) =O[nhds (0 : ℂ)]
        fun _ : ℂ ↦ (1 : ℝ) := by
      simpa using hB.mul (isBigO_one_complexSqrt β)
    exact hA.add hC
  have hc₃ : c₃ =O[nhds (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) :=
    isBigO_one_of_continuous (by dsimp only [c₃, p₂]; fun_prop)
  have h_err : (fun z ↦ f z - mqRK3StabilityFunction a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ (p₂ z) (p₃ z) z)
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 := by
    rw [show (fun z ↦ f z - mqRK3StabilityFunction a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ (p₂ z) (p₃ z) z) =
        fun z ↦ z * (c₂ z * (s₂ z - p₂ z) + c₃ z * (s₃ z - p₃ z)) by
      ext z; rw [hf z, mqRK3StabilityFunction_apply, mqRK3StabilityFunction_apply]
      dsimp only [s₂, s₃, c₂, c₃]; ring]
    have hT₁ : (fun z ↦ c₂ z * (s₂ z - p₂ z)) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 4 := by
      simpa using hc₂.mul (isBigO_complexSqrt_one_add_sq' α)
    have hT₂ : (fun z ↦ c₃ z * (s₃ z - p₃ z)) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 4 := by
      simpa using hc₃.mul (isBigO_complexSqrt_one_add_sq' β)
    exact isBigO_id_mul_of_norm4' (hT₁.add hT₂)
  have h_poly : (fun z ↦ mqRK3StabilityFunction a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ (p₂ z) (p₃ z) z -
      (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 := by
    let P : ℂ → ℂ := fun z ↦ b₃ * a₃₂ * a₂₁ * (α + β) / 2 +
      (b₃ * a₃₂ * α * β / 4) * z + (b₃ * a₃₂ * a₂₁ * α * β / 4) * z ^ 2
    rw [show (fun z ↦ mqRK3StabilityFunction a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ (p₂ z) (p₃ z) z -
        (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)) = fun z ↦ P z * z ^ 5 by
      ext z; rw [mqRK3StabilityFunction_apply]; dsimp only [p₂, p₃, P]
      linear_combination z * h1 + z ^ 2 * h2 + z ^ 3 * h3 + z ^ 4 * h4]
    simpa using (isBigO_one_of_continuous (by dsimp only [P]; fun_prop)).mul
      isBigO_pow5_self_complex
  simpa only [sub_add_sub_cancel] using h_err.add h_poly

private lemma isBigO_imqRK3_of_conds (f : ℂ → ℂ) (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ α β : ℂ)
    (hf : ∀ z : ℂ, f z = imqRK3StabilityFunction a₂₁ a₃₁ a₃₂ b₁ b₂ b₃
      (Complex.sqrt (1 + α * z ^ 2)) (Complex.sqrt (1 + β * z ^ 2)) z)
    (hcond : b₁ + b₂ + b₃ = 1 ∧ b₂ * a₂₁ + b₃ * (a₃₁ + a₃₂) = 1 / 2 ∧
      -(b₂ * α / 2) + b₃ * (a₃₂ * a₂₁ - β / 2) = 1 / 6 ∧
      b₂ * a₂₁ * α / 2 + b₃ * (-(a₃₂ * α / 2) + (a₃₁ + a₃₂) * β / 2) = 1 / 24) :
    (fun z : ℂ ↦ f z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 := by
  rcases hcond with ⟨h1, h2, h3, h4⟩
  let s₂ : ℂ → ℂ := fun z ↦ Complex.sqrt (1 + α * z ^ 2)
  let s₃ : ℂ → ℂ := fun z ↦ Complex.sqrt (1 + β * z ^ 2)
  let p₂ : ℂ → ℂ := fun z ↦ 1 + α * z ^ 2 / 2; let q₂ : ℂ → ℂ := fun z ↦ 1 - α * z ^ 2 / 2
  let p₃ : ℂ → ℂ := fun z ↦ 1 + β * z ^ 2 / 2; let q₃ : ℂ → ℂ := fun z ↦ 1 - β * z ^ 2 / 2
  let u₂ : ℂ → ℂ := fun z ↦ s₂ z * z * a₂₁ + 1 / s₂ z
  let v₂ : ℂ → ℂ := fun z ↦ p₂ z * z * a₂₁ + q₂ z
  let u₃ : ℂ → ℂ := fun z ↦ s₃ z * z * (a₃₁ + a₃₂ * u₂ z) + 1 / s₃ z
  let v₃ : ℂ → ℂ := fun z ↦ p₃ z * z * (a₃₁ + a₃₂ * v₂ z) + q₃ z
  have hu₂ : (fun z ↦ u₂ z - v₂ z) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 4 := by
    rw [show (fun z ↦ u₂ z - v₂ z) = fun z ↦ (z * a₂₁) * (s₂ z - p₂ z) + (1 / s₂ z - q₂ z) by
      ext z; dsimp only [u₂, v₂]; ring]
    have hA := isBigO_one_of_continuous (by fun_prop : Continuous fun z ↦ z * a₂₁)
    have hB : (fun z ↦ (z * a₂₁) * (s₂ z - p₂ z)) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 4 := by
      simpa using hA.mul (isBigO_complexSqrt_one_add_sq' α)
    exact hB.add (isBigO_inv_complexSqrt_one_add_sq' α)
  have hu₃ : (fun z ↦ u₃ z - v₃ z) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 4 := by
    rw [show (fun z ↦ u₃ z - v₃ z) = fun z ↦ (z * (a₃₁ + a₃₂ * v₂ z)) * (s₃ z - p₃ z) +
        (s₃ z * (z * a₃₂)) * (u₂ z - v₂ z) + (1 / s₃ z - q₃ z) by ext z; dsimp only [u₃, v₃]; ring]
    have hcoeff1 := isBigO_one_of_continuous
      (by dsimp only [v₂, p₂, q₂]; fun_prop : Continuous fun z ↦ z * (a₃₁ + a₃₂ * v₂ z))
    have hcoeff2 : (fun z ↦ s₃ z * (z * a₃₂)) =O[nhds (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
      simpa using (isBigO_one_complexSqrt β).mul
        (isBigO_one_of_continuous (by fun_prop : Continuous fun z ↦ z * a₃₂))
    have hT₁ : (fun z ↦ (z * (a₃₁ + a₃₂ * v₂ z)) * (s₃ z - p₃ z)) =O[nhds (0 : ℂ)]
        fun z : ℂ ↦ ‖z‖ ^ 4 := by
      simpa using hcoeff1.mul (isBigO_complexSqrt_one_add_sq' β)
    have hT₂ : (fun z ↦ (s₃ z * (z * a₃₂)) * (u₂ z - v₂ z)) =O[nhds (0 : ℂ)]
        fun z : ℂ ↦ ‖z‖ ^ 4 := by
      simpa using hcoeff2.mul hu₂
    exact (hT₁.add hT₂).add (isBigO_inv_complexSqrt_one_add_sq' β)
  have h_err : (fun z ↦ f z - (1 + z * (b₁ + b₂ * v₂ z + b₃ * v₃ z)))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 := by
    rw [show (fun z ↦ f z - (1 + z * (b₁ + b₂ * v₂ z + b₃ * v₃ z))) =
        fun z ↦ z * (b₂ * (u₂ z - v₂ z) + b₃ * (u₃ z - v₃ z)) by
      ext z; rw [hf z, imqRK3StabilityFunction_apply]; dsimp only [u₂, u₃, s₂, s₃]; ring]
    have hT₁ : (fun z ↦ b₂ * (u₂ z - v₂ z)) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 4 := by
      simpa using (isBigO_one_of_continuous (by fun_prop : Continuous fun _ : ℂ ↦ b₂)).mul hu₂
    have hT₂ : (fun z ↦ b₃ * (u₃ z - v₃ z)) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 4 := by
      simpa using (isBigO_one_of_continuous (by fun_prop : Continuous fun _ : ℂ ↦ b₃)).mul hu₃
    exact isBigO_id_mul_of_norm4' (hT₁.add hT₂)
  have h_poly : (fun z ↦ (1 + z * (b₁ + b₂ * v₂ z + b₃ * v₃ z)) -
      (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)) =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 := by
    let P : ℂ → ℂ := fun z ↦ b₃ * a₃₂ * a₂₁ * (α + β) / 2 -
      (b₃ * a₃₂ * α * β / 4) * z + (b₃ * a₃₂ * a₂₁ * α * β / 4) * z ^ 2
    rw [show (fun z ↦ (1 + z * (b₁ + b₂ * v₂ z + b₃ * v₃ z)) -
        (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)) = fun z ↦ P z * z ^ 5 by
      ext z; dsimp only [v₂, v₃, p₂, q₂, p₃, q₃, P]
      linear_combination z * h1 + z ^ 2 * h2 + z ^ 3 * h3 + z ^ 4 * h4]
    simpa using (isBigO_one_of_continuous (by dsimp only [P]; fun_prop)).mul
      isBigO_pow5_self_complex
  simpa only [sub_add_sub_cancel] using h_err.add h_poly

private lemma realSqrt_bounds_pos (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 9 / 8) :
    1 ≤ Real.sqrt x ∧ Real.sqrt x ≤ 11 / 10 :=
  ⟨Real.le_sqrt_of_sq_le (by linarith), (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩⟩

private lemma realSqrt_bounds_sub (x : ℝ) (h1 : 3 / 4 ≤ x) (h2 : x ≤ 1) :
    4 / 5 ≤ Real.sqrt x ∧ Real.sqrt x ≤ 1 :=
  ⟨Real.le_sqrt_of_sq_le (by linarith), (Real.sqrt_le_iff).mpr ⟨zero_le_one, by linarith⟩⟩

private lemma imqSqrt_inv_bounds {x y : ℝ} (s₂ s₃ : ℝ) (hs₂ : s₂ = Real.sqrt x)
    (hs₃ : s₃ = Real.sqrt y) (hx1 : 3 / 4 ≤ x) (hx2 : x ≤ 1) (hy1 : 1 ≤ y) (hy2 : y ≤ 9 / 8) :
    (4 / 5 ≤ s₂ ∧ s₂ ≤ 1) ∧ (1 ≤ s₃ ∧ s₃ ≤ 11 / 10) ∧
    (1 ≤ s₂⁻¹ ∧ s₂⁻¹ ≤ 5 / 4) ∧ (10 / 11 ≤ s₃⁻¹ ∧ s₃⁻¹ ≤ 1) := by
  subst hs₂ hs₃
  have hx := realSqrt_bounds_sub x hx1 hx2
  have hy := realSqrt_bounds_pos y hy1 hy2
  have his2_lo : 1 ≤ (Real.sqrt x)⁻¹ := one_le_inv₀ (by linarith [hx.1]) |>.mpr hx.2
  have his2_hi : (Real.sqrt x)⁻¹ ≤ 5 / 4 := by
    rw [← one_div, div_le_iff₀ (by linarith [hx.1])]; linarith [hx.1]
  have his3_lo : 10 / 11 ≤ (Real.sqrt y)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith [hy.1])]; linarith [hy.2]
  have his3_hi : (Real.sqrt y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy.1
  exact ⟨hx, hy, ⟨his2_lo, his2_hi⟩, ⟨his3_lo, his3_hi⟩⟩

private lemma imqSqrt_pos_inv_bounds {x y : ℝ} (s₂ s₃ : ℝ) (hs₂ : s₂ = Real.sqrt x)
    (hs₃ : s₃ = Real.sqrt y) (hx1 : 0 < x) (hx2 : x ≤ 1) (hy : 0 < y) :
    (0 < s₂ ∧ s₂ ≤ 1) ∧ 0 < s₃ ∧ 1 ≤ s₂⁻¹ ∧ 0 ≤ s₃⁻¹ := by
  subst hs₂ hs₃
  have hs2_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx1
  have hs2_hi : Real.sqrt x ≤ 1 := (Real.sqrt_le_iff).mpr ⟨zero_le_one, by linarith⟩
  have hs3_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  exact ⟨⟨hs2_pos, hs2_hi⟩, hs3_pos, one_le_inv₀ hs2_pos |>.mpr hs2_hi,
    inv_nonneg.mpr hs3_pos.le⟩

private lemma real_mem_stabilityRegion_of_abs_le {R : ℂ → ℂ} {r z : ℝ}
    (hR : R (z : ℂ) = (r : ℂ)) (hr : -1 ≤ r ∧ r ≤ 1) :
    (z : ℂ) ∈ Dahlquist.stabilityRegion R := by
  rw [Dahlquist.mem_stabilityRegion_iff, hR, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact hr

private lemma not_mem_stabilityRegion_of_real_gt_one {R : ℂ → ℂ} {r z : ℝ}
    (hR : R (z : ℂ) = (r : ℂ)) (hr : 1 < r) :
    (z : ℂ) ∉ Dahlquist.stabilityRegion R := by
  rw [Dahlquist.mem_stabilityRegion_iff, hR, Complex.norm_real, Real.norm_eq_abs]
  linarith [le_abs_self r]

end ThreeStagePrivateHelpers

/-! ### MQ-RK3 Cases I–III: Complex Stability, Maclaurin Bounds, and Stability Regions -/

section MQRK3Cases

/-- Specialized complex stability function for MQ-RK3 Case I (`σ₂ = 3 λ²`, `σ₃ = -3/5 λ²`). -/
noncomputable def mqRK3CaseIStabilityFunction (z : ℂ) : ℂ :=
  mqRK3StabilityFunction (1 / 3) (-5 / 12) (5 / 4) (1 / 10) (1 / 2) (2 / 5)
    (Complex.sqrt (1 + z ^ 2 / 3)) (Complex.sqrt (1 - 5 * z ^ 2 / 12)) z
/-- Evaluation formula for `mqRK3CaseIStabilityFunction`. -/
@[grind =] lemma mqRK3CaseIStabilityFunction_apply (z : ℂ) :
    mqRK3CaseIStabilityFunction z = mqRK3StabilityFunction (1 / 3) (-5 / 12) (5 / 4) (1 / 10)
      (1 / 2) (2 / 5) (Complex.sqrt (1 + z ^ 2 / 3)) (Complex.sqrt (1 - 5 * z ^ 2 / 12)) z := by
  rw [mqRK3CaseIStabilityFunction]
/-- Real-axis value of `mqRK3CaseIStabilityFunction` when `0 ≤ 1 - 5 * z ^ 2 / 12`. -/
lemma mqRK3CaseIStabilityFunction_ofReal {z : ℝ} (hz : 0 ≤ 1 - 5 * z ^ 2 / 12) :
    mqRK3CaseIStabilityFunction (z : ℂ) =
      ((1 + z * (1 / 10 + 1 / 2 * (1 + z * (1 / 3)) * Real.sqrt (1 + z ^ 2 / 3) +
        2 / 5 * (1 + z * (-5 / 12 + 5 / 4 * (1 + z * (1 / 3)) * Real.sqrt (1 + z ^ 2 / 3))) *
          Real.sqrt (1 - 5 * z ^ 2 / 12)) : ℝ) : ℂ) := by
  rw [mqRK3CaseIStabilityFunction_apply, mqRK3StabilityFunction_apply]
  have hs₂ : Complex.sqrt (1 + (z : ℂ) ^ 2 / 3) = ((Real.sqrt (1 + z ^ 2 / 3) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + (z : ℂ) ^ 2 / 3 = ((1 + z ^ 2 / 3 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by positivity))]; rfl
  have hs₃ : Complex.sqrt (1 - 5 * (z : ℂ) ^ 2 / 12) =
      ((Real.sqrt (1 - 5 * z ^ 2 / 12) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - 5 * (z : ℂ) ^ 2 / 12 =
      ((1 - 5 * z ^ 2 / 12 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hz)]; rfl
  rw [hs₂, hs₃]; push_cast; ring

/-- Guarded linear-ODE step identity for MQ-RK3 Case I. -/
theorem mqRK3CaseI_step_linear_eq {lam h : ℝ} (hs : 0 < 1 - 5 * (lam * h) ^ 2 / 12) (t v : ℝ) :
    (mqRK3Step (fun _ w ↦ lam * w) (1 / 3) (-5 / 12) (5 / 4) (1 / 10) (1 / 2) (2 / 5)
        (1 / 3) (5 / 6) (3 * lam ^ 2) (-(1 / 5) * (3 * lam ^ 2)) t h v : ℂ) =
      mqRK3CaseIStabilityFunction ((lam * h : ℝ) : ℂ) * v := by
  rw [mqRK3Step_linear_eq _ _ _ _ _ _ _ _ (by positivity) (by linarith),
    mqRK3CaseIStabilityFunction_apply]
  congr 3 <;> push_cast <;> ring

/-- Fourth-order complex Maclaurin accuracy `O(‖z‖ ^ 5)` for `mqRK3CaseIStabilityFunction`. -/
theorem mqRK3CaseIStabilityFunction_taylor_bound :
    (fun z : ℂ ↦ mqRK3CaseIStabilityFunction z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 :=
  isBigO_mqRK3_of_conds _ (1 / 3) (-5 / 12) (5 / 4) (1 / 10) (1 / 2) (2 / 5) (1 / 3) (-5 / 12)
    (fun z ↦ by rw [mqRK3CaseIStabilityFunction_apply]; ring_nf) (by norm_num)

/-- MQ-RK3 Case I is stable on the real interval `[-1 / 2, 0]`, and unstable on all positive
reals within its real-radicand domain and at `-3`. -/
theorem mqRK3CaseI_stabilityRegion_bounds :
    (∀ z ∈ Set.Icc (-1 / 2 : ℝ) 0,
      (z : ℂ) ∈ Dahlquist.stabilityRegion mqRK3CaseIStabilityFunction) ∧
    (∀ z : ℝ, 0 < z → 0 ≤ 1 - 5 * z ^ 2 / 12 →
      (z : ℂ) ∉ Dahlquist.stabilityRegion mqRK3CaseIStabilityFunction) ∧
    (-3 : ℂ) ∉ Dahlquist.stabilityRegion mqRK3CaseIStabilityFunction := by
  refine ⟨fun z hz ↦ ?_, fun z hz_pos hrad ↦ ?_, ?_⟩
  · have hrad : 0 ≤ 1 - 5 * z ^ 2 / 12 := by nlinarith [hz.1, hz.2]
    refine real_mem_stabilityRegion_of_abs_le (mqRK3CaseIStabilityFunction_ofReal hrad) ?_
    set s₂ := Real.sqrt (1 + z ^ 2 / 3)
    set s₃ := Real.sqrt (1 - 5 * z ^ 2 / 12)
    have hs₂ := realSqrt_bounds_pos (1 + z ^ 2 / 3)
      (by linarith [sq_nonneg z]) (by nlinarith [hz.1, hz.2])
    have hs₃ := realSqrt_bounds_sub (1 - 5 * z ^ 2 / 12)
      (by nlinarith [hz.1, hz.2]) (by linarith [sq_nonneg z])
    have hs₂_lo : 1 ≤ s₂ := hs₂.1; have hs₂_hi : s₂ ≤ 11 / 10 := hs₂.2
    have hs₃_lo : 4 / 5 ≤ s₃ := hs₃.1; have hs₃_hi : s₃ ≤ 1 := hs₃.2
    set y₂ := (1 + z * (1 / 3)) * s₂
    have hy₂_lo : 0 ≤ y₂ := by dsimp only [y₂]; nlinarith [hz.1, hz.2]
    have hy₂_hi : y₂ ≤ 11 / 10 := by dsimp only [y₂]; nlinarith [hz.1, hz.2]
    set zu := z * (-5 / 12 + 5 / 4 * y₂)
    have hzu_lo : -(1 / 2 : ℝ) ≤ zu := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    have hzu_hi : zu ≤ 5 / 24 := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    set y₃ := (1 + zu) * s₃
    have hy₃_lo : 0 ≤ y₃ := by dsimp only [y₃]; nlinarith
    have hy₃_hi : y₃ ≤ 2 := by dsimp only [y₃]; nlinarith
    rw [show 1 + z * (1 / 10 + 1 / 2 * (1 + z * (1 / 3)) * s₂ + 2 / 5 *
        (1 + z * (-5 / 12 + 5 / 4 * (1 + z * (1 / 3)) * s₂)) * s₃) =
      1 + z * (1 / 10 + 1 / 2 * y₂ + 2 / 5 * y₃) by dsimp only [y₂, y₃, zu]; ring]
    exact ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
  · refine not_mem_stabilityRegion_of_real_gt_one (mqRK3CaseIStabilityFunction_ofReal hrad) ?_
    set s₂ := Real.sqrt (1 + z ^ 2 / 3)
    set s₃ := Real.sqrt (1 - 5 * z ^ 2 / 12)
    have hs₂ : 1 ≤ s₂ := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg z])
    have hs₃ : 0 ≤ s₃ := Real.sqrt_nonneg _
    set y₂ := (1 + z * (1 / 3)) * s₂
    have hy₂ : 1 ≤ y₂ := by dsimp only [y₂]; nlinarith
    have hy₃ : 0 ≤ (1 + z * (-5 / 12 + 5 / 4 * y₂)) * s₃ :=
      mul_nonneg (by nlinarith) hs₃
    rw [show 1 + z * (1 / 10 + 1 / 2 * (1 + z * (1 / 3)) * s₂ + 2 / 5 *
        (1 + z * (-5 / 12 + 5 / 4 * (1 + z * (1 / 3)) * s₂)) * s₃) =
      1 + z * (1 / 10 + 1 / 2 * y₂ + 2 / 5 * ((1 + z * (-5 / 12 + 5 / 4 * y₂)) * s₃)) by
      dsimp only [y₂]; ring]
    nlinarith
  · rw [Dahlquist.mem_stabilityRegion_iff]
    have hs₂ : Complex.sqrt (1 + (-3 : ℂ) ^ 2 / 3) = (2 : ℂ) := by
      rw [show (1 : ℂ) + (-3 : ℂ) ^ 2 / 3 = ((4 : ℝ) : ℂ) by norm_num,
        Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by norm_num))]
      rw [Complex.ofReal_re, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      norm_num
    have hs₃ : Complex.sqrt (1 - 5 * (-3 : ℂ) ^ 2 / 12) =
        Complex.I * ((Real.sqrt (11 / 4) : ℝ) : ℂ) := by
      rw [show (1 : ℂ) - 5 * (-3 : ℂ) ^ 2 / 12 = -((11 / 4 : ℝ) : ℂ) by norm_num,
        Complex.sqrt_neg_of_nonneg (Complex.zero_le_real.mpr (by norm_num)),
        Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by norm_num))]
      rfl
    have hval : mqRK3CaseIStabilityFunction (-3) =
        (7 / 10 : ℂ) - ((27 / 10 * Real.sqrt (11 / 4) : ℝ) : ℂ) * Complex.I := by
      rw [mqRK3CaseIStabilityFunction_apply, mqRK3StabilityFunction_apply, hs₂, hs₃]
      push_cast; ring
    have h_im : (mqRK3CaseIStabilityFunction (-3)).im = -(27 / 10 * Real.sqrt (11 / 4)) := by
      rw [hval]; simp
    have him : 1 < |(mqRK3CaseIStabilityFunction (-3)).im| := by
      have hsq : 3 / 2 ≤ Real.sqrt (11 / 4) := Real.le_sqrt_of_sq_le (by norm_num)
      rw [h_im, abs_neg, abs_of_nonneg (by positivity)]; linarith
    linarith [Complex.abs_im_le_norm (mqRK3CaseIStabilityFunction (-3))]

/-- Specialized complex stability function for MQ-RK3 Case II (`σ₂ = λ² / 3`, `σ₃ = -λ² / 3`). -/
noncomputable def mqRK3CaseIIStabilityFunction (z : ℂ) : ℂ :=
  mqRK3StabilityFunction 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6) (2 / 3)
    (Complex.sqrt (1 + z ^ 2 / 3)) (Complex.sqrt (1 - z ^ 2 / 12)) z
/-- Evaluation formula for `mqRK3CaseIIStabilityFunction`. -/
@[grind =] lemma mqRK3CaseIIStabilityFunction_apply (z : ℂ) :
    mqRK3CaseIIStabilityFunction z = mqRK3StabilityFunction 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6)
      (2 / 3) (Complex.sqrt (1 + z ^ 2 / 3)) (Complex.sqrt (1 - z ^ 2 / 12)) z := by
  rw [mqRK3CaseIIStabilityFunction]
/-- Real-axis value of `mqRK3CaseIIStabilityFunction` when `0 ≤ 1 - z ^ 2 / 12`. -/
lemma mqRK3CaseIIStabilityFunction_ofReal {z : ℝ} (hz : 0 ≤ 1 - z ^ 2 / 12) :
    mqRK3CaseIIStabilityFunction (z : ℂ) =
      ((1 + z * (1 / 6 + 1 / 6 * (1 + z) * Real.sqrt (1 + z ^ 2 / 3) +
        2 / 3 * (1 + z * (1 / 4 + 1 / 4 * (1 + z) * Real.sqrt (1 + z ^ 2 / 3))) *
          Real.sqrt (1 - z ^ 2 / 12)) : ℝ) : ℂ) := by
  rw [mqRK3CaseIIStabilityFunction_apply, mqRK3StabilityFunction_apply]
  have hs₂ : Complex.sqrt (1 + (z : ℂ) ^ 2 / 3) = ((Real.sqrt (1 + z ^ 2 / 3) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + (z : ℂ) ^ 2 / 3 = ((1 + z ^ 2 / 3 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by positivity))]; rfl
  have hs₃ : Complex.sqrt (1 - (z : ℂ) ^ 2 / 12) = ((Real.sqrt (1 - z ^ 2 / 12) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - (z : ℂ) ^ 2 / 12 = ((1 - z ^ 2 / 12 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hz)]; rfl
  rw [hs₂, hs₃]; push_cast; ring

/-- Guarded linear-ODE step identity for MQ-RK3 Case II. -/
theorem mqRK3CaseII_step_linear_eq {lam h : ℝ} (hs : 0 < 1 - (lam * h) ^ 2 / 12) (t v : ℝ) :
    (mqRK3Step (fun _ w ↦ lam * w) 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6) (2 / 3)
        1 (1 / 2) (lam ^ 2 / 3) (-(lam ^ 2 / 3)) t h v : ℂ) =
      mqRK3CaseIIStabilityFunction ((lam * h : ℝ) : ℂ) * v := by
  rw [mqRK3Step_linear_eq _ _ _ _ _ _ _ _ (by positivity) (by linarith),
    mqRK3CaseIIStabilityFunction_apply]
  congr 3 <;> push_cast <;> ring

/-- Fourth-order complex Maclaurin accuracy `O(‖z‖ ^ 5)` for `mqRK3CaseIIStabilityFunction`. -/
theorem mqRK3CaseIIStabilityFunction_taylor_bound :
    (fun z : ℂ ↦ mqRK3CaseIIStabilityFunction z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 :=
  isBigO_mqRK3_of_conds _ 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6) (2 / 3) (1 / 3) (-1 / 12)
    (fun z ↦ by rw [mqRK3CaseIIStabilityFunction_apply]; ring_nf) (by norm_num)

/-- **Figure 1(d) / `IJCMmanuscript.tex` line 1061 counterexample**: at `z = -3` (where both stage
radicands are positive), `MQ-RK3 Case II` is strictly stable (`mqRK3CaseIIStabilityFunction (-3) =
-3 / 4`, hence `-3 ∈ Dahlquist.stabilityRegion mqRK3CaseIIStabilityFunction`), whereas classical
`RK3` is unstable (`rk3ClassicalTableau.stabilityFunction (-3) = -2`), refuting containment on the
negative real axis itself. -/
theorem mqRK3CaseII_stable_at_minus_three_not_rk3 :
    mqRK3CaseIIStabilityFunction (-3) = -3 / 4 ∧
    (-3 : ℂ) ∈ Dahlquist.stabilityRegion mqRK3CaseIIStabilityFunction ∧
    (-3 : ℂ) ∉ Dahlquist.stabilityRegion rk3ClassicalTableau.stabilityFunction := by
  have hm3 : ((-3 : ℝ) : ℂ) = (-3 : ℂ) := by norm_num
  have hval : mqRK3CaseIIStabilityFunction (-3) = -3 / 4 := by
    rw [← hm3, mqRK3CaseIIStabilityFunction_ofReal (by norm_num)]
    have h4 : Real.sqrt (1 + (-3 : ℝ) ^ 2 / 3) = 2 := by
      rw [show (1 + (-3 : ℝ) ^ 2 / 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h14 : Real.sqrt (1 - (-3 : ℝ) ^ 2 / 12) = 1 / 2 := by
      rw [show (1 - (-3 : ℝ) ^ 2 / 12 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, h14]; norm_num
  refine ⟨hval, ?_, rk3_real_stability_subset_and_minus_three.2⟩
  rw [Dahlquist.mem_stabilityRegion_iff, hval]; norm_num

/-- MQ-RK3 Case II is stable on `[-1 / 2, 0]`, and unstable on positive reals within its
real-radicand domain as well as at `-17 / 5`. -/
theorem mqRK3CaseII_stabilityRegion_bounds :
    (∀ z ∈ Set.Icc (-1 / 2 : ℝ) 0,
      (z : ℂ) ∈ Dahlquist.stabilityRegion mqRK3CaseIIStabilityFunction) ∧
    (∀ z : ℝ, 0 < z → 0 ≤ 1 - z ^ 2 / 12 →
      (z : ℂ) ∉ Dahlquist.stabilityRegion mqRK3CaseIIStabilityFunction) ∧
    (-17 / 5 : ℂ) ∉ Dahlquist.stabilityRegion mqRK3CaseIIStabilityFunction := by
  refine ⟨fun z hz ↦ ?_, fun z hz_pos hrad ↦ ?_, ?_⟩
  · have hrad : 0 ≤ 1 - z ^ 2 / 12 := by nlinarith [hz.1, hz.2]
    refine real_mem_stabilityRegion_of_abs_le (mqRK3CaseIIStabilityFunction_ofReal hrad) ?_
    set s₂ := Real.sqrt (1 + z ^ 2 / 3)
    set s₃ := Real.sqrt (1 - z ^ 2 / 12)
    have hs₂ := realSqrt_bounds_pos (1 + z ^ 2 / 3)
      (by linarith [sq_nonneg z]) (by nlinarith [hz.1, hz.2])
    have hs₃ := realSqrt_bounds_sub (1 - z ^ 2 / 12)
      (by nlinarith [hz.1, hz.2]) (by linarith [sq_nonneg z])
    have hs₂_lo : 1 ≤ s₂ := hs₂.1; have hs₂_hi : s₂ ≤ 11 / 10 := hs₂.2
    have hs₃_lo : 4 / 5 ≤ s₃ := hs₃.1; have hs₃_hi : s₃ ≤ 1 := hs₃.2
    set y₂ := (1 + z) * s₂
    have hy₂_lo : 0 ≤ y₂ := by dsimp only [y₂]; nlinarith [hz.1, hz.2]
    have hy₂_hi : y₂ ≤ 11 / 10 := by dsimp only [y₂]; nlinarith [hz.1, hz.2]
    set zu := z * (1 / 4 + 1 / 4 * y₂)
    have hzu_lo : -(1 / 2 : ℝ) ≤ zu := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    have hzu_hi : zu ≤ 0 := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    set y₃ := (1 + zu) * s₃
    have hy₃_lo : 0 ≤ y₃ := by dsimp only [y₃]; nlinarith
    have hy₃_hi : y₃ ≤ 2 := by dsimp only [y₃]; nlinarith
    rw [show 1 + z * (1 / 6 + 1 / 6 * (1 + z) * s₂ + 2 / 3 *
        (1 + z * (1 / 4 + 1 / 4 * (1 + z) * s₂)) * s₃) =
      1 + z * (1 / 6 + 1 / 6 * y₂ + 2 / 3 * y₃) by dsimp only [y₂, y₃, zu]; ring]
    exact ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
  · refine not_mem_stabilityRegion_of_real_gt_one (mqRK3CaseIIStabilityFunction_ofReal hrad) ?_
    set s₂ := Real.sqrt (1 + z ^ 2 / 3)
    set s₃ := Real.sqrt (1 - z ^ 2 / 12)
    have hs₂ : 1 ≤ s₂ := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg z])
    have hs₃ : 0 ≤ s₃ := Real.sqrt_nonneg _
    set y₂ := (1 + z) * s₂
    have hy₂ : 1 ≤ y₂ := by dsimp only [y₂]; nlinarith
    have hy₃ : 0 ≤ (1 + z * (1 / 4 + 1 / 4 * y₂)) * s₃ := mul_nonneg (by nlinarith) hs₃
    rw [show 1 + z * (1 / 6 + 1 / 6 * (1 + z) * s₂ + 2 / 3 *
        (1 + z * (1 / 4 + 1 / 4 * (1 + z) * s₂)) * s₃) =
      1 + z * (1 / 6 + 1 / 6 * y₂ + 2 / 3 * ((1 + z * (1 / 4 + 1 / 4 * y₂)) * s₃)) by
      dsimp only [y₂]; ring]
    nlinarith
  · have hm : ((-17 / 5 : ℝ) : ℂ) = (-17 / 5 : ℂ) := by norm_num
    rw [← hm]
    refine not_mem_stabilityRegion_of_real_gt_one
      (mqRK3CaseIIStabilityFunction_ofReal (z := -17 / 5) (by norm_num)) ?_
    set s₂ := Real.sqrt (1 + (-17 / 5 : ℝ) ^ 2 / 3)
    set s₃ := Real.sqrt (1 - (-17 / 5 : ℝ) ^ 2 / 12)
    have hs₂_lo : 22 / 10 ≤ s₂ := Real.le_sqrt_of_sq_le (by norm_num)
    have hs₂_hi : s₂ ≤ 23 / 10 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have hs₃_lo : 19 / 100 ≤ s₃ := Real.le_sqrt_of_sq_le (by norm_num)
    have hs₃_hi : s₃ ≤ 1 / 5 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    set y₂ := (1 + (-17 / 5 : ℝ)) * s₂
    have hy₂_lo : -(552 / 100 : ℝ) ≤ y₂ := by dsimp only [y₂]; nlinarith
    have hy₂_hi : y₂ ≤ -(264 / 50) := by dsimp only [y₂]; nlinarith
    set y₃ := (1 + (-17 / 5 : ℝ) * (1 / 4 + 1 / 4 * y₂)) * s₃
    have hy₃ : y₃ ≤ 98 / 100 := by dsimp only [y₃]; nlinarith
    rw [show 1 + (-17 / 5 : ℝ) * (1 / 6 + 1 / 6 * (1 + (-17 / 5 : ℝ)) * s₂ + 2 / 3 *
        (1 + (-17 / 5 : ℝ) * (1 / 4 + 1 / 4 * (1 + (-17 / 5 : ℝ)) * s₂)) * s₃) =
      1 + (-17 / 5 : ℝ) * (1 / 6 + 1 / 6 * y₂ + 2 / 3 * y₃) by dsimp only [y₂, y₃]; ring]
    nlinarith

/-- Specialized complex stability function for MQ-RK3 Case III (`σ₂ = 4 λ² / 3`,
`σ₃ = -4 λ² / 9`). -/
noncomputable def mqRK3CaseIIIStabilityFunction (z : ℂ) : ℂ :=
  mqRK3StabilityFunction (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9)
    (Complex.sqrt (1 + z ^ 2 / 3)) (Complex.sqrt (1 - z ^ 2 / 4)) z
/-- Evaluation formula for `mqRK3CaseIIIStabilityFunction`. -/
@[grind =] lemma mqRK3CaseIIIStabilityFunction_apply (z : ℂ) :
    mqRK3CaseIIIStabilityFunction z = mqRK3StabilityFunction (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3)
      (4 / 9) (Complex.sqrt (1 + z ^ 2 / 3)) (Complex.sqrt (1 - z ^ 2 / 4)) z := by
  rw [mqRK3CaseIIIStabilityFunction]
/-- Real-axis value of `mqRK3CaseIIIStabilityFunction` when `0 ≤ 1 - z ^ 2 / 4`. -/
lemma mqRK3CaseIIIStabilityFunction_ofReal {z : ℝ} (hz : 0 ≤ 1 - z ^ 2 / 4) :
    mqRK3CaseIIIStabilityFunction (z : ℂ) =
      ((1 + z * (2 / 9 + 1 / 3 * (1 + z * (1 / 2)) * Real.sqrt (1 + z ^ 2 / 3) +
        4 / 9 * (1 + z * (3 / 4 * (1 + z * (1 / 2)) * Real.sqrt (1 + z ^ 2 / 3))) *
          Real.sqrt (1 - z ^ 2 / 4)) : ℝ) : ℂ) := by
  rw [mqRK3CaseIIIStabilityFunction_apply, mqRK3StabilityFunction_apply]
  have hs₂ : Complex.sqrt (1 + (z : ℂ) ^ 2 / 3) = ((Real.sqrt (1 + z ^ 2 / 3) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + (z : ℂ) ^ 2 / 3 = ((1 + z ^ 2 / 3 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by positivity))]; rfl
  have hs₃ : Complex.sqrt (1 - (z : ℂ) ^ 2 / 4) = ((Real.sqrt (1 - z ^ 2 / 4) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - (z : ℂ) ^ 2 / 4 = ((1 - z ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hz)]; rfl
  rw [hs₂, hs₃]; push_cast; ring

/-- Guarded linear-ODE step identity for MQ-RK3 Case III. -/
theorem mqRK3CaseIII_step_linear_eq {lam h : ℝ} (hs : 0 < 1 - (lam * h) ^ 2 / 4) (t v : ℝ) :
    (mqRK3Step (fun _ w ↦ lam * w) (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9)
        (1 / 2) (3 / 4) (4 * lam ^ 2 / 3) (-(1 / 3) * (4 * lam ^ 2 / 3)) t h v : ℂ) =
      mqRK3CaseIIIStabilityFunction ((lam * h : ℝ) : ℂ) * v := by
  rw [mqRK3Step_linear_eq _ _ _ _ _ _ _ _ (by positivity) (by linarith),
    mqRK3CaseIIIStabilityFunction_apply]
  congr 3 <;> push_cast <;> ring

/-- Fourth-order complex Maclaurin accuracy `O(‖z‖ ^ 5)` for `mqRK3CaseIIIStabilityFunction`. -/
theorem mqRK3CaseIIIStabilityFunction_taylor_bound :
    (fun z : ℂ ↦ mqRK3CaseIIIStabilityFunction z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 :=
  isBigO_mqRK3_of_conds _ (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9) (1 / 3) (-1 / 4)
    (fun z ↦ by rw [mqRK3CaseIIIStabilityFunction_apply]; ring_nf) (by norm_num)

/-- MQ-RK3 Case III is stable on `[-1 / 2, 0]` and at `-2`, and unstable on positive reals in
its real-radicand domain and at `-3`. -/
theorem mqRK3CaseIII_stabilityRegion_bounds :
    (∀ z ∈ Set.Icc (-1 / 2 : ℝ) 0,
      (z : ℂ) ∈ Dahlquist.stabilityRegion mqRK3CaseIIIStabilityFunction) ∧
    (∀ z : ℝ, 0 < z → 0 ≤ 1 - z ^ 2 / 4 →
      (z : ℂ) ∉ Dahlquist.stabilityRegion mqRK3CaseIIIStabilityFunction) ∧
    (-2 : ℂ) ∈ Dahlquist.stabilityRegion mqRK3CaseIIIStabilityFunction ∧
    (-3 : ℂ) ∉ Dahlquist.stabilityRegion mqRK3CaseIIIStabilityFunction := by
  refine ⟨fun z hz ↦ ?_, fun z hz_pos hrad ↦ ?_, ?_, ?_⟩
  · have hrad : 0 ≤ 1 - z ^ 2 / 4 := by nlinarith [hz.1, hz.2]
    refine real_mem_stabilityRegion_of_abs_le (mqRK3CaseIIIStabilityFunction_ofReal hrad) ?_
    set s₂ := Real.sqrt (1 + z ^ 2 / 3)
    set s₃ := Real.sqrt (1 - z ^ 2 / 4)
    have hs₂ := realSqrt_bounds_pos (1 + z ^ 2 / 3)
      (by linarith [sq_nonneg z]) (by nlinarith [hz.1, hz.2])
    have hs₃ := realSqrt_bounds_sub (1 - z ^ 2 / 4)
      (by nlinarith [hz.1, hz.2]) (by linarith [sq_nonneg z])
    have hs₂_lo : 1 ≤ s₂ := hs₂.1; have hs₂_hi : s₂ ≤ 11 / 10 := hs₂.2
    have hs₃_lo : 4 / 5 ≤ s₃ := hs₃.1; have hs₃_hi : s₃ ≤ 1 := hs₃.2
    set y₂ := (1 + z * (1 / 2)) * s₂
    have hy₂_lo : 0 ≤ y₂ := by dsimp only [y₂]; nlinarith [hz.1, hz.2]
    have hy₂_hi : y₂ ≤ 11 / 10 := by dsimp only [y₂]; nlinarith [hz.1, hz.2]
    set zu := z * (3 / 4 * y₂)
    have hzu_lo : -(1 / 2 : ℝ) ≤ zu := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    have hzu_hi : zu ≤ 0 := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    set y₃ := (1 + zu) * s₃
    have hy₃_lo : 0 ≤ y₃ := by dsimp only [y₃]; nlinarith
    have hy₃_hi : y₃ ≤ 2 := by dsimp only [y₃]; nlinarith
    rw [show 1 + z * (2 / 9 + 1 / 3 * (1 + z * (1 / 2)) * s₂ + 4 / 9 *
        (1 + z * (3 / 4 * (1 + z * (1 / 2)) * s₂)) * s₃) =
      1 + z * (2 / 9 + 1 / 3 * y₂ + 4 / 9 * y₃) by dsimp only [y₂, y₃, zu]; ring]
    exact ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
  · refine not_mem_stabilityRegion_of_real_gt_one (mqRK3CaseIIIStabilityFunction_ofReal hrad) ?_
    set s₂ := Real.sqrt (1 + z ^ 2 / 3)
    set s₃ := Real.sqrt (1 - z ^ 2 / 4)
    have hs₂ : 1 ≤ s₂ := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg z])
    have hs₃ : 0 ≤ s₃ := Real.sqrt_nonneg _
    set y₂ := (1 + z * (1 / 2)) * s₂
    have hy₂ : 1 ≤ y₂ := by dsimp only [y₂]; nlinarith
    have hy₃ : 0 ≤ (1 + z * (3 / 4 * y₂)) * s₃ := mul_nonneg (by nlinarith) hs₃
    rw [show 1 + z * (2 / 9 + 1 / 3 * (1 + z * (1 / 2)) * s₂ + 4 / 9 *
        (1 + z * (3 / 4 * (1 + z * (1 / 2)) * s₂)) * s₃) =
      1 + z * (2 / 9 + 1 / 3 * y₂ + 4 / 9 * ((1 + z * (3 / 4 * y₂)) * s₃)) by
      dsimp only [y₂]; ring]
    nlinarith
  · rw [Dahlquist.mem_stabilityRegion_iff]
    have hm2 : ((-2 : ℝ) : ℂ) = (-2 : ℂ) := by norm_num
    rw [← hm2, mqRK3CaseIIIStabilityFunction_ofReal (by norm_num),
      show (1 - (-2 : ℝ) ^ 2 / 4 : ℝ) = 0 by norm_num, Real.sqrt_zero,
      show 1 + (-2 : ℝ) * (1 / 2) = 0 by norm_num]
    simp; norm_num
  · rw [Dahlquist.mem_stabilityRegion_iff]
    have hs₂ : Complex.sqrt (1 + (-3 : ℂ) ^ 2 / 3) = (2 : ℂ) := by
      rw [show (1 : ℂ) + (-3 : ℂ) ^ 2 / 3 = ((4 : ℝ) : ℂ) by norm_num,
        Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by norm_num))]
      rw [Complex.ofReal_re, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      norm_num
    have hs₃ : Complex.sqrt (1 - (-3 : ℂ) ^ 2 / 4) =
        Complex.I * ((Real.sqrt (5 / 4) : ℝ) : ℂ) := by
      rw [show (1 : ℂ) - (-3 : ℂ) ^ 2 / 4 = -((5 / 4 : ℝ) : ℂ) by norm_num,
        Complex.sqrt_neg_of_nonneg (Complex.zero_le_real.mpr (by norm_num)),
        Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by norm_num))]; rfl
    have hval : mqRK3CaseIIIStabilityFunction (-3) =
        (4 / 3 : ℂ) - ((13 / 3 * Real.sqrt (5 / 4) : ℝ) : ℂ) * Complex.I := by
      rw [mqRK3CaseIIIStabilityFunction_apply, mqRK3StabilityFunction_apply, hs₂, hs₃]
      push_cast; ring
    have h_im : (mqRK3CaseIIIStabilityFunction (-3)).im = -(13 / 3 * Real.sqrt (5 / 4)) := by
      rw [hval]; simp
    have him : 1 < |(mqRK3CaseIIIStabilityFunction (-3)).im| := by
      have hsq : 1 ≤ Real.sqrt (5 / 4) := Real.le_sqrt_of_sq_le (by norm_num)
      rw [h_im, abs_neg, abs_of_nonneg (by positivity)]; linarith
    linarith [Complex.abs_im_le_norm (mqRK3CaseIIIStabilityFunction (-3))]

end MQRK3Cases

/-! ### IMQ-RK3 Cases I–IV: Complex Stability, Maclaurin Bounds, and Stability Regions -/

section IMQRK3Cases

/-- Specialized complex stability function for IMQ-RK3 Case I (`σ₂ = -λ² / 2`, `σ₃ = λ² / 2`). -/
noncomputable def imqRK3CaseIStabilityFunction (z : ℂ) : ℂ :=
  imqRK3StabilityFunction (1 / 2) (-1) 2 (1 / 6) (2 / 3) (1 / 6)
    (Complex.sqrt (1 - z ^ 2 / 8)) (Complex.sqrt (1 + z ^ 2 / 2)) z
/-- Evaluation formula for `imqRK3CaseIStabilityFunction`. -/
@[grind =] lemma imqRK3CaseIStabilityFunction_apply (z : ℂ) :
    imqRK3CaseIStabilityFunction z = imqRK3StabilityFunction (1 / 2) (-1) 2 (1 / 6) (2 / 3) (1 / 6)
      (Complex.sqrt (1 - z ^ 2 / 8)) (Complex.sqrt (1 + z ^ 2 / 2)) z := by
  rw [imqRK3CaseIStabilityFunction]
/-- Real-axis value of `imqRK3CaseIStabilityFunction` when `0 ≤ 1 - z ^ 2 / 8`. -/
lemma imqRK3CaseIStabilityFunction_ofReal {z : ℝ} (hz : 0 ≤ 1 - z ^ 2 / 8) :
    imqRK3CaseIStabilityFunction (z : ℂ) =
      ((1 + z * (1 / 6 + 2 / 3 * (Real.sqrt (1 - z ^ 2 / 8) * z * (1 / 2) +
          (Real.sqrt (1 - z ^ 2 / 8))⁻¹) +
        1 / 6 * (Real.sqrt (1 + z ^ 2 / 2) * z * (-1 + 2 * (Real.sqrt (1 - z ^ 2 / 8) * z *
          (1 / 2) + (Real.sqrt (1 - z ^ 2 / 8))⁻¹)) +
          (Real.sqrt (1 + z ^ 2 / 2))⁻¹)) : ℝ) : ℂ) := by
  rw [imqRK3CaseIStabilityFunction_apply, imqRK3StabilityFunction_apply]
  have hs₂ : Complex.sqrt (1 - (z : ℂ) ^ 2 / 8) = ((Real.sqrt (1 - z ^ 2 / 8) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - (z : ℂ) ^ 2 / 8 = ((1 - z ^ 2 / 8 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hz)]; rfl
  have hs₃ : Complex.sqrt (1 + (z : ℂ) ^ 2 / 2) = ((Real.sqrt (1 + z ^ 2 / 2) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + (z : ℂ) ^ 2 / 2 = ((1 + z ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by positivity))]; rfl
  rw [hs₂, hs₃]; push_cast; simp only [one_div]

/-- Guarded linear-ODE step identity for IMQ-RK3 Case I. -/
theorem imqRK3CaseI_step_linear_eq {lam h : ℝ} (hs : 0 < 1 - (lam * h) ^ 2 / 8) (t v : ℝ) :
    (imqRK3Step (fun _ w ↦ lam * w) (1 / 2) (-1) 2 (1 / 6) (2 / 3) (1 / 6)
        (1 / 2) 1 (-(lam ^ 2) / 2) (-(-(lam ^ 2) / 2)) t h v : ℂ) =
      imqRK3CaseIStabilityFunction ((lam * h : ℝ) : ℂ) * v := by
  rw [imqRK3Step_linear_eq _ _ _ _ _ _ _ _ (by linarith)
    (by nlinarith [sq_nonneg lam, sq_nonneg h]), imqRK3CaseIStabilityFunction_apply]
  congr 3 <;> push_cast <;> ring

/-- Fourth-order complex Maclaurin accuracy `O(‖z‖ ^ 5)` for `imqRK3CaseIStabilityFunction`. -/
theorem imqRK3CaseIStabilityFunction_taylor_bound :
    (fun z : ℂ ↦ imqRK3CaseIStabilityFunction z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 :=
  isBigO_imqRK3_of_conds _ (1 / 2) (-1) 2 (1 / 6) (2 / 3) (1 / 6) (-1 / 8) (1 / 2)
    (fun z ↦ by rw [imqRK3CaseIStabilityFunction_apply]; ring_nf) (by norm_num)

/-- IMQ-RK3 Case I is stable on `[-1 / 2, 0]`, and unstable on positive reals in its real-radicand
domain and at `-5 / 2`. -/
theorem imqRK3CaseI_stabilityRegion_bounds :
    (∀ z ∈ Set.Icc (-1 / 2 : ℝ) 0,
      (z : ℂ) ∈ Dahlquist.stabilityRegion imqRK3CaseIStabilityFunction) ∧
    (∀ z : ℝ, 0 < z → 0 < 1 - z ^ 2 / 8 →
      (z : ℂ) ∉ Dahlquist.stabilityRegion imqRK3CaseIStabilityFunction) ∧
    (-5 / 2 : ℂ) ∉ Dahlquist.stabilityRegion imqRK3CaseIStabilityFunction := by
  refine ⟨fun z hz ↦ ?_, fun z hz_pos hrad ↦ ?_, ?_⟩
  · have hrad : 0 ≤ 1 - z ^ 2 / 8 := by nlinarith [hz.1, hz.2]
    refine real_mem_stabilityRegion_of_abs_le (imqRK3CaseIStabilityFunction_ofReal hrad) ?_
    set s₂ := Real.sqrt (1 - z ^ 2 / 8)
    set s₃ := Real.sqrt (1 + z ^ 2 / 2)
    obtain ⟨⟨hs₂_lo, hs₂_hi⟩, ⟨hs₃_lo, hs₃_hi⟩, ⟨his₂_lo, his₂_hi⟩, ⟨his₃_lo, his₃_hi⟩⟩ :=
      imqSqrt_inv_bounds s₂ s₃ rfl rfl
        (by nlinarith [hz.1, hz.2]) (by linarith [sq_nonneg z])
        (by linarith [sq_nonneg z]) (by nlinarith [hz.1, hz.2])
    set w₂ := s₂ * z * (1 / 2) + s₂⁻¹
    have hw₂_lo : 0 ≤ w₂ := by dsimp only [w₂]; nlinarith [hz.1, hz.2]
    have hw₂_hi : w₂ ≤ 5 / 4 := by dsimp only [w₂]; nlinarith [hz.1, hz.2]
    set zu := z * (-1 + 2 * w₂)
    have hzu_lo : -(3 / 4 : ℝ) ≤ zu := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    have hzu_hi : zu ≤ 1 / 2 := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    set w₃ := s₃ * zu + s₃⁻¹
    have hw₃_lo : 0 ≤ w₃ := by dsimp only [w₃]; nlinarith
    have hw₃_hi : w₃ ≤ 2 := by dsimp only [w₃]; nlinarith
    rw [show 1 + z * (1 / 6 + 2 / 3 * (s₂ * z * (1 / 2) + s₂⁻¹) +
        1 / 6 * (s₃ * z * (-1 + 2 * (s₂ * z * (1 / 2) + s₂⁻¹)) + s₃⁻¹)) =
      1 + z * (1 / 6 + 2 / 3 * w₂ + 1 / 6 * w₃) by dsimp only [w₂, w₃, zu]; ring]
    exact ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
  · refine not_mem_stabilityRegion_of_real_gt_one (imqRK3CaseIStabilityFunction_ofReal hrad.le) ?_
    set s₂ := Real.sqrt (1 - z ^ 2 / 8); set s₃ := Real.sqrt (1 + z ^ 2 / 2)
    obtain ⟨⟨hs₂_pos, hs₂_hi⟩, hs₃_pos, his₂, his₃⟩ :=
      imqSqrt_pos_inv_bounds s₂ s₃ rfl rfl hrad (by linarith [sq_nonneg z]) (by positivity)
    set w₂ := s₂ * z * (1 / 2) + s₂⁻¹
    have hw₂ : 1 ≤ w₂ := by dsimp only [w₂]; nlinarith
    have hzu : 0 ≤ z * (-1 + 2 * w₂) := mul_nonneg hz_pos.le (by linarith)
    have hw₃ : 0 ≤ s₃ * (z * (-1 + 2 * w₂)) + s₃⁻¹ :=
      add_nonneg (mul_nonneg hs₃_pos.le hzu) his₃
    rw [show 1 + z * (1 / 6 + 2 / 3 * (s₂ * z * (1 / 2) + s₂⁻¹) +
        1 / 6 * (s₃ * z * (-1 + 2 * (s₂ * z * (1 / 2) + s₂⁻¹)) + s₃⁻¹)) =
      1 + z * (1 / 6 + 2 / 3 * w₂ + 1 / 6 * (s₃ * (z * (-1 + 2 * w₂)) + s₃⁻¹)) by
      dsimp only [w₂]; ring]
    nlinarith
  · have hm : ((-5 / 2 : ℝ) : ℂ) = (-5 / 2 : ℂ) := by norm_num
    rw [← hm]
    refine not_mem_stabilityRegion_of_real_gt_one
      (imqRK3CaseIStabilityFunction_ofReal (z := -5 / 2) (by norm_num)) ?_
    set s₂ := Real.sqrt (1 - (-5 / 2 : ℝ) ^ 2 / 8)
    set s₃ := Real.sqrt (1 + (-5 / 2 : ℝ) ^ 2 / 2)
    have hs₂_lo : 46 / 100 ≤ s₂ := Real.le_sqrt_of_sq_le (by norm_num)
    have hs₂_hi : s₂ ≤ 47 / 100 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have hs₃_lo : 203 / 100 ≤ s₃ := Real.le_sqrt_of_sq_le (by norm_num)
    have hs₃_hi : s₃ ≤ 204 / 100 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have his₂_lo : 100 / 47 ≤ s₂⁻¹ := by rw [← one_div, le_div_iff₀ (by linarith)]; linarith
    have his₂_hi : s₂⁻¹ ≤ 100 / 46 := by rw [← one_div, div_le_iff₀ (by linarith)]; linarith
    have his₃_hi : s₃⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    set w₂ := s₂ * (-5 / 2) * (1 / 2) + s₂⁻¹
    have hw₂_lo : 154 / 100 ≤ w₂ := by dsimp only [w₂]; nlinarith
    have hw₂_hi : w₂ ≤ 160 / 100 := by dsimp only [w₂]; nlinarith
    set w₃ := s₃ * (-5 / 2) * (-1 + 2 * w₂) + s₃⁻¹
    have hw₃_hi : w₃ ≤ -9 := by dsimp only [w₃]; nlinarith
    rw [show 1 + (-5 / 2 : ℝ) * (1 / 6 + 2 / 3 * (s₂ * (-5 / 2) * (1 / 2) + s₂⁻¹) +
        1 / 6 * (s₃ * (-5 / 2) * (-1 + 2 * (s₂ * (-5 / 2) * (1 / 2) + s₂⁻¹)) + s₃⁻¹)) =
      1 + (-5 / 2 : ℝ) * (1 / 6 + 2 / 3 * w₂ + 1 / 6 * w₃) by dsimp only [w₂, w₃]]
    nlinarith

/-- Specialized complex stability function for IMQ-RK3 Case II (`σ₂ = -λ²`, `σ₃ = λ² / 5`). -/
noncomputable def imqRK3CaseIIStabilityFunction (z : ℂ) : ℂ :=
  imqRK3StabilityFunction (1 / 3) (-5 / 12) (5 / 4) (1 / 10) (1 / 2) (2 / 5)
    (Complex.sqrt (1 - z ^ 2 / 9)) (Complex.sqrt (1 + 5 * z ^ 2 / 36)) z
/-- Evaluation formula for `imqRK3CaseIIStabilityFunction`. -/
@[grind =] lemma imqRK3CaseIIStabilityFunction_apply (z : ℂ) :
    imqRK3CaseIIStabilityFunction z = imqRK3StabilityFunction (1 / 3) (-5 / 12) (5 / 4) (1 / 10)
      (1 / 2) (2 / 5) (Complex.sqrt (1 - z ^ 2 / 9)) (Complex.sqrt (1 + 5 * z ^ 2 / 36)) z := by
  rw [imqRK3CaseIIStabilityFunction]
/-- Real-axis value of `imqRK3CaseIIStabilityFunction` when `0 ≤ 1 - z ^ 2 / 9`. -/
lemma imqRK3CaseIIStabilityFunction_ofReal {z : ℝ} (hz : 0 ≤ 1 - z ^ 2 / 9) :
    imqRK3CaseIIStabilityFunction (z : ℂ) =
      ((1 + z * (1 / 10 + 1 / 2 * (Real.sqrt (1 - z ^ 2 / 9) * z * (1 / 3) +
          (Real.sqrt (1 - z ^ 2 / 9))⁻¹) +
        2 / 5 * (Real.sqrt (1 + 5 * z ^ 2 / 36) * z * (-5 / 12 + 5 / 4 *
          (Real.sqrt (1 - z ^ 2 / 9) * z * (1 / 3) + (Real.sqrt (1 - z ^ 2 / 9))⁻¹)) +
          (Real.sqrt (1 + 5 * z ^ 2 / 36))⁻¹)) : ℝ) : ℂ) := by
  rw [imqRK3CaseIIStabilityFunction_apply, imqRK3StabilityFunction_apply]
  have hs₂ : Complex.sqrt (1 - (z : ℂ) ^ 2 / 9) = ((Real.sqrt (1 - z ^ 2 / 9) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - (z : ℂ) ^ 2 / 9 = ((1 - z ^ 2 / 9 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hz)]; rfl
  have hs₃ : Complex.sqrt (1 + 5 * (z : ℂ) ^ 2 / 36) =
      ((Real.sqrt (1 + 5 * z ^ 2 / 36) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + 5 * (z : ℂ) ^ 2 / 36 = ((1 + 5 * z ^ 2 / 36 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by positivity))]; rfl
  rw [hs₂, hs₃]; push_cast; simp only [one_div]

/-- Guarded linear-ODE step identity for IMQ-RK3 Case II. -/
theorem imqRK3CaseII_step_linear_eq {lam h : ℝ} (hs : 0 < 1 - (lam * h) ^ 2 / 9) (t v : ℝ) :
    (imqRK3Step (fun _ w ↦ lam * w) (1 / 3) (-5 / 12) (5 / 4) (1 / 10) (1 / 2) (2 / 5)
        (1 / 3) (5 / 6) (-(lam ^ 2)) (-(1 / 5) * -(lam ^ 2)) t h v : ℂ) =
      imqRK3CaseIIStabilityFunction ((lam * h : ℝ) : ℂ) * v := by
  rw [imqRK3Step_linear_eq _ _ _ _ _ _ _ _ (by linarith)
    (by nlinarith [sq_nonneg lam, sq_nonneg h]), imqRK3CaseIIStabilityFunction_apply]
  congr 3 <;> push_cast <;> ring

/-- Fourth-order complex Maclaurin accuracy `O(‖z‖ ^ 5)` for `imqRK3CaseIIStabilityFunction`. -/
theorem imqRK3CaseIIStabilityFunction_taylor_bound :
    (fun z : ℂ ↦ imqRK3CaseIIStabilityFunction z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 :=
  isBigO_imqRK3_of_conds _ (1 / 3) (-5 / 12) (5 / 4) (1 / 10) (1 / 2) (2 / 5) (-1 / 9) (5 / 36)
    (fun z ↦ by rw [imqRK3CaseIIStabilityFunction_apply]; ring_nf) (by norm_num)

/-- IMQ-RK3 Case II is stable on `[-1 / 2, 0]`, and unstable on positive reals in its real-radicand
domain and at `-5 / 2`. -/
theorem imqRK3CaseII_stabilityRegion_bounds :
    (∀ z ∈ Set.Icc (-1 / 2 : ℝ) 0,
      (z : ℂ) ∈ Dahlquist.stabilityRegion imqRK3CaseIIStabilityFunction) ∧
    (∀ z : ℝ, 0 < z → 0 < 1 - z ^ 2 / 9 →
      (z : ℂ) ∉ Dahlquist.stabilityRegion imqRK3CaseIIStabilityFunction) ∧
    (-5 / 2 : ℂ) ∉ Dahlquist.stabilityRegion imqRK3CaseIIStabilityFunction := by
  refine ⟨fun z hz ↦ ?_, fun z hz_pos hrad ↦ ?_, ?_⟩
  · have hrad : 0 ≤ 1 - z ^ 2 / 9 := by nlinarith [hz.1, hz.2]
    refine real_mem_stabilityRegion_of_abs_le (imqRK3CaseIIStabilityFunction_ofReal hrad) ?_
    set s₂ := Real.sqrt (1 - z ^ 2 / 9)
    set s₃ := Real.sqrt (1 + 5 * z ^ 2 / 36)
    obtain ⟨⟨hs₂_lo, hs₂_hi⟩, ⟨hs₃_lo, hs₃_hi⟩, ⟨his₂_lo, his₂_hi⟩, ⟨his₃_lo, his₃_hi⟩⟩ :=
      imqSqrt_inv_bounds s₂ s₃ rfl rfl
        (by nlinarith [hz.1, hz.2]) (by linarith [sq_nonneg z])
        (by linarith [sq_nonneg z]) (by nlinarith [hz.1, hz.2])
    set w₂ := s₂ * z * (1 / 3) + s₂⁻¹
    have hw₂_lo : 0 ≤ w₂ := by dsimp only [w₂]; nlinarith [hz.1, hz.2]
    have hw₂_hi : w₂ ≤ 5 / 4 := by dsimp only [w₂]; nlinarith [hz.1, hz.2]
    set zu := z * (-5 / 12 + 5 / 4 * w₂)
    have hzu_lo : -(5 / 8 : ℝ) ≤ zu := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    have hzu_hi : zu ≤ 5 / 24 := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    set w₃ := s₃ * zu + s₃⁻¹
    have hw₃_lo : 0 ≤ w₃ := by dsimp only [w₃]; nlinarith
    have hw₃_hi : w₃ ≤ 2 := by dsimp only [w₃]; nlinarith
    rw [show 1 + z * (1 / 10 + 1 / 2 * (s₂ * z * (1 / 3) + s₂⁻¹) +
        2 / 5 * (s₃ * z * (-5 / 12 + 5 / 4 * (s₂ * z * (1 / 3) + s₂⁻¹)) + s₃⁻¹)) =
      1 + z * (1 / 10 + 1 / 2 * w₂ + 2 / 5 * w₃) by dsimp only [w₂, w₃, zu]; ring]
    exact ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
  · refine not_mem_stabilityRegion_of_real_gt_one (imqRK3CaseIIStabilityFunction_ofReal hrad.le) ?_
    set s₂ := Real.sqrt (1 - z ^ 2 / 9); set s₃ := Real.sqrt (1 + 5 * z ^ 2 / 36)
    obtain ⟨⟨hs₂_pos, hs₂_hi⟩, hs₃_pos, his₂, his₃⟩ :=
      imqSqrt_pos_inv_bounds s₂ s₃ rfl rfl hrad (by linarith [sq_nonneg z]) (by positivity)
    set w₂ := s₂ * z * (1 / 3) + s₂⁻¹
    have hw₂ : 1 ≤ w₂ := by dsimp only [w₂]; nlinarith
    have hzu : 0 ≤ z * (-5 / 12 + 5 / 4 * w₂) := mul_nonneg hz_pos.le (by linarith)
    have hw₃ : 0 ≤ s₃ * (z * (-5 / 12 + 5 / 4 * w₂)) + s₃⁻¹ :=
      add_nonneg (mul_nonneg hs₃_pos.le hzu) his₃
    rw [show 1 + z * (1 / 10 + 1 / 2 * (s₂ * z * (1 / 3) + s₂⁻¹) +
        2 / 5 * (s₃ * z * (-5 / 12 + 5 / 4 * (s₂ * z * (1 / 3) + s₂⁻¹)) + s₃⁻¹)) =
      1 + z * (1 / 10 + 1 / 2 * w₂ + 2 / 5 * (s₃ * (z * (-5 / 12 + 5 / 4 * w₂)) + s₃⁻¹)) by
      dsimp only [w₂]; ring]
    nlinarith
  · have hm : ((-5 / 2 : ℝ) : ℂ) = (-5 / 2 : ℂ) := by norm_num
    rw [← hm]
    refine not_mem_stabilityRegion_of_real_gt_one
      (imqRK3CaseIIStabilityFunction_ofReal (z := -5 / 2) (by norm_num)) ?_
    set s₂ := Real.sqrt (1 - (-5 / 2 : ℝ) ^ 2 / 9)
    set s₃ := Real.sqrt (1 + 5 * (-5 / 2 : ℝ) ^ 2 / 36)
    have hs₂_lo : 33 / 60 ≤ s₂ := Real.le_sqrt_of_sq_le (by norm_num)
    have hs₂_hi : s₂ ≤ 34 / 60 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have hs₃_lo : 164 / 120 ≤ s₃ := Real.le_sqrt_of_sq_le (by norm_num)
    have hs₃_hi : s₃ ≤ 165 / 120 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have his₂_lo : 60 / 34 ≤ s₂⁻¹ := by rw [← one_div, le_div_iff₀ (by linarith)]; linarith
    have his₂_hi : s₂⁻¹ ≤ 60 / 33 := by rw [← one_div, div_le_iff₀ (by linarith)]; linarith
    have his₃_hi : s₃⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    set w₂ := s₂ * (-5 / 2) * (1 / 3) + s₂⁻¹
    have hw₂_lo : 129 / 100 ≤ w₂ := by dsimp only [w₂]; nlinarith
    have hw₂_hi : w₂ ≤ 137 / 100 := by dsimp only [w₂]; nlinarith
    set w₃ := s₃ * (-5 / 2) * (-5 / 12 + 5 / 4 * w₂) + s₃⁻¹
    have hw₃_hi : w₃ ≤ -3 := by dsimp only [w₃]; nlinarith
    rw [show 1 + (-5 / 2 : ℝ) * (1 / 10 + 1 / 2 * (s₂ * (-5 / 2) * (1 / 3) + s₂⁻¹) +
        2 / 5 * (s₃ * (-5 / 2) * (-5 / 12 + 5 / 4 * (s₂ * (-5 / 2) * (1 / 3) + s₂⁻¹)) + s₃⁻¹)) =
      1 + (-5 / 2 : ℝ) * (1 / 10 + 1 / 2 * w₂ + 2 / 5 * w₃) by dsimp only [w₂, w₃]]
    nlinarith

/-- Specialized complex stability function for IMQ-RK3 Case III (`σ₂ = -λ²`, `σ₃ = λ²`). -/
noncomputable def imqRK3CaseIIIStabilityFunction (z : ℂ) : ℂ :=
  imqRK3StabilityFunction 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6) (2 / 3)
    (Complex.sqrt (1 - z ^ 2)) (Complex.sqrt (1 + z ^ 2 / 4)) z
/-- Evaluation formula for `imqRK3CaseIIIStabilityFunction`. -/
@[grind =] lemma imqRK3CaseIIIStabilityFunction_apply (z : ℂ) :
    imqRK3CaseIIIStabilityFunction z = imqRK3StabilityFunction 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6)
      (2 / 3) (Complex.sqrt (1 - z ^ 2)) (Complex.sqrt (1 + z ^ 2 / 4)) z := by
  rw [imqRK3CaseIIIStabilityFunction]
/-- Real-axis value of `imqRK3CaseIIIStabilityFunction` when `0 ≤ 1 - z ^ 2`. -/
lemma imqRK3CaseIIIStabilityFunction_ofReal {z : ℝ} (hz : 0 ≤ 1 - z ^ 2) :
    imqRK3CaseIIIStabilityFunction (z : ℂ) =
      ((1 + z * (1 / 6 + 1 / 6 * (Real.sqrt (1 - z ^ 2) * z + (Real.sqrt (1 - z ^ 2))⁻¹) +
        2 / 3 * (Real.sqrt (1 + z ^ 2 / 4) * z * (1 / 4 + 1 / 4 * (Real.sqrt (1 - z ^ 2) * z +
          (Real.sqrt (1 - z ^ 2))⁻¹)) + (Real.sqrt (1 + z ^ 2 / 4))⁻¹)) : ℝ) : ℂ) := by
  rw [imqRK3CaseIIIStabilityFunction_apply, imqRK3StabilityFunction_apply]
  have hs₂ : Complex.sqrt (1 - (z : ℂ) ^ 2) = ((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - (z : ℂ) ^ 2 = ((1 - z ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hz)]; rfl
  have hs₃ : Complex.sqrt (1 + (z : ℂ) ^ 2 / 4) = ((Real.sqrt (1 + z ^ 2 / 4) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + (z : ℂ) ^ 2 / 4 = ((1 + z ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by positivity))]; rfl
  rw [hs₂, hs₃]; push_cast; simp only [one_div, mul_one]

/-- Guarded linear-ODE step identity for IMQ-RK3 Case III. -/
theorem imqRK3CaseIII_step_linear_eq {lam h : ℝ} (hs : 0 < 1 - (lam * h) ^ 2) (t v : ℝ) :
    (imqRK3Step (fun _ w ↦ lam * w) 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6) (2 / 3)
        1 (1 / 2) (-(lam ^ 2)) (-(-(lam ^ 2))) t h v : ℂ) =
      imqRK3CaseIIIStabilityFunction ((lam * h : ℝ) : ℂ) * v := by
  rw [imqRK3Step_linear_eq _ _ _ _ _ _ _ _ (by linarith)
    (by nlinarith [sq_nonneg lam, sq_nonneg h]), imqRK3CaseIIIStabilityFunction_apply]
  congr 3 <;> push_cast <;> ring

/-- Fourth-order complex Maclaurin accuracy `O(‖z‖ ^ 5)` for `imqRK3CaseIIIStabilityFunction`. -/
theorem imqRK3CaseIIIStabilityFunction_taylor_bound :
    (fun z : ℂ ↦ imqRK3CaseIIIStabilityFunction z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 :=
  isBigO_imqRK3_of_conds _ 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6) (2 / 3) (-1) (1 / 4)
    (fun z ↦ by rw [imqRK3CaseIIIStabilityFunction_apply]; ring_nf) (by norm_num)

/-- IMQ-RK3 Case III is stable on `[-1 / 2, 0]`, and unstable on positive reals in its
real-radicand domain and at `-2`. -/
theorem imqRK3CaseIII_stabilityRegion_bounds :
    (∀ z ∈ Set.Icc (-1 / 2 : ℝ) 0,
      (z : ℂ) ∈ Dahlquist.stabilityRegion imqRK3CaseIIIStabilityFunction) ∧
    (∀ z : ℝ, 0 < z → 0 < 1 - z ^ 2 →
      (z : ℂ) ∉ Dahlquist.stabilityRegion imqRK3CaseIIIStabilityFunction) ∧
    (-2 : ℂ) ∉ Dahlquist.stabilityRegion imqRK3CaseIIIStabilityFunction := by
  refine ⟨fun z hz ↦ ?_, fun z hz_pos hrad ↦ ?_, ?_⟩
  · have hrad : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    refine real_mem_stabilityRegion_of_abs_le (imqRK3CaseIIIStabilityFunction_ofReal hrad) ?_
    set s₂ := Real.sqrt (1 - z ^ 2)
    set s₃ := Real.sqrt (1 + z ^ 2 / 4)
    obtain ⟨⟨hs₂_lo, hs₂_hi⟩, ⟨hs₃_lo, hs₃_hi⟩, ⟨his₂_lo, his₂_hi⟩, ⟨his₃_lo, his₃_hi⟩⟩ :=
      imqSqrt_inv_bounds s₂ s₃ rfl rfl
        (by nlinarith [hz.1, hz.2]) (by linarith [sq_nonneg z])
        (by linarith [sq_nonneg z]) (by nlinarith [hz.1, hz.2])
    set w₂ := s₂ * z + s₂⁻¹
    have hw₂_lo : 0 ≤ w₂ := by dsimp only [w₂]; nlinarith [hz.1, hz.2]
    have hw₂_hi : w₂ ≤ 5 / 4 := by dsimp only [w₂]; nlinarith [hz.1, hz.2]
    set zu := z * (1 / 4 + 1 / 4 * w₂)
    have hzu_lo : -(1 / 2 : ℝ) ≤ zu := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    have hzu_hi : zu ≤ 0 := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    set w₃ := s₃ * zu + s₃⁻¹
    have hw₃_lo : 0 ≤ w₃ := by dsimp only [w₃]; nlinarith
    have hw₃_hi : w₃ ≤ 2 := by dsimp only [w₃]; nlinarith
    rw [show 1 + z * (1 / 6 + 1 / 6 * (s₂ * z + s₂⁻¹) +
        2 / 3 * (s₃ * z * (1 / 4 + 1 / 4 * (s₂ * z + s₂⁻¹)) + s₃⁻¹)) =
      1 + z * (1 / 6 + 1 / 6 * w₂ + 2 / 3 * w₃) by dsimp only [w₂, w₃, zu]; ring]
    exact ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
  · refine not_mem_stabilityRegion_of_real_gt_one
      (imqRK3CaseIIIStabilityFunction_ofReal hrad.le) ?_
    set s₂ := Real.sqrt (1 - z ^ 2); set s₃ := Real.sqrt (1 + z ^ 2 / 4)
    obtain ⟨⟨hs₂_pos, hs₂_hi⟩, hs₃_pos, his₂, his₃⟩ :=
      imqSqrt_pos_inv_bounds s₂ s₃ rfl rfl hrad (by linarith [sq_nonneg z]) (by positivity)
    set w₂ := s₂ * z + s₂⁻¹
    have hw₂ : 0 ≤ w₂ := by dsimp only [w₂]; nlinarith
    have hzu : 0 ≤ z * (1 / 4 + 1 / 4 * w₂) := mul_nonneg hz_pos.le (by linarith)
    have hw₃ : 0 ≤ s₃ * (z * (1 / 4 + 1 / 4 * w₂)) + s₃⁻¹ :=
      add_nonneg (mul_nonneg hs₃_pos.le hzu) his₃
    rw [show 1 + z * (1 / 6 + 1 / 6 * (s₂ * z + s₂⁻¹) +
        2 / 3 * (s₃ * z * (1 / 4 + 1 / 4 * (s₂ * z + s₂⁻¹)) + s₃⁻¹)) =
      1 + z * (1 / 6 + 1 / 6 * w₂ + 2 / 3 * (s₃ * (z * (1 / 4 + 1 / 4 * w₂)) + s₃⁻¹)) by
      dsimp only [w₂]; ring]
    nlinarith
  · rw [Dahlquist.mem_stabilityRegion_iff]
    set a : ℝ := Real.sqrt 3
    set b : ℝ := Real.sqrt 2
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
    have ha_lo : 3 / 2 ≤ a := Real.le_sqrt_of_sq_le (by norm_num)
    have hb_lo : 7 / 5 ≤ b := Real.le_sqrt_of_sq_le (by norm_num)
    have hs₂ : Complex.sqrt (1 - (-2 : ℂ) ^ 2) = Complex.I * (a : ℂ) := by
      rw [show (1 : ℂ) - (-2 : ℂ) ^ 2 = -((3 : ℝ) : ℂ) by norm_num,
        Complex.sqrt_neg_of_nonneg (Complex.zero_le_real.mpr (by norm_num)),
        Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by norm_num))]
      rfl
    have hs₃ : Complex.sqrt (1 + (-2 : ℂ) ^ 2 / 4) = (b : ℂ) := by
      rw [show (1 : ℂ) + (-2 : ℂ) ^ 2 / 4 = ((2 : ℝ) : ℂ) by norm_num,
        Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by norm_num))]
      rfl
    have himv : 1 / (Complex.I * (a : ℂ)) = -(Complex.I * ((a⁻¹ : ℝ) : ℂ)) := by
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      rw [show ((a⁻¹ : ℝ) : ℂ) = (a : ℂ)⁻¹ by push_cast; rfl]
      field_simp [ha_ne, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    have hval : imqRK3CaseIIIStabilityFunction (-2) =
        ((2 / 3 - 4 / (3 * b) + 2 / 3 * b : ℝ) : ℂ) -
          (((2 * a + a⁻¹) * (2 * b / 3 - 1 / 3) : ℝ) : ℂ) * Complex.I := by
      rw [imqRK3CaseIIIStabilityFunction_apply, imqRK3StabilityFunction_apply, hs₂, hs₃, himv]
      push_cast; ring
    have h_im : (imqRK3CaseIIIStabilityFunction (-2)).im =
        -((2 * a + a⁻¹) * (2 * b / 3 - 1 / 3)) := by
      rw [hval]
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
      ring
    have him : 1 < |(imqRK3CaseIIIStabilityFunction (-2)).im| := by
      have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha_pos
      have hpos : 0 < (2 * a + a⁻¹) * (2 * b / 3 - 1 / 3) := by nlinarith
      rw [h_im, abs_neg, abs_of_pos hpos]; nlinarith
    linarith [Complex.abs_im_le_norm (imqRK3CaseIIIStabilityFunction (-2))]

/-- Specialized complex stability function for IMQ-RK3 Case IV (`σ₂ = -4 λ² / 5`,
`σ₃ = 4 λ² / 15`). -/
noncomputable def imqRK3CaseIVStabilityFunction (z : ℂ) : ℂ :=
  imqRK3StabilityFunction (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9)
    (Complex.sqrt (1 - z ^ 2 / 5)) (Complex.sqrt (1 + 3 * z ^ 2 / 20)) z
/-- Evaluation formula for `imqRK3CaseIVStabilityFunction`. -/
@[grind =] lemma imqRK3CaseIVStabilityFunction_apply (z : ℂ) :
    imqRK3CaseIVStabilityFunction z = imqRK3StabilityFunction (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3)
      (4 / 9) (Complex.sqrt (1 - z ^ 2 / 5)) (Complex.sqrt (1 + 3 * z ^ 2 / 20)) z := by
  rw [imqRK3CaseIVStabilityFunction]
/-- Real-axis value of `imqRK3CaseIVStabilityFunction` when `0 ≤ 1 - z ^ 2 / 5`. -/
lemma imqRK3CaseIVStabilityFunction_ofReal {z : ℝ} (hz : 0 ≤ 1 - z ^ 2 / 5) :
    imqRK3CaseIVStabilityFunction (z : ℂ) =
      ((1 + z * (2 / 9 + 1 / 3 * (Real.sqrt (1 - z ^ 2 / 5) * z * (1 / 2) +
          (Real.sqrt (1 - z ^ 2 / 5))⁻¹) +
        4 / 9 * (Real.sqrt (1 + 3 * z ^ 2 / 20) * z * (3 / 4 * (Real.sqrt (1 - z ^ 2 / 5) *
          z * (1 / 2) + (Real.sqrt (1 - z ^ 2 / 5))⁻¹)) +
          (Real.sqrt (1 + 3 * z ^ 2 / 20))⁻¹)) : ℝ) : ℂ) := by
  rw [imqRK3CaseIVStabilityFunction_apply, imqRK3StabilityFunction_apply]
  have hs₂ : Complex.sqrt (1 - (z : ℂ) ^ 2 / 5) = ((Real.sqrt (1 - z ^ 2 / 5) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - (z : ℂ) ^ 2 / 5 = ((1 - z ^ 2 / 5 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hz)]; rfl
  have hs₃ : Complex.sqrt (1 + 3 * (z : ℂ) ^ 2 / 20) =
      ((Real.sqrt (1 + 3 * z ^ 2 / 20) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + 3 * (z : ℂ) ^ 2 / 20 = ((1 + 3 * z ^ 2 / 20 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by positivity))]; rfl
  rw [hs₂, hs₃]; push_cast; simp only [one_div, zero_add]

/-- Guarded linear-ODE step identity for IMQ-RK3 Case IV. -/
theorem imqRK3CaseIV_step_linear_eq {lam h : ℝ} (hs : 0 < 1 - (lam * h) ^ 2 / 5) (t v : ℝ) :
    (imqRK3Step (fun _ w ↦ lam * w) (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9)
        (1 / 2) (3 / 4) (-(4 * lam ^ 2) / 5) (-(1 / 3) * (-(4 * lam ^ 2) / 5)) t h v : ℂ) =
      imqRK3CaseIVStabilityFunction ((lam * h : ℝ) : ℂ) * v := by
  rw [imqRK3Step_linear_eq _ _ _ _ _ _ _ _ (by linarith)
    (by nlinarith [sq_nonneg lam, sq_nonneg h]), imqRK3CaseIVStabilityFunction_apply]
  congr 3 <;> push_cast <;> ring

/-- Fourth-order complex Maclaurin accuracy `O(‖z‖ ^ 5)` for `imqRK3CaseIVStabilityFunction`. -/
theorem imqRK3CaseIVStabilityFunction_taylor_bound :
    (fun z : ℂ ↦ imqRK3CaseIVStabilityFunction z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24))
      =O[nhds (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 5 :=
  isBigO_imqRK3_of_conds _ (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9) (-1 / 5) (3 / 20)
    (fun z ↦ by rw [imqRK3CaseIVStabilityFunction_apply]; ring_nf) (by norm_num)

/-- IMQ-RK3 Case IV is stable on `[-1 / 2, 0]`, and unstable on positive reals in its real-radicand
domain and at `-2`. -/
theorem imqRK3CaseIV_stabilityRegion_bounds :
    (∀ z ∈ Set.Icc (-1 / 2 : ℝ) 0,
      (z : ℂ) ∈ Dahlquist.stabilityRegion imqRK3CaseIVStabilityFunction) ∧
    (∀ z : ℝ, 0 < z → 0 < 1 - z ^ 2 / 5 →
      (z : ℂ) ∉ Dahlquist.stabilityRegion imqRK3CaseIVStabilityFunction) ∧
    (-2 : ℂ) ∉ Dahlquist.stabilityRegion imqRK3CaseIVStabilityFunction := by
  refine ⟨fun z hz ↦ ?_, fun z hz_pos hrad ↦ ?_, ?_⟩
  · have hrad : 0 ≤ 1 - z ^ 2 / 5 := by nlinarith [hz.1, hz.2]
    refine real_mem_stabilityRegion_of_abs_le (imqRK3CaseIVStabilityFunction_ofReal hrad) ?_
    set s₂ := Real.sqrt (1 - z ^ 2 / 5)
    set s₃ := Real.sqrt (1 + 3 * z ^ 2 / 20)
    obtain ⟨⟨hs₂_lo, hs₂_hi⟩, ⟨hs₃_lo, hs₃_hi⟩, ⟨his₂_lo, his₂_hi⟩, ⟨his₃_lo, his₃_hi⟩⟩ :=
      imqSqrt_inv_bounds s₂ s₃ rfl rfl
        (by nlinarith [hz.1, hz.2]) (by linarith [sq_nonneg z])
        (by linarith [sq_nonneg z]) (by nlinarith [hz.1, hz.2])
    set w₂ := s₂ * z * (1 / 2) + s₂⁻¹
    have hw₂_lo : 0 ≤ w₂ := by dsimp only [w₂]; nlinarith [hz.1, hz.2]
    have hw₂_hi : w₂ ≤ 5 / 4 := by dsimp only [w₂]; nlinarith [hz.1, hz.2]
    set zu := z * (3 / 4 * w₂)
    have hzu_lo : -(1 / 2 : ℝ) ≤ zu := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    have hzu_hi : zu ≤ 0 := by dsimp only [zu]; nlinarith [hz.1, hz.2]
    set w₃ := s₃ * zu + s₃⁻¹
    have hw₃_lo : 0 ≤ w₃ := by dsimp only [w₃]; nlinarith
    have hw₃_hi : w₃ ≤ 2 := by dsimp only [w₃]; nlinarith
    rw [show 1 + z * (2 / 9 + 1 / 3 * (s₂ * z * (1 / 2) + s₂⁻¹) +
        4 / 9 * (s₃ * z * (3 / 4 * (s₂ * z * (1 / 2) + s₂⁻¹)) + s₃⁻¹)) =
      1 + z * (2 / 9 + 1 / 3 * w₂ + 4 / 9 * w₃) by dsimp only [w₂, w₃, zu]; ring]
    exact ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
  · refine not_mem_stabilityRegion_of_real_gt_one (imqRK3CaseIVStabilityFunction_ofReal hrad.le) ?_
    set s₂ := Real.sqrt (1 - z ^ 2 / 5); set s₃ := Real.sqrt (1 + 3 * z ^ 2 / 20)
    obtain ⟨⟨hs₂_pos, hs₂_hi⟩, hs₃_pos, his₂, his₃⟩ :=
      imqSqrt_pos_inv_bounds s₂ s₃ rfl rfl hrad (by linarith [sq_nonneg z]) (by positivity)
    set w₂ := s₂ * z * (1 / 2) + s₂⁻¹
    have hw₂ : 0 ≤ w₂ := by dsimp only [w₂]; nlinarith
    have hzu : 0 ≤ z * (3 / 4 * w₂) := mul_nonneg hz_pos.le (by linarith)
    have hw₃ : 0 ≤ s₃ * (z * (3 / 4 * w₂)) + s₃⁻¹ :=
      add_nonneg (mul_nonneg hs₃_pos.le hzu) his₃
    rw [show 1 + z * (2 / 9 + 1 / 3 * (s₂ * z * (1 / 2) + s₂⁻¹) +
        4 / 9 * (s₃ * z * (3 / 4 * (s₂ * z * (1 / 2) + s₂⁻¹)) + s₃⁻¹)) =
      1 + z * (2 / 9 + 1 / 3 * w₂ + 4 / 9 * (s₃ * (z * (3 / 4 * w₂)) + s₃⁻¹)) by
      dsimp only [w₂]; ring]
    nlinarith
  · have hm : ((-2 : ℝ) : ℂ) = (-2 : ℂ) := by norm_num
    rw [← hm]
    refine not_mem_stabilityRegion_of_real_gt_one
      (imqRK3CaseIVStabilityFunction_ofReal (z := -2) (by norm_num)) ?_
    set s₂ := Real.sqrt (1 - (-2 : ℝ) ^ 2 / 5)
    set s₃ := Real.sqrt (1 + 3 * (-2 : ℝ) ^ 2 / 20)
    have hs₂_lo : 44 / 100 ≤ s₂ := Real.le_sqrt_of_sq_le (by norm_num)
    have hs₂_hi : s₂ ≤ 45 / 100 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have hs₃_lo : 126 / 100 ≤ s₃ := Real.le_sqrt_of_sq_le (by norm_num)
    have hs₃_hi : s₃ ≤ 127 / 100 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have his₂_lo : 100 / 45 ≤ s₂⁻¹ := by rw [← one_div, le_div_iff₀ (by linarith)]; linarith
    have his₂_hi : s₂⁻¹ ≤ 100 / 44 := by rw [← one_div, div_le_iff₀ (by linarith)]; linarith
    have his₃_hi : s₃⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    set w₂ := s₂ * (-2) * (1 / 2) + s₂⁻¹
    have hw₂_lo : 177 / 100 ≤ w₂ := by dsimp only [w₂]; nlinarith
    have hw₂_hi : w₂ ≤ 184 / 100 := by dsimp only [w₂]; nlinarith
    set w₃ := s₃ * (-2) * (3 / 4 * w₂) + s₃⁻¹
    have hw₃_hi : w₃ ≤ -23 / 10 := by dsimp only [w₃]; nlinarith
    rw [show 1 + (-2 : ℝ) * (2 / 9 + 1 / 3 * (s₂ * (-2) * (1 / 2) + s₂⁻¹) +
        4 / 9 * (s₃ * (-2) * (3 / 4 * (s₂ * (-2) * (1 / 2) + s₂⁻¹)) + s₃⁻¹)) =
      1 + (-2 : ℝ) * (2 / 9 + 1 / 3 * w₂ + 4 / 9 * w₃) by dsimp only [w₂, w₃]]
    nlinarith

end IMQRK3Cases

end Papers.arxiv_2507_14474
