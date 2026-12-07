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

public import Papers.arxiv_2507_14474.OrderConditions
public import Mathlib.Analysis.Calculus.Taylor

import Papers.arxiv_2507_14474.TaylorExpansion

/-!
# Local Truncation Error Theorems for Two- and Three-Stage MQ-RBF and IMQ-RBF RK Schemes

Taylor local truncation error theorems proving third-order accuracy ($\mathcal{O}(h^3)$
truncation residual, $\mathcal{O}(h^4)$ step error) for two-stage MQ-RK2 and IMQ-RK2 and
fourth-order accuracy ($\mathcal{O}(h^4)$ truncation residual, $\mathcal{O}(h^5)$ step error) for
three-stage MQ-RK3 (Cases I–III) and IMQ-RK3 (Cases I–IV) from Section 3 of `arXiv:2507.14474`.

## Main declarations

- `norm_mqRK2Step_local_error_le`, `norm_imqRK2Step_local_error_le`: third-order local error
  bounds for two-stage MQ-RK2 and IMQ-RK2 at the optimal shape parameter.
- `norm_mqRK3Step_local_error_le`, `norm_mqRK3Step_caseI_local_error_le`,
  `norm_mqRK3Step_caseII_local_error_le`, `norm_mqRK3Step_caseIII_local_error_le`: fourth-order
  local error bounds for three-stage MQ-RK3 and Cases I–III.
- `norm_imqRK3Step_local_error_le`, `norm_imqRK3Step_caseI_local_error_le`,
  `norm_imqRK3Step_caseII_local_error_le`, `norm_imqRK3Step_caseIII_local_error_le`,
  `norm_imqRK3Step_caseIV_local_error_le`: fourth-order local error bounds for three-stage
  IMQ-RK3 and Cases I–IV.

## Source correspondence

- `IJCMmanuscript.tex` (`arXiv:2507.14474v2`, Section 3):
  - Two-stage MQ-RK2 and IMQ-RK2 LTE (`IJCMmanuscript.tex` lines 331–419).
  - Three-stage MQ-RK3 LTE & Cases I–III (`IJCMmanuscript.tex` lines 420–560).
  - Three-stage IMQ-RK3 LTE & Cases I–IV (`IJCMmanuscript.tex` lines 561–668).
-/

public section

namespace Papers.arxiv_2507_14474

open scoped ContDiff

/-! ### Two-Stage Third-Order Local Truncation Error Theorems -/

section TwoStageLocalError

private lemma rbfRK2_local_error_core {f : ℝ → ℝ → ℝ} {u y : ℝ → ℝ} {tₙ : ℝ}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (tₙ, u tₙ)) (hu : ContDiffAt ℝ 3 u tₙ)
    (hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt u (f s (u s)) s)
    (hy : ContDiffAt ℝ 3 y 0) (hy0 : y 0 = u tₙ)
    (hy1 : iteratedDeriv 1 y 0 = (2 / 3 : ℝ) * f tₙ (u tₙ))
    (hy2 : iteratedDeriv 2 y 0 = (2 / 3) ^ 2 * (fderiv ℝ (Function.uncurry f) (tₙ, u tₙ) (1, 0) +
      f tₙ (u tₙ) * fderiv ℝ (Function.uncurry f) (tₙ, u tₙ) (0, 1))) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(u (tₙ + h) - u tₙ) / h - ((1 / 4 : ℝ) * f tₙ (u tₙ) +
        (3 / 4 : ℝ) * f (tₙ + (2 / 3 : ℝ) * h) (y h))| ≤ C * h ^ 3 := by
  let F := Function.uncurry f; let z := (tₙ, u tₙ); let f₀ := f tₙ (u tₙ)
  let ft := fderiv ℝ F z (1, 0); let fu := fderiv ℝ F z (0, 1)
  let ftt := fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)
  let ftu := fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1)
  let fuu := fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)
  let u₂ := ft + f₀ * fu; let u₃ := (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) + fu * u₂
  obtain ⟨hsh, hu0, hu1, hu2, hu3, _⟩ := ode_derivs hf hu hu_ode
  obtain ⟨h₁, hh₁, C₁, _, hrem₁⟩ := taylor_bound3 hsh hu0 hu1 hu2 hu3
  obtain ⟨h₂, hh₂, C₂, _, hrem₂⟩ := stage_taylor2 hf hy hy0 hy1 hy2 (c := 2 / 3)
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, C₁ + (3 / 4 : ℝ) * C₂, by positivity, fun h hh ↦ ?_⟩
  let P₁ := u tₙ + h * f₀ + 2⁻¹ * h ^ 2 * u₂ + (6 : ℝ)⁻¹ * h ^ 3 * u₃
  let P₂ := f₀ + h * ((2 / 3 : ℝ) * u₂) +
    2⁻¹ * h ^ 2 * ((4 / 9 : ℝ) * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu + fu * u₂))
  have hid : (P₁ - u tₙ) / h - ((1 / 4 : ℝ) * f₀ + (3 / 4 : ℝ) * P₂ + 0 * 0) = 0 := by
    dsimp [P₁, P₂]; field_simp [hh.1.ne']; ring
  have hR₂ : |f (tₙ + (2 / 3 : ℝ) * h) (y h) - P₂| ≤ C₂ * h ^ 3 := by
    refine (hrem₂ h ⟨hh.1.le, hh.2.trans (min_le_right _ _)⟩).trans_eq' (congrArg abs ?_)
    dsimp [P₂, z, F, f₀, ft, fu, ftt, ftu, fuu, u₂]; ring_nf
  simpa only [F, Function.uncurry_apply_pair, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
    abs_zero, zero_mul, add_zero] using res_bound3 hh.1 (k₃ := 0) (P₃ := 0) (b₃ := 0) (C₃ := 0)
    (by simp [f₀]) hid (hrem₁ h ⟨hh.1.le, hh.2.trans (min_le_left _ _)⟩) hR₂ (by simp)

/-- **Third-order local truncation error for MQ-RK2**: for a $C^3$ solution $u$ of
$u'(t) = f(t, u(t))$ with $f \in C^3$ and $u(t_n) \neq 0$, at $a_{21} = c_2 = 2/3$, $b_1 = 1/4$,
$b_2 = 3/4$, and $\sigma = \mathrm{mqRK2OptimalShape}$, the truncation residual is
$\mathcal{O}(h^3)$ and the step error is $\mathcal{O}(h^4)$ for small $h > 0$. -/
theorem norm_mqRK2Step_local_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {tₙ : ℝ}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (tₙ, u tₙ)) (hu : ContDiffAt ℝ 3 u tₙ)
    (hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt u (f s (u s)) s) (hne : u tₙ ≠ 0) :
    let F := Function.uncurry f; let z := (tₙ, u tₙ)
    let σ := mqRK2OptimalShape (f tₙ (u tₙ)) (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1)) (u tₙ)
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(u (tₙ + h) - u tₙ) / h -
          (mqRK2Step f (2 / 3) (1 / 4) (3 / 4) (2 / 3) σ tₙ h (u tₙ) - u tₙ) / h| ≤ C * h ^ 3 ∧
        |mqRK2Step f (2 / 3) (1 / 4) (3 / 4) (2 / 3) σ tₙ h (u tₙ) - u (tₙ + h)| ≤ C * h ^ 4 := by
  dsimp only
  set F := Function.uncurry f; set z := (tₙ, u tₙ)
  set σ := mqRK2OptimalShape (f tₙ (u tₙ)) (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1)) (u tₙ)
  let y : ℝ → ℝ := fun h ↦ (u tₙ + h * ((2 / 3 : ℝ) * f tₙ (u tₙ))) * mqRadialFactor σ (2 / 3) h
  obtain ⟨hy_sm, hy0, hy1, hy2, _⟩ :=
    mq_stage_derivs (u tₙ) σ (2 / 3) (contDiffAt_const : ContDiffAt ℝ 4 (fun _ : ℝ ↦ _) 0)
  simp only [iteratedDeriv_const, show (1 : ℕ) ≠ 0 by decide, ite_false, mul_zero, zero_add] at hy2
  have hy2' : iteratedDeriv 2 y 0 = (2 / 3 : ℝ) ^ 2 * (fderiv ℝ F z (1, 0) +
      f tₙ (u tₙ) * fderiv ℝ F z (0, 1)) := by
    rw [show y = fun h ↦ (u tₙ + h * ((2 / 3 : ℝ) * f tₙ (u tₙ))) * mqRadialFactor σ (2 / 3) h
      from rfl, hy2, show σ = mqRK2OptimalShape (f tₙ (u tₙ)) (fderiv ℝ F z (1, 0))
        (fderiv ℝ F z (0, 1)) (u tₙ) from rfl, mqRK2OptimalShape_def]
    field_simp [hne]
  obtain ⟨h₀, hh₀, C, hC, hbd⟩ := rbfRK2_local_error_core hf hu hu_ode
    (hy_sm.of_le (by norm_num)) hy0 hy1 hy2'
  refine ⟨h₀, hh₀, C, hC, fun h hh ↦ ?_⟩
  have hstep : (mqRK2Step f (2 / 3) (1 / 4) (3 / 4) (2 / 3) σ tₙ h (u tₙ) - u tₙ) / h =
      (1 / 4 : ℝ) * f tₙ (u tₙ) + (3 / 4 : ℝ) * f (tₙ + (2 / 3 : ℝ) * h) (y h) := by
    rw [mqRK2Step_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ hh.1.ne']; simp [y, mul_assoc]
  have hres := hbd h hh; rw [← hstep] at hres; exact ⟨hres, step_error_of_res_le hh.1 hres⟩

/-- **Third-order local truncation error for IMQ-RK2**: for a $C^3$ solution $u$ of
$u'(t) = f(t, u(t))$ with $f \in C^3$ and $u(t_n) \neq 0$, at $a_{21} = c_2 = 2/3$, $b_1 = 1/4$,
$b_2 = 3/4$, and $\sigma = \mathrm{imqRK2OptimalShape}$, the truncation residual is
$\mathcal{O}(h^3)$ and the step error is $\mathcal{O}(h^4)$ for small $h > 0$. -/
theorem norm_imqRK2Step_local_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {tₙ : ℝ}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (tₙ, u tₙ)) (hu : ContDiffAt ℝ 3 u tₙ)
    (hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt u (f s (u s)) s) (hne : u tₙ ≠ 0) :
    let F := Function.uncurry f; let z := (tₙ, u tₙ)
    let σ := imqRK2OptimalShape (f tₙ (u tₙ)) (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1)) (u tₙ)
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(u (tₙ + h) - u tₙ) / h -
          (imqRK2Step f (2 / 3) (1 / 4) (3 / 4) (2 / 3) σ tₙ h (u tₙ) - u tₙ) / h| ≤ C * h ^ 3 ∧
        |imqRK2Step f (2 / 3) (1 / 4) (3 / 4) (2 / 3) σ tₙ h (u tₙ) - u (tₙ + h)| ≤ C * h ^ 4 := by
  dsimp only
  set F := Function.uncurry f; set z := (tₙ, u tₙ)
  set σ := imqRK2OptimalShape (f tₙ (u tₙ)) (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1)) (u tₙ)
  let y : ℝ → ℝ := fun h ↦ mqRadialFactor σ (2 / 3) h * h * ((2 / 3 : ℝ) * f tₙ (u tₙ)) +
    u tₙ / mqRadialFactor σ (2 / 3) h
  obtain ⟨hy_sm, hy0, hy1, hy2, _⟩ :=
    imq_stage_derivs (u tₙ) σ (2 / 3) (contDiffAt_const : ContDiffAt ℝ 4 (fun _ : ℝ ↦ _) 0)
  simp only [iteratedDeriv_const, show (1 : ℕ) ≠ 0 by decide, ite_false, mul_zero, zero_sub] at hy2
  have hy2' : iteratedDeriv 2 y 0 = (2 / 3 : ℝ) ^ 2 * (fderiv ℝ F z (1, 0) +
      f tₙ (u tₙ) * fderiv ℝ F z (0, 1)) := by
    rw [show y = fun h ↦ mqRadialFactor σ (2 / 3) h * h * ((2 / 3 : ℝ) * f tₙ (u tₙ)) +
        u tₙ / mqRadialFactor σ (2 / 3) h from rfl, hy2,
      show σ = imqRK2OptimalShape (f tₙ (u tₙ)) (fderiv ℝ F z (1, 0))
        (fderiv ℝ F z (0, 1)) (u tₙ) from rfl, imqRK2OptimalShape_def]
    field_simp [hne]
  obtain ⟨h₀, hh₀, C, hC, hbd⟩ := rbfRK2_local_error_core hf hu hu_ode
    (hy_sm.of_le (by norm_num)) hy0 hy1 hy2'
  refine ⟨h₀, hh₀, C, hC, fun h hh ↦ ?_⟩
  have hstep : (imqRK2Step f (2 / 3) (1 / 4) (3 / 4) (2 / 3) σ tₙ h (u tₙ) - u tₙ) / h =
      (1 / 4 : ℝ) * f tₙ (u tₙ) + (3 / 4 : ℝ) * f (tₙ + (2 / 3 : ℝ) * h) (y h) := by
    rw [imqRK2Step_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ hh.1.ne']
    have hy_eq : mqRadialFactor σ (2 / 3) h * h * (2 / 3 : ℝ) * f tₙ (u tₙ) +
        u tₙ / mqRadialFactor σ (2 / 3) h = y h := by dsimp [y]; ring
    rw [hy_eq]
  have hres := hbd h hh; rw [← hstep] at hres; exact ⟨hres, step_error_of_res_le hh.1 hres⟩

end TwoStageLocalError

/-! ### Three-Stage Fourth-Order Local Truncation Error Theorems -/

section ThreeStageLocalError

private lemma rk3_poly_id_zero_gen
    {uₙ f₀ ft fu ftt ftu fuu fttt fttu ftuu fuuu a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ s_sign h : ℝ}
    (hh : h ≠ 0) (hb : b₁ + b₂ + b₃ = 1) (h1 : b₂ * c₂ + b₃ * c₃ = 1 / 2)
    (h2 : b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2 = 1 / 3) (h3 : a₃₂ * b₃ * c₂ = 1 / 6)
    (hcoup : b₂ * c₂ ^ 2 * σ₂ + b₃ * c₃ ^ 2 * σ₃ = 0)
    (hcubic : (1 - 4 * (b₂ * c₂ ^ 3 + b₃ * c₃ ^ 3)) *
        (fttt + 3 * f₀ * fttu + 3 * f₀ ^ 2 * ftuu + f₀ ^ 3 * fuuu) +
      (3 - 24 * a₃₂ * b₃ * c₂ * c₃) * (ft + f₀ * fu) * (ftu + f₀ * fuu) +
      (1 - 12 * a₃₂ * b₃ * c₂ ^ 2) * fu * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) +
      fu ^ 2 * (ft + f₀ * fu) -
      12 * (b₂ * c₂ ^ 3 * σ₂ + b₃ * c₃ ^ 3 * σ₃) * (f₀ * fu + s_sign * uₙ * (ftu + f₀ * fuu)) -
      12 * s_sign * a₃₂ * b₃ * c₂ ^ 2 * σ₂ * uₙ * fu ^ 2 = 0) :
    let u₂ := ft + f₀ * fu; let u₃ := (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) + fu * u₂
    let u₄ := (fttt + 3 * f₀ * fttu + 3 * f₀ ^ 2 * ftuu + f₀ ^ 3 * fuuu) +
      3 * u₂ * (ftu + f₀ * fuu) + fu * u₃
    let P₁ := uₙ + h * f₀ + 2⁻¹ * h ^ 2 * u₂ + (6 : ℝ)⁻¹ * h ^ 3 * u₃ + (24 : ℝ)⁻¹ * h ^ 4 * u₄
    let d₂₁ := c₂ * u₂
    let d₂₂ := c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) + (s_sign * uₙ * (σ₂ * c₂ ^ 2)) * fu
    let d₂₃ := c₂ ^ 3 * (fttt + 3 * f₀ * fttu + 3 * f₀ ^ 2 * ftuu + f₀ ^ 3 * fuuu) +
      3 * c₂ * (s_sign * uₙ * (σ₂ * c₂ ^ 2)) * (ftu + f₀ * fuu) +
      (3 * (c₂ * f₀) * (σ₂ * c₂ ^ 2)) * fu
    let P₂ := f₀ + h * d₂₁ + 2⁻¹ * h ^ 2 * d₂₂ + (6 : ℝ)⁻¹ * h ^ 3 * d₂₃
    let d₃₁ := c₃ * u₂
    let d₃₂ := c₃ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) +
      (2 * a₃₂ * d₂₁ + s_sign * uₙ * (σ₃ * c₃ ^ 2)) * fu
    let d₃₃ := c₃ ^ 3 * (fttt + 3 * f₀ * fttu + 3 * f₀ ^ 2 * ftuu + f₀ ^ 3 * fuuu) +
      3 * c₃ * (2 * a₃₂ * d₂₁ + s_sign * uₙ * (σ₃ * c₃ ^ 2)) * (ftu + f₀ * fuu) +
      (3 * a₃₂ * d₂₂ + 3 * (c₃ * f₀) * (σ₃ * c₃ ^ 2)) * fu
    let P₃ := f₀ + h * d₃₁ + 2⁻¹ * h ^ 2 * d₃₂ + (6 : ℝ)⁻¹ * h ^ 3 * d₃₃
    (P₁ - uₙ) / h - (b₁ * f₀ + b₂ * P₂ + b₃ * P₃) = 0 := by
  dsimp only
  apply mul_left_cancel₀ hh; rw [mul_zero]
  have hb' : 1 - b₁ - b₂ - b₃ = 0 := by linarith
  have h1' : 1 / 2 - (b₂ * c₂ + b₃ * c₃) = 0 := by linarith
  have h2' : 1 / 3 - (b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2) = 0 := by linarith
  have h3' : 1 / 6 - a₃₂ * b₃ * c₂ = 0 := by linarith
  calc _ = f₀ * (1 - b₁ - b₂ - b₃) * h + (ft + f₀ * fu) * (1 / 2 - (b₂ * c₂ + b₃ * c₃)) * h ^ 2 +
      ((ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) * (1 / 3 - (b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2)) / 2 +
        fu * (ft + f₀ * fu) * (1 / 6 - a₃₂ * b₃ * c₂) -
        s_sign * (b₂ * c₂ ^ 2 * σ₂ + b₃ * c₃ ^ 2 * σ₃) * uₙ * fu / 2) * h ^ 3 +
      ((1 - 4 * (b₂ * c₂ ^ 3 + b₃ * c₃ ^ 3)) *
          (fttt + 3 * f₀ * fttu + 3 * f₀ ^ 2 * ftuu + f₀ ^ 3 * fuuu) +
        (3 - 24 * a₃₂ * b₃ * c₂ * c₃) * (ft + f₀ * fu) * (ftu + f₀ * fuu) +
        (1 - 12 * a₃₂ * b₃ * c₂ ^ 2) * fu * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) +
        fu ^ 2 * (ft + f₀ * fu) -
        12 * (b₂ * c₂ ^ 3 * σ₂ + b₃ * c₃ ^ 3 * σ₃) * (f₀ * fu + s_sign * uₙ * (ftu + f₀ * fuu)) -
        12 * s_sign * a₃₂ * b₃ * c₂ ^ 2 * σ₂ * uₙ * fu ^ 2) * h ^ 4 / 24 := by field_simp [hh]; ring
    _ = 0 := by rw [hb', h1', h2', h3', hcoup, hcubic]; ring

private lemma rbfRK3_local_error_core {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {tₙ : ℝ}
    (a₂₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ s_sign : ℝ) (stepVal : ℝ → ℝ) (y₂ y₃ : ℝ → ℝ)
    (hf : ContDiffAt ℝ 4 (Function.uncurry f) (tₙ, u tₙ)) (hu : ContDiffAt ℝ 5 u tₙ)
    (hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt u (f s (u s)) s)
    (hnc₂ : a₂₁ = c₂) (hb : b₁ + b₂ + b₃ = 1)
    (h1 : b₂ * c₂ + b₃ * c₃ = 1 / 2) (h2 : b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2 = 1 / 3)
    (h3 : a₃₂ * b₃ * c₂ = 1 / 6) (hcoup : mqRK3ShapeCoupling b₂ b₃ c₂ c₃ σ₂ σ₃)
    (hcubic : let F := Function.uncurry f; let z := (tₙ, u tₙ); let f₀ := f tₙ (u tₙ)
      let ft := fderiv ℝ F z (1, 0); let fu := fderiv ℝ F z (0, 1)
      let ftt := fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)
      let ftu := fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1)
      let fuu := fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)
      let fttt := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (1, 0)
      let fttu := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (0, 1)
      let ftuu := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (0, 1) (0, 1)
      let fuuu := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (0, 1) (0, 1)
      (1 - 4 * (b₂ * c₂ ^ 3 + b₃ * c₃ ^ 3)) *
          (fttt + 3 * f₀ * fttu + 3 * f₀ ^ 2 * ftuu + f₀ ^ 3 * fuuu) +
        (3 - 24 * a₃₂ * b₃ * c₂ * c₃) * (ft + f₀ * fu) * (ftu + f₀ * fuu) +
        (1 - 12 * a₃₂ * b₃ * c₂ ^ 2) * fu * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) +
        fu ^ 2 * (ft + f₀ * fu) -
        12 * (b₂ * c₂ ^ 3 * σ₂ + b₃ * c₃ ^ 3 * σ₃) *
          (f₀ * fu + s_sign * u tₙ * (ftu + f₀ * fuu)) -
        12 * s_sign * a₃₂ * b₃ * c₂ ^ 2 * σ₂ * u tₙ * fu ^ 2 = 0)
    (hy₂_sm : ContDiffAt ℝ 4 y₂ 0) (hy₂0 : y₂ 0 = u tₙ)
    (hy₂1 : iteratedDeriv 1 y₂ 0 = a₂₁ * f tₙ (u tₙ))
    (hy₂2 : iteratedDeriv 2 y₂ 0 = s_sign * u tₙ * (σ₂ * c₂ ^ 2))
    (hy₂3 : iteratedDeriv 3 y₂ 0 = 3 * (a₂₁ * f tₙ (u tₙ)) * (σ₂ * c₂ ^ 2))
    (hy₃_sm : ContDiffAt ℝ 4 y₃ 0) (hy₃0 : y₃ 0 = u tₙ)
    (hy₃1 : iteratedDeriv 1 y₃ 0 = c₃ * f tₙ (u tₙ))
    (hy₃2 : iteratedDeriv 2 y₃ 0 =
      2 * (a₃₂ * iteratedDeriv 1 (fun h ↦ f (tₙ + c₂ * h) (y₂ h)) 0) +
        s_sign * u tₙ * (σ₃ * c₃ ^ 2))
    (hy₃3 : iteratedDeriv 3 y₃ 0 =
      3 * (a₃₂ * iteratedDeriv 2 (fun h ↦ f (tₙ + c₂ * h) (y₂ h)) 0) +
        3 * (c₃ * f tₙ (u tₙ)) * (σ₃ * c₃ ^ 2))
    (hstep : ∀ h : ℝ, h ≠ 0 → (stepVal h - u tₙ) / h =
      b₁ * f tₙ (u tₙ) + b₂ * f (tₙ + c₂ * h) (y₂ h) + b₃ * f (tₙ + c₃ * h) (y₃ h)) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(u (tₙ + h) - u tₙ) / h - (stepVal h - u tₙ) / h| ≤ C * h ^ 4 ∧
        |stepVal h - u (tₙ + h)| ≤ C * h ^ 5 := by
  dsimp only at hcubic
  let F := Function.uncurry f; let z := (tₙ, u tₙ); let f₀ := f tₙ (u tₙ)
  let ft := fderiv ℝ F z (1, 0); let fu := fderiv ℝ F z (0, 1)
  let ftt := fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)
  let ftu := fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1)
  let fuu := fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)
  let fttt := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (1, 0)
  let fttu := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (0, 1)
  let ftuu := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (0, 1) (0, 1)
  let fuuu := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (0, 1) (0, 1)
  let u₂ := ft + f₀ * fu; let u₃ := (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) + fu * u₂
  let u₄ := (fttt + 3 * f₀ * fttu + 3 * f₀ ^ 2 * ftuu + f₀ ^ 3 * fuuu) +
    3 * u₂ * (ftu + f₀ * fuu) + fu * u₃
  obtain ⟨_, hu0, hu1, hu2, hu3, hu4⟩ := ode_derivs
    (hf.of_le (by norm_num)) (hu.of_le (by norm_num)) hu_ode
  have hu5 : ContDiffAt ℝ 5 (fun h ↦ u (tₙ + h)) 0 :=
    (show ContDiffAt ℝ 5 u (tₙ + 0) by simpa using hu).comp 0 (contDiffAt_const.add contDiffAt_id)
  obtain ⟨h₁, hh₁, C₁, _, hrem₁⟩ := taylor_bound4 hu5 hu0 hu1 hu2 hu3 hu4
  obtain ⟨hk₂1, hk₂2, h₂, hh₂, C₂, _, hrem₂⟩ :=
    stage_taylor3 hf hy₂_sm hy₂0 hy₂1 hy₂2 hy₂3 (c := c₂)
  simp only [Function.uncurry_apply_pair] at hk₂1 hk₂2
  rw [hk₂1] at hy₃2; rw [hk₂2] at hy₃3
  obtain ⟨_, _, h₃, hh₃, C₃, _, hrem₃⟩ := stage_taylor3 hf hy₃_sm hy₃0 hy₃1 hy₃2 hy₃3 (c := c₃)
  refine ⟨min h₁ (min h₂ h₃), lt_min hh₁ (lt_min hh₂ hh₃),
    C₁ + |b₂| * C₂ + |b₃| * C₃, by positivity, fun h hh ↦ ?_⟩
  have hR₁ := hrem₁ h ⟨hh.1.le, hh.2.trans (min_le_left _ _)⟩
  have hR₂ := hrem₂ h ⟨hh.1.le, hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hR₃ := hrem₃ h ⟨hh.1.le, hh.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  simp only [hnc₂] at hR₂ hR₃
  have hid := rk3_poly_id_zero_gen (h := h) (uₙ := u tₙ) (f₀ := f₀) (ft := ft) (fu := fu)
    (ftt := ftt) (ftu := ftu) (fuu := fuu) (fttt := fttt) (fttu := fttu) (ftuu := ftuu)
    (fuuu := fuuu) (s_sign := s_sign) hh.1.ne' hb h1 h2 h3
    ((mqRK3ShapeCoupling_def _ _ _ _ _ _).mp hcoup) hcubic
  have hR₂' : |f (tₙ + c₂ * h) (y₂ h) -
      (f₀ + h * (c₂ * (ft + f₀ * fu)) +
        2⁻¹ * h ^ 2 * (c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) +
          s_sign * u tₙ * (σ₂ * c₂ ^ 2) * fu) +
        (6 : ℝ)⁻¹ * h ^ 3 * (c₂ ^ 3 * (fttt + 3 * f₀ * fttu + 3 * f₀ ^ 2 * ftuu + f₀ ^ 3 * fuuu) +
          3 * c₂ * (s_sign * u tₙ * (σ₂ * c₂ ^ 2)) * (ftu + f₀ * fuu) +
          3 * (c₂ * f₀) * (σ₂ * c₂ ^ 2) * fu))| ≤ C₂ * h ^ 4 := by
    refine hR₂.trans_eq' (congrArg abs ?_)
    have heq : f tₙ (u tₙ) + h * (c₂ * ft + c₂ * f₀ * fu) +
          2⁻¹ * h ^ 2 * (c₂ ^ 2 * ftt + 2 * c₂ * (c₂ * f₀) * ftu + (c₂ * f₀) ^ 2 * fuu +
            s_sign * u tₙ * (σ₂ * c₂ ^ 2) * fu) +
          6⁻¹ * h ^ 3 * (c₂ ^ 3 * fttt + 3 * c₂ ^ 2 * (c₂ * f₀) * fttu +
            3 * c₂ * (c₂ * f₀) ^ 2 * ftuu + (c₂ * f₀) ^ 3 * fuuu +
            3 * c₂ * (s_sign * u tₙ * (σ₂ * c₂ ^ 2)) * ftu +
            3 * (c₂ * f₀) * (s_sign * u tₙ * (σ₂ * c₂ ^ 2)) * fuu +
            3 * (c₂ * f₀) * (σ₂ * c₂ ^ 2) * fu) =
        f₀ + h * (c₂ * (ft + f₀ * fu)) +
          2⁻¹ * h ^ 2 * (c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) +
            s_sign * u tₙ * (σ₂ * c₂ ^ 2) * fu) +
          (6 : ℝ)⁻¹ * h ^ 3 * (c₂ ^ 3 * (fttt + 3 * f₀ * fttu + 3 * f₀ ^ 2 * ftuu + f₀ ^ 3 * fuuu) +
            3 * c₂ * (s_sign * u tₙ * (σ₂ * c₂ ^ 2)) * (ftu + f₀ * fuu) +
            3 * (c₂ * f₀) * (σ₂ * c₂ ^ 2) * fu) := by
      dsimp [f₀]; ring
    exact congrArg (f (tₙ + c₂ * h) (y₂ h) - ·) heq
  have hR₃' : |f (tₙ + c₃ * h) (y₃ h) -
      (f₀ + h * (c₃ * (ft + f₀ * fu)) +
        2⁻¹ * h ^ 2 * (c₃ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) +
          (2 * a₃₂ * (c₂ * (ft + f₀ * fu)) + s_sign * u tₙ * (σ₃ * c₃ ^ 2)) * fu) +
        (6 : ℝ)⁻¹ * h ^ 3 * (c₃ ^ 3 * (fttt + 3 * f₀ * fttu + 3 * f₀ ^ 2 * ftuu + f₀ ^ 3 * fuuu) +
          3 * c₃ * (2 * a₃₂ * (c₂ * (ft + f₀ * fu)) + s_sign * u tₙ * (σ₃ * c₃ ^ 2)) *
            (ftu + f₀ * fuu) +
          (3 * a₃₂ * (c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) +
              s_sign * u tₙ * (σ₂ * c₂ ^ 2) * fu) +
            3 * (c₃ * f₀) * (σ₃ * c₃ ^ 2)) * fu))| ≤ C₃ * h ^ 4 := by
    refine hR₃.trans_eq' (congrArg abs ?_)
    have heq : f tₙ (u tₙ) + h * (c₃ * ft + c₃ * f₀ * fu) +
          2⁻¹ * h ^ 2 * (c₃ ^ 2 * ftt + 2 * c₃ * (c₃ * f₀) * ftu + (c₃ * f₀) ^ 2 * fuu +
            (2 * (a₃₂ * (c₂ * ft + c₂ * f₀ * fu)) + s_sign * u tₙ * (σ₃ * c₃ ^ 2)) * fu) +
          6⁻¹ * h ^ 3 * (c₃ ^ 3 * fttt + 3 * c₃ ^ 2 * (c₃ * f₀) * fttu +
            3 * c₃ * (c₃ * f₀) ^ 2 * ftuu + (c₃ * f₀) ^ 3 * fuuu +
            3 * c₃ * (2 * (a₃₂ * (c₂ * ft + c₂ * f₀ * fu)) + s_sign * u tₙ * (σ₃ * c₃ ^ 2)) * ftu +
            3 * (c₃ * f₀) * (2 * (a₃₂ * (c₂ * ft + c₂ * f₀ * fu)) +
              s_sign * u tₙ * (σ₃ * c₃ ^ 2)) * fuu +
            (3 * (a₃₂ * (c₂ ^ 2 * ftt + 2 * c₂ * (c₂ * f₀) * ftu + (c₂ * f₀) ^ 2 * fuu +
              s_sign * u tₙ * (σ₂ * c₂ ^ 2) * fu)) + 3 * (c₃ * f₀) * (σ₃ * c₃ ^ 2)) * fu) =
        f₀ + h * (c₃ * (ft + f₀ * fu)) +
          2⁻¹ * h ^ 2 * (c₃ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) +
            (2 * a₃₂ * (c₂ * (ft + f₀ * fu)) + s_sign * u tₙ * (σ₃ * c₃ ^ 2)) * fu) +
          (6 : ℝ)⁻¹ * h ^ 3 * (c₃ ^ 3 * (fttt + 3 * f₀ * fttu + 3 * f₀ ^ 2 * ftuu + f₀ ^ 3 * fuuu) +
            3 * c₃ * (2 * a₃₂ * (c₂ * (ft + f₀ * fu)) + s_sign * u tₙ * (σ₃ * c₃ ^ 2)) *
              (ftu + f₀ * fuu) +
            (3 * a₃₂ * (c₂ ^ 2 * (ftt + 2 * f₀ * ftu + f₀ ^ 2 * fuu) +
                s_sign * u tₙ * (σ₂ * c₂ ^ 2) * fu) +
              3 * (c₃ * f₀) * (σ₃ * c₃ ^ 2)) * fu) := by
      dsimp [f₀]; ring
    exact congrArg (f (tₙ + c₃ * h) (y₃ h) - ·) heq
  have hres := res_bound3 hh.1 (hstep h hh.1.ne') (by dsimp only at hid; exact hid) hR₁ hR₂' hR₃'
  exact ⟨hres, step_error_of_res_le hh.1 hres⟩

/-- **Fourth-order local truncation error for MQ-RK3**: for a $C^5$ solution $u$ of
$u'(t) = f(t, u(t))$ with $f \in C^4$, under node consistency, third-order Butcher conditions,
`mqRK3ShapeCoupling`, and `mqRK3CubicAnnihilation`, the truncation residual is $\mathcal{O}(h^4)$
and the step error is $\mathcal{O}(h^5)$ for small $h > 0$. -/
theorem norm_mqRK3Step_local_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {tₙ : ℝ}
    (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ : ℝ)
    (hf : ContDiffAt ℝ 4 (Function.uncurry f) (tₙ, u tₙ)) (hu : ContDiffAt ℝ 5 u tₙ)
    (hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt u (f s (u s)) s)
    (hnc₂ : a₂₁ = c₂) (hnc₃ : a₃₁ + a₃₂ = c₃) (hb : b₁ + b₂ + b₃ = 1)
    (h1 : b₂ * c₂ + b₃ * c₃ = 1 / 2) (h2 : b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2 = 1 / 3)
    (h3 : a₃₂ * b₃ * c₂ = 1 / 6) (hcoup : mqRK3ShapeCoupling b₂ b₃ c₂ c₃ σ₂ σ₃)
    (hann : let F := Function.uncurry f; let z := (tₙ, u tₙ)
      mqRK3CubicAnnihilation a₃₂ b₂ b₃ c₂ c₃ σ₂ σ₃ (f tₙ (u tₙ))
        (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1))
        (fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)) (fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1))
        (fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (1, 0))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (0, 1))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (0, 1) (0, 1))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (0, 1) (0, 1)) (u tₙ)) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(u (tₙ + h) - u tₙ) / h -
          (mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ tₙ h (u tₙ) - u tₙ) / h| ≤ C * h ^ 4 ∧
        |mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ tₙ h (u tₙ) - u (tₙ + h)| ≤ C * h ^ 5 := by
  let F := Function.uncurry f; let f₀ := f tₙ (u tₙ)
  let y₂ : ℝ → ℝ := fun h ↦ (u tₙ + h * (a₂₁ * f₀)) * mqRadialFactor σ₂ c₂ h
  let q₃ : ℝ → ℝ := fun h ↦ a₃₁ * f₀ + a₃₂ * f (tₙ + c₂ * h) (y₂ h)
  let y₃ : ℝ → ℝ := fun h ↦ (u tₙ + h * q₃ h) * mqRadialFactor σ₃ c₃ h
  obtain ⟨hy₂_sm, hy₂0, hy₂1, hy₂2, hy₂3⟩ :=
    mq_stage_derivs (u tₙ) σ₂ c₂ (contDiffAt_const : ContDiffAt ℝ 4 (fun _ : ℝ ↦ a₂₁ * f₀) 0)
  change ContDiffAt ℝ 4 y₂ 0 at hy₂_sm
  change y₂ 0 = u tₙ at hy₂0
  change iteratedDeriv 1 y₂ 0 = a₂₁ * f₀ at hy₂1
  change iteratedDeriv 2 y₂ 0 =
    2 * iteratedDeriv 1 (fun _ : ℝ ↦ a₂₁ * f₀) 0 + u tₙ * (σ₂ * c₂ ^ 2) at hy₂2
  change iteratedDeriv 3 y₂ 0 =
    3 * iteratedDeriv 2 (fun _ : ℝ ↦ a₂₁ * f₀) 0 + 3 * (a₂₁ * f₀) * (σ₂ * c₂ ^ 2) at hy₂3
  simp only [iteratedDeriv_const, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    ite_false, mul_zero, zero_add] at hy₂2 hy₂3
  have hk₂_sm : ContDiffAt ℝ 4 (fun h ↦ F (tₙ + c₂ * h, y₂ h)) 0 :=
    ContDiffAt.comp (g := F) (0 : ℝ) (by simpa only [mul_zero, add_zero, hy₂0] using hf)
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).prodMk hy₂_sm :
        ContDiffAt ℝ 4 (fun h ↦ (tₙ + c₂ * h, y₂ h)) 0)
  change ContDiffAt ℝ 4 (fun h ↦ f (tₙ + c₂ * h) (y₂ h)) 0 at hk₂_sm
  have hq₃_sm : ContDiffAt ℝ 4 q₃ 0 := contDiffAt_const.add (contDiffAt_const.mul hk₂_sm)
  have hq₃0 : q₃ 0 = c₃ * f₀ := by
    rw [show q₃ 0 = a₃₁ * f₀ + a₃₂ * f (tₙ + c₂ * 0) (y₂ 0) from rfl, mul_zero, add_zero, hy₂0,
      ← hnc₃]; ring
  have hq₃1 : iteratedDeriv 1 q₃ 0 = a₃₂ * iteratedDeriv 1 (fun h ↦ f (tₙ + c₂ * h) (y₂ h)) 0 := by
    rw [show q₃ = fun h ↦ a₃₁ * f₀ + a₃₂ * f (tₙ + c₂ * h) (y₂ h) from rfl,
      iteratedDeriv_const_add (by decide), iteratedDeriv_const_mul a₃₂ (hk₂_sm.of_le (by norm_num))]
  have hq₃2 : iteratedDeriv 2 q₃ 0 = a₃₂ * iteratedDeriv 2 (fun h ↦ f (tₙ + c₂ * h) (y₂ h)) 0 := by
    rw [show q₃ = fun h ↦ a₃₁ * f₀ + a₃₂ * f (tₙ + c₂ * h) (y₂ h) from rfl,
      iteratedDeriv_const_add (by decide), iteratedDeriv_const_mul a₃₂ (hk₂_sm.of_le (by norm_num))]
  obtain ⟨hy₃_sm, hy₃0, hy₃1, hy₃2, hy₃3⟩ := mq_stage_derivs (u tₙ) σ₃ c₃ hq₃_sm
  change ContDiffAt ℝ 4 y₃ 0 at hy₃_sm
  change y₃ 0 = u tₙ at hy₃0
  change iteratedDeriv 1 y₃ 0 = q₃ 0 at hy₃1
  change iteratedDeriv 2 y₃ 0 = 2 * iteratedDeriv 1 q₃ 0 + u tₙ * (σ₃ * c₃ ^ 2) at hy₃2
  change iteratedDeriv 3 y₃ 0 =
    3 * iteratedDeriv 2 q₃ 0 + 3 * q₃ 0 * (σ₃ * c₃ ^ 2) at hy₃3
  rw [hq₃0] at hy₃1 hy₃3; rw [hq₃1] at hy₃2; rw [hq₃2] at hy₃3
  rw [mqRK3CubicAnnihilation_def] at hann
  refine rbfRK3_local_error_core a₂₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ 1
    (fun h ↦ mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ tₙ h (u tₙ)) y₂ y₃
    hf hu hu_ode hnc₂ hb h1 h2 h3 hcoup ?_ hy₂_sm hy₂0 hy₂1 ?_ ?_
    hy₃_sm hy₃0 hy₃1 ?_ ?_ ?_
  · simpa only [one_mul, mul_one] using hann
  · simpa only [one_mul] using hy₂2
  · exact hy₂3
  · simpa only [one_mul] using hy₃2
  · exact hy₃3
  · intro h hh
    rw [mqRK3Step_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ hh]
    have hy₂_eq : (u tₙ + h * a₂₁ * f tₙ (u tₙ)) * mqRadialFactor σ₂ c₂ h = y₂ h := by
      dsimp [y₂, f₀]; ring
    have hy₃_eq : (u tₙ + h * (a₃₁ * f tₙ (u tₙ) + a₃₂ * f (tₙ + c₂ * h) (y₂ h))) *
        mqRadialFactor σ₃ c₃ h = y₃ h := by dsimp [y₃, q₃, f₀]
    rw [hy₂_eq, hy₃_eq]

/-- **Fourth-order local truncation error for IMQ-RK3**: for a $C^5$ solution $u$ of
$u'(t) = f(t, u(t))$ with $f \in C^4$, under node consistency, third-order Butcher conditions,
`mqRK3ShapeCoupling`, and `imqRK3CubicAnnihilation`, the truncation residual is $\mathcal{O}(h^4)$
and the step error is $\mathcal{O}(h^5)$ for small $h > 0$. -/
theorem norm_imqRK3Step_local_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {tₙ : ℝ}
    (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ : ℝ)
    (hf : ContDiffAt ℝ 4 (Function.uncurry f) (tₙ, u tₙ)) (hu : ContDiffAt ℝ 5 u tₙ)
    (hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt u (f s (u s)) s)
    (hnc₂ : a₂₁ = c₂) (hnc₃ : a₃₁ + a₃₂ = c₃) (hb : b₁ + b₂ + b₃ = 1)
    (h1 : b₂ * c₂ + b₃ * c₃ = 1 / 2) (h2 : b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2 = 1 / 3)
    (h3 : a₃₂ * b₃ * c₂ = 1 / 6) (hcoup : mqRK3ShapeCoupling b₂ b₃ c₂ c₃ σ₂ σ₃)
    (hann : let F := Function.uncurry f; let z := (tₙ, u tₙ)
      imqRK3CubicAnnihilation a₃₂ b₂ b₃ c₂ c₃ σ₂ σ₃ (f tₙ (u tₙ))
        (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1))
        (fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)) (fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1))
        (fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (1, 0))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (0, 1))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (0, 1) (0, 1))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (0, 1) (0, 1)) (u tₙ)) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(u (tₙ + h) - u tₙ) / h -
          (imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ tₙ h (u tₙ) - u tₙ) / h| ≤ C * h ^ 4 ∧
        |imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ tₙ h (u tₙ) - u (tₙ + h)| ≤ C * h ^ 5 := by
  let F := Function.uncurry f; let f₀ := f tₙ (u tₙ)
  let y₂ : ℝ → ℝ := fun h ↦ mqRadialFactor σ₂ c₂ h * h * (a₂₁ * f₀) + u tₙ / mqRadialFactor σ₂ c₂ h
  let q₃ : ℝ → ℝ := fun h ↦ a₃₁ * f₀ + a₃₂ * f (tₙ + c₂ * h) (y₂ h)
  let y₃ : ℝ → ℝ := fun h ↦ mqRadialFactor σ₃ c₃ h * h * q₃ h + u tₙ / mqRadialFactor σ₃ c₃ h
  obtain ⟨hy₂_sm, hy₂0, hy₂1, hy₂2, hy₂3⟩ :=
    imq_stage_derivs (u tₙ) σ₂ c₂ (contDiffAt_const : ContDiffAt ℝ 4 (fun _ : ℝ ↦ a₂₁ * f₀) 0)
  change ContDiffAt ℝ 4 y₂ 0 at hy₂_sm
  change y₂ 0 = u tₙ at hy₂0
  change iteratedDeriv 1 y₂ 0 = a₂₁ * f₀ at hy₂1
  change iteratedDeriv 2 y₂ 0 =
    2 * iteratedDeriv 1 (fun _ : ℝ ↦ a₂₁ * f₀) 0 - u tₙ * (σ₂ * c₂ ^ 2) at hy₂2
  change iteratedDeriv 3 y₂ 0 =
    3 * iteratedDeriv 2 (fun _ : ℝ ↦ a₂₁ * f₀) 0 + 3 * (a₂₁ * f₀) * (σ₂ * c₂ ^ 2) at hy₂3
  simp only [iteratedDeriv_const, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    ite_false, mul_zero, zero_sub, zero_add] at hy₂2 hy₂3
  have hk₂_sm : ContDiffAt ℝ 4 (fun h ↦ F (tₙ + c₂ * h, y₂ h)) 0 :=
    ContDiffAt.comp (g := F) (0 : ℝ) (by simpa only [mul_zero, add_zero, hy₂0] using hf)
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).prodMk hy₂_sm :
        ContDiffAt ℝ 4 (fun h ↦ (tₙ + c₂ * h, y₂ h)) 0)
  change ContDiffAt ℝ 4 (fun h ↦ f (tₙ + c₂ * h) (y₂ h)) 0 at hk₂_sm
  have hq₃_sm : ContDiffAt ℝ 4 q₃ 0 := contDiffAt_const.add (contDiffAt_const.mul hk₂_sm)
  have hq₃0 : q₃ 0 = c₃ * f₀ := by
    rw [show q₃ 0 = a₃₁ * f₀ + a₃₂ * f (tₙ + c₂ * 0) (y₂ 0) from rfl, mul_zero, add_zero, hy₂0,
      ← hnc₃]; ring
  have hq₃1 : iteratedDeriv 1 q₃ 0 = a₃₂ * iteratedDeriv 1 (fun h ↦ f (tₙ + c₂ * h) (y₂ h)) 0 := by
    rw [show q₃ = fun h ↦ a₃₁ * f₀ + a₃₂ * f (tₙ + c₂ * h) (y₂ h) from rfl,
      iteratedDeriv_const_add (by decide), iteratedDeriv_const_mul a₃₂ (hk₂_sm.of_le (by norm_num))]
  have hq₃2 : iteratedDeriv 2 q₃ 0 = a₃₂ * iteratedDeriv 2 (fun h ↦ f (tₙ + c₂ * h) (y₂ h)) 0 := by
    rw [show q₃ = fun h ↦ a₃₁ * f₀ + a₃₂ * f (tₙ + c₂ * h) (y₂ h) from rfl,
      iteratedDeriv_const_add (by decide), iteratedDeriv_const_mul a₃₂ (hk₂_sm.of_le (by norm_num))]
  obtain ⟨hy₃_sm, hy₃0, hy₃1, hy₃2, hy₃3⟩ := imq_stage_derivs (u tₙ) σ₃ c₃ hq₃_sm
  change ContDiffAt ℝ 4 y₃ 0 at hy₃_sm
  change y₃ 0 = u tₙ at hy₃0
  change iteratedDeriv 1 y₃ 0 = q₃ 0 at hy₃1
  change iteratedDeriv 2 y₃ 0 = 2 * iteratedDeriv 1 q₃ 0 - u tₙ * (σ₃ * c₃ ^ 2) at hy₃2
  change iteratedDeriv 3 y₃ 0 =
    3 * iteratedDeriv 2 q₃ 0 + 3 * q₃ 0 * (σ₃ * c₃ ^ 2) at hy₃3
  rw [hq₃0] at hy₃1 hy₃3; rw [hq₃1] at hy₃2; rw [hq₃2] at hy₃3
  rw [imqRK3CubicAnnihilation_def] at hann
  refine rbfRK3_local_error_core a₂₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ (-1)
    (fun h ↦ imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ tₙ h (u tₙ)) y₂ y₃
    hf hu hu_ode hnc₂ hb h1 h2 h3 hcoup ?_ hy₂_sm hy₂0 hy₂1 ?_ ?_
    hy₃_sm hy₃0 hy₃1 ?_ ?_ ?_
  · dsimp only; exact Eq.mpr (congrArg (· = 0) (by ring)) hann
  · rw [hy₂2]; ring
  · exact hy₂3
  · rw [hy₃2]; ring
  · exact hy₃3
  · intro h hh
    rw [imqRK3Step_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ hh]
    have hy₂_eq : mqRadialFactor σ₂ c₂ h * h * a₂₁ * f tₙ (u tₙ) +
        u tₙ / mqRadialFactor σ₂ c₂ h = y₂ h := by dsimp [y₂, f₀]; ring
    have hy₃_eq : mqRadialFactor σ₃ c₃ h * h *
        (a₃₁ * f tₙ (u tₙ) + a₃₂ * f (tₙ + c₂ * h) (y₂ h)) +
        u tₙ / mqRadialFactor σ₃ c₃ h = y₃ h := by dsimp [y₃, q₃, f₀]
    rw [hy₂_eq, hy₃_eq]

/-- **Fourth-order local truncation error for MQ-RK3 Case I**. -/
theorem norm_mqRK3Step_caseI_local_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {tₙ : ℝ}
    (hf : ContDiffAt ℝ 4 (Function.uncurry f) (tₙ, u tₙ)) (hu : ContDiffAt ℝ 5 u tₙ)
    (hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt u (f s (u s)) s)
    (hden : let F := Function.uncurry f; let z := (tₙ, u tₙ)
      u tₙ * f tₙ (u tₙ) * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1) -
        2 * u tₙ * fderiv ℝ F z (0, 1) ^ 2 +
        u tₙ * fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) +
        f tₙ (u tₙ) * fderiv ℝ F z (0, 1) ≠ 0) :
    let F := Function.uncurry f; let z := (tₙ, u tₙ)
    let σ₂ := mqRK3OptimalShapeI (f tₙ (u tₙ)) (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1))
      (fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)) (fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1))
      (fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)) (u tₙ)
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(u (tₙ + h) - u tₙ) / h -
          (mqRK3Step f (1 / 3) (-5 / 12) (5 / 4) (1 / 10) (1 / 2) (2 / 5) (1 / 3) (5 / 6)
            σ₂ (-(1 / 5) * σ₂) tₙ h (u tₙ) - u tₙ) / h| ≤ C * h ^ 4 ∧
        |mqRK3Step f (1 / 3) (-5 / 12) (5 / 4) (1 / 10) (1 / 2) (2 / 5) (1 / 3) (5 / 6)
            σ₂ (-(1 / 5) * σ₂) tₙ h (u tₙ) - u (tₙ + h)| ≤ C * h ^ 5 :=
  norm_mqRK3Step_local_error_le (1 / 3) (-5 / 12) (5 / 4) (1 / 10) (1 / 2) (2 / 5) (1 / 3) (5 / 6)
    _ _ hf hu hu_ode rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mqRK3ShapeCoupling_caseI _) (mqRK3CubicAnnihilation_caseI _ _ _ _ _ _ _ _ _ _ _ hden)

/-- **Fourth-order local truncation error for MQ-RK3 Case II**. -/
theorem norm_mqRK3Step_caseII_local_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {tₙ : ℝ}
    (hf : ContDiffAt ℝ 4 (Function.uncurry f) (tₙ, u tₙ)) (hu : ContDiffAt ℝ 5 u tₙ)
    (hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt u (f s (u s)) s)
    (hden : let F := Function.uncurry f; let z := (tₙ, u tₙ)
      u tₙ * f tₙ (u tₙ) * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1) +
        2 * u tₙ * fderiv ℝ F z (0, 1) ^ 2 +
        u tₙ * fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) +
        f tₙ (u tₙ) * fderiv ℝ F z (0, 1) ≠ 0) :
    let F := Function.uncurry f; let z := (tₙ, u tₙ)
    let σ₂ := mqRK3OptimalShapeII (f tₙ (u tₙ)) (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1))
      (fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)) (fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1))
      (fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)) (u tₙ)
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(u (tₙ + h) - u tₙ) / h -
          (mqRK3Step f 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6) (2 / 3) 1 (1 / 2)
            σ₂ (-σ₂) tₙ h (u tₙ) - u tₙ) / h| ≤ C * h ^ 4 ∧
        |mqRK3Step f 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6) (2 / 3) 1 (1 / 2)
            σ₂ (-σ₂) tₙ h (u tₙ) - u (tₙ + h)| ≤ C * h ^ 5 :=
  norm_mqRK3Step_local_error_le 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6) (2 / 3) 1 (1 / 2)
    _ _ hf hu hu_ode rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mqRK3ShapeCoupling_caseII _) (mqRK3CubicAnnihilation_caseII _ _ _ _ _ _ _ _ _ _ _ hden)

/-- **Fourth-order local truncation error for MQ-RK3 Case III**. -/
theorem norm_mqRK3Step_caseIII_local_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {tₙ : ℝ}
    (hf : ContDiffAt ℝ 4 (Function.uncurry f) (tₙ, u tₙ)) (hu : ContDiffAt ℝ 5 u tₙ)
    (hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt u (f s (u s)) s)
    (hden : let F := Function.uncurry f; let z := (tₙ, u tₙ)
      u tₙ * f tₙ (u tₙ) * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1) -
        4 * u tₙ * fderiv ℝ F z (0, 1) ^ 2 +
        u tₙ * fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) +
        f tₙ (u tₙ) * fderiv ℝ F z (0, 1) ≠ 0) :
    let F := Function.uncurry f; let z := (tₙ, u tₙ)
    let σ₂ := mqRK3OptimalShapeIII (f tₙ (u tₙ)) (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1))
      (fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1)) (fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (1, 0))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (0, 1))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (0, 1) (0, 1))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (0, 1) (0, 1)) (u tₙ)
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(u (tₙ + h) - u tₙ) / h -
          (mqRK3Step f (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9) (1 / 2) (3 / 4)
            σ₂ (-(1 / 3) * σ₂) tₙ h (u tₙ) - u tₙ) / h| ≤ C * h ^ 4 ∧
        |mqRK3Step f (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9) (1 / 2) (3 / 4)
            σ₂ (-(1 / 3) * σ₂) tₙ h (u tₙ) - u (tₙ + h)| ≤ C * h ^ 5 :=
  norm_mqRK3Step_local_error_le (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9) (1 / 2) (3 / 4)
    _ _ hf hu hu_ode rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mqRK3ShapeCoupling_caseIII _) (mqRK3CubicAnnihilation_caseIII _ _ _ _ _ _ _ _ _ _ _ hden)

/-- **Fourth-order local truncation error for IMQ-RK3 Case I (Kutta tableau)**. -/
theorem norm_imqRK3Step_caseI_local_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {tₙ : ℝ}
    (hf : ContDiffAt ℝ 4 (Function.uncurry f) (tₙ, u tₙ)) (hu : ContDiffAt ℝ 5 u tₙ)
    (hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt u (f s (u s)) s)
    (hden : let F := Function.uncurry f; let z := (tₙ, u tₙ)
      u tₙ * f tₙ (u tₙ) * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1) -
        u tₙ * fderiv ℝ F z (0, 1) ^ 2 +
        u tₙ * fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) -
        f tₙ (u tₙ) * fderiv ℝ F z (0, 1) ≠ 0) :
    let F := Function.uncurry f; let z := (tₙ, u tₙ)
    let σ₂ := imqRK3OptimalShapeI (f tₙ (u tₙ)) (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1))
      (fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1)) (fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)) (u tₙ)
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(u (tₙ + h) - u tₙ) / h -
          (imqRK3Step f (1 / 2) (-1) 2 (1 / 6) (2 / 3) (1 / 6) (1 / 2) 1
            σ₂ (-σ₂) tₙ h (u tₙ) - u tₙ) / h| ≤ C * h ^ 4 ∧
        |imqRK3Step f (1 / 2) (-1) 2 (1 / 6) (2 / 3) (1 / 6) (1 / 2) 1
            σ₂ (-σ₂) tₙ h (u tₙ) - u (tₙ + h)| ≤ C * h ^ 5 :=
  norm_imqRK3Step_local_error_le (1 / 2) (-1) 2 (1 / 6) (2 / 3) (1 / 6) (1 / 2) 1
    _ _ hf hu hu_ode rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (imqRK3ShapeCoupling_caseI _) (imqRK3CubicAnnihilation_caseI _ _ _ _ _ _ _ _ _ _ _ hden)

/-- **Fourth-order local truncation error for IMQ-RK3 Case II**. -/
theorem norm_imqRK3Step_caseII_local_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {tₙ : ℝ}
    (hf : ContDiffAt ℝ 4 (Function.uncurry f) (tₙ, u tₙ)) (hu : ContDiffAt ℝ 5 u tₙ)
    (hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt u (f s (u s)) s)
    (hden : let F := Function.uncurry f; let z := (tₙ, u tₙ)
      u tₙ * f tₙ (u tₙ) * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1) -
        2 * u tₙ * fderiv ℝ F z (0, 1) ^ 2 +
        u tₙ * fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) -
        f tₙ (u tₙ) * fderiv ℝ F z (0, 1) ≠ 0) :
    let F := Function.uncurry f; let z := (tₙ, u tₙ)
    let σ₂ := imqRK3OptimalShapeII (f tₙ (u tₙ)) (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1))
      (fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)) (fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1))
      (fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)) (u tₙ)
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(u (tₙ + h) - u tₙ) / h -
          (imqRK3Step f (1 / 3) (-5 / 12) (5 / 4) (1 / 10) (1 / 2) (2 / 5) (1 / 3) (5 / 6)
            σ₂ (-(1 / 5) * σ₂) tₙ h (u tₙ) - u tₙ) / h| ≤ C * h ^ 4 ∧
        |imqRK3Step f (1 / 3) (-5 / 12) (5 / 4) (1 / 10) (1 / 2) (2 / 5) (1 / 3) (5 / 6)
            σ₂ (-(1 / 5) * σ₂) tₙ h (u tₙ) - u (tₙ + h)| ≤ C * h ^ 5 :=
  norm_imqRK3Step_local_error_le (1 / 3) (-5 / 12) (5 / 4) (1 / 10) (1 / 2) (2 / 5) (1 / 3) (5 / 6)
    _ _ hf hu hu_ode rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mqRK3ShapeCoupling_caseI _) (imqRK3CubicAnnihilation_caseII _ _ _ _ _ _ _ _ _ _ _ hden)

/-- **Fourth-order local truncation error for IMQ-RK3 Case III**. -/
theorem norm_imqRK3Step_caseIII_local_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {tₙ : ℝ}
    (hf : ContDiffAt ℝ 4 (Function.uncurry f) (tₙ, u tₙ)) (hu : ContDiffAt ℝ 5 u tₙ)
    (hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt u (f s (u s)) s)
    (hden : let F := Function.uncurry f; let z := (tₙ, u tₙ)
      u tₙ * f tₙ (u tₙ) * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1) +
        2 * u tₙ * fderiv ℝ F z (0, 1) ^ 2 +
        u tₙ * fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) -
        f tₙ (u tₙ) * fderiv ℝ F z (0, 1) ≠ 0) :
    let F := Function.uncurry f; let z := (tₙ, u tₙ)
    let σ₂ := imqRK3OptimalShapeIII (f tₙ (u tₙ)) (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1))
      (fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)) (fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1))
      (fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)) (u tₙ)
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(u (tₙ + h) - u tₙ) / h -
          (imqRK3Step f 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6) (2 / 3) 1 (1 / 2)
            σ₂ (-σ₂) tₙ h (u tₙ) - u tₙ) / h| ≤ C * h ^ 4 ∧
        |imqRK3Step f 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6) (2 / 3) 1 (1 / 2)
            σ₂ (-σ₂) tₙ h (u tₙ) - u (tₙ + h)| ≤ C * h ^ 5 :=
  norm_imqRK3Step_local_error_le 1 (1 / 4) (1 / 4) (1 / 6) (1 / 6) (2 / 3) 1 (1 / 2)
    _ _ hf hu hu_ode rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mqRK3ShapeCoupling_caseII _) (imqRK3CubicAnnihilation_caseIII _ _ _ _ _ _ _ _ _ _ _ hden)

/-- **Fourth-order local truncation error for IMQ-RK3 Case IV (Ralston tableau)**. -/
theorem norm_imqRK3Step_caseIV_local_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {tₙ : ℝ}
    (hf : ContDiffAt ℝ 4 (Function.uncurry f) (tₙ, u tₙ)) (hu : ContDiffAt ℝ 5 u tₙ)
    (hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt u (f s (u s)) s)
    (hden : let F := Function.uncurry f; let z := (tₙ, u tₙ)
      u tₙ * f tₙ (u tₙ) * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1) -
        4 * u tₙ * fderiv ℝ F z (0, 1) ^ 2 +
        u tₙ * fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) -
        f tₙ (u tₙ) * fderiv ℝ F z (0, 1) ≠ 0) :
    let F := Function.uncurry f; let z := (tₙ, u tₙ)
    let σ₂ := imqRK3OptimalShapeIV (f tₙ (u tₙ)) (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1))
      (fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1)) (fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (1, 0))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (0, 1))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (0, 1) (0, 1))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (0, 1) (0, 1)) (u tₙ)
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(u (tₙ + h) - u tₙ) / h -
          (imqRK3Step f (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9) (1 / 2) (3 / 4)
            σ₂ (-(1 / 3) * σ₂) tₙ h (u tₙ) - u tₙ) / h| ≤ C * h ^ 4 ∧
        |imqRK3Step f (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9) (1 / 2) (3 / 4)
            σ₂ (-(1 / 3) * σ₂) tₙ h (u tₙ) - u (tₙ + h)| ≤ C * h ^ 5 :=
  norm_imqRK3Step_local_error_le (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9) (1 / 2) (3 / 4)
    _ _ hf hu hu_ode rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mqRK3ShapeCoupling_caseIII _) (imqRK3CubicAnnihilation_caseIV _ _ _ _ _ _ _ _ _ _ _ hden)

end ThreeStageLocalError

end Papers.arxiv_2507_14474
