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

public import Papers.arxiv_2507_14474.LocalTruncation
public import Papers.arxiv_2507_14474.UniformConvergence
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Numerical Examples (Section 6) and Joint Non-Vacuous Convergence Witnesses

Formalization of Section 6 of `IJCMmanuscript.tex`
(`arXiv:2507.14474v2`) under standard Lean axioms: analytical verification of Examples 6.1–6.3
(monotonicity, optimal shape-parameter formulas, and uniform bounds), componentwise system
extensions of MQ-RK2 and IMQ-RK2, analytical verification and printed-solution refutation for
Example 6.4, Duffing Hamiltonian conservation, exact-solution boundedness, RK2 linear-oscillator
instability for Example 6.5 (Figure 2), and joint non-vacuous instantiations of Theorems 4.1–4.4.

## Main declarations

- `example61RHS`, `example61Sol`, `example61OptimalShape`, `example61Sol_strictAntiOn`,
  `example61OptimalShape_eq`, `example61OptimalShape_bounds`, `example61_mqRK2_local_error_le`.
- `example62RHS`, `example62Sol`, `example62OptimalShape`, `example62OptimalShape_eq`,
  `example62OptimalShape_bounds`, `example62_mqRK2_local_error_le`.
- `example63RHS`, `example63Sol`, `example63_denom_pos`, `example63Sol_hasDerivAt`,
  `example63Sol_strictMonoOn`.
- `classicalRK2SystemStep`, `componentwiseMQRK2Step`, `componentwiseIMQRK2Step`,
  `componentwiseRKGridIterate`, `componentwiseMQRK2Step_zero_shape`,
  `componentwiseIMQRK2Step_zero_shape`, `componentwiseMQRK2Step_unit`,
  `componentwiseIMQRK2Step_unit`.
- `example64RHS`, `example64Sol`, `example64Sol_zero`, `example64Sol_hasDerivAt`,
  `example64RHS_lip`, `example64_printed_sol_ne`.
- `duffingRHS`, `duffingHamiltonian`, `duffingHamiltonian_const_of_ode`,
  `duffing_exact_bounded`, `duffing_k_zero_witness`, `duffing_rk2_linear_oscillator_unstable`,
  `example65_const_sn_not_sol`.
- `linearDecay_mqRK2_global_order_two`, `linearDecay_mqRK3_global_order_two`,
  `linearDecay_imqRK2_global_order_two`, `linearDecay_imqRK3_global_order_two`.

## Source correspondence

- `IJCMmanuscript.tex` (`arXiv:2507.14474v2`, Section 6,
  lines 1096–1386, and Figure 2 `\label{duff}`):
  - Example 6.1 (`L1098–1175`; RHS `L1101`, solution `L1107`).
  - Example 6.2 (`L1176–1251`; RHS `L1179`, solution `L1181`).
  - Example 6.3 (`L1252–1327`; RHS `L1255`, solution `L1259`).
  - Componentwise system extension (`L1329`) and Example 6.4 (`L1328–1371`; printed typo `L1341`).
  - Example 6.5 Duffing equation (`L1372–1386`) and Figure 2 `\label{duff}` (`rk2.eps`).
-/

public section

namespace Papers.arxiv_2507_14474

/-! ### Section 6: Analytical Benchmark ODEs (Examples 6.1, 6.2, and 6.3) -/

section NumericalExamples

open scoped ContDiff

/-- Right-hand side `f(t, u) = -u ^ 2` of Example 6.1 (`IJCMmanuscript.tex` line 1101). -/
def example61RHS (_ u : ℝ) : ℝ := -(u ^ 2)

/-- Exact solution `u(t) = 1 / (t + 1)` of Example 6.1 (`IJCMmanuscript.tex` line 1107). -/
noncomputable def example61Sol (t : ℝ) : ℝ := 1 / (t + 1)

/-- Optimal two-stage MQ-RK2 shape parameter `σ(t) = 2 / (t + 1) ^ 2` for Example 6.1. -/
noncomputable def example61OptimalShape (t : ℝ) : ℝ := 2 / (t + 1) ^ 2

/-- Initial condition `u(0) = 1` for Example 6.1. -/
@[simp, grind =] theorem example61Sol_zero : example61Sol 0 = 1 := by
  rw [example61Sol]; norm_num

/-- Positivity of `example61Sol t` for `t > -1`. -/
theorem example61Sol_pos {t : ℝ} (ht : -1 < t) : 0 < example61Sol t := by
  rw [example61Sol]; exact one_div_pos.mpr (by linarith)

/-- Exact solution `u(t) = 1 / (t + 1)` is strictly decreasing on `(-1, ∞)`
(`IJCMmanuscript.tex` line 1107). -/
theorem example61Sol_strictAntiOn : StrictAntiOn example61Sol (Set.Ioi (-1 : ℝ)) := by
  intro x hx y hy hxy
  rw [example61Sol, example61Sol]
  exact one_div_lt_one_div_of_lt (by linarith [Set.mem_Ioi.mp hx]) (by linarith)

/-- Exact ODE verification `du/dt = -u(t)^2` for Example 6.1 on `t > -1`. -/
theorem example61Sol_hasDerivAt {t : ℝ} (ht : -1 < t) :
    HasDerivAt example61Sol (example61RHS t (example61Sol t)) t := by
  have hne : t + 1 ≠ 0 := by linarith
  have hinv := ((hasDerivAt_id' t).add_const 1).inv hne
  have hval : -1 / (t + 1) ^ 2 = example61RHS t (example61Sol t) := by
    rw [example61RHS, example61Sol]; field_simp [hne]
  rw [← hval]
  exact (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    simp [example61Sol, one_div])).congr_deriv (by ring)

/-- Exact evaluation of `mqRK2OptimalShape` along `example61Sol`:
`σ(t) = (f_t + f f_u) / u = 2 / (t + 1) ^ 2`. -/
theorem example61OptimalShape_eq {t : ℝ} (ht : -1 < t) :
    let F := Function.uncurry example61RHS
    let z := (t, example61Sol t)
    mqRK2OptimalShape (example61RHS t (example61Sol t))
        (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1)) (example61Sol t) =
      example61OptimalShape t := by
  have hF_eq : Function.uncurry example61RHS = fun p : ℝ × ℝ ↦ -(p.2 ^ 2) := by
    ext p; rfl
  have hfd : HasFDerivAt (Function.uncurry example61RHS)
      ((-2 * example61Sol t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, example61Sol t) := by
    rw [hF_eq]
    refine ((hasFDerivAt_snd (p := (t, example61Sol t))).pow 2).neg.congr_fderiv ?_
    ext <;> simp
  intro F z; dsimp only [F, z]; rw [hfd.fderiv]
  have hsnd1 : ContinuousLinearMap.snd ℝ ℝ ℝ (1, 0) = 0 := rfl
  have hsnd0 : ContinuousLinearMap.snd ℝ ℝ ℝ (0, 1) = 1 := rfl
  have hsmul : ∀ (c : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (x : ℝ × ℝ), (c • L) x = c * L x := fun _ _ _ ↦ rfl
  rw [hsmul, hsmul, hsnd1, hsnd0, mul_zero, mul_one, mqRK2OptimalShape_def]
  simp only [example61RHS, example61Sol, example61OptimalShape]
  have hne : t + 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Uniform boundedness `0 ≤ example61OptimalShape t ≤ 2` on `t ∈ [0, 1]`. -/
theorem example61OptimalShape_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ example61OptimalShape t ∧ example61OptimalShape t ≤ 2 := by
  rw [example61OptimalShape]
  have hden : 1 ≤ (t + 1) ^ 2 := by nlinarith [ht.1]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Non-vacuous local third-order truncation instantiation (`O(h^3)` residual, `O(h^4)` step
error) for MQ-RK2 on Example 6.1 at any `tₙ > -1` using `example61OptimalShape tₙ`. -/
theorem example61_mqRK2_local_error_le {tₙ : ℝ} (htₙ : -1 < tₙ) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(example61Sol (tₙ + h) - example61Sol tₙ) / h -
          (mqRK2Step example61RHS (2 / 3) (1 / 4) (3 / 4) (2 / 3)
            (example61OptimalShape tₙ) tₙ h (example61Sol tₙ) - example61Sol tₙ) / h| ≤
          C * h ^ 3 ∧
        |mqRK2Step example61RHS (2 / 3) (1 / 4) (3 / 4) (2 / 3)
            (example61OptimalShape tₙ) tₙ h (example61Sol tₙ) - example61Sol (tₙ + h)| ≤
          C * h ^ 4 := by
  have hF_eq : Function.uncurry example61RHS = fun p : ℝ × ℝ ↦ -(p.2 ^ 2) := by ext p; rfl
  have hf_sm : ContDiffAt ℝ 3 (Function.uncurry example61RHS) (tₙ, example61Sol tₙ) := by
    rw [hF_eq]; exact ((contDiff_snd.pow 2).neg).contDiffAt
  have hu_sm : ContDiffAt ℝ 3 example61Sol tₙ := by
    have hne : tₙ + 1 ≠ 0 := by linarith
    change ContDiffAt ℝ 3 (fun x : ℝ ↦ (1 : ℝ) / (x + 1)) tₙ
    exact contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) hne
  have hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt example61Sol (example61RHS s (example61Sol s)) s :=
    Filter.Eventually.mono (Ioi_mem_nhds htₙ) fun _ hs ↦ example61Sol_hasDerivAt hs
  have hres := norm_mqRK2Step_local_error_le hf_sm hu_sm hu_ode (example61Sol_pos htₙ).ne'
  dsimp only at hres
  rwa [example61OptimalShape_eq htₙ] at hres

/-- Right-hand side `f(t, u) = -4 t ^ 3 u ^ 2` of Example 6.2 (`IJCMmanuscript.tex` line 1179). -/
def example62RHS (t u : ℝ) : ℝ := -4 * t ^ 3 * u ^ 2

/-- Exact solution `u(t) = 1 / (t ^ 4 + 1)` of Example 6.2 (`IJCMmanuscript.tex` line 1181). -/
noncomputable def example62Sol (t : ℝ) : ℝ := 1 / (t ^ 4 + 1)

/-- Optimal two-stage MQ-RK2 shape parameter `σ(t) = (20 t^6 - 12 t^2) / (t^4 + 1)^2` for
Example 6.2. -/
noncomputable def example62OptimalShape (t : ℝ) : ℝ := (20 * t ^ 6 - 12 * t ^ 2) / (t ^ 4 + 1) ^ 2

/-- Initial condition `u(-10) = 1 / 10001` for Example 6.2. -/
@[simp, grind =] theorem example62Sol_neg_ten : example62Sol (-10) = 1 / 10001 := by
  rw [example62Sol]; norm_num

/-- Positivity of `example62Sol t` for all `t : ℝ`. -/
theorem example62Sol_pos (t : ℝ) : 0 < example62Sol t := by
  rw [example62Sol]; positivity

/-- Exact ODE verification `du/dt = -4 t^3 u(t)^2` for Example 6.2 on all `t : ℝ`. -/
theorem example62Sol_hasDerivAt (t : ℝ) :
    HasDerivAt example62Sol (example62RHS t (example62Sol t)) t := by
  have hne : t ^ 4 + 1 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun s : ℝ ↦ s ^ 4 + 1) (4 * t ^ 3) t := by
    simpa using ((hasDerivAt_pow 4 t).add_const 1)
  have hinv := hinner.inv hne
  have hval : -(4 * t ^ 3) / (t ^ 4 + 1) ^ 2 = example62RHS t (example62Sol t) := by
    rw [example62RHS, example62Sol]; field_simp [hne]
  rw [← hval]
  exact hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    simp [example62Sol, one_div])

/-- Exact evaluation of `mqRK2OptimalShape` along `example62Sol`. -/
theorem example62OptimalShape_eq (t : ℝ) :
    let F := Function.uncurry example62RHS
    let z := (t, example62Sol t)
    mqRK2OptimalShape (example62RHS t (example62Sol t))
        (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1)) (example62Sol t) =
      example62OptimalShape t := by
  have hF_eq : Function.uncurry example62RHS = fun p : ℝ × ℝ ↦ -4 * p.1 ^ 3 * p.2 ^ 2 := by
    ext p; rfl
  have hfd : HasFDerivAt (Function.uncurry example62RHS)
      ((-12 * t ^ 2 * example62Sol t ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-8 * t ^ 3 * example62Sol t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, example62Sol t) := by
    rw [hF_eq]
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -4 * p.1 ^ 3)
        ((-12 * t ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, example62Sol t) := by
      refine (((hasFDerivAt_fst (p := (t, example62Sol t))).pow 3).const_mul (-4)).congr_fderiv
        ?_
      (ext <;> simp); ring
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2)
        ((2 * example62Sol t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, example62Sol t) := by
      refine ((hasFDerivAt_snd (p := (t, example62Sol t))).pow 2).congr_fderiv ?_
      ext <;> simp
    refine (h1.mul h2).congr_fderiv ?_
    ext <;> simp <;> ring
  intro F z; dsimp only [F, z]; rw [hfd.fderiv]
  have hfst1 : ContinuousLinearMap.fst ℝ ℝ ℝ (1, 0) = 1 := rfl
  have hfst0 : ContinuousLinearMap.fst ℝ ℝ ℝ (0, 1) = 0 := rfl
  have hsnd1 : ContinuousLinearMap.snd ℝ ℝ ℝ (1, 0) = 0 := rfl
  have hsnd0 : ContinuousLinearMap.snd ℝ ℝ ℝ (0, 1) = 1 := rfl
  have hsmul : ∀ (c : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (x : ℝ × ℝ), (c • L) x = c * L x := fun _ _ _ ↦ rfl
  have hadd : ∀ (L₁ L₂ : ℝ × ℝ →L[ℝ] ℝ) (x : ℝ × ℝ), (L₁ + L₂) x = L₁ x + L₂ x := fun _ _ _ ↦ rfl
  rw [hadd, hadd, hsmul, hsmul, hsmul, hsmul, hfst1, hfst0, hsnd1, hsnd0,
    mqRK2OptimalShape_def]
  simp only [example62RHS, example62Sol, example62OptimalShape]
  have hne : t ^ 4 + 1 ≠ 0 := by positivity
  field_simp [hne]; ring

/-- Uniform boundedness `|example62OptimalShape t| ≤ 32` for all `t : ℝ`. -/
theorem example62OptimalShape_bounds (t : ℝ) :
    |example62OptimalShape t| ≤ 32 := by
  rw [example62OptimalShape]
  have hden_pos : 0 < (t ^ 4 + 1) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hnum : |20 * t ^ 6 - 12 * t ^ 2| ≤ 20 * t ^ 6 + 12 * t ^ 2 := by
    calc |20 * t ^ 6 - 12 * t ^ 2| ≤ |20 * t ^ 6| + |12 * t ^ 2| := abs_sub _ _
      _ = 20 * t ^ 6 + 12 * t ^ 2 := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hpoly : 20 * t ^ 6 + 12 * t ^ 2 ≤ 32 * (t ^ 4 + 1) ^ 2 := by
    have hnonneg : 0 ≤ 2 * (t - 1) ^ 2 * (t + 1) ^ 2 * (5 * t ^ 4 + 3) +
        (22 * t ^ 8 + 48 * t ^ 4 + 26) := by positivity
    linarith
  exact hnum.trans hpoly

/-- Non-vacuous local third-order truncation instantiation (`O(h^3)` residual, `O(h^4)` step
error) for MQ-RK2 on Example 6.2 at any `tₙ : ℝ` using `example62OptimalShape tₙ`. -/
theorem example62_mqRK2_local_error_le (tₙ : ℝ) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      |(example62Sol (tₙ + h) - example62Sol tₙ) / h -
          (mqRK2Step example62RHS (2 / 3) (1 / 4) (3 / 4) (2 / 3)
            (example62OptimalShape tₙ) tₙ h (example62Sol tₙ) - example62Sol tₙ) / h| ≤
          C * h ^ 3 ∧
        |mqRK2Step example62RHS (2 / 3) (1 / 4) (3 / 4) (2 / 3)
            (example62OptimalShape tₙ) tₙ h (example62Sol tₙ) - example62Sol (tₙ + h)| ≤
          C * h ^ 4 := by
  have hF_eq : Function.uncurry example62RHS = fun p : ℝ × ℝ ↦ -4 * p.1 ^ 3 * p.2 ^ 2 := by
    ext p; rfl
  have hf_sm : ContDiffAt ℝ 3 (Function.uncurry example62RHS) (tₙ, example62Sol tₙ) := by
    rw [hF_eq]
    exact ((contDiff_const.mul (contDiff_fst.pow 3)).mul (contDiff_snd.pow 2)).contDiffAt
  have hu_sm : ContDiffAt ℝ 3 example62Sol tₙ := by
    have hne : tₙ ^ 4 + 1 ≠ 0 := by positivity
    change ContDiffAt ℝ 3 (fun x : ℝ ↦ (1 : ℝ) / (x ^ 4 + 1)) tₙ
    exact contDiffAt_const.div ((contDiffAt_id.pow 4).add contDiffAt_const) hne
  have hu_ode : ∀ᶠ s in nhds tₙ, HasDerivAt example62Sol (example62RHS s (example62Sol s)) s :=
    Filter.Eventually.of_forall example62Sol_hasDerivAt
  have hres := norm_mqRK2Step_local_error_le hf_sm hu_sm hu_ode (example62Sol_pos tₙ).ne'
  dsimp only at hres
  rwa [example62OptimalShape_eq tₙ] at hres

/-- Right-hand side `f(t, u) = (2 t ^ 2 - u) / (t ^ 2 u - t)` of Example 6.3
(`IJCMmanuscript.tex` line 1255). -/
noncomputable def example63RHS (t u : ℝ) : ℝ := (2 * t ^ 2 - u) / (t ^ 2 * u - t)

/-- Exact solution `u(t) = 1 / t + √(1 / t ^ 2 + 4 t - 4)` of Example 6.3
(`IJCMmanuscript.tex` line 1259). -/
noncomputable def example63Sol (t : ℝ) : ℝ := 1 / t + Real.sqrt (1 / t ^ 2 + 4 * t - 4)

/-- Initial condition `u(1) = 2` for Example 6.3. -/
@[simp, grind =] theorem example63Sol_one : example63Sol 1 = 2 := by
  rw [example63Sol]; norm_num

/-- Positivity of the ODE denominator `t ^ 2 * example63Sol t - t` on `t ∈ [1, 2]`. -/
theorem example63_denom_pos {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    0 < t ^ 2 * example63Sol t - t := by
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht.1
  have hg_pos : 0 < 1 / t ^ 2 + 4 * t - 4 := by
    have h1 : 0 < 1 / t ^ 2 := by positivity
    linarith [ht.1]
  rw [example63Sol]
  have hid : t ^ 2 * (1 / t + Real.sqrt (1 / t ^ 2 + 4 * t - 4)) - t =
      t ^ 2 * Real.sqrt (1 / t ^ 2 + 4 * t - 4) := by
    field_simp [ht_pos.ne']; ring
  rw [hid]
  exact mul_pos (sq_pos_of_pos ht_pos) (Real.sqrt_pos.mpr hg_pos)

/-- Exact ODE verification `du/dt = (2 t^2 - u) / (t^2 u - t)` for Example 6.3 on `[1, 2]`. -/
theorem example63Sol_hasDerivAt {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    HasDerivAt example63Sol (example63RHS t (example63Sol t)) t := by
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht.1
  have ht_ne : t ≠ 0 := ht_pos.ne'
  set g : ℝ → ℝ := fun s ↦ 1 / s ^ 2 + 4 * s - 4
  have hg_pos : 0 < g t := by
    dsimp only [g]
    have h1 : 0 < 1 / t ^ 2 := by positivity
    linarith [ht.1]
  have hs_pos : 0 < Real.sqrt (g t) := Real.sqrt_pos.mpr hg_pos
  have hs_ne : Real.sqrt (g t) ≠ 0 := hs_pos.ne'
  have hs_sq : Real.sqrt (g t) ^ 2 = 1 / t ^ 2 + 4 * t - 4 := Real.sq_sqrt hg_pos.le
  have hd_inv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
    simpa [one_div] using (hasDerivAt_inv ht_ne)
  have hd_inv_sq : HasDerivAt (fun s : ℝ ↦ 1 / s ^ 2) (-(2 * t) / (t ^ 2) ^ 2) t := by
    have hinv := (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t).inv
      (pow_ne_zero 2 ht_ne)
    exact (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp [one_div])).congr_deriv (by ring)
  have hd_g : HasDerivAt g (-(2 * t) / (t ^ 2) ^ 2 + 4) t := by
    have h4 : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by simpa using hasDerivAt_const_mul (4 : ℝ)
    simpa [g] using (hd_inv_sq.add h4).sub_const 4
  have hd_sqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (g s))
      ((-(2 * t) / (t ^ 2) ^ 2 + 4) / (2 * Real.sqrt (g t))) t :=
    HasDerivAt.sqrt hd_g hg_pos.ne'
  have hd_sol : HasDerivAt example63Sol
      (-(t ^ 2)⁻¹ + (-(2 * t) / (t ^ 2) ^ 2 + 4) / (2 * Real.sqrt (g t))) t :=
    (hd_inv.add hd_sqrt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hrhs : -(t ^ 2)⁻¹ + (-(2 * t) / (t ^ 2) ^ 2 + 4) / (2 * Real.sqrt (g t)) =
      example63RHS t (example63Sol t) := by
    rw [example63RHS, example63Sol]
    change -(t ^ 2)⁻¹ + (-(2 * t) / (t ^ 2) ^ 2 + 4) / (2 * Real.sqrt (g t)) =
      (2 * t ^ 2 - (1 / t + Real.sqrt (g t))) / (t ^ 2 * (1 / t + Real.sqrt (g t)) - t)
    have hden' : t ^ 2 * (1 / t + Real.sqrt (g t)) - t = t ^ 2 * Real.sqrt (g t) := by
      field_simp [ht_ne]; ring
    rw [hden', eq_div_iff (mul_ne_zero (pow_ne_zero 2 ht_ne) hs_ne)]
    field_simp [ht_ne, hs_ne]; nlinarith [hs_sq]
  rwa [← hrhs]

/-- Exact solution `u(t) = 1 / t + √(1 / t^2 + 4 t - 4)` is strictly increasing on `[1, 2]`
(`IJCMmanuscript.tex` line 1259). -/
theorem example63Sol_strictMonoOn : StrictMonoOn example63Sol (Set.Icc (1 : ℝ) 2) := by
  have hcont : ContinuousOn example63Sol (Set.Icc (1 : ℝ) 2) :=
    fun t ht ↦ (example63Sol_hasDerivAt ht).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc (1 : ℝ) 2) hcont fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have ht_icc : t ∈ Set.Icc (1 : ℝ) 2 := Set.Ioo_subset_Icc_self ht
  rw [(example63Sol_hasDerivAt ht_icc).deriv, example63RHS]
  refine div_pos ?_ (example63_denom_pos ht_icc)
  have ht1 : 1 < t := ht.1
  have h_cube : 1 < t ^ 3 := one_lt_pow₀ ht1 (by decide)
  have hnum_diff : 0 < 2 * t ^ 2 - 1 / t := by
    have : 0 < 2 * t ^ 3 - 1 := by linarith
    rw [show 2 * t ^ 2 - 1 / t = (2 * t ^ 3 - 1) / t by field_simp [show t ≠ 0 by linarith]]
    exact div_pos this (by linarith)
  have hsq_gap : 1 / t ^ 2 + 4 * t - 4 < (2 * t ^ 2 - 1 / t) ^ 2 := by
    have hsub : 0 < t - 1 := sub_pos.mpr ht1
    have hpoly : 0 < t ^ 3 + t ^ 2 + t - 1 := by nlinarith
    have hpos : 0 < 4 * (t - 1) * (t ^ 3 + t ^ 2 + t - 1) := by positivity
    have hid : (2 * t ^ 2 - 1 / t) ^ 2 - (1 / t ^ 2 + 4 * t - 4) =
        4 * (t - 1) * (t ^ 3 + t ^ 2 + t - 1) := by
      field_simp [show t ≠ 0 by linarith]; ring
    linarith
  have hsqrt_lt : Real.sqrt (1 / t ^ 2 + 4 * t - 4) < 2 * t ^ 2 - 1 / t :=
    Real.sqrt_lt' hnum_diff |>.mpr hsq_gap
  rw [example63Sol]; linarith

end NumericalExamples

/-! ### Joint Non-Vacuous Global Convergence Witnesses (Theorems 4.1–4.4) -/

section GlobalConvergenceInstances

private lemma linearDecay_rhs_contDiff :
    ContDiff ℝ 3 (Function.uncurry (fun _ u : ℝ ↦ -u)) :=
  contDiff_snd.neg

private lemma linearDecay_rhs_lip (_ x y : ℝ) : |(-x) - (-y)| ≤ 1 * |x - y| := by
  rw [one_mul, neg_sub_neg, abs_sub_comm]

private lemma linearDecay_sol_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
  ((hasDerivAt_id' t).neg.exp).congr_deriv (by simp [Pi.neg_apply])

/-- Joint non-vacuous witness instantiating `theorem_4_1_mqRK2_order_two` on `u' = -u`,
`u(0) = 1` over `[0, 1]` with `σ = 1`. -/
theorem linearDecay_mqRK2_global_order_two :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ C ≥ 0, ∀ N : ℕ, N₀ ≤ N → ∀ n ≤ N,
      |Real.exp (-uniformGridPoint 0 (1 / (N : ℝ)) n) -
        rbfRKGridIterate (fun t h v ↦ mqRK2Step (fun _ u ↦ -u) (2 / 3) (1 / 4) (3 / 4) (2 / 3)
          1 t h v) 0 (1 / (N : ℝ)) 1 n| ≤ C * (1 / (N : ℝ)) ^ 2 := by
  simpa only [sub_zero, neg_zero, Real.exp_zero] using
    theorem_4_1_mqRK2_order_two (f := fun _ u ↦ -u) (σ := fun _ ↦ (1 : ℝ))
      (u := fun t ↦ Real.exp (-t)) (a₂₁ := 2 / 3) (b₁ := 1 / 4) (b₂ := 3 / 4) (c₂ := 2 / 3)
      (L := 1) (M_σ := 1) (a := 0) (b := 1) zero_le_one zero_le_one
      (linearDecay_rhs_contDiff.of_le (by norm_num)) linearDecay_rhs_lip
      (fun t _ ↦ linearDecay_sol_hasDerivAt t) (fun _ _ ↦ by norm_num) rfl (by norm_num)
      (by norm_num)

/-- Joint non-vacuous witness instantiating `theorem_4_2_mqRK3_order_two` on `u' = -u`,
`u(0) = 1` over `[0, 1]` with Kutta third-order weights and `σ₂ = 3`, `σ₃ = -3 / 5`. -/
theorem linearDecay_mqRK3_global_order_two :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ C ≥ 0, ∀ N : ℕ, N₀ ≤ N → ∀ n ≤ N,
      |Real.exp (-uniformGridPoint 0 (1 / (N : ℝ)) n) -
        rbfRKGridIterate (fun t h v ↦ mqRK3Step (fun _ u ↦ -u) (1 / 2) (-1) 2 (1 / 6) (2 / 3)
          (1 / 6) (1 / 2) 1 (3 : ℝ) (-(3 / 5)) t h v) 0 (1 / (N : ℝ)) 1 n| ≤
        C * (1 / (N : ℝ)) ^ 2 := by
  simpa only [sub_zero, neg_zero, Real.exp_zero] using
    theorem_4_2_mqRK3_order_two (f := fun _ u ↦ -u) (σ₂ := fun _ ↦ (3 : ℝ))
      (σ₃ := fun _ ↦ -(3 / 5 : ℝ)) (u := fun t ↦ Real.exp (-t)) (a₂₁ := 1 / 2) (a₃₁ := -1)
      (a₃₂ := 2) (b₁ := 1 / 6) (b₂ := 2 / 3) (b₃ := 1 / 6) (c₂ := 1 / 2) (c₃ := 1)
      (L := 1) (M_σ := 3) (a := 0) (b := 1) zero_le_one zero_le_one
      linearDecay_rhs_contDiff linearDecay_rhs_lip
      (fun t _ ↦ linearDecay_sol_hasDerivAt t) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Joint non-vacuous witness instantiating `theorem_4_3_imqRK2_order_two` on `u' = -u`,
`u(0) = 1` over `[0, 1]` with `σ = -1`. -/
theorem linearDecay_imqRK2_global_order_two :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ C ≥ 0, ∀ N : ℕ, N₀ ≤ N → ∀ n ≤ N,
      |Real.exp (-uniformGridPoint 0 (1 / (N : ℝ)) n) -
        rbfRKGridIterate (fun t h v ↦ imqRK2Step (fun _ u ↦ -u) (2 / 3) (1 / 4) (3 / 4) (2 / 3)
          (-1) t h v) 0 (1 / (N : ℝ)) 1 n| ≤ C * (1 / (N : ℝ)) ^ 2 := by
  simpa only [sub_zero, neg_zero, Real.exp_zero] using
    theorem_4_3_imqRK2_order_two (f := fun _ u ↦ -u) (σ := fun _ ↦ (-1 : ℝ))
      (u := fun t ↦ Real.exp (-t)) (a₂₁ := 2 / 3) (b₁ := 1 / 4) (b₂ := 3 / 4) (c₂ := 2 / 3)
      (L := 1) (M_σ := 1) (a := 0) (b := 1) zero_le_one zero_le_one
      (linearDecay_rhs_contDiff.of_le (by norm_num)) linearDecay_rhs_lip
      (fun t _ ↦ linearDecay_sol_hasDerivAt t) (fun _ _ ↦ by norm_num) rfl (by norm_num)
      (by norm_num)

/-- Joint non-vacuous witness instantiating `theorem_4_4_imqRK3_order_two` on `u' = -u`,
`u(0) = 1` over `[0, 1]` with Kutta third-order weights and `σ₂ = -1 / 2`, `σ₃ = 1 / 2`. -/
theorem linearDecay_imqRK3_global_order_two :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ C ≥ 0, ∀ N : ℕ, N₀ ≤ N → ∀ n ≤ N,
      |Real.exp (-uniformGridPoint 0 (1 / (N : ℝ)) n) -
        rbfRKGridIterate (fun t h v ↦ imqRK3Step (fun _ u ↦ -u) (1 / 2) (-1) 2 (1 / 6) (2 / 3)
          (1 / 6) (1 / 2) 1 (-(1 / 2)) (1 / 2) t h v) 0 (1 / (N : ℝ)) 1 n| ≤
        C * (1 / (N : ℝ)) ^ 2 := by
  simpa only [sub_zero, neg_zero, Real.exp_zero] using
    theorem_4_4_imqRK3_order_two (f := fun _ u ↦ -u) (σ₂ := fun _ ↦ -(1 / 2 : ℝ))
      (σ₃ := fun _ ↦ (1 / 2 : ℝ)) (u := fun t ↦ Real.exp (-t)) (a₂₁ := 1 / 2) (a₃₁ := -1)
      (a₃₂ := 2) (b₁ := 1 / 6) (b₂ := 2 / 3) (b₃ := 1 / 6) (c₂ := 1 / 2) (c₃ := 1)
      (L := 1) (M_σ := 1) (a := 0) (b := 1) zero_le_one zero_le_one
      linearDecay_rhs_contDiff linearDecay_rhs_lip
      (fun t _ ↦ linearDecay_sol_hasDerivAt t) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end GlobalConvergenceInstances

/-! ### Componentwise System Extensions (Section 6, `IJCMmanuscript.tex` line 1329) -/

section ComponentwiseSystemExtension

/-- Classical two-stage explicit Runge–Kutta one-step map for a non-autonomous system
`u' = f(t, u)` on `ι → ℝ`. -/
def classicalRK2SystemStep {ι : Type*} (f : ℝ → (ι → ℝ) → (ι → ℝ))
    (a₂₁ b₁ b₂ c₂ t h : ℝ) (v : ι → ℝ) : ι → ℝ :=
  let k₁ := f t v
  let k₂ := f (t + c₂ * h) (fun i ↦ v i + h * a₂₁ * k₁ i)
  fun i ↦ v i + h * (b₁ * k₁ i + b₂ * k₂ i)

/-- Componentwise evaluation formula for `classicalRK2SystemStep`. -/
@[grind =] lemma classicalRK2SystemStep_apply {ι : Type*} (f : ℝ → (ι → ℝ) → (ι → ℝ))
    (a₂₁ b₁ b₂ c₂ t h : ℝ) (v : ι → ℝ) (i : ι) :
    classicalRK2SystemStep f a₂₁ b₁ b₂ c₂ t h v i =
      v i + h * (b₁ * f t v i +
        b₂ * f (t + c₂ * h) (fun j ↦ v j + h * a₂₁ * f t v j) i) := by rw [classicalRK2SystemStep]

/-- Componentwise two-stage MQ-RBF explicit Runge–Kutta system step (`IJCMmanuscript.tex` line
1329): stage `i` scales `v i + h * a₂₁ * f t v i` by `mqRadialFactor (σ i) a₂₁ h`. -/
noncomputable def componentwiseMQRK2Step {ι : Type*} (f : ℝ → (ι → ℝ) → (ι → ℝ))
    (a₂₁ b₁ b₂ c₂ : ℝ) (σ : ι → ℝ) (t h : ℝ) (v : ι → ℝ) : ι → ℝ :=
  let k₁ := f t v
  let k₂ := f (t + c₂ * h) (fun i ↦ (v i + h * a₂₁ * k₁ i) * mqRadialFactor (σ i) a₂₁ h)
  fun i ↦ v i + h * (b₁ * k₁ i + b₂ * k₂ i)

/-- Componentwise evaluation formula for `componentwiseMQRK2Step`. -/
@[grind =] lemma componentwiseMQRK2Step_apply {ι : Type*} (f : ℝ → (ι → ℝ) → (ι → ℝ))
    (a₂₁ b₁ b₂ c₂ : ℝ) (σ : ι → ℝ) (t h : ℝ) (v : ι → ℝ) (i : ι) :
    componentwiseMQRK2Step f a₂₁ b₁ b₂ c₂ σ t h v i =
      v i + h * (b₁ * f t v i + b₂ * f (t + c₂ * h)
        (fun j ↦ (v j + h * a₂₁ * f t v j) * mqRadialFactor (σ j) a₂₁ h) i) := by
  rw [componentwiseMQRK2Step]

/-- At `σ = 0`, `componentwiseMQRK2Step` reduces to `classicalRK2SystemStep`. -/
theorem componentwiseMQRK2Step_zero_shape {ι : Type*} (f : ℝ → (ι → ℝ) → (ι → ℝ))
    (a₂₁ b₁ b₂ c₂ t h : ℝ) (v : ι → ℝ) :
    componentwiseMQRK2Step f a₂₁ b₁ b₂ c₂ 0 t h v =
      classicalRK2SystemStep f a₂₁ b₁ b₂ c₂ t h v := by
  ext i; simp [componentwiseMQRK2Step_apply, classicalRK2SystemStep_apply]

/-- Scalar reduction on `Unit → ℝ`: `componentwiseMQRK2Step` coincides with `mqRK2Step`. -/
theorem componentwiseMQRK2Step_unit (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ σ t h : ℝ) (v : Unit → ℝ) :
    componentwiseMQRK2Step (fun s x _ ↦ f s (x ())) a₂₁ b₁ b₂ c₂ (fun _ ↦ σ) t h v =
      fun _ ↦ mqRK2Step f a₂₁ b₁ b₂ c₂ σ t h (v ()) := by
  ext ⟨⟩; simp [componentwiseMQRK2Step_apply, mqRK2Step_apply]

/-- Componentwise two-stage IMQ-RBF explicit Runge–Kutta system step (`IJCMmanuscript.tex` line
1329): stage `i` uses `mqRadialFactor (σ i) a₂₁ h * h * a₂₁ * f t v i +
v i / mqRadialFactor (σ i) a₂₁ h`. -/
noncomputable def componentwiseIMQRK2Step {ι : Type*} (f : ℝ → (ι → ℝ) → (ι → ℝ))
    (a₂₁ b₁ b₂ c₂ : ℝ) (σ : ι → ℝ) (t h : ℝ) (v : ι → ℝ) : ι → ℝ :=
  let k₁ := f t v
  let k₂ := f (t + c₂ * h) (fun i ↦
    mqRadialFactor (σ i) a₂₁ h * h * a₂₁ * k₁ i + v i / mqRadialFactor (σ i) a₂₁ h)
  fun i ↦ v i + h * (b₁ * k₁ i + b₂ * k₂ i)

/-- Componentwise evaluation formula for `componentwiseIMQRK2Step`. -/
@[grind =] lemma componentwiseIMQRK2Step_apply {ι : Type*} (f : ℝ → (ι → ℝ) → (ι → ℝ))
    (a₂₁ b₁ b₂ c₂ : ℝ) (σ : ι → ℝ) (t h : ℝ) (v : ι → ℝ) (i : ι) :
    componentwiseIMQRK2Step f a₂₁ b₁ b₂ c₂ σ t h v i =
      v i + h * (b₁ * f t v i + b₂ * f (t + c₂ * h)
        (fun j ↦ mqRadialFactor (σ j) a₂₁ h * h * a₂₁ * f t v j +
          v j / mqRadialFactor (σ j) a₂₁ h) i) := by rw [componentwiseIMQRK2Step]

/-- At `σ = 0`, `componentwiseIMQRK2Step` reduces to `classicalRK2SystemStep`. -/
theorem componentwiseIMQRK2Step_zero_shape {ι : Type*} (f : ℝ → (ι → ℝ) → (ι → ℝ))
    (a₂₁ b₁ b₂ c₂ t h : ℝ) (v : ι → ℝ) :
    componentwiseIMQRK2Step f a₂₁ b₁ b₂ c₂ 0 t h v =
      classicalRK2SystemStep f a₂₁ b₁ b₂ c₂ t h v := by
  ext i; simp [componentwiseIMQRK2Step_apply, classicalRK2SystemStep_apply, add_comm]

/-- Scalar reduction on `Unit → ℝ`: `componentwiseIMQRK2Step` coincides with `imqRK2Step`. -/
theorem componentwiseIMQRK2Step_unit (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ σ t h : ℝ) (v : Unit → ℝ) :
    componentwiseIMQRK2Step (fun s x _ ↦ f s (x ())) a₂₁ b₁ b₂ c₂ (fun _ ↦ σ) t h v =
      fun _ ↦ imqRK2Step f a₂₁ b₁ b₂ c₂ σ t h (v ()) := by
  ext ⟨⟩; simp [componentwiseIMQRK2Step_apply, imqRK2Step_apply]

/-- Componentwise uniform-grid iteration `v_{n+1} = step (a + n h) h v_n` on `ι → ℝ`. -/
def componentwiseRKGridIterate {ι : Type*} (step : ℝ → ℝ → (ι → ℝ) → (ι → ℝ))
    (a h : ℝ) (v₀ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => v₀
  | n + 1 => step (uniformGridPoint a h n) h (componentwiseRKGridIterate step a h v₀ n)

/-- Base step `v₀` of `componentwiseRKGridIterate`. -/
@[simp, grind =] lemma componentwiseRKGridIterate_zero {ι : Type*}
    (step : ℝ → ℝ → (ι → ℝ) → (ι → ℝ)) (a h : ℝ) (v₀ : ι → ℝ) :
    componentwiseRKGridIterate step a h v₀ 0 = v₀ := by rw [componentwiseRKGridIterate]

/-- Recursive step `v_{n+1}` of `componentwiseRKGridIterate`. -/
@[simp, grind =] lemma componentwiseRKGridIterate_succ {ι : Type*}
    (step : ℝ → ℝ → (ι → ℝ) → (ι → ℝ)) (a h : ℝ) (v₀ : ι → ℝ) (n : ℕ) :
    componentwiseRKGridIterate step a h v₀ (n + 1) =
      step (uniformGridPoint a h n) h (componentwiseRKGridIterate step a h v₀ n) := by
  rw [componentwiseRKGridIterate]

/-- Scalar reduction on `Unit → ℝ`: `componentwiseRKGridIterate` matches `rbfRKGridIterate`. -/
theorem componentwiseRKGridIterate_unit (step : ℝ → ℝ → ℝ → ℝ) (a h : ℝ) (v₀ : Unit → ℝ) (n : ℕ) :
    componentwiseRKGridIterate (fun t h' v _ ↦ step t h' (v ())) a h v₀ n =
      fun _ ↦ rbfRKGridIterate step a h (v₀ ()) n := by
  induction n with
  | zero => ext ⟨⟩; simp
  | succ n ih => ext ⟨⟩; simp [ih]

end ComponentwiseSystemExtension

/-! ### Example 6.4 (`IJCMmanuscript.tex` lines 1328–1371) -/

section Example64

/-- Right-hand side `f(t, u) = (e^t - 5 u₁ + 3 u₂, -3 u₁ + u₂)` of Example 6.4
(`IJCMmanuscript.tex` lines 1332–1333). -/
noncomputable def example64RHS (t : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp t - 5 * u 0 + 3 * u 1, -3 * u 0 + u 1]

/-- Evaluation formula for `example64RHS`. -/
@[grind =] lemma example64RHS_apply (t : ℝ) (u : Fin 2 → ℝ) :
    example64RHS t u = ![Real.exp t - 5 * u 0 + 3 * u 1, -3 * u 0 + u 1] := by rw [example64RHS]

/-- Exact solution `u(t) = ((1 - 2 t) e^{-2 t}, (1 / 3 - 2 t) e^{-2 t} - (1 / 3) e^t)` of
Example 6.4 (correcting the missing minus sign in `e^2t` at `IJCMmanuscript.tex` line 1341). -/
noncomputable def example64Sol (t : ℝ) : Fin 2 → ℝ :=
  ![(1 - 2 * t) * Real.exp (-2 * t),
    (1 / 3 - 2 * t) * Real.exp (-2 * t) - (1 / 3) * Real.exp t]

/-- Evaluation formula for `example64Sol`. -/
@[grind =] lemma example64Sol_apply (t : ℝ) :
    example64Sol t =
      ![(1 - 2 * t) * Real.exp (-2 * t),
        (1 / 3 - 2 * t) * Real.exp (-2 * t) - (1 / 3) * Real.exp t] := by rw [example64Sol]

/-- Initial condition `u₁(0) = 1, u₂(0) = 0` for Example 6.4 (`IJCMmanuscript.tex` L1338). -/
theorem example64Sol_zero : example64Sol 0 0 = 1 ∧ example64Sol 0 1 = 0 := by
  simp [example64Sol_apply]

/-- Exact ODE verification `u'(t) = example64RHS t (example64Sol t)` for Example 6.4. -/
theorem example64Sol_hasDerivAt (t : ℝ) :
    HasDerivAt example64Sol (example64RHS t (example64Sol t)) t := by
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
    (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).congr_deriv (by ring)
  have hl1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul 2)).congr_deriv (by ring)
  have hl2 : HasDerivAt (fun s : ℝ ↦ 1 / 3 - 2 * s) (-2) t :=
    ((hasDerivAt_const t (1 / 3 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul 2)).congr_deriv
      (by ring)
  refine ⟨?_, ?_⟩
  · change HasDerivAt (fun s ↦ (1 - 2 * s) * Real.exp (-2 * s))
      (example64RHS t (example64Sol t) 0) t
    exact (hl1.fun_mul he2).congr_deriv (by simp [example64RHS_apply, example64Sol_apply]; ring)
  · change HasDerivAt (fun s ↦ (1 / 3 - 2 * s) * Real.exp (-2 * s) - (1 / 3) * Real.exp s)
      (example64RHS t (example64Sol t) 1) t
    exact ((hl2.fun_mul he2).fun_sub ((Real.hasDerivAt_exp t).const_mul (1 / 3))).congr_deriv
      (by simp [example64RHS_apply, example64Sol_apply]; ring)

/-- Global `8`-Lipschitz continuity of `example64RHS` in `u : Fin 2 → ℝ`. -/
theorem example64RHS_lip (t : ℝ) (x y : Fin 2 → ℝ) :
    ‖example64RHS t x - example64RHS t y‖ ≤ 8 * ‖x - y‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h0 : |x 0 - y 0| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) 0
  have h1 : |x 1 - y 1| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) 1
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i <;> dsimp
  · have h := abs_add_le (-5 * (x 0 - y 0)) (3 * (x 1 - y 1))
    rw [abs_mul, abs_mul, show |(-5 : ℝ)| = 5 by norm_num, show |(3 : ℝ)| = 3 by norm_num] at h
    rw [show example64RHS t x 0 - example64RHS t y 0 = -5 * (x 0 - y 0) + 3 * (x 1 - y 1) by
      simp [example64RHS_apply]; ring]
    linarith
  · have h := abs_add_le (-3 * (x 0 - y 0)) (x 1 - y 1)
    rw [abs_mul, show |(-3 : ℝ)| = 3 by norm_num] at h
    rw [show example64RHS t x 1 - example64RHS t y 1 = -3 * (x 0 - y 0) + (x 1 - y 1) by
      simp [example64RHS_apply]; ring]
    linarith [norm_nonneg (x - y)]

/-- Disproof of the printed formula `(1 - 2 t) e^{2 t}` (`IJCMmanuscript.tex` line 1341): its
derivative at `t = 0` is `0 ≠ -4`, failing the first ODE component at `t = 0`. -/
theorem example64_printed_sol_ne :
    let u_printed : ℝ → Fin 2 → ℝ := fun t ↦
      ![(1 - 2 * t) * Real.exp (2 * t),
        (1 / 3 - 2 * t) * Real.exp (-2 * t) - (1 / 3) * Real.exp t]
    ¬ HasDerivAt (fun s ↦ u_printed s 0) (example64RHS 0 (u_printed 0) 0) 0 := by
  intro u_printed h
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id' 0).const_mul 2)).congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) 2 0 :=
    (((hasDerivAt_id' 0).const_mul (2 : ℝ)).exp).congr_deriv (by norm_num)
  have hprod : HasDerivAt (fun s ↦ u_printed s 0) 0 0 := (h1.fun_mul h2).congr_deriv (by norm_num)
  have hrhs : example64RHS 0 (u_printed 0) 0 = -4 := by
    simp [example64RHS_apply, u_printed]; norm_num
  linarith [h.unique hprod]

end Example64

/-! ### Example 6.5: Duffing Equation (`IJCMmanuscript.tex` lines 1372–1386, Figure 2) -/

section Example65Duffing

/-- First-order Hamiltonian vector field `f(p, q) = (-ω^2 q + k^2 (2 q^3 - q), p)` for the
Duffing equation `q'' + ω^2 q = k^2 (2 q^3 - q)` (`IJCMmanuscript.tex` lines 1374, 1377),
where `u 0 = p = q'` and `u 1 = q`. -/
def duffingRHS (ω k : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(ω ^ 2) * u 1 + k ^ 2 * (2 * u 1 ^ 3 - u 1), u 0]

/-- Evaluation formula for `duffingRHS`. -/
@[grind =] lemma duffingRHS_apply (ω k : ℝ) (u : Fin 2 → ℝ) :
    duffingRHS ω k u = ![-(ω ^ 2) * u 1 + k ^ 2 * (2 * u 1 ^ 3 - u 1), u 0] := by rw [duffingRHS]

/-- Conserved Hamiltonian `H(p, q) = p^2 / 2 + (ω^2 + k^2) q^2 / 2 - k^2 q^4 / 2` for the
Duffing system (`IJCMmanuscript.tex` lines 1374–1377). -/
noncomputable def duffingHamiltonian (ω k p q : ℝ) : ℝ :=
  p ^ 2 / 2 + (ω ^ 2 + k ^ 2) * q ^ 2 / 2 - k ^ 2 * q ^ 4 / 2

/-- Evaluation formula for `duffingHamiltonian`. -/
@[grind =] lemma duffingHamiltonian_apply (ω k p q : ℝ) :
    duffingHamiltonian ω k p q =
      p ^ 2 / 2 + (ω ^ 2 + k ^ 2) * q ^ 2 / 2 - k ^ 2 * q ^ 4 / 2 := by rw [duffingHamiltonian]

/-- Conservation of `duffingHamiltonian` along any Duffing ODE solution `(p, q)` on `[0, T]`
with `q(0) = 0`, `p(0) = ω`. -/
theorem duffingHamiltonian_const_of_ode {ω k T : ℝ} {p q : ℝ → ℝ} (_hT : 0 ≤ T)
    (hq0 : q 0 = 0) (hp0 : p 0 = ω) (hqd : ∀ t ∈ Set.Icc 0 T, HasDerivAt q (p t) t)
    (hpd : ∀ t ∈ Set.Icc 0 T, HasDerivAt p (-(ω ^ 2) * q t + k ^ 2 * (2 * q t ^ 3 - q t)) t) :
    ∀ t ∈ Set.Icc 0 T, duffingHamiltonian ω k (p t) (q t) = ω ^ 2 / 2 := by
  let H : ℝ → ℝ := fun t ↦ duffingHamiltonian ω k (p t) (q t)
  have hH0 : H 0 = ω ^ 2 / 2 := by simp [H, duffingHamiltonian_apply, hq0, hp0]
  have hHd : ∀ s ∈ Set.Icc 0 T, HasDerivAt H 0 s := fun s hs ↦
    ((((hpd s hs).pow 2).div_const 2).fun_add
      ((((hqd s hs).pow 2).const_mul (ω ^ 2 + k ^ 2)).div_const 2)).fun_sub
      ((((hqd s hs).pow 4).const_mul (k ^ 2)).div_const 2) |>.congr_deriv (by ring)
  have hHc : ContinuousOn H (Set.Icc 0 T) :=
    fun s hs ↦ (hHd s hs).continuousAt.continuousWithinAt
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | htp
  · exact hH0
  · obtain ⟨c, _, hs⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ (0 : ℝ)) htp
      (hHc.mono (Set.Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hHd s (Set.Icc_subset_Icc_right ht.2 (Set.Ioo_subset_Icc_self hs)))
    have h0 : (H t - H 0) / (t - 0) = 0 := hs.symm; rw [div_eq_zero_iff] at h0
    exact (sub_eq_zero.mp (h0.resolve_right (sub_ne_zero.mpr htp.ne'))).trans hH0

/-- Exact Duffing solution bounds (`IJCMmanuscript.tex` lines 1374–1377): for `0 ≤ k < ω` and
`0 ≤ T`, any solution `(p, q)` on `[0, T]` with `q(0) = 0`, `p(0) = ω` satisfies `|q(t)| ≤ 1`
and `|p(t)| ≤ ω`, refuting the line 1377 prose claim that the exact solution blows up. -/
theorem duffing_exact_bounded {ω k T : ℝ} (hk : 0 ≤ k) (hkω : k < ω) (hT : 0 ≤ T)
    {p q : ℝ → ℝ} (hq0 : q 0 = 0) (hp0 : p 0 = ω)
    (hqd : ∀ t ∈ Set.Icc 0 T, HasDerivAt q (p t) t)
    (hpd : ∀ t ∈ Set.Icc 0 T, HasDerivAt p (-(ω ^ 2) * q t + k ^ 2 * (2 * q t ^ 3 - q t)) t) :
    ∀ t ∈ Set.Icc 0 T, |q t| ≤ 1 ∧ |p t| ≤ ω := by
  have hω : 0 < ω := lt_of_le_of_lt hk hkω
  have hH := duffingHamiltonian_const_of_ode hT hq0 hp0 hqd hpd
  have hid : ∀ s ∈ Set.Icc 0 T, (q s ^ 2 - 1) * (ω ^ 2 - k ^ 2 * q s ^ 2) = -(p s ^ 2) := by
    intro s hs; have h := hH s hs
    simp only [duffingHamiltonian_apply] at h; linear_combination 2 * h
  have hq_le : ∀ t ∈ Set.Icc 0 T, |q t| ≤ 1 := by
    intro t ht; by_contra hgt; push Not at hgt
    have hqsq : 1 < q t ^ 2 := by nlinarith [sq_abs (q t)]
    by_cases hk0 : k = 0
    · have := hid t ht; rw [hk0] at this
      have hpos : 0 < (q t ^ 2 - 1) * ω ^ 2 := mul_pos (sub_pos.mpr hqsq) (sq_pos_of_pos hω)
      linarith [sq_nonneg (p t)]
    · have hk_pos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
      have hfac : ω ^ 2 - k ^ 2 * q t ^ 2 ≤ 0 := by nlinarith [hid t ht, sq_nonneg (p t)]
      have hdiv : ω / k ≤ |q t| := (div_le_iff₀ hk_pos).mpr
        (by nlinarith [sq_abs (q t), mul_nonneg hk (abs_nonneg (q t)), hω])
      set m : ℝ := (1 + ω / k) / 2
      have hm1 : 1 < m := by dsimp only [m]; linarith [(one_lt_div hk_pos).mpr hkω]
      have hm2 : m < ω / k := by dsimp only [m]; linarith [(one_lt_div hk_pos).mpr hkω]
      have hm_mem : m ∈ Set.Icc |q 0| |q t| := by
        rw [hq0, abs_zero]; exact ⟨by linarith, by linarith⟩
      have hq_cont : ContinuousOn (fun s ↦ |q s|) (Set.Icc 0 t) :=
        fun s hs ↦ (hqd s (Set.Icc_subset_Icc_right ht.2 hs)).continuousAt.abs.continuousWithinAt
      obtain ⟨s, hs_t, hs_eq⟩ := intermediate_value_Icc ht.1 hq_cont hm_mem
      have hs_sq : q s ^ 2 = m ^ 2 := by rw [← sq_abs (q s)]; exact congrArg (· ^ 2) hs_eq
      have hkm : m * k < ω := (lt_div_iff₀ hk_pos).mp hm2
      have hp1 : 0 < q s ^ 2 - 1 := by rw [hs_sq]; nlinarith
      have hp2 : 0 < ω ^ 2 - k ^ 2 * q s ^ 2 := by
        rw [hs_sq, show k ^ 2 * m ^ 2 = (m * k) ^ 2 by ring]
        nlinarith [mul_nonneg (by linarith : 0 ≤ m) hk]
      linarith [hid s (Set.Icc_subset_Icc_right ht.2 hs_t), mul_pos hp1 hp2, sq_nonneg (p s)]
  intro t ht; refine ⟨hq_le t ht, ?_⟩
  have hqsq : q t ^ 2 ≤ 1 := by nlinarith [sq_abs (q t), abs_nonneg (q t), hq_le t ht]
  have hpsq : p t ^ 2 ≤ ω ^ 2 := by
    have h1 : 0 ≤ 1 - q t ^ 2 := by linarith
    have hk2 : 0 ≤ k ^ 2 * q t ^ 2 := by positivity
    have h2 : 0 ≤ ω ^ 2 - k ^ 2 * q t ^ 2 := by nlinarith
    nlinarith [hid t ht]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hpsq hω.le)

/-- Unconditional joint non-vacuity witness instantiating `duffingHamiltonian_const_of_ode`
and `duffing_exact_bounded` at `ω = 10`, `k = 0`, `T = 20`. -/
theorem duffing_k_zero_witness :
    let q : ℝ → ℝ := fun t ↦ Real.sin (10 * t)
    let p : ℝ → ℝ := fun t ↦ 10 * Real.cos (10 * t)
    q 0 = 0 ∧ p 0 = 10 ∧ (∀ t : ℝ, HasDerivAt q (p t) t) ∧
      (∀ t : ℝ, HasDerivAt p (-(10 ^ 2 : ℝ) * q t + 0 ^ 2 * (2 * q t ^ 3 - q t)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ ![p s, q s]) (duffingRHS 10 0 ![p t, q t]) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 20, duffingHamiltonian 10 0 (p t) (q t) = 10 ^ 2 / 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 20, |q t| ≤ 1 ∧ |p t| ≤ 10) := by
  intro q p
  have hq0 : q 0 = 0 := by simp [q]
  have hp0 : p 0 = 10 := by simp [p]
  have hqd : ∀ t : ℝ, HasDerivAt q (p t) t := fun t ↦
    (((hasDerivAt_id' t).const_mul (10 : ℝ)).sin).congr_deriv (by dsimp only [p]; ring)
  have hpd : ∀ t : ℝ, HasDerivAt p (-(10 ^ 2 : ℝ) * q t + 0 ^ 2 * (2 * q t ^ 3 - q t)) t :=
    fun t ↦ (((hasDerivAt_id' t).const_mul (10 : ℝ)).cos.const_mul (10 : ℝ)).congr_deriv
      (by dsimp only [q]; ring)
  have hvec : ∀ t : ℝ, HasDerivAt (fun s ↦ ![p s, q s]) (duffingRHS 10 0 ![p t, q t]) t := by
    intro t; rw [hasDerivAt_pi, Fin.forall_fin_two]
    exact ⟨by simpa [duffingRHS_apply] using hpd t, hqd t⟩
  exact ⟨hq0, hp0, hqd, hpd, hvec,
    duffingHamiltonian_const_of_ode (by norm_num) hq0 hp0 (fun t _ ↦ hqd t) (fun t _ ↦ hpd t),
    duffing_exact_bounded le_rfl (by norm_num) (by norm_num) hq0 hp0 (fun t _ ↦ hqd t)
      (fun t _ ↦ hpd t)⟩

/-- Explanation of the RK2 blowup in Figure 2 (`rk2.eps`, `IJCMmanuscript.tex` line 1380):
at `ω = 10`, `h = 1 / 20`, `z = i ω h = i / 2` lies outside
`Dahlquist.stabilityRegion heunTableau.stabilityFunction`, with `‖R(i / 2)‖ ^ 2 = 65 / 64 > 1`
and `‖R(i / 2) ^ 400‖ = (65 / 64) ^ 200 > 20`. -/
theorem duffing_rk2_linear_oscillator_unstable :
    let z : ℂ := ((10 * (1 / 20) : ℝ) : ℂ) * Complex.I
    z ∉ Dahlquist.stabilityRegion heunTableau.stabilityFunction ∧
      ‖heunTableau.stabilityFunction z‖ ^ 2 = 65 / 64 ∧
      (20 : ℝ) < (65 / 64 : ℝ) ^ 200 ∧
      (20 : ℝ) < ‖heunTableau.stabilityFunction z ^ 400‖ := by
  intro z
  have hval : heunTableau.stabilityFunction z =
      ((7 / 8 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [heunTableau_stabilityFunction]; dsimp only [z]; ring_nf; rw [Complex.I_sq]; push_cast; ring
  have hsq : ‖heunTableau.stabilityFunction z‖ ^ 2 = 65 / 64 := by
    rw [hval, Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
  have hnot : z ∉ Dahlquist.stabilityRegion heunTableau.stabilityFunction := by
    rw [Dahlquist.mem_stabilityRegion_iff]
    nlinarith [norm_nonneg (heunTableau.stabilityFunction z)]
  have h4 : (1063 / 1000 : ℝ) < (65 / 64 : ℝ) ^ 4 := by norm_num
  have h20 : (1357 / 1000 : ℝ) < (65 / 64 : ℝ) ^ 20 := by
    rw [show (65 / 64 : ℝ) ^ 20 = ((65 / 64 : ℝ) ^ 4) ^ 5 by ring]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ h4 (by positivity) (Nat.succ_ne_zero 4))
  have h40 : (1841 / 1000 : ℝ) < (65 / 64 : ℝ) ^ 40 := by
    rw [show (65 / 64 : ℝ) ^ 40 = ((65 / 64 : ℝ) ^ 20) ^ 2 by ring]; nlinarith
  have hpow200 : (20 : ℝ) < (65 / 64 : ℝ) ^ 200 := by
    rw [show (65 / 64 : ℝ) ^ 200 = ((65 / 64 : ℝ) ^ 40) ^ 5 by ring]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ h40 (by positivity) (Nat.succ_ne_zero 4))
  have hpow400 : (20 : ℝ) < ‖heunTableau.stabilityFunction z ^ 400‖ := by
    rw [norm_pow, show (400 : ℕ) = 2 * 200 by rfl, pow_mul, hsq]; exact hpow200
  exact ⟨hnot, hsq, hpow200, hpow400⟩

/-- No constant function `t ↦ c` (such as printed `sn(ω, k/ω)` omitting `t` at
`IJCMmanuscript.tex` line 1377) satisfies `q'(0) = ω` for `ω ≠ 0`. -/
theorem example65_const_sn_not_sol {ω c : ℝ} (hω : ω ≠ 0) :
    ¬ HasDerivAt (fun _ : ℝ ↦ c) ω 0 :=
  fun h ↦ hω (h.unique (hasDerivAt_const 0 c))

end Example65Duffing

end Papers.arxiv_2507_14474
