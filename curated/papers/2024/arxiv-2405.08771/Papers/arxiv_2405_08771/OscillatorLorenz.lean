module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javier A. Lemus, Benjamin Herrmann,
"Multi-objective SINDy for parameterized model discovery from single transient trajectory data",
arXiv:2405.08771 (v1), https://arxiv.org/abs/2405.08771v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coupled Stuart–Landau Oscillators, Lorenz Bifurcations, and Subspace-Attractor Dynamics

Formalization under standard Lean axioms of the four-dimensional coupled Stuart–Landau oscillator
benchmark, the three-dimensional Lorenz convection system, and the four-dimensional augmented
Lorenz subspace-attractor system from Lemus and Herrmann, *Multi-objective SINDy for parameterized
model discovery from single transient trajectory data* (`arXiv:2405.08771v1`):

1. **Coupled Stuart–Landau oscillators**: unidirectional skew-product vector field
   `stuartLandauField`, autonomous driver decoupling (`stuartLandauField_driver_eq`,
   `hasDerivAt_stuartLandau_driver`), complex normal-form identity
   `stuartLandauField_complex_osc1`, unforced frequency-ratio irrationality
   `irrational_stuartLandau_freq_ratio`, critical $2:1$ Adler synchronization threshold
   `stuartLandauSyncThreshold` with tight numerical bounds `stuartLandauSyncThreshold_paper_bounds`
   ($0.908 < \mu_c < 0.909$), exact $2:1$ phase-locked periodic orbit
   `exists_stuartLandau_two_to_one_orbit`, and sub-threshold phase-locking impossibility
   (`stuartLandau_phase_drift_ne_zero_of_lt`, `not_exists_stuartLandau_two_to_one_orbit_of_lt`).
2. **Lorenz system**: vector field `lorenzField`, half-turn symmetry `lorenzField_symm`, state
   Jacobian `lorenzJacobian` (`hasFDerivAt_lorenzField`) with constant divergence
   `trace_lorenzJacobian` (`trace_lorenzJacobian_paper` $= -41/3$), twin equilibria `lorenzTwinEq`
   and complete equilibrium classification `lorenzField_eq_zero_iff`, twin linearization
   `lorenzTwinJacobian` (`lorenzJacobian_twinEq`, `charpoly_lorenzTwinJacobian`), subcritical Hopf
   bifurcation parameter `lorenzHopfThreshold` (`lorenzHopfThreshold_paper_eq` $= 470/19 \approx
   24.74$, `one_lt_lorenzHopfThreshold`), and the complete Routh–Hurwitz eigenvalue stability
   trichotomy (`re_neg_of_charpoly_lorenzTwinJacobian_lt`,
   `aeval_imag_charpoly_lorenzTwinJacobian_eq`, `exists_re_pos_charpoly_lorenzTwinJacobian_gt`).
3. **Augmented 4D Lorenz system with subspace attractor**: vector field `lorenz4DField` appending
   $\dot{w} = -w$ to `lorenzField`, projection agreement `lorenz4DField_proj_eq_lorenzField`,
   hyperplane invariance `lorenz4DField_three_eq_zero_iff` and `hasDerivAt_lorenz4D_lift_zero`, and
   exact ODE uniqueness and exponential decay (`hasDerivAt_lorenz4D_fourth_exp`,
   `tendsto_exp_neg_smul_atTop`, `eq_exp_neg_and_tendsto_lorenz4D_three`) driving every trajectory
   to $\{x \mid x_3 = 0\}$ as $t \to +\infty$.

## Main declarations

- `stuartLandauField`, `stuartLandauField_driver_eq`, `hasDerivAt_stuartLandau_driver`,
  `stuartLandauField_complex_osc1`, `irrational_stuartLandau_freq_ratio`,
  `stuartLandauSyncThreshold`, `stuartLandauSyncThreshold_paper_bounds`,
  `exists_stuartLandau_two_to_one_orbit`, `stuartLandau_phase_drift_ne_zero_of_lt`,
  `not_exists_stuartLandau_two_to_one_orbit_of_lt`.
- `lorenzField`, `lorenzJacobian`, `hasFDerivAt_lorenzField`, `trace_lorenzJacobian`,
  `lorenzTwinEq`, `lorenzField_eq_zero_iff`, `lorenzTwinJacobian`, `charpoly_lorenzTwinJacobian`,
  `lorenzHopfThreshold`, `lorenzHopfThreshold_paper_eq`,
  `re_neg_of_charpoly_lorenzTwinJacobian_lt`, `aeval_imag_charpoly_lorenzTwinJacobian_eq`,
  `exists_re_pos_charpoly_lorenzTwinJacobian_gt`.
- `lorenz4DField`, `lorenz4DField_proj_eq_lorenzField`, `lorenz4DField_three_eq_zero_iff`,
  `hasDerivAt_lorenz4D_lift_zero`, `hasDerivAt_lorenz4D_fourth_exp`, `tendsto_exp_neg_smul_atTop`,
  `eq_exp_neg_and_tendsto_lorenz4D_three`.

## Source correspondence

Formalizes `manuscript_arxiv.tex` (`arXiv:2405.08771v1`):
- Section 4.3 (`\label{sec:data}`, lines 323–338): `stuartLandauField`,
  `stuartLandauField_driver_eq`, `hasDerivAt_stuartLandau_driver`,
  `stuartLandauField_complex_osc1`, `irrational_stuartLandau_freq_ratio`,
  `stuartLandauSyncThreshold`, `stuartLandauSyncThreshold_paper_bounds`,
  `exists_stuartLandau_two_to_one_orbit`, `stuartLandau_phase_drift_ne_zero_of_lt`,
  `not_exists_stuartLandau_two_to_one_orbit_of_lt`.
- Section 4.4 (lines 339–353): `lorenzField`, `lorenzField_symm`, `lorenzJacobian`,
  `hasFDerivAt_lorenzField`, `trace_lorenzJacobian`, `trace_lorenzJacobian_paper`, `lorenzTwinEq`,
  `lorenzField_eq_zero_iff`, `lorenzTwinJacobian`, `lorenzJacobian_twinEq`,
  `charpoly_lorenzTwinJacobian`, `lorenzHopfThreshold`, `lorenzHopfThreshold_paper_eq`,
  `one_lt_lorenzHopfThreshold`, `re_neg_of_charpoly_lorenzTwinJacobian_lt`,
  `aeval_imag_charpoly_lorenzTwinJacobian_eq`, `exists_re_pos_charpoly_lorenzTwinJacobian_gt`.
- Section 5.1 (`\label{sec:results}`, line 395, 4D Lorenz subspace-attractor extension):
  `lorenz4DField`, `lorenz4DField_proj_eq_lorenzField`, `lorenz4DField_three_eq_zero_iff`,
  `hasDerivAt_lorenz4D_lift_zero`, `hasDerivAt_lorenz4D_fourth_exp`, `tendsto_exp_neg_smul_atTop`,
  `eq_exp_neg_and_tendsto_lorenz4D_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_08771

/-! ### 1. Coupled Stuart–Landau oscillators -/

section StuartLandau

/-- Four-dimensional vector field of two unidirectionally coupled Stuart–Landau oscillators with
state $(x_1, y_1, x_2, y_2) = (x_0, x_1, x_2, x_3)$ and coupling parameter $\mu$. -/
def stuartLandauField (R₁ R₂ ω₁ ω₂ μ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-ω₁ * x 1 + (R₁ ^ 2 - (x 0 ^ 2 + x 1 ^ 2)) * x 0 + μ * (x 0 * x 2 + x 1 * x 3),
    ω₁ * x 0 + (R₁ ^ 2 - (x 0 ^ 2 + x 1 ^ 2)) * x 1 + μ * (x 0 * x 3 - x 1 * x 2),
    -ω₂ * x 3 + (R₂ ^ 2 - (x 2 ^ 2 + x 3 ^ 2)) * x 2,
    ω₂ * x 2 + (R₂ ^ 2 - (x 2 ^ 2 + x 3 ^ 2)) * x 3]

lemma stuartLandauField_def (R₁ R₂ ω₁ ω₂ μ : ℝ) :
    stuartLandauField R₁ R₂ ω₁ ω₂ μ = fun x ↦
      ![-ω₁ * x 1 + (R₁ ^ 2 - (x 0 ^ 2 + x 1 ^ 2)) * x 0 + μ * (x 0 * x 2 + x 1 * x 3),
        ω₁ * x 0 + (R₁ ^ 2 - (x 0 ^ 2 + x 1 ^ 2)) * x 1 + μ * (x 0 * x 3 - x 1 * x 2),
        -ω₂ * x 3 + (R₂ ^ 2 - (x 2 ^ 2 + x 3 ^ 2)) * x 2,
        ω₂ * x 2 + (R₂ ^ 2 - (x 2 ^ 2 + x 3 ^ 2)) * x 3] := rfl

@[simp, grind =] lemma stuartLandauField_zero_coord (R₁ R₂ ω₁ ω₂ μ : ℝ) (x : Fin 4 → ℝ) :
    stuartLandauField R₁ R₂ ω₁ ω₂ μ x 0 =
      -ω₁ * x 1 + (R₁ ^ 2 - (x 0 ^ 2 + x 1 ^ 2)) * x 0 + μ * (x 0 * x 2 + x 1 * x 3) := rfl

@[simp, grind =] lemma stuartLandauField_one_coord (R₁ R₂ ω₁ ω₂ μ : ℝ) (x : Fin 4 → ℝ) :
    stuartLandauField R₁ R₂ ω₁ ω₂ μ x 1 =
      ω₁ * x 0 + (R₁ ^ 2 - (x 0 ^ 2 + x 1 ^ 2)) * x 1 + μ * (x 0 * x 3 - x 1 * x 2) := rfl

@[simp, grind =] lemma stuartLandauField_two_coord (R₁ R₂ ω₁ ω₂ μ : ℝ) (x : Fin 4 → ℝ) :
    stuartLandauField R₁ R₂ ω₁ ω₂ μ x 2 = -ω₂ * x 3 + (R₂ ^ 2 - (x 2 ^ 2 + x 3 ^ 2)) * x 2 := rfl

@[simp, grind =] lemma stuartLandauField_three_coord (R₁ R₂ ω₁ ω₂ μ : ℝ) (x : Fin 4 → ℝ) :
    stuartLandauField R₁ R₂ ω₁ ω₂ μ x 3 = ω₂ * x 2 + (R₂ ^ 2 - (x 2 ^ 2 + x 3 ^ 2)) * x 3 := rfl

/-- The origin in $\mathbb{R}^4$ is an equilibrium of `stuartLandauField` for all parameters. -/
@[simp] theorem stuartLandauField_zero (R₁ R₂ ω₁ ω₂ μ : ℝ) :
    stuartLandauField R₁ R₂ ω₁ ω₂ μ 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Unilateral skew-product decoupling of `stuartLandauField`: the driver coordinates $(x_2, x_3)$
are completely independent of $(R_1, \omega_1, \mu, x_0, x_1)$. -/
theorem stuartLandauField_driver_eq (R₁ R₁' R₂ ω₁ ω₁' ω₂ μ μ' : ℝ)
    {x y : Fin 4 → ℝ} (h2 : x 2 = y 2) (h3 : x 3 = y 3) :
    stuartLandauField R₁ R₂ ω₁ ω₂ μ x 2 = stuartLandauField R₁' R₂ ω₁' ω₂ μ' y 2 ∧
      stuartLandauField R₁ R₂ ω₁ ω₂ μ x 3 = stuartLandauField R₁' R₂ ω₁' ω₂ μ' y 3 := by
  simp [h2, h3]

/-- Exact harmonic periodic orbit of the autonomous driver subsystem $(x_2, x_3)$: any trajectory
whose driver coordinates equal $(R_2 \cos(\omega_2 t + \phi_2), R_2 \sin(\omega_2 t + \phi_2))$
satisfies the third and fourth equations of `stuartLandauField`. -/
theorem hasDerivAt_stuartLandau_driver (R₁ R₂ ω₁ ω₂ μ φ₂ t : ℝ) {γ : ℝ → Fin 4 → ℝ}
    (hγ2 : ∀ s, γ s 2 = R₂ * Real.cos (ω₂ * s + φ₂))
    (hγ3 : ∀ s, γ s 3 = R₂ * Real.sin (ω₂ * s + φ₂)) :
    HasDerivAt (fun s ↦ γ s 2) (stuartLandauField R₁ R₂ ω₁ ω₂ μ (γ t) 2) t ∧
      HasDerivAt (fun s ↦ γ s 3) (stuartLandauField R₁ R₂ ω₁ ω₂ μ (γ t) 3) t := by
  have hphase : HasDerivAt (fun s : ℝ ↦ ω₂ * s + φ₂) ω₂ t :=
    (((hasDerivAt_id' t).const_mul ω₂).add_const φ₂).congr_deriv (mul_one ω₂)
  have hrad : γ t 2 ^ 2 + γ t 3 ^ 2 = R₂ ^ 2 := by
    rw [hγ2 t, hγ3 t]; linear_combination R₂ ^ 2 * Real.sin_sq_add_cos_sq (ω₂ * t + φ₂)
  rw [show (fun s ↦ γ s 2) = fun s ↦ R₂ * Real.cos (ω₂ * s + φ₂) from funext hγ2,
    show (fun s ↦ γ s 3) = fun s ↦ R₂ * Real.sin (ω₂ * s + φ₂) from funext hγ3]
  exact ⟨(hphase.cos.const_mul R₂).congr_deriv (by
      rw [stuartLandauField_two_coord, hrad, hγ3 t]; ring),
    (hphase.sin.const_mul R₂).congr_deriv (by
      rw [stuartLandauField_three_coord, hrad, hγ2 t]; ring)⟩

/-- Complex normal-form identity for the driven Stuart–Landau oscillator: writing
$z_1 = x_0 + i x_1$ and $z_2 = x_2 + i x_3$, the first two equations of `stuartLandauField`
assemble to $\dot{z}_1 = (i\omega_1 + R_1^2 - (x_0^2 + x_1^2)) z_1 + \mu \bar{z}_1 z_2$. -/
theorem stuartLandauField_complex_osc1 (R₁ R₂ ω₁ ω₂ μ : ℝ) (x : Fin 4 → ℝ) :
    (stuartLandauField R₁ R₂ ω₁ ω₂ μ x 0 : ℂ) +
        Complex.I * (stuartLandauField R₁ R₂ ω₁ ω₂ μ x 1 : ℂ) =
      (Complex.I * (ω₁ : ℂ) + ((R₁ : ℂ) ^ 2 - ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2))) *
          ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) +
        (μ : ℂ) * star ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) *
          ((x 2 : ℂ) + Complex.I * (x 3 : ℂ)) := by
  apply Complex.ext <;> simp [stuartLandauField_zero_coord, stuartLandauField_one_coord] <;> ring

/-- Irrationality (incommensurability) of the unforced frequency ratio $\omega_1 / \omega_2$ for
$\omega_1 = 1/\pi$ and $\omega_2 = 1$. -/
theorem irrational_stuartLandau_freq_ratio : Irrational ((1 / Real.pi) / 1) := by
  simpa only [div_one, one_div] using irrational_pi.inv

/-- Critical coupling threshold $\mu_c = \frac{|\omega_2 - 2\omega_1|}{2 R_2}$ for $2:1$ Adler
phase synchronization in `stuartLandauField`. -/
noncomputable def stuartLandauSyncThreshold (R₂ ω₁ ω₂ : ℝ) : ℝ :=
  |ω₂ - 2 * ω₁| / (2 * R₂)

lemma stuartLandauSyncThreshold_def (R₂ ω₁ ω₂ : ℝ) :
    stuartLandauSyncThreshold R₂ ω₁ ω₂ = |ω₂ - 2 * ω₁| / (2 * R₂) := rfl

@[simp, grind =] lemma stuartLandauSyncThreshold_apply (R₂ ω₁ ω₂ : ℝ) :
    stuartLandauSyncThreshold R₂ ω₁ ω₂ = |ω₂ - 2 * ω₁| / (2 * R₂) := rfl

/-- Tight numerical enclosure $0.908 < \mu_c < 0.909$ of `stuartLandauSyncThreshold` at
$R_2 = 1/5$, $\omega_1 = 1/\pi$, and $\omega_2 = 1$. -/
theorem stuartLandauSyncThreshold_paper_bounds :
    (0.908 : ℝ) < stuartLandauSyncThreshold (1 / 5) (1 / Real.pi) 1 ∧
      stuartLandauSyncThreshold (1 / 5) (1 / Real.pi) 1 < 0.909 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := by linarith
  have h2pi_lt_one : 2 * (1 / Real.pi) < 1 := by rw [mul_one_div, div_lt_one hpi_pos]; linarith
  have heq : stuartLandauSyncThreshold (1 / 5) (1 / Real.pi) 1 = 5 / 2 - 5 / Real.pi := by
    rw [stuartLandauSyncThreshold_apply, abs_of_pos (by linarith)]; ring
  rw [heq]
  exact ⟨by linarith [show 5 / Real.pi < 5 / 3.1415 by gcongr,
      show (0.908 : ℝ) < 5 / 2 - 5 / 3.1415 by norm_num],
    by linarith [show 5 / 3.1416 < 5 / Real.pi by gcongr,
      show 5 / 2 - 5 / (3.1416 : ℝ) < 0.909 by norm_num]⟩

/-- Above the synchronization threshold ($\mu \ge \frac{|\omega_2 - 2\omega_1|}{2 R_2}$ with
$R_1, R_2, \mu > 0$), `stuartLandauField` admits an exact $2:1$ phase-locked periodic solution
whose driven oscillator has positive amplitude $r_1 > 0$ and locks to half the driver frequency
$\omega_2 / 2$, with period $4\pi / \omega_2$ whenever $\omega_2 \ne 0$. -/
theorem exists_stuartLandau_two_to_one_orbit {R₁ R₂ ω₁ ω₂ μ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hμ_pos : 0 < μ)
    (hμ : stuartLandauSyncThreshold R₂ ω₁ ω₂ ≤ μ) :
    ∃ r₁ > 0, ∃ ψ : ℝ,
      let γ : ℝ → Fin 4 → ℝ := fun t ↦
        ![r₁ * Real.cos ((ω₂ / 2) * t - ψ / 2),
          r₁ * Real.sin ((ω₂ / 2) * t - ψ / 2),
          R₂ * Real.cos (ω₂ * t),
          R₂ * Real.sin (ω₂ * t)]
      (∀ t : ℝ, ∀ i : Fin 4,
          HasDerivAt (fun s ↦ γ s i) (stuartLandauField R₁ R₂ ω₁ ω₂ μ (γ t) i) t) ∧
        (ω₂ ≠ 0 → ∀ t : ℝ, γ (t + 4 * Real.pi / ω₂) = γ t) := by
  have h2R₂ : 0 < 2 * R₂ := by positivity
  have h2μR₂ : 0 < 2 * μ * R₂ := by positivity
  have habs : |ω₂ - 2 * ω₁| ≤ 2 * μ * R₂ := by
    linarith [(div_le_iff₀ h2R₂).mp (by simpa [stuartLandauSyncThreshold_apply] using hμ)]
  let s : ℝ := (ω₂ - 2 * ω₁) / (2 * μ * R₂)
  have hs_abs : |s| ≤ 1 := by
    dsimp [s]; rw [abs_div, abs_of_pos h2μR₂, div_le_one h2μR₂]; exact habs
  obtain ⟨hs_lo, hs_hi⟩ := abs_le.mp hs_abs
  let ψ : ℝ := Real.arcsin s
  have hcos_nonneg : 0 ≤ Real.cos ψ := Real.cos_arcsin_nonneg s
  have hfreq : ω₁ + μ * R₂ * Real.sin ψ = ω₂ / 2 := by
    have h1 : 2 * μ * R₂ * Real.sin ψ = ω₂ - 2 * ω₁ := by
      rw [Real.sin_arcsin hs_lo hs_hi]; exact mul_div_cancel₀ (ω₂ - 2 * ω₁) h2μR₂.ne'
    linarith
  have hrad_pos : 0 < R₁ ^ 2 + μ * R₂ * Real.cos ψ := by positivity
  let r₁ : ℝ := Real.sqrt (R₁ ^ 2 + μ * R₂ * Real.cos ψ)
  have hr₁_sq : r₁ ^ 2 = R₁ ^ 2 + μ * R₂ * Real.cos ψ := Real.sq_sqrt hrad_pos.le
  refine ⟨r₁, Real.sqrt_pos.mpr hrad_pos, ψ, ?_⟩
  let γ : ℝ → Fin 4 → ℝ := fun t ↦
    ![r₁ * Real.cos ((ω₂ / 2) * t - ψ / 2), r₁ * Real.sin ((ω₂ / 2) * t - ψ / 2),
      R₂ * Real.cos (ω₂ * t), R₂ * Real.sin (ω₂ * t)]
  change (∀ t : ℝ, ∀ i : Fin 4,
      HasDerivAt (fun s ↦ γ s i) (stuartLandauField R₁ R₂ ω₁ ω₂ μ (γ t) i) t) ∧
    (ω₂ ≠ 0 → ∀ t : ℝ, γ (t + 4 * Real.pi / ω₂) = γ t)
  refine ⟨fun t i ↦ ?_, fun hω₂ t ↦ ?_⟩
  · let θ₁ : ℝ := (ω₂ / 2) * t - ψ / 2
    have hθ₁_deriv : HasDerivAt (fun τ : ℝ ↦ (ω₂ / 2) * τ - ψ / 2) (ω₂ / 2) t :=
      (((hasDerivAt_id' t).const_mul (ω₂ / 2)).sub_const (ψ / 2)).congr_deriv (mul_one _)
    have hrad1 : γ t 0 ^ 2 + γ t 1 ^ 2 = R₁ ^ 2 + μ * R₂ * Real.cos ψ := by
      dsimp [γ]; linear_combination r₁ ^ 2 * Real.sin_sq_add_cos_sq θ₁ + hr₁_sq
    have hdiff_angle : ω₂ * t - θ₁ = θ₁ + ψ := by dsimp [θ₁]; ring
    have hdot : γ t 0 * γ t 2 + γ t 1 * γ t 3 =
        r₁ * R₂ * (Real.cos θ₁ * Real.cos ψ - Real.sin θ₁ * Real.sin ψ) := by
      dsimp [γ]
      calc r₁ * Real.cos θ₁ * (R₂ * Real.cos (ω₂ * t)) +
            r₁ * Real.sin θ₁ * (R₂ * Real.sin (ω₂ * t))
          = r₁ * R₂ * Real.cos (ω₂ * t - θ₁) := by rw [Real.cos_sub (ω₂ * t) θ₁]; ring
        _ = r₁ * R₂ * (Real.cos θ₁ * Real.cos ψ - Real.sin θ₁ * Real.sin ψ) := by
            rw [hdiff_angle, Real.cos_add]
    have hcross : γ t 0 * γ t 3 - γ t 1 * γ t 2 =
        r₁ * R₂ * (Real.sin θ₁ * Real.cos ψ + Real.cos θ₁ * Real.sin ψ) := by
      dsimp [γ]
      calc r₁ * Real.cos θ₁ * (R₂ * Real.sin (ω₂ * t)) -
            r₁ * Real.sin θ₁ * (R₂ * Real.cos (ω₂ * t))
          = r₁ * R₂ * Real.sin (ω₂ * t - θ₁) := by rw [Real.sin_sub (ω₂ * t) θ₁]; ring
        _ = r₁ * R₂ * (Real.sin θ₁ * Real.cos ψ + Real.cos θ₁ * Real.sin ψ) := by
            rw [hdiff_angle, Real.sin_add]
    have hdrv := hasDerivAt_stuartLandau_driver R₁ R₂ ω₁ ω₂ μ 0 t (γ := γ)
      (fun τ ↦ by simp [γ]) (fun τ ↦ by simp [γ])
    fin_cases i
    · change HasDerivAt (fun s ↦ γ s 0) (stuartLandauField R₁ R₂ ω₁ ω₂ μ (γ t) 0) t
      refine (hθ₁_deriv.cos.const_mul r₁).congr_deriv ?_
      calc r₁ * (-Real.sin ((ω₂ / 2) * t - ψ / 2) * (ω₂ / 2))
          = -r₁ * Real.sin ((ω₂ / 2) * t - ψ / 2) * (ω₁ + μ * R₂ * Real.sin ψ) := by
            rw [hfreq]; ring
        _ = stuartLandauField R₁ R₂ ω₁ ω₂ μ (γ t) 0 := by
            rw [stuartLandauField_zero_coord, hrad1, hdot]; dsimp [γ, θ₁]; ring
    · change HasDerivAt (fun s ↦ γ s 1) (stuartLandauField R₁ R₂ ω₁ ω₂ μ (γ t) 1) t
      refine (hθ₁_deriv.sin.const_mul r₁).congr_deriv ?_
      calc r₁ * (Real.cos ((ω₂ / 2) * t - ψ / 2) * (ω₂ / 2))
          = r₁ * Real.cos ((ω₂ / 2) * t - ψ / 2) * (ω₁ + μ * R₂ * Real.sin ψ) := by
            rw [hfreq]; ring
        _ = stuartLandauField R₁ R₂ ω₁ ω₂ μ (γ t) 1 := by
            rw [stuartLandauField_one_coord, hrad1, hcross]; dsimp [γ, θ₁]; ring
    · exact hdrv.1
    · exact hdrv.2
  · have harg1 : (ω₂ / 2) * (t + 4 * Real.pi / ω₂) - ψ / 2 =
        ((ω₂ / 2) * t - ψ / 2) + 2 * Real.pi := by field_simp [hω₂]; ring
    have harg2 : ω₂ * (t + 4 * Real.pi / ω₂) = (ω₂ * t + 2 * Real.pi) + 2 * Real.pi := by
      field_simp [hω₂]; ring
    ext i; fin_cases i <;> simp [γ, harg1, harg2, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Below the synchronization threshold ($0 \le \mu < \frac{|\omega_2 - 2\omega_1|}{2 R_2}$ with
$R_2 > 0$), the $2:1$ Adler phase-detuning equation $\omega_2 - 2\omega_1 - 2\mu R_2 \sin\psi = 0$
has no real root $\psi \in \mathbb{R}$. -/
theorem stuartLandau_phase_drift_ne_zero_of_lt {R₂ ω₁ ω₂ μ : ℝ}
    (hR₂ : 0 < R₂) (hμ0 : 0 ≤ μ) (hμ : μ < stuartLandauSyncThreshold R₂ ω₁ ω₂) (ψ : ℝ) :
    ω₂ - 2 * ω₁ - 2 * μ * R₂ * Real.sin ψ ≠ 0 := by
  have h2R₂ : 0 < 2 * R₂ := by positivity
  have hlt : 2 * μ * R₂ < |ω₂ - 2 * ω₁| := by
    linarith [(lt_div_iff₀ h2R₂).mp (by simpa [stuartLandauSyncThreshold_apply] using hμ)]
  have hsin_le : |2 * μ * R₂ * Real.sin ψ| ≤ 2 * μ * R₂ := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * μ * R₂)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one ψ)
  intro heq; rw [sub_eq_zero.mp heq] at hlt; linarith

/-- Below the synchronization threshold ($0 \le \mu < \frac{|\omega_2 - 2\omega_1|}{2 R_2}$ with
$R_2 > 0$), `stuartLandauField` admits no constant-amplitude $2:1$ phase-locked trajectory
$\gamma(t) = (r_1 \cos((\omega_2/2)t - \psi/2), r_1 \sin((\omega_2/2)t - \psi/2),
R_2 \cos(\omega_2 t), R_2 \sin(\omega_2 t))$ with positive amplitude $r_1 > 0$. -/
theorem not_exists_stuartLandau_two_to_one_orbit_of_lt {R₁ R₂ ω₁ ω₂ μ : ℝ}
    (hR₂ : 0 < R₂) (hμ0 : 0 ≤ μ) (hμ : μ < stuartLandauSyncThreshold R₂ ω₁ ω₂) :
    ¬ ∃ r₁ > 0, ∃ ψ : ℝ,
      let γ : ℝ → Fin 4 → ℝ := fun t ↦
        ![r₁ * Real.cos ((ω₂ / 2) * t - ψ / 2),
          r₁ * Real.sin ((ω₂ / 2) * t - ψ / 2),
          R₂ * Real.cos (ω₂ * t),
          R₂ * Real.sin (ω₂ * t)]
      ∀ t : ℝ, ∀ i : Fin 4,
        HasDerivAt (fun s ↦ γ s i) (stuartLandauField R₁ R₂ ω₁ ω₂ μ (γ t) i) t := by
  rintro ⟨r₁, hr₁, ψ, hsol⟩
  let γ : ℝ → Fin 4 → ℝ := fun t ↦
    ![r₁ * Real.cos ((ω₂ / 2) * t - ψ / 2),
      r₁ * Real.sin ((ω₂ / 2) * t - ψ / 2),
      R₂ * Real.cos (ω₂ * t),
      R₂ * Real.sin (ω₂ * t)]
  have hθ : HasDerivAt (fun s : ℝ ↦ (ω₂ / 2) * s - ψ / 2) (ω₂ / 2) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul (ω₂ / 2)).sub_const (ψ / 2)).congr_deriv (mul_one _)
  have hd0 : HasDerivAt (fun s ↦ γ s 0) (r₁ * (-Real.sin ((ω₂ / 2) * 0 - ψ / 2) * (ω₂ / 2))) 0 :=
    hθ.cos.const_mul r₁
  have hd1 : HasDerivAt (fun s ↦ γ s 1) (r₁ * (Real.cos ((ω₂ / 2) * 0 - ψ / 2) * (ω₂ / 2))) 0 :=
    hθ.sin.const_mul r₁
  have heq0 := hd0.unique (hsol 0 0)
  have heq1 := hd1.unique (hsol 0 1)
  simp only [stuartLandauField_zero_coord, stuartLandauField_one_coord, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, mul_zero, zero_sub, Real.cos_neg, Real.sin_neg, Real.cos_zero,
    Real.sin_zero] at heq0 heq1
  have hsc := Real.sin_sq_add_cos_sq (ψ / 2)
  have hsin2 : Real.sin ψ = 2 * Real.sin (ψ / 2) * Real.cos (ψ / 2) := by
    conv_lhs => rw [show ψ = 2 * (ψ / 2) by ring, Real.sin_two_mul]
  have hcomb : r₁ * (ω₂ - 2 * ω₁ - 2 * μ * R₂ * Real.sin ψ) = 0 := by
    linear_combination 2 * Real.sin (ψ / 2) * heq0 + 2 * Real.cos (ψ / 2) * heq1 -
      r₁ * ω₂ * hsc + 2 * r₁ * ω₁ * hsc - 2 * μ * r₁ * R₂ * hsin2
  exact stuartLandau_phase_drift_ne_zero_of_lt hR₂ hμ0 hμ ψ
    ((mul_eq_zero.mp hcomb).resolve_left hr₁.ne')

end StuartLandau

/-! ### 2. Lorenz system -/

section Lorenz

/-- Three-dimensional Lorenz vector field $\dot{x} = \sigma(y - x)$, $\dot{y} = x(\mu - z) - y$,
$\dot{z} = x y - \beta z$ with state $(x, y, z) = (x_0, x_1, x_2)$. -/
def lorenzField (σ β μ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![σ * (x 1 - x 0), x 0 * (μ - x 2) - x 1, x 0 * x 1 - β * x 2]

lemma lorenzField_def (σ β μ : ℝ) :
    lorenzField σ β μ =
      fun x ↦ ![σ * (x 1 - x 0), x 0 * (μ - x 2) - x 1, x 0 * x 1 - β * x 2] := rfl

@[simp, grind =] lemma lorenzField_zero_coord (σ β μ : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ β μ x 0 = σ * (x 1 - x 0) := rfl

@[simp, grind =] lemma lorenzField_one_coord (σ β μ : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ β μ x 1 = x 0 * (μ - x 2) - x 1 := rfl

@[simp, grind =] lemma lorenzField_two_coord (σ β μ : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ β μ x 2 = x 0 * x 1 - β * x 2 := rfl

/-- The origin is an equilibrium of `lorenzField` for all $(\sigma, \beta, \mu)$. -/
@[simp] theorem lorenzField_zero (σ β μ : ℝ) : lorenzField σ β μ 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Equivariance of `lorenzField` under the half-turn involution $(x, y, z) \mapsto (-x, -y, z)$. -/
theorem lorenzField_symm (σ β μ : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ β μ ![-x 0, -x 1, x 2] =
      ![-lorenzField σ β μ x 0, -lorenzField σ β μ x 1, lorenzField σ β μ x 2] := by
  ext i; fin_cases i <;> simp <;> ring

/-- State-dependent Jacobian matrix of `lorenzField` at $x \in \mathbb{R}^3$. -/
def lorenzJacobian (σ β μ : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-σ, σ, 0], ![μ - x 2, -1, -x 0], ![x 1, x 0, -β]]

lemma lorenzJacobian_def (σ β μ : ℝ) (x : Fin 3 → ℝ) :
    lorenzJacobian σ β μ x =
      Matrix.of ![![-σ, σ, 0], ![μ - x 2, -1, -x 0], ![x 1, x 0, -β]] := rfl

/-- `lorenzJacobian σ β μ x` is the exact Fréchet derivative of `lorenzField σ β μ` at every state
$x \in \mathbb{R}^3$. -/
theorem hasFDerivAt_lorenzField (σ β μ : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (lorenzField σ β μ)
      (Matrix.toLin' (lorenzJacobian σ β μ x)).toContinuousLinearMap x := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (Matrix.toLin' (lorenzJacobian σ β μ x)).toContinuousLinearMap
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1) p1 x := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2) p2 x := p2.hasFDerivAt
  refine (hasFDerivAt_pi (φ := fun i y ↦ lorenzField σ β μ y i)
    (φ' := fun i ↦ (ContinuousLinearMap.proj i).comp L) |>.mpr fun i ↦ ?_).congr_fderiv
    (by ext v j; rfl)
  fin_cases i
  · change HasFDerivAt (fun y : Fin 3 → ℝ ↦ σ * (y 1 - y 0)) _ x
    refine ((hp1.sub hp0).const_mul σ).congr_fderiv ?_
    ext v; simp [L, p0, p1, lorenzJacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    ring
  · change HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 * (μ - y 2) - y 1) _ x
    refine ((hp0.mul ((hasFDerivAt_const μ x).sub hp2)).sub hp1).congr_fderiv ?_
    ext v; simp [L, p0, p1, p2, lorenzJacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    ring
  · change HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 * y 1 - β * y 2) _ x
    refine ((hp0.mul hp1).sub (hp2.const_mul β)).congr_fderiv ?_
    ext v; simp [L, p0, p1, p2, lorenzJacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    ring

/-- Constant divergence $\mathrm{tr}(D\mathrm{lorenzField}(x)) = -(\sigma + 1 + \beta)$ at every
state $x \in \mathbb{R}^3$. -/
@[simp] theorem trace_lorenzJacobian (σ β μ : ℝ) (x : Fin 3 → ℝ) :
    (lorenzJacobian σ β μ x).trace = -(σ + 1 + β) := by
  simp [lorenzJacobian, Matrix.trace, Fin.sum_univ_three]; ring

/-- At the classical Lorenz parameters $\sigma = 10$ and $\beta = 8/3$, the trace of
`lorenzJacobian` equals $-41/3$. -/
theorem trace_lorenzJacobian_paper (μ : ℝ) (x : Fin 3 → ℝ) :
    (lorenzJacobian 10 (8 / 3) μ x).trace = -41 / 3 := by
  rw [trace_lorenzJacobian]; norm_num

/-- Twin convection equilibria $(s\sqrt{\beta(\mu - 1)}, s\sqrt{\beta(\mu - 1)}, \mu - 1)^\top$ of
`lorenzField` for sign $s \in \{+1, -1\}$. -/
noncomputable def lorenzTwinEq (β μ s : ℝ) : Fin 3 → ℝ :=
  ![s * Real.sqrt (β * (μ - 1)), s * Real.sqrt (β * (μ - 1)), μ - 1]

lemma lorenzTwinEq_def (β μ s : ℝ) :
    lorenzTwinEq β μ s = ![s * Real.sqrt (β * (μ - 1)), s * Real.sqrt (β * (μ - 1)), μ - 1] := rfl

@[simp, grind =] lemma lorenzTwinEq_zero_coord (β μ s : ℝ) :
    lorenzTwinEq β μ s 0 = s * Real.sqrt (β * (μ - 1)) := rfl

@[simp, grind =] lemma lorenzTwinEq_one_coord (β μ s : ℝ) :
    lorenzTwinEq β μ s 1 = s * Real.sqrt (β * (μ - 1)) := rfl

@[simp, grind =] lemma lorenzTwinEq_two_coord (β μ s : ℝ) : lorenzTwinEq β μ s 2 = μ - 1 := rfl

/-- Complete equilibrium classification of `lorenzField` for $\mu > 1$, $\beta > 0$, and
$\sigma \ne 0$: the equilibria are precisely $0$, $C_+ = \mathrm{lorenzTwinEq}(\beta, \mu, 1)$, and
$C_- = \mathrm{lorenzTwinEq}(\beta, \mu, -1)$. -/
theorem lorenzField_eq_zero_iff {σ β μ : ℝ} (hσ : σ ≠ 0) (hβ : 0 < β) (hμ : 1 < μ)
    (x : Fin 3 → ℝ) :
    lorenzField σ β μ x = 0 ↔
      x = 0 ∨ x = lorenzTwinEq β μ 1 ∨ x = lorenzTwinEq β μ (-1) := by
  have hβμ_pos : 0 < β * (μ - 1) := mul_pos hβ (sub_pos.mpr hμ)
  have hsq : Real.sqrt (β * (μ - 1)) ^ 2 = β * (μ - 1) := Real.sq_sqrt hβμ_pos.le
  constructor
  · intro h
    have h0 : σ * (x 1 - x 0) = 0 := congr_fun h 0
    have h1 : x 0 * (μ - x 2) - x 1 = 0 := congr_fun h 1
    have h2 : x 0 * x 1 - β * x 2 = 0 := congr_fun h 2
    have hx1 : x 1 = x 0 := by linarith [(mul_eq_zero.mp h0).resolve_left hσ]
    rw [hx1] at h1 h2
    rcases mul_eq_zero.mp (show x 0 * (μ - 1 - x 2) = 0 by linarith) with hx0 | hx2_sub
    · left
      have hx2 : x 2 = 0 := by
        rw [hx0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h2
        exact h2.resolve_left hβ.ne'
      ext i; fin_cases i <;> simp [hx0, hx1, hx2]
    · right
      have hx2 : x 2 = μ - 1 := by linarith
      have hx0_sq : x 0 ^ 2 = Real.sqrt (β * (μ - 1)) ^ 2 := by rw [hsq]; rw [hx2] at h2; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx0_sq with hx0_pos | hx0_neg
      · left; ext i; fin_cases i <;> simp [hx0_pos, hx1, hx2]
      · right; ext i; fin_cases i <;> simp [hx0_neg, hx1, hx2]
  · rintro (rfl | rfl | rfl)
    · exact lorenzField_zero σ β μ
    · (ext i; fin_cases i <;> simp); linarith [hsq]
    · (ext i; fin_cases i <;> simp); linarith [hsq]

/-- Linearization matrix of `lorenzField` evaluated at `lorenzTwinEq β μ s`. -/
noncomputable def lorenzTwinJacobian (σ β μ s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-σ, σ, 0],
              ![1, -1, -(s * Real.sqrt (β * (μ - 1)))],
              ![s * Real.sqrt (β * (μ - 1)), s * Real.sqrt (β * (μ - 1)), -β]]

lemma lorenzTwinJacobian_def (σ β μ s : ℝ) :
    lorenzTwinJacobian σ β μ s =
      Matrix.of ![![-σ, σ, 0],
                  ![1, -1, -(s * Real.sqrt (β * (μ - 1)))],
                  ![s * Real.sqrt (β * (μ - 1)), s * Real.sqrt (β * (μ - 1)), -β]] := rfl

/-- `lorenzTwinJacobian` agrees identically with `lorenzJacobian` evaluated at
`lorenzTwinEq β μ s`. -/
theorem lorenzJacobian_twinEq (σ β μ s : ℝ) :
    lorenzJacobian σ β μ (lorenzTwinEq β μ s) = lorenzTwinJacobian σ β μ s := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lorenzJacobian, lorenzTwinJacobian]

/-- Exact characteristic polynomial of `lorenzTwinJacobian`: for $\beta(\mu - 1) \ge 0$ and
$s^2 = 1$,
$\chi_J(X) = X^3 + (\sigma + \beta + 1) X^2 + \beta(\sigma + \mu) X + 2\sigma\beta(\mu - 1)$. -/
theorem charpoly_lorenzTwinJacobian {σ β μ s : ℝ}
    (hβμ : 0 ≤ β * (μ - 1)) (hs : s ^ 2 = 1) :
    (lorenzTwinJacobian σ β μ s).charpoly =
      Polynomial.X ^ 3 + Polynomial.C (σ + β + 1) * Polynomial.X ^ 2 +
        Polynomial.C (β * (σ + μ)) * Polynomial.X +
        Polynomial.C (2 * σ * β * (μ - 1)) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hq2 : (s * Real.sqrt (β * (μ - 1))) ^ 2 = β * (μ - 1) := by
    calc (s * Real.sqrt (β * (μ - 1))) ^ 2
        = s ^ 2 * Real.sqrt (β * (μ - 1)) ^ 2 := by ring
      _ = β * (μ - 1) := by rw [hs, one_mul, Real.sq_sqrt hβμ]
  have hCq : Polynomial.C (s * Real.sqrt (β * (μ - 1))) *
      Polynomial.C (s * Real.sqrt (β * (μ - 1))) = Polynomial.C (β * (μ - 1)) := by
    rw [← map_mul, ← sq, hq2]
  rw [Matrix.charpoly, Matrix.det_fin_three,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ h01, Matrix.charmatrix_apply_ne _ _ _ h01.symm,
    Matrix.charmatrix_apply_ne _ _ _ h02, Matrix.charmatrix_apply_ne _ _ _ h02.symm,
    Matrix.charmatrix_apply_ne _ _ _ h12, Matrix.charmatrix_apply_ne _ _ _ h12.symm]
  rw [show lorenzTwinJacobian σ β μ s 0 0 = -σ from rfl,
    show lorenzTwinJacobian σ β μ s 0 1 = σ from rfl,
    show lorenzTwinJacobian σ β μ s 0 2 = 0 from rfl,
    show lorenzTwinJacobian σ β μ s 1 0 = 1 from rfl,
    show lorenzTwinJacobian σ β μ s 1 1 = -1 from rfl,
    show lorenzTwinJacobian σ β μ s 1 2 = -(s * Real.sqrt (β * (μ - 1))) from rfl,
    show lorenzTwinJacobian σ β μ s 2 0 = s * Real.sqrt (β * (μ - 1)) from rfl,
    show lorenzTwinJacobian σ β μ s 2 1 = s * Real.sqrt (β * (μ - 1)) from rfl,
    show lorenzTwinJacobian σ β μ s 2 2 = -β from rfl]
  simp only [map_zero, map_one, map_neg]
  linear_combination (Polynomial.X + 2 * Polynomial.C σ) * hCq +
    (by simp only [map_add, map_sub, map_mul, map_one, map_ofNat]; ring :
      0 = Polynomial.X ^ 3 + Polynomial.C (σ + β + 1) * Polynomial.X ^ 2 +
        Polynomial.C (β * (σ + μ)) * Polynomial.X + Polynomial.C (2 * σ * β * (μ - 1)) -
        ((Polynomial.X + Polynomial.C σ) *
          ((Polynomial.X + 1) * (Polynomial.X + Polynomial.C β) + Polynomial.C (β * (μ - 1))) +
          Polynomial.C σ * (-(Polynomial.X + Polynomial.C β) + Polynomial.C (β * (μ - 1)))))

/-- Exact subcritical Hopf bifurcation parameter
$\mu_{\mathrm{Hopf}}(\sigma, \beta) = \frac{\sigma(\sigma + \beta + 3)}{\sigma - \beta - 1}$ for
the twin equilibria of `lorenzField`. -/
noncomputable def lorenzHopfThreshold (σ β : ℝ) : ℝ := σ * (σ + β + 3) / (σ - β - 1)

lemma lorenzHopfThreshold_def (σ β : ℝ) :
    lorenzHopfThreshold σ β = σ * (σ + β + 3) / (σ - β - 1) := rfl

@[simp, grind =] lemma lorenzHopfThreshold_apply (σ β : ℝ) :
    lorenzHopfThreshold σ β = σ * (σ + β + 3) / (σ - β - 1) := rfl

/-- At the classical Lorenz parameters $\sigma = 10$ and $\beta = 8/3$, `lorenzHopfThreshold`
evaluates to $470/19 \in (24.736, 24.74)$. -/
theorem lorenzHopfThreshold_paper_eq :
    lorenzHopfThreshold 10 (8 / 3) = 470 / 19 ∧
      (24.736 : ℝ) < 470 / 19 ∧ (470 / 19 : ℝ) < 24.74 := by
  rw [lorenzHopfThreshold_apply]; norm_num

/-- Whenever $\beta > 0$ and $\beta + 1 < \sigma$, the Hopf threshold satisfies
$1 < \mu_{\mathrm{Hopf}}(\sigma, \beta)$. -/
theorem one_lt_lorenzHopfThreshold {σ β : ℝ} (hβ : 0 < β) (hσ : β + 1 < σ) :
    1 < lorenzHopfThreshold σ β := by
  rw [lorenzHopfThreshold_apply, one_lt_div (by linarith)]; nlinarith

private lemma lorenz_routh_hurwitz_identity (σ β μ : ℝ) :
    (σ + β + 1) * (β * (σ + μ)) - 2 * σ * β * (μ - 1) =
      β * (σ * (σ + β + 3) - (σ - β - 1) * μ) := by ring

private lemma aeval_charpoly_lorenzTwinJacobian {σ β μ s : ℝ}
    (hβμ : 0 ≤ β * (μ - 1)) (hs : s ^ 2 = 1) (z : ℂ) :
    Polynomial.aeval z (lorenzTwinJacobian σ β μ s).charpoly =
      z ^ 3 + ((σ + β + 1 : ℝ) : ℂ) * z ^ 2 + ((β * (σ + μ) : ℝ) : ℂ) * z +
        ((2 * σ * β * (μ - 1) : ℝ) : ℂ) := by
  rw [charpoly_lorenzTwinJacobian hβμ hs]
  simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]

/-- Subcritical linear stability of `lorenzTwinJacobian`: for $\beta > 0$, $\beta + 1 < \sigma$,
$1 < \mu < \mu_{\mathrm{Hopf}}(\sigma, \beta)$, and $s^2 = 1$, every complex root $z \in \mathbb{C}$
of `(lorenzTwinJacobian σ β μ s).charpoly` has strictly negative real part $\mathrm{Re}(z) < 0$. -/
theorem re_neg_of_charpoly_lorenzTwinJacobian_lt {σ β μ s : ℝ}
    (hβ : 0 < β) (hσ : β + 1 < σ) (hμ1 : 1 < μ)
    (hμ : μ < lorenzHopfThreshold σ β) (hs : s ^ 2 = 1)
    {z : ℂ} (hz : Polynomial.aeval z (lorenzTwinJacobian σ β μ s).charpoly = 0) :
    z.re < 0 := by
  have hβμ : 0 < β * (μ - 1) := mul_pos hβ (sub_pos.mpr hμ1)
  have hden : 0 < σ - β - 1 := by linarith
  have hlt_num : (σ - β - 1) * μ < σ * (σ + β + 3) := by
    linarith [(lt_div_iff₀ hden).mp (by simpa [lorenzHopfThreshold_apply] using hμ)]
  let a₂ : ℝ := σ + β + 1
  let a₁ : ℝ := β * (σ + μ)
  let a₀ : ℝ := 2 * σ * β * (μ - 1)
  have ha₂ : 0 < a₂ := by dsimp [a₂]; linarith
  have ha₁ : 0 < a₁ := by dsimp [a₁]; nlinarith
  have ha₀ : 0 < a₀ := by dsimp [a₀]; nlinarith
  have hRH : 0 < a₂ * a₁ - a₀ := by
    dsimp [a₂, a₁, a₀]; rw [lorenz_routh_hurwitz_identity]; exact mul_pos hβ (by linarith)
  rw [aeval_charpoly_lorenzTwinJacobian hβμ.le hs] at hz
  change z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 at hz
  let x : ℝ := z.re
  let y : ℝ := z.im
  rw [show z = (x : ℂ) + (y : ℂ) * Complex.I from (Complex.re_add_im z).symm] at hz
  have hre : x ^ 3 - 3 * x * y ^ 2 + a₂ * (x ^ 2 - y ^ 2) + a₁ * x + a₀ = 0 := by
    have h := congr_arg Complex.re hz
    simp only [pow_three, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re] at h
    linarith
  have him : y * (3 * x ^ 2 + 2 * a₂ * x + a₁ - y ^ 2) = 0 := by
    have h := congr_arg Complex.im hz
    simp only [pow_three, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im] at h
    linarith
  by_contra hx_nonneg
  have hx0 : 0 ≤ x := not_lt.mp hx_nonneg
  rcases mul_eq_zero.mp him with hy0 | hy2_eq
  · rw [hy0] at hre; nlinarith [pow_nonneg hx0 3, sq_nonneg x]
  · have hy2 : y ^ 2 = 3 * x ^ 2 + 2 * a₂ * x + a₁ := by linarith
    have horlando : 8 * x ^ 3 + 8 * a₂ * x ^ 2 + 2 * (a₂ ^ 2 + a₁) * x + (a₂ * a₁ - a₀) = 0 := by
      linear_combination -hre - (3 * x + a₂) * hy2
    linarith [show 0 ≤ 8 * x ^ 3 by positivity, show 0 ≤ 8 * a₂ * x ^ 2 by positivity,
      show 0 ≤ 2 * (a₂ ^ 2 + a₁) * x by positivity]

/-- Critical imaginary eigenvalue pair at $\mu = \mu_{\mathrm{Hopf}}(\sigma, \beta)$: for
$\beta > 0$, $\beta + 1 < \sigma$, and $s^2 = 1$,
$z = \pm i \sqrt{\beta(\sigma + \mu_{\mathrm{Hopf}}(\sigma, \beta))}$ are pure imaginary nonzero
roots of `(lorenzTwinJacobian σ β (lorenzHopfThreshold σ β) s).charpoly`. -/
theorem aeval_imag_charpoly_lorenzTwinJacobian_eq {σ β s : ℝ}
    (hβ : 0 < β) (hσ : β + 1 < σ) (hs : s ^ 2 = 1) :
    let z : ℂ := Complex.I * (Real.sqrt (β * (σ + lorenzHopfThreshold σ β)) : ℂ)
    Polynomial.aeval z
        (lorenzTwinJacobian σ β (lorenzHopfThreshold σ β) s).charpoly = 0 ∧
      Polynomial.aeval (-z)
        (lorenzTwinJacobian σ β (lorenzHopfThreshold σ β) s).charpoly = 0 ∧
      z.re = 0 ∧ z.im ≠ 0 := by
  let μ : ℝ := lorenzHopfThreshold σ β
  have hμ1 : 1 < μ := one_lt_lorenzHopfThreshold hβ hσ
  have hβμ : 0 < β * (μ - 1) := mul_pos hβ (sub_pos.mpr hμ1)
  have hden : 0 < σ - β - 1 := by linarith
  have heq_num : (σ - β - 1) * μ = σ * (σ + β + 3) := by
    dsimp [μ, lorenzHopfThreshold]; exact mul_div_cancel₀ _ hden.ne'
  have hRH0 : (σ + β + 1) * (β * (σ + μ)) = 2 * σ * β * (μ - 1) := by
    have h := lorenz_routh_hurwitz_identity σ β μ
    rw [heq_num, sub_self, mul_zero] at h; linarith
  have hω_pos : 0 < β * (σ + μ) := mul_pos hβ (by linarith)
  let ω : ℝ := Real.sqrt (β * (σ + μ))
  have hω2 : ω ^ 2 = β * (σ + μ) := Real.sq_sqrt hω_pos.le
  intro z
  have hz_eq : z = Complex.I * (ω : ℂ) := rfl
  refine ⟨?_, ?_, by simp [hz_eq], by simpa [hz_eq] using (Real.sqrt_pos.mpr hω_pos).ne'⟩
  · rw [aeval_charpoly_lorenzTwinJacobian hβμ.le hs, hz_eq, ← hRH0, ← hω2]; push_cast
    calc (Complex.I * (ω : ℂ)) ^ 3 + ((σ : ℂ) + β + 1) * (Complex.I * ω) ^ 2 +
          (ω : ℂ) ^ 2 * (Complex.I * ω) + ((σ : ℂ) + β + 1) * ω ^ 2
        = (Complex.I ^ 2 + 1) * (Complex.I * (ω : ℂ) ^ 3 + ((σ : ℂ) + β + 1) * ω ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  · rw [aeval_charpoly_lorenzTwinJacobian hβμ.le hs, hz_eq, ← hRH0, ← hω2]; push_cast
    calc (-(Complex.I * (ω : ℂ))) ^ 3 + ((σ : ℂ) + β + 1) * (-(Complex.I * ω)) ^ 2 +
          (ω : ℂ) ^ 2 * (-(Complex.I * ω)) + ((σ : ℂ) + β + 1) * ω ^ 2
        = (Complex.I ^ 2 + 1) * (-Complex.I * (ω : ℂ) ^ 3 + ((σ : ℂ) + β + 1) * ω ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring

/-- Supercritical linear instability of `lorenzTwinJacobian`: for $\beta > 0$, $\beta + 1 < \sigma$,
$\mu > \mu_{\mathrm{Hopf}}(\sigma, \beta)$, and $s^2 = 1$, there exists a complex root
$z \in \mathbb{C}$ of `(lorenzTwinJacobian σ β μ s).charpoly` with strictly positive real part
$\mathrm{Re}(z) > 0$. -/
theorem exists_re_pos_charpoly_lorenzTwinJacobian_gt {σ β μ s : ℝ}
    (hβ : 0 < β) (hσ : β + 1 < σ)
    (hμ : lorenzHopfThreshold σ β < μ) (hs : s ^ 2 = 1) :
    ∃ z : ℂ, Polynomial.aeval z (lorenzTwinJacobian σ β μ s).charpoly = 0 ∧ 0 < z.re := by
  have hμ1 : 1 < μ := (one_lt_lorenzHopfThreshold hβ hσ).trans hμ
  have hβμ : 0 < β * (μ - 1) := mul_pos hβ (sub_pos.mpr hμ1)
  have hden : 0 < σ - β - 1 := by linarith
  have hgt_num : σ * (σ + β + 3) < (σ - β - 1) * μ := by
    linarith [(div_lt_iff₀ hden).mp (by simpa [lorenzHopfThreshold_apply] using hμ)]
  let a₂ : ℝ := σ + β + 1
  let a₁ : ℝ := β * (σ + μ)
  let a₀ : ℝ := 2 * σ * β * (μ - 1)
  have ha₂ : 1 < a₂ := by dsimp [a₂]; linarith
  have ha₁ : 0 < a₁ := by dsimp [a₁]; nlinarith
  have ha₀ : 0 < a₀ := by dsimp [a₀]; nlinarith
  have hRH : a₂ * a₁ < a₀ := by
    have h := lorenz_routh_hurwitz_identity σ β μ
    dsimp [a₂, a₁, a₀]; linarith [mul_neg_of_pos_of_neg hβ (by linarith :
      σ * (σ + β + 3) - (σ - β - 1) * μ < 0)]
  let g : ℝ → ℝ := fun x ↦ x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀
  let M : ℝ := a₂ + a₀ + 1
  have hg_hi : 0 < g (-a₂) := by
    dsimp [g]; linarith [show (-a₂) ^ 3 + a₂ * (-a₂) ^ 2 + a₁ * (-a₂) + a₀ = a₀ - a₂ * a₁ by ring]
  have hg_lo : g (-M) < 0 := by
    have hM1 : 1 ≤ M := by dsimp [M]; linarith
    have hM_sq : 1 ≤ M ^ 2 := by nlinarith
    have hprod : a₀ + 1 ≤ M ^ 2 * (M - a₂) := by
      rw [show M - a₂ = a₀ + 1 by dsimp [M]; ring]; nlinarith
    linarith [show g (-M) = -M ^ 2 * (M - a₂) - a₁ * M + a₀ by dsimp [g]; ring,
      mul_pos ha₁ (by linarith : 0 < M)]
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (by dsimp [M]; linarith : -M ≤ -a₂)
    hg_cont.continuousOn ⟨hg_lo.le, hg_hi.le⟩
  have hr_lt : r < -a₂ := lt_of_le_of_ne hr_mem.2 fun h ↦ hg_hi.ne' (h ▸ hr_eq)
  let b₁ : ℝ := a₂ + r
  let b₀ : ℝ := r ^ 2 + a₂ * r + a₁
  have hb₁_neg : b₁ < 0 := by dsimp [b₁]; linarith
  have hfac : ∀ z : ℂ, z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) =
      (z - (r : ℂ)) * (z ^ 2 + (b₁ : ℂ) * z + (b₀ : ℂ)) := fun z ↦ by
    have hrC : ((g r : ℝ) : ℂ) = 0 := by rw [hr_eq, Complex.ofReal_zero]
    dsimp [g, b₁, b₀] at hrC ⊢; push_cast at hrC ⊢; linear_combination hrC
  by_cases hdisc : 0 ≤ b₁ ^ 2 - 4 * b₀
  · let s_disc : ℝ := Real.sqrt (b₁ ^ 2 - 4 * b₀)
    let x_root : ℝ := (-b₁ + s_disc) / 2
    have hx_pos : 0 < x_root := by dsimp [x_root]; linarith [Real.sqrt_nonneg (b₁ ^ 2 - 4 * b₀)]
    have hx_quad : x_root ^ 2 + b₁ * x_root + b₀ = 0 := by
      dsimp [x_root]; linear_combination (1 / 4 : ℝ) * Real.sq_sqrt hdisc
    refine ⟨(x_root : ℂ), ?_, by simpa using hx_pos⟩
    rw [aeval_charpoly_lorenzTwinJacobian hβμ.le hs]
    change (x_root : ℂ) ^ 3 + (a₂ : ℂ) * (x_root : ℂ) ^ 2 + (a₁ : ℂ) * (x_root : ℂ) + (a₀ : ℂ) = 0
    rw [hfac, show (x_root : ℂ) ^ 2 + (b₁ : ℂ) * (x_root : ℂ) + (b₀ : ℂ) = 0 from
      by exact_mod_cast hx_quad, mul_zero]
  · have hdisc_pos : 0 < 4 * b₀ - b₁ ^ 2 := by linarith
    let s_disc : ℝ := Real.sqrt (4 * b₀ - b₁ ^ 2)
    let z : ℂ := ((-b₁ / 2 : ℝ) : ℂ) + Complex.I * ((s_disc / 2 : ℝ) : ℂ)
    have hz_quad : z ^ 2 + (b₁ : ℂ) * z + (b₀ : ℂ) = 0 := by
      dsimp [z]
      have hsC : (s_disc : ℂ) ^ 2 = 4 * (b₀ : ℂ) - (b₁ : ℂ) ^ 2 :=
        by exact_mod_cast Real.sq_sqrt hdisc_pos.le
      calc (((-b₁ / 2 : ℝ) : ℂ) + Complex.I * ((s_disc / 2 : ℝ) : ℂ)) ^ 2 +
            (b₁ : ℂ) * (((-b₁ / 2 : ℝ) : ℂ) + Complex.I * ((s_disc / 2 : ℝ) : ℂ)) + (b₀ : ℂ)
          = -((b₁ : ℂ) ^ 2) / 4 + Complex.I ^ 2 * ((s_disc : ℂ) ^ 2 / 4) + (b₀ : ℂ) := by
            push_cast; ring
        _ = 0 := by rw [Complex.I_sq, hsC]; ring
    refine ⟨z, ?_, by simp [z]; linarith⟩
    rw [aeval_charpoly_lorenzTwinJacobian hβμ.le hs]
    change z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0
    rw [hfac, hz_quad, mul_zero]

end Lorenz

/-! ### 3. Augmented 4D Lorenz system with subspace attractor -/

section Lorenz4D

/-- Four-dimensional Lorenz vector field augmented by an exponentially decaying fourth state
coordinate $\dot{w} = -w$ with state $(x, y, z, w) = (x_0, x_1, x_2, x_3)$. -/
def lorenz4DField (σ β μ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![σ * (x 1 - x 0), x 0 * (μ - x 2) - x 1, x 0 * x 1 - β * x 2, -x 3]

lemma lorenz4DField_def (σ β μ : ℝ) :
    lorenz4DField σ β μ =
      fun x ↦ ![σ * (x 1 - x 0), x 0 * (μ - x 2) - x 1, x 0 * x 1 - β * x 2, -x 3] := rfl

@[simp, grind =] lemma lorenz4DField_zero_coord (σ β μ : ℝ) (x : Fin 4 → ℝ) :
    lorenz4DField σ β μ x 0 = σ * (x 1 - x 0) := rfl

@[simp, grind =] lemma lorenz4DField_one_coord (σ β μ : ℝ) (x : Fin 4 → ℝ) :
    lorenz4DField σ β μ x 1 = x 0 * (μ - x 2) - x 1 := rfl

@[simp, grind =] lemma lorenz4DField_two_coord (σ β μ : ℝ) (x : Fin 4 → ℝ) :
    lorenz4DField σ β μ x 2 = x 0 * x 1 - β * x 2 := rfl

@[simp, grind =] lemma lorenz4DField_three_coord (σ β μ : ℝ) (x : Fin 4 → ℝ) :
    lorenz4DField σ β μ x 3 = -x 3 := rfl

/-- The origin in $\mathbb{R}^4$ is an equilibrium of `lorenz4DField` for all
$(\sigma, \beta, \mu)$. -/
@[simp] theorem lorenz4DField_zero (σ β μ : ℝ) : lorenz4DField σ β μ 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Projection of `lorenz4DField` onto its first three coordinates coincides with `lorenzField`
evaluated on the projected state $(x_0, x_1, x_2)$, decoupled from $x_3$. -/
theorem lorenz4DField_proj_eq_lorenzField (σ β μ : ℝ) (x : Fin 4 → ℝ) :
    (fun i : Fin 3 ↦ lorenz4DField σ β μ x i.castSucc) =
      lorenzField σ β μ (fun i : Fin 3 ↦ x i.castSucc) := by
  ext i; fin_cases i <;> rfl

/-- Hyperplane invariance of $\{x \in \mathbb{R}^4 \mid x_3 = 0\}$ under `lorenz4DField`: the
fourth velocity component vanishes if and only if $x_3 = 0$. -/
theorem lorenz4DField_three_eq_zero_iff (σ β μ : ℝ) (x : Fin 4 → ℝ) :
    lorenz4DField σ β μ x 3 = 0 ↔ x 3 = 0 := by
  simp

/-- Every trajectory $\gamma : \mathbb{R} \to \mathbb{R}^3$ of `lorenzField` embeds via
$t \mapsto (\gamma_0(t), \gamma_1(t), \gamma_2(t), 0)$ as an exact trajectory of `lorenz4DField`
contained in the invariant hyperplane $\{x \in \mathbb{R}^4 \mid x_3 = 0\}$. -/
theorem hasDerivAt_lorenz4D_lift_zero (σ β μ : ℝ) {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun s ↦ γ s i) (lorenzField σ β μ (γ t) i) t) :
    let γ4 : ℝ → Fin 4 → ℝ := fun t ↦ ![γ t 0, γ t 1, γ t 2, 0]
    (∀ t : ℝ, ∀ i : Fin 4, HasDerivAt (fun s ↦ γ4 s i) (lorenz4DField σ β μ (γ4 t) i) t) ∧
      ∀ t : ℝ, γ4 t 3 = 0 := by
  intro γ4
  refine ⟨fun t i ↦ ?_, fun _ ↦ rfl⟩
  fin_cases i
  · simpa [γ4] using hγ t 0
  · simpa [γ4] using hγ t 1
  · simpa [γ4] using hγ t 2
  · simpa [γ4] using hasDerivAt_const t (0 : ℝ)

/-- Exact closed-form derivative of $t \mapsto w_0 e^{-t}$, solving the fourth-coordinate equation
$\dot{w} = -w$ of `lorenz4DField`. -/
theorem hasDerivAt_lorenz4D_fourth_exp (w0 t : ℝ) :
    HasDerivAt (fun t ↦ w0 * Real.exp (-t)) (-(w0 * Real.exp (-t))) t := by
  simpa [mul_neg, mul_one] using (((hasDerivAt_id' t).neg.exp).const_mul w0)

/-- Exponential decay $w_0 e^{-t} \to 0$ as $t \to +\infty$ for every initial value
$w_0 \in \mathbb{R}$. -/
theorem tendsto_exp_neg_smul_atTop (w0 : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ w0 * Real.exp (-t)) Filter.atTop (nhds 0) := by
  simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul w0

/-- ODE uniqueness and exponential decay of the fourth coordinate of `lorenz4DField`: for any
trajectory $\gamma : \mathbb{R} \to \mathbb{R}^4$ satisfying the fourth-coordinate equation
`HasDerivAt (fun s ↦ γ s 3) (lorenz4DField σ β μ (γ t) 3) t` for all $t \in \mathbb{R}$, one has
$\gamma(t)_3 = \gamma(0)_3 e^{-t}$ for all $t \in \mathbb{R}$ and $\gamma(t)_3 \to 0$ as
$t \to +\infty$, driving the state to $\{x \mid x_3 = 0\}$. -/
theorem eq_exp_neg_and_tendsto_lorenz4D_three {σ β μ : ℝ} {γ : ℝ → Fin 4 → ℝ}
    (hγ : ∀ t : ℝ, HasDerivAt (fun s ↦ γ s 3) (lorenz4DField σ β μ (γ t) 3) t) :
    (∀ t : ℝ, γ t 3 = γ 0 3 * Real.exp (-t)) ∧
      Filter.Tendsto (fun t : ℝ ↦ γ t 3) Filter.atTop (nhds 0) := by
  have hderiv0 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ γ s 3 * Real.exp s) 0 t := fun t ↦ by
    have hd := (hγ t).mul (Real.hasDerivAt_exp t)
    rw [lorenz4DField_three_coord] at hd
    exact hd.congr_deriv (by ring)
  have hconst : ∀ t : ℝ, γ t 3 * Real.exp t = γ 0 3 := fun t ↦ by
    have heq := is_const_of_deriv_eq_zero (𝕜 := ℝ)
      (fun s ↦ (hderiv0 s).differentiableAt) (fun s ↦ (hderiv0 s).deriv) t 0
    simpa using heq
  have hsol : ∀ t : ℝ, γ t 3 = γ 0 3 * Real.exp (-t) := fun t ↦ by
    calc γ t 3 = (γ t 3 * Real.exp t) * Real.exp (-t) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = γ 0 3 * Real.exp (-t) := by rw [hconst t]
  refine ⟨hsol, ?_⟩
  rw [show (fun t : ℝ ↦ γ t 3) = fun t ↦ γ 0 3 * Real.exp (-t) from funext hsol]
  exact tendsto_exp_neg_smul_atTop (γ 0 3)

end Lorenz4D

end Papers.arxiv_2405_08771
