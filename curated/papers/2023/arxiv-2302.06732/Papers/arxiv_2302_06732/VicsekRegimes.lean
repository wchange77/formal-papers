module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trenton Gerew and Ming Zhong,
   "Concurrent Emergence of Clustering, Flocking and Synchronization in Systems of
   Interacting Agents", arXiv:2302.06732v1, https://arxiv.org/abs/2302.06732v1.
   Original paper copyright (c) 2023 Trenton Gerew and Ming Zhong, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   definitions, equations, and analytical properties formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2302_06732.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Concrete Swarmalator-Vicsek Kernels, Parameter Regimes, and Analytical Properties

Formalization of the concrete Swarmalator-Vicsek interaction kernels, polar-angle scatter-plot
observable, analytical parameter-regime properties, and sharp kernel characterizations from
Gerew and Zhong (`arXiv:2302.06732v1`, Sections 2.1 and 3.1):

1. **Concrete interaction kernels and spatial polar angle**: the parametric spatial
   attraction-repulsion kernel `spatialKernelAB` and normalized `A = B = 1` specialization
   `spatialKernel`, the sinusoidal kernel `literalPhaseKernel` and sinc-normalized Kuramoto phase
   kernel `kuramotoSincPhaseKernel`, the constant Vicsek alignment kernel `unitHeadingKernel`, and
   the planar polar-angle observable `spatialPolarAngle`.
2. **Parameter-regime dynamics**: frozen phases when `K = 0` and `ω₀ = 0`, phase-independence at
   `J = 0` and in-phase versus anti-phase ordering of `spatialKernelAB` according to the sign of
   `J`, linear Vicsek heading averaging for `unitHeadingKernel` together with total-heading
   conservation and exponential heading consensus in the global-neighborhood regime, and an
   explicit two-agent witness in `[0, 1]^2` demonstrating the interaction-radius transition between
   `r = 1 / 5` (`0.20`) and `r = 13 / 20` (`0.65`).
3. **Sharp sign and phase-coupling characterizations**: exact equivalence between `J ∈ [-1, 1]`
   and uniform nonnegativity of `1 + J cos s`, exact sign and equilibrium-distance criteria for
   `spatialKernelAB` together with short-distance negativity witnesses on `J ∈ [-1, 1]`, two-agent
   invariance of relative phase under literal multiplicative substitution of `literalPhaseKernel`,
   and restored Kuramoto phase-difference contraction (`K > 0`) and expansion (`K < 0`) under
   `kuramotoSincPhaseKernel`.

## Main declarations

- `Papers.arxiv_2302_06732.spatialKernelAB`, `Papers.arxiv_2302_06732.spatialKernel`,
  `Papers.arxiv_2302_06732.literalPhaseKernel`, `Papers.arxiv_2302_06732.kuramotoSincPhaseKernel`,
  `Papers.arxiv_2302_06732.unitHeadingKernel`, `Papers.arxiv_2302_06732.spatialPolarAngle`,
  `Papers.arxiv_2302_06732.spatialPolarAngle_eq_arctan`,
  `Papers.arxiv_2302_06732.spatialPolarAngle_smul_headingVec`:
  concrete spatial, phase, and heading kernels and planar polar-angle observable.
- `Papers.arxiv_2302_06732.phases_const_of_isSwarmalatorVicsekTrajectory_zero_phase`,
  `Papers.arxiv_2302_06732.phases_const_of_literalPhaseKernel_zero`,
  `Papers.arxiv_2302_06732.phases_const_of_kuramotoSincPhaseKernel_zero`:
  frozen-phase trajectories when `K = 0` and `ω₀ = 0`.
- `Papers.arxiv_2302_06732.spatialKernelAB_zero_J`,
  `Papers.arxiv_2302_06732.spatialKernelAB_zero_sub_pi`,
  `Papers.arxiv_2302_06732.spatialKernelAB_le_zero_phase_of_J_nonneg`,
  `Papers.arxiv_2302_06732.spatialKernelAB_pi_lt_zero_of_J_pos`,
  `Papers.arxiv_2302_06732.spatialKernelAB_le_pi_phase_of_J_nonpos`,
  `Papers.arxiv_2302_06732.spatialKernelAB_zero_lt_pi_of_J_neg`:
  phase-similarity dependence of spatial attraction across `J = 0`, `J > 0`, and `J < 0`.
- `Papers.arxiv_2302_06732.swarmalatorVicsekHeadingVel_unitHeadingKernel`,
  `Papers.arxiv_2302_06732.globalSwarmalatorVicsekHeadingVel_unitHeadingKernel`,
  `Papers.arxiv_2302_06732.sum_heading_eq_of_global_unitHeadingKernel`,
  `Papers.arxiv_2302_06732.heading_sub_eq_exp_mul_of_global_unitHeadingKernel`,
  `Papers.arxiv_2302_06732.tendsto_heading_sub_zero_of_global_unitHeadingKernel`,
  `Papers.arxiv_2302_06732.tendsto_heading_mean_of_global_unitHeadingKernel`,
  `Papers.arxiv_2302_06732.swarmalatorVicsekHeadingVel_radius_sensitivity_witness`:
  linear Vicsek heading dynamics, global exponential alignment, and radius sensitivity.
- `Papers.arxiv_2302_06732.forall_one_add_mul_cos_nonneg_iff`,
  `Papers.arxiv_2302_06732.spatialKernelAB_nonneg_iff`,
  `Papers.arxiv_2302_06732.spatialKernelAB_eq_zero_iff`,
  `Papers.arxiv_2302_06732.spatialKernel_eq_zero_iff`,
  `Papers.arxiv_2302_06732.spatialKernel_neg_of_lt_inv`,
  `Papers.arxiv_2302_06732.spatialKernel_neg_of_lt_half`,
  `Papers.arxiv_2302_06732.spatialKernel_quarter_neg_of_mem_Icc`,
  `Papers.arxiv_2302_06732.spatialKernel_fig1_counterexample`:
  sharp attraction-numerator characterization, short-range negativity counterexamples, and exact
  zero-crossing radius of `spatialKernelAB`.
- `Papers.arxiv_2302_06732.swarmalatorVicsekPhaseVel_literal_two_eq`,
  `Papers.arxiv_2302_06732.phase_sub_const_of_literalPhaseKernel_two`,
  `Papers.arxiv_2302_06732.swarmalatorVicsekPhaseVel_literal_two_counterexample`,
  `Papers.arxiv_2302_06732.kuramotoSincPhaseKernel_mul_self`,
  `Papers.arxiv_2302_06732.sum_globalSwarmalatorVicsekPhaseVel_kuramotoSinc`,
  `Papers.arxiv_2302_06732.swarmalatorVicsekPhaseVel_kuramotoSinc_two_sub`,
  `Papers.arxiv_2302_06732.swarmalatorVicsekPhaseVel_kuramotoSinc_two_mul_neg_of_pos`,
  `Papers.arxiv_2302_06732.swarmalatorVicsekPhaseVel_kuramotoSinc_two_mul_pos_of_neg`:
  evenness of `literalPhaseKernel * s` on two-agent phase differences versus antisymmetric
  Kuramoto coupling under `kuramotoSincPhaseKernel`.

## Source correspondence

- `final.tex`:
  - Remark 2.1 (Section 2.1, lines 98–100) and small- versus intermediate-radius heading behavior
    (Section 3.1, lines 134–154): `swarmalatorVicsekHeadingVel_radius_sensitivity_witness`.
  - Concrete Swarmalator-Vicsek kernels (Section 3.1, lines 125–132):
    `spatialKernelAB`, `spatialKernel`, `literalPhaseKernel`, `kuramotoSincPhaseKernel`,
    `unitHeadingKernel`.
  - Parameter regimes for `(r, J, K)` and static wave / alignment discussion (Section 3.1,
    lines 130–134, 176): `phases_const_of_isSwarmalatorVicsekTrajectory_zero_phase`,
    `spatialKernelAB_zero_J`, `spatialKernelAB_pi_lt_zero_of_J_pos`,
    `spatialKernelAB_zero_lt_pi_of_J_neg`, `swarmalatorVicsekHeadingVel_unitHeadingKernel`,
    `heading_sub_eq_exp_mul_of_global_unitHeadingKernel`,
    `tendsto_heading_sub_zero_of_global_unitHeadingKernel`.
  - Scatter-plot polar angle $\psi = \tan^{-1}(y / x)$ (Figures 6–7, Section 3.1, lines 261, 278):
    `spatialPolarAngle`, `spatialPolarAngle_eq_arctan`, `spatialPolarAngle_smul_headingVec`.
-/

@[expose] public section

namespace Papers.arxiv_2302_06732

/-! ### Private finite-sum and trigonometric helpers -/

section Helpers

private lemma double_sum_eq_zero_of_skew {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hf : ∀ i j, f j i = -f i j) :
    (∑ i : Fin N, ∑ j : Fin N, f i j) = 0 := by
  have hswap : (∑ i : Fin N, ∑ j : Fin N, f i j) = -(∑ i : Fin N, ∑ j : Fin N, f i j) := by
    calc
      (∑ i : Fin N, ∑ j : Fin N, f i j)
        = ∑ j : Fin N, ∑ i : Fin N, f i j := Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, -f i j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hf i j
      _ = -(∑ i : Fin N, ∑ j : Fin N, f i j) := by simp [Finset.sum_neg_distrib]
  linarith

private lemma sum_univ_erase_zero_fin_two {E : Type*} [AddCommMonoid E] (f : Fin 2 → E) :
    (∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, f j) = f 1 := by
  have h : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [h, Finset.sum_singleton]

private lemma sum_univ_erase_one_fin_two {E : Type*} [AddCommMonoid E] (f : Fin 2 → E) :
    (∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 1, f j) = f 0 := by
  have h : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [h, Finset.sum_singleton]

private lemma norm_half_e0 :
    ‖(WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 / 2 := by
  rw [EuclideanSpace.norm_eq]
  have hsq :
      (∑ i : Fin 2, ‖(WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) i‖ ^ 2) =
        (1 / 2 : ℝ) ^ 2 := by
    simp [Fin.sum_univ_two]
  rw [hsq, Real.sqrt_sq (by norm_num)]

private lemma mul_sin_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (-Real.pi) Real.pi)
    (hs₀ : s ≠ 0) : 0 < s * Real.sin s := by
  rcases lt_or_gt_of_ne hs₀ with hneg | hpos
  · have hpos' : 0 < -s := neg_pos.mpr hneg
    have hlt' : -s < Real.pi := by linarith [hs.1]
    have hsin : 0 < Real.sin (-s) := Real.sin_pos_of_pos_of_lt_pi hpos' hlt'
    rw [Real.sin_neg] at hsin
    nlinarith
  · exact mul_pos hpos (Real.sin_pos_of_pos_of_lt_pi hpos hs.2)

end Helpers

/-! ### Concrete interaction kernels and spatial polar-angle observable -/

section ConcreteKernels

/-- Parametric attraction-repulsion spatial interaction kernel `(A + J * cos s) / r - B / r ^ 2`
at pairwise distance `r` and phase difference `s`, with attraction amplitude `A`, short-range
repulsion amplitude `B`, and phase-similarity coupling `J`. -/
noncomputable def spatialKernelAB (A B J r s : ℝ) : ℝ :=
  (A + J * Real.cos s) / r - B / r ^ 2

/-- Normalized spatial interaction kernel `(1 + J * cos s) / r - 1 / r ^ 2` with unit attraction
and repulsion amplitudes `A = 1` and `B = 1`. -/
noncomputable def spatialKernel (J r s : ℝ) : ℝ :=
  spatialKernelAB 1 1 J r s

/-- Distance-weighted sinusoidal phase kernel `K * sin s / r` at pairwise distance `r` and phase
difference `s`, with phase coupling strength `K`. -/
noncomputable def literalPhaseKernel (K r s : ℝ) : ℝ :=
  K * Real.sin s / r

/-- Sinc-normalized Kuramoto phase kernel: `0` at `s = 0` and `K * sin s / (r * s)` for `s ≠ 0`,
so that multiplying by the relative phase factor `s` yields `K * sin s / r`. -/
noncomputable def kuramotoSincPhaseKernel (K r s : ℝ) : ℝ :=
  if s = 0 then 0 else K * Real.sin s / (r * s)

/-- Constant unit heading-alignment kernel taking the value `1` for all pairwise distances,
heading differences, and phase differences. -/
def unitHeadingKernel : ℝ → ℝ → ℝ → ℝ :=
  fun _ _ _ ↦ 1

/-- Four-quadrant planar polar angle `Complex.arg ⟨p 0, p 1⟩ ∈ (-π, π]` of a position vector
`p ∈ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def spatialPolarAngle (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg ⟨p 0, p 1⟩

/-- Explicit rational-trigonometric formula for `spatialKernelAB`. -/
theorem spatialKernelAB_def (A B J r s : ℝ) :
    spatialKernelAB A B J r s = (A + J * Real.cos s) / r - B / r ^ 2 :=
  rfl

@[simp, grind =]
theorem spatialKernelAB_zero_dist (A B J s : ℝ) : spatialKernelAB A B J 0 s = 0 := by
  simp [spatialKernelAB_def]

@[simp, grind =]
theorem spatialKernelAB_neg_phase (A B J r s : ℝ) :
    spatialKernelAB A B J r (-s) = spatialKernelAB A B J r s := by simp [spatialKernelAB_def]

@[simp, grind =]
theorem spatialKernelAB_add_two_pi (A B J r s : ℝ) :
    spatialKernelAB A B J r (s + 2 * Real.pi) = spatialKernelAB A B J r s := by
  simp [spatialKernelAB_def, Real.cos_add_two_pi]

/-- Definition of `spatialKernel` as `spatialKernelAB 1 1`. -/
theorem spatialKernel_def (J r s : ℝ) : spatialKernel J r s = spatialKernelAB 1 1 J r s := rfl

/-- Explicit rational-trigonometric formula for `spatialKernel`. -/
theorem spatialKernel_eq_div_sub (J r s : ℝ) :
    spatialKernel J r s = (1 + J * Real.cos s) / r - 1 / r ^ 2 := rfl

@[simp, grind =]
theorem spatialKernel_zero_dist (J s : ℝ) : spatialKernel J 0 s = 0 := by simp [spatialKernel_def]

@[simp, grind =]
theorem spatialKernel_neg_phase (J r s : ℝ) : spatialKernel J r (-s) = spatialKernel J r s := by
  simp [spatialKernel_def]

@[simp, grind =]
theorem spatialKernel_add_two_pi (J r s : ℝ) :
    spatialKernel J r (s + 2 * Real.pi) = spatialKernel J r s := by simp [spatialKernel_def]

/-- Explicit formula for `literalPhaseKernel`. -/
theorem literalPhaseKernel_def (K r s : ℝ) : literalPhaseKernel K r s = K * Real.sin s / r := rfl

@[simp, grind =]
theorem literalPhaseKernel_zero_left (r s : ℝ) : literalPhaseKernel 0 r s = 0 := by
  simp [literalPhaseKernel_def]

@[simp, grind =]
theorem literalPhaseKernel_zero_dist (K s : ℝ) : literalPhaseKernel K 0 s = 0 := by
  simp [literalPhaseKernel_def]

@[simp, grind =]
theorem literalPhaseKernel_zero_phase (K r : ℝ) : literalPhaseKernel K r 0 = 0 := by
  simp [literalPhaseKernel_def]

@[simp, grind =]
theorem literalPhaseKernel_neg_phase (K r s : ℝ) :
    literalPhaseKernel K r (-s) = -literalPhaseKernel K r s := by
  simp [literalPhaseKernel_def, neg_div]

@[simp, grind =]
theorem literalPhaseKernel_add_two_pi (K r s : ℝ) :
    literalPhaseKernel K r (s + 2 * Real.pi) = literalPhaseKernel K r s := by
  simp [literalPhaseKernel_def, Real.sin_add_two_pi]

/-- Multiplying `literalPhaseKernel K r s` by the phase difference `s` produces an even function
of `s`. -/
theorem literalPhaseKernel_mul_self_neg (K r s : ℝ) :
    literalPhaseKernel K r (-s) * (-s) = literalPhaseKernel K r s * s := by simp

/-- Explicit piecewise formula for `kuramotoSincPhaseKernel`. -/
theorem kuramotoSincPhaseKernel_def (K r s : ℝ) :
    kuramotoSincPhaseKernel K r s = if s = 0 then 0 else K * Real.sin s / (r * s) := rfl

@[simp, grind =]
theorem kuramotoSincPhaseKernel_zero_left (r s : ℝ) : kuramotoSincPhaseKernel 0 r s = 0 := by
  simp [kuramotoSincPhaseKernel_def]

@[simp, grind =]
theorem kuramotoSincPhaseKernel_zero_dist (K s : ℝ) : kuramotoSincPhaseKernel K 0 s = 0 := by
  simp [kuramotoSincPhaseKernel_def]

@[simp, grind =]
theorem kuramotoSincPhaseKernel_zero_phase (K r : ℝ) : kuramotoSincPhaseKernel K r 0 = 0 := by
  simp [kuramotoSincPhaseKernel_def]

/-- Away from `s = 0`, `kuramotoSincPhaseKernel K r s` equals `K * sin s / (r * s)`. -/
theorem kuramotoSincPhaseKernel_of_ne_zero (K r : ℝ) {s : ℝ} (hs : s ≠ 0) :
    kuramotoSincPhaseKernel K r s = K * Real.sin s / (r * s) := by
  simp [kuramotoSincPhaseKernel_def, hs]

@[simp, grind =]
theorem kuramotoSincPhaseKernel_neg_phase (K r s : ℝ) :
    kuramotoSincPhaseKernel K r (-s) = kuramotoSincPhaseKernel K r s := by
  rw [kuramotoSincPhaseKernel_def, kuramotoSincPhaseKernel_def]
  by_cases hs : s = 0
  · simp [hs]
  · have hns : -s ≠ 0 := neg_ne_zero.mpr hs
    simp only [hs, hns, ↓reduceIte, Real.sin_neg, mul_neg, div_neg]
    ring

/-- Multiplying `kuramotoSincPhaseKernel K r s` by `s` recovers the Kuramoto sinusoidal coupling
`K * sin s / r` for all `K r s : ℝ`. -/
@[simp, grind =]
theorem kuramotoSincPhaseKernel_mul_self (K r s : ℝ) :
    kuramotoSincPhaseKernel K r s * s = K * Real.sin s / r := by
  rw [kuramotoSincPhaseKernel_def]
  by_cases hs : s = 0
  · simp [hs]
  · simp only [hs, ↓reduceIte, div_eq_mul_inv, mul_inv]
    calc
      K * Real.sin s * (r⁻¹ * s⁻¹) * s = K * Real.sin s * r⁻¹ * (s⁻¹ * s) := by ring
      _ = K * Real.sin s * r⁻¹ := by rw [inv_mul_cancel₀ hs, mul_one]

/-- Multiplying `kuramotoSincPhaseKernel K r s` by `s` equals `literalPhaseKernel K r s`. -/
theorem kuramotoSincPhaseKernel_mul_self_eq_literalPhaseKernel (K r s : ℝ) :
    kuramotoSincPhaseKernel K r s * s = literalPhaseKernel K r s := by
  rw [kuramotoSincPhaseKernel_mul_self, literalPhaseKernel_def]

/-- Explicit constant-one function definition of `unitHeadingKernel`. -/
theorem unitHeadingKernel_def : unitHeadingKernel = fun _ _ _ ↦ 1 := rfl

@[simp, grind =]
theorem unitHeadingKernel_apply (r z s : ℝ) : unitHeadingKernel r z s = 1 := rfl

/-- Explicit complex-argument formula for `spatialPolarAngle`. -/
theorem spatialPolarAngle_def (p : EuclideanSpace ℝ (Fin 2)) :
    spatialPolarAngle p = Complex.arg ⟨p 0, p 1⟩ := rfl

@[simp, grind =]
theorem spatialPolarAngle_zero : spatialPolarAngle 0 = 0 := by
  rw [spatialPolarAngle_def]
  exact Complex.arg_zero

/-- For every planar vector `p`, `spatialPolarAngle p` lies in `(-π, π]`. -/
theorem spatialPolarAngle_mem_Ioc (p : EuclideanSpace ℝ (Fin 2)) :
    spatialPolarAngle p ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [spatialPolarAngle_def]
  exact Complex.arg_mem_Ioc _

/-- Scaling a planar position vector by a positive scalar preserves `spatialPolarAngle`. -/
@[simp, grind =]
theorem spatialPolarAngle_smul_pos {c : ℝ} (hc : 0 < c) (p : EuclideanSpace ℝ (Fin 2)) :
    spatialPolarAngle (c • p) = spatialPolarAngle p := by
  rw [spatialPolarAngle_def, spatialPolarAngle_def]
  have hmul : (⟨(c • p) 0, (c • p) 1⟩ : ℂ) = (c : ℂ) * ⟨p 0, p 1⟩ := by
    apply Complex.ext <;> simp
  rw [hmul, Complex.arg_real_mul _ hc]

/-- On the open right half-plane `p 0 > 0`, `spatialPolarAngle p` agrees with
`Real.arctan (p 1 / p 0)`. -/
theorem spatialPolarAngle_eq_arctan {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) :
    spatialPolarAngle p = Real.arctan (p 1 / p 0) := by
  rw [spatialPolarAngle_def]
  have hre : 0 < (⟨p 0, p 1⟩ : ℂ).re := hp
  have hIoo : Complex.arg (⟨p 0, p 1⟩ : ℂ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre) |> abs_lt.mp
  have htan : Real.tan (Complex.arg (⟨p 0, p 1⟩ : ℂ)) = p 1 / p 0 :=
    Complex.tan_arg ⟨p 0, p 1⟩
  rw [← htan, Real.arctan_tan hIoo.1 hIoo.2]

/-- For every angle `θ ∈ (-π, π]`, the polar angle of `headingVec θ` equals `θ`. -/
@[simp, grind =]
theorem spatialPolarAngle_headingVec {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    spatialPolarAngle (headingVec θ) = θ := by
  rw [spatialPolarAngle_def, headingVec_apply_zero, headingVec_apply_one]
  have hz : (⟨Real.cos θ, Real.sin θ⟩ : ℂ) = Complex.cos θ + Complex.sin θ * Complex.I := by
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hz]
  exact Complex.arg_cos_add_sin_mul_I hθ

/-- For any positive radius `r > 0` and polar angle `θ ∈ (-π, π]`, the polar angle of
`r • headingVec θ` recovers `θ`. -/
theorem spatialPolarAngle_smul_headingVec {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    spatialPolarAngle (r • headingVec θ) = θ := by
  rw [spatialPolarAngle_smul_pos hr, spatialPolarAngle_headingVec hθ]

end ConcreteKernels

/-! ### Frozen-phase regime (`K = 0`, `ω₀ = 0`) -/

section FrozenPhaseRegime

@[simp, grind =]
theorem swarmalatorVicsekHetPhaseVel_zero_kernel {N : ℕ} (r : ℝ) (ω : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorVicsekHetPhaseVel r ω (fun _ _ _ ↦ 0) x θ ξ i = ω i := by
  rw [swarmalatorVicsekHetPhaseVel_def]
  simp

@[simp, grind =]
theorem swarmalatorVicsekPhaseVel_zero_kernel {N : ℕ} (r ω₀ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorVicsekPhaseVel r ω₀ (fun _ _ _ ↦ 0) x θ ξ i = ω₀ := by
  rw [swarmalatorVicsekPhaseVel_def]
  simp

@[simp, grind =]
theorem globalSwarmalatorVicsekPhaseVel_zero_kernel {N : ℕ} (ω₀ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    globalSwarmalatorVicsekPhaseVel ω₀ (fun _ _ _ ↦ 0) x θ ξ i = ω₀ := by
  rw [globalSwarmalatorVicsekPhaseVel_def]
  simp

/-- Along any homogeneous Swarmalator-Vicsek trajectory with natural frequency `ω₀ = 0` and
identically zero phase interaction kernel, every agent's phase remains constant and equal to its
initial value `ξ 0 i` for all `t : ℝ`. -/
theorem phases_const_of_isSwarmalatorVicsekTrajectory_zero_phase {N : ℕ} {r : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 2)} {φE φθ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorVicsekTrajectory r v₀ 0 φE φθ (fun _ _ _ ↦ 0) x θ ξ)
    (t : ℝ) (i : Fin N) :
    ξ t i = ξ 0 i := by
  have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ ξ τ i) 0 s := fun s ↦ by
    have hξ := (isSwarmalatorVicsekTrajectory_iff.mp h s i).2.2
    rwa [swarmalatorVicsekPhaseVel_zero_kernel] at hξ
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Specialization of frozen phases to `literalPhaseKernel 0` (`K = 0`) with zero natural
frequency `ω₀ = 0`. -/
theorem phases_const_of_literalPhaseKernel_zero {N : ℕ} {r : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 2)} {φE φθ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorVicsekTrajectory r v₀ 0 φE φθ (fun d _ s ↦ literalPhaseKernel 0 d s) x θ ξ)
    (t : ℝ) (i : Fin N) :
    ξ t i = ξ 0 i := by
  have h0 : (fun d (_ : ℝ) s ↦ literalPhaseKernel 0 d s) = fun _ _ _ ↦ 0 := by
    ext d _ s
    exact literalPhaseKernel_zero_left d s
  rw [h0] at h
  exact phases_const_of_isSwarmalatorVicsekTrajectory_zero_phase h t i

/-- Specialization of frozen phases to `kuramotoSincPhaseKernel 0` (`K = 0`) with zero natural
frequency `ω₀ = 0`. -/
theorem phases_const_of_kuramotoSincPhaseKernel_zero {N : ℕ} {r : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 2)} {φE φθ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorVicsekTrajectory r v₀ 0 φE φθ
      (fun d _ s ↦ kuramotoSincPhaseKernel 0 d s) x θ ξ)
    (t : ℝ) (i : Fin N) :
    ξ t i = ξ 0 i := by
  have h0 : (fun d (_ : ℝ) s ↦ kuramotoSincPhaseKernel 0 d s) = fun _ _ _ ↦ 0 := by
    ext d _ s
    exact kuramotoSincPhaseKernel_zero_left d s
  rw [h0] at h
  exact phases_const_of_isSwarmalatorVicsekTrajectory_zero_phase h t i

end FrozenPhaseRegime

/-! ### Phase-similarity parameter `J` in spatial attraction -/

section PhaseSimilaritySpatial

/-- When `J = 0`, `spatialKernelAB A B 0 r s` is independent of the phase difference `s`. -/
theorem spatialKernelAB_zero_J (A B r s₁ s₂ : ℝ) :
    spatialKernelAB A B 0 r s₁ = spatialKernelAB A B 0 r s₂ := by
  simp [spatialKernelAB_def]

/-- When `J = 0`, `spatialKernel 0 r s` is independent of the phase difference `s`. -/
theorem spatialKernel_zero_J (r s₁ s₂ : ℝ) :
    spatialKernel 0 r s₁ = spatialKernel 0 r s₂ :=
  spatialKernelAB_zero_J 1 1 r s₁ s₂

/-- For any nonzero distance `r ≠ 0`, the gap between in-phase (`s = 0`) and anti-phase (`s = π`)
values of `spatialKernelAB` equals `2 * J / r`. -/
theorem spatialKernelAB_zero_sub_pi (A B J : ℝ) {r : ℝ} (hr : r ≠ 0) :
    spatialKernelAB A B J r 0 - spatialKernelAB A B J r Real.pi = 2 * J / r := by
  rw [spatialKernelAB_def, spatialKernelAB_def, Real.cos_zero, Real.cos_pi]
  field_simp
  ring

/-- For any nonzero distance `r ≠ 0`, the gap between in-phase (`s = 0`) and anti-phase (`s = π`)
values of `spatialKernel` equals `2 * J / r`. -/
theorem spatialKernel_zero_sub_pi (J : ℝ) {r : ℝ} (hr : r ≠ 0) :
    spatialKernel J r 0 - spatialKernel J r Real.pi = 2 * J / r :=
  spatialKernelAB_zero_sub_pi 1 1 J hr

/-- For `r > 0` and `J ≥ 0`, `spatialKernelAB A B J r s` achieves its maximum over all phase
differences `s` when the agents are in phase (`s = 0`). -/
theorem spatialKernelAB_le_zero_phase_of_J_nonneg (A B : ℝ) {J r : ℝ}
    (hr : 0 < r) (hJ : 0 ≤ J) (s : ℝ) :
    spatialKernelAB A B J r s ≤ spatialKernelAB A B J r 0 := by
  rw [spatialKernelAB_def, spatialKernelAB_def, Real.cos_zero, mul_one]
  refine sub_le_sub_right (div_le_div_of_nonneg_right ?_ hr.le) _
  linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one s) hJ]

/-- Specialization of `spatialKernelAB_le_zero_phase_of_J_nonneg` to `spatialKernel`. -/
theorem spatialKernel_le_zero_phase_of_J_nonneg {J r : ℝ} (hr : 0 < r) (hJ : 0 ≤ J) (s : ℝ) :
    spatialKernel J r s ≤ spatialKernel J r 0 :=
  spatialKernelAB_le_zero_phase_of_J_nonneg 1 1 hr hJ s

/-- For `r > 0` and `J > 0`, in-phase spatial coupling (`s = 0`) strictly exceeds anti-phase
spatial coupling (`s = π`). -/
theorem spatialKernelAB_pi_lt_zero_of_J_pos (A B : ℝ) {J r : ℝ} (hr : 0 < r) (hJ : 0 < J) :
    spatialKernelAB A B J r Real.pi < spatialKernelAB A B J r 0 := by
  refine sub_pos.mp ?_
  rw [spatialKernelAB_zero_sub_pi A B J hr.ne']
  exact div_pos (by linarith) hr

/-- Specialization of `spatialKernelAB_pi_lt_zero_of_J_pos` to `spatialKernel`. -/
theorem spatialKernel_pi_lt_zero_of_J_pos {J r : ℝ} (hr : 0 < r) (hJ : 0 < J) :
    spatialKernel J r Real.pi < spatialKernel J r 0 :=
  spatialKernelAB_pi_lt_zero_of_J_pos 1 1 hr hJ

/-- For `r > 0` and `J ≤ 0`, `spatialKernelAB A B J r s` achieves its maximum over all phase
differences `s` when the agents are in anti-phase (`s = π`). -/
theorem spatialKernelAB_le_pi_phase_of_J_nonpos (A B : ℝ) {J r : ℝ}
    (hr : 0 < r) (hJ : J ≤ 0) (s : ℝ) :
    spatialKernelAB A B J r s ≤ spatialKernelAB A B J r Real.pi := by
  rw [spatialKernelAB_def, spatialKernelAB_def, Real.cos_pi]
  refine sub_le_sub_right (div_le_div_of_nonneg_right ?_ hr.le) _
  linarith [mul_le_mul_of_nonpos_left (Real.neg_one_le_cos s) hJ]

/-- Specialization of `spatialKernelAB_le_pi_phase_of_J_nonpos` to `spatialKernel`. -/
theorem spatialKernel_le_pi_phase_of_J_nonpos {J r : ℝ} (hr : 0 < r) (hJ : J ≤ 0) (s : ℝ) :
    spatialKernel J r s ≤ spatialKernel J r Real.pi :=
  spatialKernelAB_le_pi_phase_of_J_nonpos 1 1 hr hJ s

/-- For `r > 0` and `J < 0`, anti-phase spatial coupling (`s = π`) strictly exceeds in-phase
spatial coupling (`s = 0`). -/
theorem spatialKernelAB_zero_lt_pi_of_J_neg (A B : ℝ) {J r : ℝ} (hr : 0 < r) (hJ : J < 0) :
    spatialKernelAB A B J r 0 < spatialKernelAB A B J r Real.pi := by
  refine sub_neg.mp ?_
  rw [spatialKernelAB_zero_sub_pi A B J hr.ne']
  exact div_neg_of_neg_of_pos (by linarith) hr

/-- Specialization of `spatialKernelAB_zero_lt_pi_of_J_neg` to `spatialKernel`. -/
theorem spatialKernel_zero_lt_pi_of_J_neg {J r : ℝ} (hr : 0 < r) (hJ : J < 0) :
    spatialKernel J r 0 < spatialKernel J r Real.pi :=
  spatialKernelAB_zero_lt_pi_of_J_neg 1 1 hr hJ

end PhaseSimilaritySpatial

/-! ### Linear Vicsek heading consensus (`unitHeadingKernel`) and radius sensitivity -/

section LinearHeadingConsensus

/-- For `r ≥ 0` and `unitHeadingKernel`, the local Swarmalator-Vicsek heading angular velocity
equals the neighborhood mean heading minus the agent's own heading `θ i`. -/
theorem swarmalatorVicsekHeadingVel_unitHeadingKernel {N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorVicsekHeadingVel r unitHeadingKernel x θ ξ i =
      ((interactionNeighborhood r x i).card : ℝ)⁻¹ *
        (∑ j ∈ interactionNeighborhood r x i, θ j) - θ i := by
  have hc : ((interactionNeighborhood r x i).card : ℝ) ≠ 0 :=
    card_interactionNeighborhood_ne_zero hr x i
  rw [swarmalatorVicsekHeadingVel_def]
  simp only [unitHeadingKernel_apply, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- For `unitHeadingKernel`, the global Swarmalator-Vicsek heading angular velocity equals the
population mean heading `(N : ℝ)⁻¹ * ∑ j, θ j` minus `θ i`. -/
theorem globalSwarmalatorVicsekHeadingVel_unitHeadingKernel {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    globalSwarmalatorVicsekHeadingVel unitHeadingKernel x θ ξ i =
      (N : ℝ)⁻¹ * (∑ j : Fin N, θ j) - θ i := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  rw [globalSwarmalatorVicsekHeadingVel_eq_sum_univ]
  simp only [unitHeadingKernel_apply, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

/-- The sum of global Swarmalator-Vicsek heading velocities under `unitHeadingKernel` vanishes for
every configuration. -/
theorem sum_globalSwarmalatorVicsekHeadingVel_unitHeadingKernel {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) :
    (∑ i : Fin N, globalSwarmalatorVicsekHeadingVel unitHeadingKernel x θ ξ i) = 0 := by
  simp_rw [globalSwarmalatorVicsekHeadingVel_eq_sum_univ, unitHeadingKernel_apply, one_mul,
    ← Finset.mul_sum]
  suffices h0 : (∑ i : Fin N, ∑ j : Fin N, (θ j - θ i)) = 0 by
    rw [h0, mul_zero]
  exact double_sum_eq_zero_of_skew (fun i j ↦ θ j - θ i) fun i j ↦ (neg_sub (θ j) (θ i)).symm

/-- Along any Swarmalator-Vicsek trajectory with `unitHeadingKernel` whose interaction
neighborhoods equal `Finset.univ` at all times, the sum of all agent headings is conserved. -/
theorem sum_heading_eq_of_global_unitHeadingKernel {N : ℕ} {r : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 2)} {ω₀ : ℝ} {φE φξ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorVicsekTrajectory r v₀ ω₀ φE unitHeadingKernel φξ x θ ξ)
    (huniv : ∀ t i, interactionNeighborhood r (x t) i = Finset.univ) (t : ℝ) :
    (∑ i : Fin N, θ t i) = ∑ i : Fin N, θ 0 i := by
  have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ ∑ i : Fin N, θ τ i) 0 s := fun s ↦ by
    have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin N, θ τ i)
        (∑ i : Fin N, swarmalatorVicsekHeadingVel r unitHeadingKernel (x s) (θ s) (ξ s) i) s :=
      HasDerivAt.fun_sum fun i _ ↦ (isSwarmalatorVicsekTrajectory_iff.mp h s i).2.1
    have heq :
        (∑ i : Fin N, swarmalatorVicsekHeadingVel r unitHeadingKernel (x s) (θ s) (ξ s) i) =
          ∑ i : Fin N, globalSwarmalatorVicsekHeadingVel unitHeadingKernel (x s) (θ s) (ξ s) i :=
      Finset.sum_congr rfl fun i _ ↦
        swarmalatorVicsekHeadingVel_eq_global_of_eq_univ unitHeadingKernel (θ s) (ξ s) (huniv s i)
    rwa [heq, sum_globalSwarmalatorVicsekHeadingVel_unitHeadingKernel] at hsum
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Along any Swarmalator-Vicsek trajectory with `unitHeadingKernel` whose interaction
neighborhoods equal `Finset.univ` at all times, every pairwise heading difference decays explicitly
as `θ t j - θ t i = exp (-t) * (θ 0 j - θ 0 i)`. -/
theorem heading_sub_eq_exp_mul_of_global_unitHeadingKernel {N : ℕ} {r : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 2)} {ω₀ : ℝ} {φE φξ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorVicsekTrajectory r v₀ ω₀ φE unitHeadingKernel φξ x θ ξ)
    (huniv : ∀ t i, interactionNeighborhood r (x t) i = Finset.univ)
    (t : ℝ) (i j : Fin N) :
    θ t j - θ t i = Real.exp (-t) * (θ 0 j - θ 0 i) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.exp τ * (θ τ j - θ τ i)) 0 s := fun s ↦ by
    have hj := (isSwarmalatorVicsekTrajectory_iff.mp h s j).2.1
    have hi := (isSwarmalatorVicsekTrajectory_iff.mp h s i).2.1
    rw [swarmalatorVicsekHeadingVel_eq_global_of_eq_univ unitHeadingKernel (θ s) (ξ s) (huniv s j),
      globalSwarmalatorVicsekHeadingVel_unitHeadingKernel] at hj
    rw [swarmalatorVicsekHeadingVel_eq_global_of_eq_univ unitHeadingKernel (θ s) (ξ s) (huniv s i),
      globalSwarmalatorVicsekHeadingVel_unitHeadingKernel] at hi
    have hsub : HasDerivAt (fun τ ↦ θ τ j - θ τ i) (-(θ s j - θ s i)) s := by
      convert hj.sub hi using 1
      ring
    convert (Real.hasDerivAt_exp s).mul hsub using 1
    ring
  have hconst :
      Real.exp t * (θ t j - θ t i) = Real.exp 0 * (θ 0 j - θ 0 i) :=
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
  rw [Real.exp_zero, one_mul] at hconst
  calc
    θ t j - θ t i = Real.exp (-t) * (Real.exp t * (θ t j - θ t i)) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-t) * (θ 0 j - θ 0 i) := by rw [hconst]

/-- Along any Swarmalator-Vicsek trajectory with `unitHeadingKernel` whose interaction
neighborhoods equal `Finset.univ` at all times, every pairwise heading difference `θ t j - θ t i`
converges to `0` as `t → ∞`. -/
theorem tendsto_heading_sub_zero_of_global_unitHeadingKernel {N : ℕ} {r : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 2)} {ω₀ : ℝ} {φE φξ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorVicsekTrajectory r v₀ ω₀ φE unitHeadingKernel φξ x θ ξ)
    (huniv : ∀ t i, interactionNeighborhood r (x t) i = Finset.univ) (i j : Fin N) :
    Filter.Tendsto (fun t ↦ θ t j - θ t i) Filter.atTop (nhds 0) := by
  have heq : (fun t ↦ θ t j - θ t i) = fun t ↦ Real.exp (-t) * (θ 0 j - θ 0 i) := by
    ext t
    exact heading_sub_eq_exp_mul_of_global_unitHeadingKernel h huniv t i j
  rw [heq]
  simpa using
    (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).mul_const (θ 0 j - θ 0 i)

/-- Explicit individual-heading trajectory formula in the global `unitHeadingKernel` regime:
each heading `θ t i` relaxes exponentially to the conserved initial mean heading. -/
theorem heading_eq_mean_add_exp_of_global_unitHeadingKernel {N : ℕ} {r : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 2)} {ω₀ : ℝ} {φE φξ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorVicsekTrajectory r v₀ ω₀ φE unitHeadingKernel φξ x θ ξ)
    (huniv : ∀ t i, interactionNeighborhood r (x t) i = Finset.univ)
    (t : ℝ) (i : Fin N) :
    θ t i =
      (N : ℝ)⁻¹ * (∑ j : Fin N, θ 0 j) +
        Real.exp (-t) * (θ 0 i - (N : ℝ)⁻¹ * ∑ j : Fin N, θ 0 j) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hsum_diff :
      (∑ j : Fin N, (θ t j - θ t i)) =
        Real.exp (-t) * ∑ j : Fin N, (θ 0 j - θ 0 i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      heading_sub_eq_exp_mul_of_global_unitHeadingKernel h huniv t i j
  have hcons := sum_heading_eq_of_global_unitHeadingKernel h huniv t
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_diff
  rw [hcons] at hsum_diff
  have hmul : (N : ℝ) * θ t i =
      (∑ j : Fin N, θ 0 j) - Real.exp (-t) * ((∑ j : Fin N, θ 0 j) - (N : ℝ) * θ 0 i) := by
    linarith
  calc
    θ t i = (N : ℝ)⁻¹ * ((N : ℝ) * θ t i) := by rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]
    _ = (N : ℝ)⁻¹ *
          ((∑ j : Fin N, θ 0 j) - Real.exp (-t) * ((∑ j : Fin N, θ 0 j) - (N : ℝ) * θ 0 i)) := by
          rw [hmul]
    _ = (N : ℝ)⁻¹ * (∑ j : Fin N, θ 0 j) +
          Real.exp (-t) * (θ 0 i - (N : ℝ)⁻¹ * ∑ j : Fin N, θ 0 j) := by
          field_simp
          ring

/-- Along any Swarmalator-Vicsek trajectory with `unitHeadingKernel` whose interaction
neighborhoods equal `Finset.univ` at all times, every individual heading `θ t i` converges to the
initial mean heading `(N : ℝ)⁻¹ * ∑ j, θ 0 j` as `t → ∞`. -/
theorem tendsto_heading_mean_of_global_unitHeadingKernel {N : ℕ} {r : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 2)} {ω₀ : ℝ} {φE φξ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorVicsekTrajectory r v₀ ω₀ φE unitHeadingKernel φξ x θ ξ)
    (huniv : ∀ t i, interactionNeighborhood r (x t) i = Finset.univ) (i : Fin N) :
    Filter.Tendsto (fun t ↦ θ t i) Filter.atTop
      (nhds ((N : ℝ)⁻¹ * ∑ j : Fin N, θ 0 j)) := by
  have heq :
      (fun t ↦ θ t i) = fun t ↦
        (N : ℝ)⁻¹ * (∑ j : Fin N, θ 0 j) +
          Real.exp (-t) * (θ 0 i - (N : ℝ)⁻¹ * ∑ j : Fin N, θ 0 j) := by
    ext t
    exact heading_eq_mean_add_exp_of_global_unitHeadingKernel h huniv t i
  rw [heq]
  have hexp :
      Filter.Tendsto
        (fun t ↦ Real.exp (-t) * (θ 0 i - (N : ℝ)⁻¹ * ∑ j : Fin N, θ 0 j))
        Filter.atTop (nhds 0) := by
    simpa using
      (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).mul_const
        (θ 0 i - (N : ℝ)⁻¹ * ∑ j : Fin N, θ 0 j)
  simpa using tendsto_const_nhds.add hexp

/-- Explicit two-agent witness in the unit square `[0, 1]^2` at separation `1 / 2` with headings
`![0, 1]`: at radius `r = 1 / 5` (`0.20`), agent `0` has singleton neighborhood `{0}` and zero
heading velocity, whereas at radius `r = 13 / 20` (`0.65`), agent `0` interacts with the full
population `Finset.univ` and has nonzero positive heading velocity `1 / 2`. -/
theorem swarmalatorVicsekHeadingVel_radius_sensitivity_witness (ξ : Fin 2 → ℝ) :
    (∀ (i : Fin 2) (k : Fin 2),
      (![0, WithLp.toLp 2 ![1 / 2, 0]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) i k ∈
        Set.Icc (0 : ℝ) 1) ∧
      interactionNeighborhood (1 / 5)
        (![0, WithLp.toLp 2 ![1 / 2, 0]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) 0 = {0} ∧
      swarmalatorVicsekHeadingVel (1 / 5) unitHeadingKernel
        (![0, WithLp.toLp 2 ![1 / 2, 0]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) ![0, 1] ξ 0 = 0 ∧
      interactionNeighborhood (13 / 20)
        (![0, WithLp.toLp 2 ![1 / 2, 0]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) 0 = Finset.univ ∧
      swarmalatorVicsekHeadingVel (13 / 20) unitHeadingKernel
        (![0, WithLp.toLp 2 ![1 / 2, 0]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) ![0, 1] ξ 0 =
          1 / 2 := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1 / 2, 0]]
  have hbox : ∀ (i : Fin 2) (k : Fin 2), x i k ∈ Set.Icc (0 : ℝ) 1 :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by simp [x], by simp [x]⟩,
        Fin.forall_fin_two.mpr ⟨by simp [x]; norm_num, by simp [x]⟩⟩
  have hdist : ‖x 1 - x 0‖ = 1 / 2 := by simpa [x] using norm_half_e0
  have hnbhd_small : interactionNeighborhood (1 / 5) x 0 = {0} := by
    refine interactionNeighborhood_eq_singleton_of_lt_dist (by norm_num)
      (Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h, fun _ ↦ ?_⟩)
    rw [hdist]
    norm_num
  have hvel_small : swarmalatorVicsekHeadingVel (1 / 5) unitHeadingKernel x ![0, 1] ξ 0 = 0 :=
    swarmalatorVicsekHeadingVel_of_eq_singleton unitHeadingKernel ![0, 1] ξ hnbhd_small
  have hnbhd_large : interactionNeighborhood (13 / 20) x 0 = Finset.univ := by
    refine interactionNeighborhood_eq_univ_of_le
      (Fin.forall_fin_two.mpr ⟨by simp; norm_num, ?_⟩)
    rw [hdist]
    norm_num
  have hvel_large :
      swarmalatorVicsekHeadingVel (13 / 20) unitHeadingKernel x ![0, 1] ξ 0 = 1 / 2 := by
    rw [swarmalatorVicsekHeadingVel_eq_global_of_eq_univ unitHeadingKernel ![0, 1] ξ hnbhd_large,
      globalSwarmalatorVicsekHeadingVel_unitHeadingKernel]
    simp [Fin.sum_univ_two]
  exact ⟨hbox, hnbhd_small, hvel_small, hnbhd_large, hvel_large⟩

end LinearHeadingConsensus

/-! ### Sharp sign characterization and short-range negativity of `spatialKernel` -/

section SpatialKernelSign

/-- Uniform nonnegativity of the `1 / r` spatial-attraction numerator `1 + J * cos s` across all
phase differences `s : ℝ` holds if and only if `J ∈ Set.Icc (-1) 1`. -/
theorem forall_one_add_mul_cos_nonneg_iff (J : ℝ) :
    (∀ s : ℝ, 0 ≤ 1 + J * Real.cos s) ↔ J ∈ Set.Icc (-1) 1 := by
  constructor
  · intro h
    have h0 := h 0
    have hpi := h Real.pi
    rw [Real.cos_zero, mul_one] at h0
    rw [Real.cos_pi, mul_neg_one] at hpi
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hJ₁, hJ₂⟩ s
    nlinarith [Real.neg_one_le_cos s, Real.cos_le_one s]

/-- Common-denominator representation of `spatialKernelAB` for any nonzero distance `r ≠ 0`. -/
theorem spatialKernelAB_eq_sub_div_sq (A B J : ℝ) {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    spatialKernelAB A B J r s = (r * (A + J * Real.cos s) - B) / r ^ 2 := by
  rw [spatialKernelAB_def]
  field_simp

/-- For positive distance `r > 0`, `spatialKernelAB A B J r s` is nonnegative if and only if
`B ≤ r * (A + J * cos s)`. -/
theorem spatialKernelAB_nonneg_iff {A B J r s : ℝ} (hr : 0 < r) :
    0 ≤ spatialKernelAB A B J r s ↔ B ≤ r * (A + J * Real.cos s) := by
  rw [spatialKernelAB_eq_sub_div_sq A B J hr.ne' s, div_nonneg_iff]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inl ⟨by linarith, hr2.le⟩

/-- For positive distance `r > 0`, `spatialKernelAB A B J r s` is strictly negative if and only if
`r * (A + J * cos s) < B`. -/
theorem spatialKernelAB_neg_iff {A B J r s : ℝ} (hr : 0 < r) :
    spatialKernelAB A B J r s < 0 ↔ r * (A + J * Real.cos s) < B := by
  rw [← not_le, spatialKernelAB_nonneg_iff hr, not_le]

/-- For positive distance `r > 0` and nonzero attraction numerator `A + J * cos s ≠ 0`,
`spatialKernelAB A B J r s` vanishes if and only if `r = B / (A + J * cos s)`. -/
theorem spatialKernelAB_eq_zero_iff {A B J r s : ℝ} (hr : 0 < r)
    (hnum : A + J * Real.cos s ≠ 0) :
    spatialKernelAB A B J r s = 0 ↔ r = B / (A + J * Real.cos s) := by
  rw [spatialKernelAB_eq_sub_div_sq A B J hr.ne' s, div_eq_zero_iff]
  have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
  simp only [hr2, or_false, sub_eq_zero, eq_div_iff hnum]

/-- For positive distance `r > 0`, `spatialKernel J r s` is nonnegative if and only if
`1 ≤ r * (1 + J * cos s)`. -/
theorem spatialKernel_nonneg_iff {J r s : ℝ} (hr : 0 < r) :
    0 ≤ spatialKernel J r s ↔ 1 ≤ r * (1 + J * Real.cos s) :=
  spatialKernelAB_nonneg_iff hr

/-- For positive distance `r > 0`, `spatialKernel J r s` is strictly negative if and only if
`r * (1 + J * cos s) < 1`. -/
theorem spatialKernel_neg_iff {J r s : ℝ} (hr : 0 < r) :
    spatialKernel J r s < 0 ↔ r * (1 + J * Real.cos s) < 1 :=
  spatialKernelAB_neg_iff hr

/-- For positive distance `r > 0` and nonzero attraction numerator `1 + J * cos s ≠ 0`,
`spatialKernel J r s` vanishes if and only if `r = 1 / (1 + J * cos s)`. -/
theorem spatialKernel_eq_zero_iff {J r s : ℝ} (hr : 0 < r)
    (hnum : 1 + J * Real.cos s ≠ 0) :
    spatialKernel J r s = 0 ↔ r = 1 / (1 + J * Real.cos s) :=
  spatialKernelAB_eq_zero_iff hr hnum

/-- Whenever `0 < r` and `r * (1 + J * cos s) < 1`, short-range repulsion strictly dominates and
`spatialKernel J r s < 0`. -/
theorem spatialKernel_neg_of_lt_inv {J r s : ℝ} (hr : 0 < r)
    (hlt : r * (1 + J * Real.cos s) < 1) :
    spatialKernel J r s < 0 :=
  (spatialKernel_neg_iff hr).mpr hlt

/-- For every `J ∈ Set.Icc (-1) 1`, every short distance `0 < r < 1 / 2`, and every phase
difference `s : ℝ`, `spatialKernel J r s` is strictly negative because `1 + J * cos s ≤ 2`. -/
theorem spatialKernel_neg_of_lt_half {J r : ℝ} (hJ : J ∈ Set.Icc (-1) 1)
    (hr₀ : 0 < r) (hr₁ : r < 1 / 2) (s : ℝ) :
    spatialKernel J r s < 0 := by
  refine spatialKernel_neg_of_lt_inv hr₀ ?_
  have hle : 1 + J * Real.cos s ≤ 2 := by
    nlinarith [hJ.1, hJ.2, Real.neg_one_le_cos s, Real.cos_le_one s]
  nlinarith

/-- At separation `r = 1 / 4` (realizable inside the unit square `[0, 1]^2`), constraining
`J ∈ Set.Icc (-1) 1` leaves `spatialKernel J (1 / 4) s` strictly negative for all `s : ℝ`. -/
theorem spatialKernel_quarter_neg_of_mem_Icc {J : ℝ} (hJ : J ∈ Set.Icc (-1) 1) (s : ℝ) :
    spatialKernel J (1 / 4) s < 0 :=
  spatialKernel_neg_of_lt_half hJ (by norm_num) (by norm_num) s

/-- Concrete numerical counterexample at `J = 1 / 10 ∈ [-1, 1]`, positive separation `r = 1 / 4`,
and phase difference `s = 0`: `spatialKernel (1 / 10) (1 / 4) 0 < 0`. -/
theorem spatialKernel_fig1_counterexample :
    (1 / 10 : ℝ) ∈ Set.Icc (-1) 1 ∧ (0 : ℝ) < 1 / 4 ∧
      spatialKernel (1 / 10) (1 / 4) 0 < 0 :=
  ⟨⟨by norm_num, by norm_num⟩, by norm_num,
    spatialKernel_quarter_neg_of_mem_Icc ⟨by norm_num, by norm_num⟩ 0⟩

end SpatialKernelSign

/-! ### Two-agent phase invariance under `literalPhaseKernel` vs Kuramoto sinc coupling -/

section PhaseCouplingComparison

/-- For `N = 2` agents and any nonnegative interaction radius `r ≥ 0`, literal substitution of
`literalPhaseKernel K` into the multiplicative `(ξ_j - ξ_i)` phase equation yields identical phase
velocities for agent `0` and agent `1`, regardless of `K`, `ω₀`, positions, headings, or phases. -/
theorem swarmalatorVicsekPhaseVel_literal_two_eq {r : ℝ} (hr : 0 ≤ r) (K ω₀ : ℝ)
    (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin 2 → ℝ) :
    swarmalatorVicsekPhaseVel r ω₀ (fun d _ s ↦ literalPhaseKernel K d s) x θ ξ 0 =
      swarmalatorVicsekPhaseVel r ω₀ (fun d _ s ↦ literalPhaseKernel K d s) x θ ξ 1 := by
  by_cases hd : ‖x 1 - x 0‖ ≤ r
  · have hu0 : interactionNeighborhood r x 0 = Finset.univ := by
      refine interactionNeighborhood_eq_univ_of_le fun j ↦ ?_
      fin_cases j
      · simpa using hr
      · exact hd
    have hu1 : interactionNeighborhood r x 1 = Finset.univ := by
      refine interactionNeighborhood_eq_univ_of_le fun j ↦ ?_
      fin_cases j
      · rwa [norm_sub_rev]
      · simpa using hr
    rw [swarmalatorVicsekPhaseVel_eq_global_of_eq_univ ω₀ _ θ ξ hu0,
      swarmalatorVicsekPhaseVel_eq_global_of_eq_univ ω₀ _ θ ξ hu1,
      globalSwarmalatorVicsekPhaseVel_def, globalSwarmalatorVicsekPhaseVel_def,
      sum_univ_erase_zero_fin_two, sum_univ_erase_one_fin_two,
      norm_sub_rev (x 0) (x 1), ← neg_sub (ξ 1) (ξ 0), literalPhaseKernel_mul_self_neg]
  · have hlt : r < ‖x 1 - x 0‖ := lt_of_not_ge hd
    have hs0 : interactionNeighborhood r x 0 = {0} := by
      refine interactionNeighborhood_eq_singleton_of_lt_dist hr fun j hj ↦ ?_
      fin_cases j
      · exact absurd rfl hj
      · exact hlt
    have hs1 : interactionNeighborhood r x 1 = {1} := by
      refine interactionNeighborhood_eq_singleton_of_lt_dist hr fun j hj ↦ ?_
      fin_cases j
      · rwa [norm_sub_rev]
      · exact absurd rfl hj
    rw [swarmalatorVicsekPhaseVel_of_eq_singleton ω₀ _ θ ξ hs0,
      swarmalatorVicsekPhaseVel_of_eq_singleton ω₀ _ θ ξ hs1]

/-- Along any two-agent Swarmalator-Vicsek trajectory at radius `r ≥ 0` using `literalPhaseKernel K`
inside the multiplicative `(ξ_j - ξ_i)` phase equation, the phase difference `ξ t 1 - ξ t 0`
is identically constant in time for every coupling `K : ℝ`. -/
theorem phase_sub_const_of_literalPhaseKernel_two {r : ℝ} (hr : 0 ≤ r)
    {v₀ : EuclideanSpace ℝ (Fin 2)} {ω₀ K : ℝ} {φE φθ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin 2 → ℝ}
    (h : IsSwarmalatorVicsekTrajectory r v₀ ω₀ φE φθ
      (fun d _ s ↦ literalPhaseKernel K d s) x θ ξ) (t : ℝ) :
    ξ t 1 - ξ t 0 = ξ 0 1 - ξ 0 0 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ ξ τ 1 - ξ τ 0) 0 s := fun s ↦ by
    have h1 := (isSwarmalatorVicsekTrajectory_iff.mp h s 1).2.2
    have h0 := (isSwarmalatorVicsekTrajectory_iff.mp h s 0).2.2
    have heq := swarmalatorVicsekPhaseVel_literal_two_eq hr K ω₀ (x s) (θ s) (ξ s)
    convert h1.sub h0 using 1
    linarith
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Concrete two-agent witness (`r = 1 > 0`, positions in `[0, 1]^2` at distance `1 / 2`, phases
`![0, π / 2]` in `[-π, π]`, `K = 1 > 0`, `ω₀ = 0`): under `literalPhaseKernel 1`, both agents
have positive individual phase velocity `π / 2 > 0`, so the relative phase velocity vanishes
rather than contracting the nonzero phase gap `π / 2`. -/
theorem swarmalatorVicsekPhaseVel_literal_two_counterexample (θ : Fin 2 → ℝ) :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1 / 2, 0]]
    let ξ : Fin 2 → ℝ := ![0, Real.pi / 2]
    0 < ‖x 1 - x 0‖ ∧ ‖x 1 - x 0‖ ≤ 1 ∧
      (∀ i : Fin 2, ξ i ∈ Set.Icc (-Real.pi) Real.pi) ∧
      swarmalatorVicsekPhaseVel 1 0 (fun d _ s ↦ literalPhaseKernel 1 d s) x θ ξ 0 =
        Real.pi / 2 ∧
      swarmalatorVicsekPhaseVel 1 0 (fun d _ s ↦ literalPhaseKernel 1 d s) x θ ξ 1 =
        Real.pi / 2 ∧
      swarmalatorVicsekPhaseVel 1 0 (fun d _ s ↦ literalPhaseKernel 1 d s) x θ ξ 1 -
        swarmalatorVicsekPhaseVel 1 0 (fun d _ s ↦ literalPhaseKernel 1 d s) x θ ξ 0 = 0 := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1 / 2, 0]]
  let ξ : Fin 2 → ℝ := ![0, Real.pi / 2]
  have hdist : ‖x 1 - x 0‖ = 1 / 2 := by simpa [x] using norm_half_e0
  have hξ_mem : ∀ i : Fin 2, ξ i ∈ Set.Icc (-Real.pi) Real.pi :=
    Fin.forall_fin_two.mpr
      ⟨by simp [ξ, Real.pi_nonneg],
        ⟨by dsimp [ξ]; linarith [Real.pi_pos], by dsimp [ξ]; linarith [Real.pi_pos]⟩⟩
  have hu0 : interactionNeighborhood 1 x 0 = Finset.univ := by
    refine interactionNeighborhood_eq_univ_of_le (Fin.forall_fin_two.mpr ⟨by simp, ?_⟩)
    rw [hdist]
    norm_num
  have hv0 :
      swarmalatorVicsekPhaseVel 1 0 (fun d _ s ↦ literalPhaseKernel 1 d s) x θ ξ 0 =
        Real.pi / 2 := by
    rw [swarmalatorVicsekPhaseVel_eq_global_of_eq_univ 0 _ θ ξ hu0,
      globalSwarmalatorVicsekPhaseVel_def, sum_univ_erase_zero_fin_two]
    dsimp only [ξ]
    simp only [hdist, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero,
      literalPhaseKernel_def, Real.sin_pi_div_two]
    ring
  have hv1 :
      swarmalatorVicsekPhaseVel 1 0 (fun d _ s ↦ literalPhaseKernel 1 d s) x θ ξ 1 =
        Real.pi / 2 := by
    rw [← swarmalatorVicsekPhaseVel_literal_two_eq (by norm_num) 1 0 x θ ξ]
    exact hv0
  refine ⟨by rw [hdist]; norm_num, by rw [hdist]; norm_num, hξ_mem, hv0, hv1, ?_⟩
  rw [hv1, hv0, sub_self]

/-- In the global Swarmalator-Vicsek regime with `kuramotoSincPhaseKernel K`, pairwise sinusoidal
couplings cancel antisymmetrically and the sum of all phase velocities equals `N * ω₀`. -/
theorem sum_globalSwarmalatorVicsekPhaseVel_kuramotoSinc {N : ℕ} (ω₀ K : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) :
    (∑ i : Fin N,
      globalSwarmalatorVicsekPhaseVel ω₀
        (fun d _ s ↦ kuramotoSincPhaseKernel K d s) x θ ξ i) = N * ω₀ := by
  simp_rw [globalSwarmalatorVicsekPhaseVel_eq_sum_univ, kuramotoSincPhaseKernel_mul_self]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  suffices h0 : (∑ i : Fin N, ∑ j : Fin N, K * Real.sin (ξ j - ξ i) / ‖x j - x i‖) = 0 by
    rw [h0, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine double_sum_eq_zero_of_skew (fun i j ↦ K * Real.sin (ξ j - ξ i) / ‖x j - x i‖) fun i j ↦ ?_
  rw [norm_sub_rev (x i) (x j), ← neg_sub (ξ j) (ξ i), Real.sin_neg, mul_neg, neg_div]

/-- For `N = 2` agents at positive separation `0 < ‖x 1 - x 0‖ ≤ r`, `kuramotoSincPhaseKernel K`
drives the relative phase velocity according to the exact Kuramoto law
`-(K * sin (ξ 1 - ξ 0) / ‖x 1 - x 0‖)`. -/
theorem swarmalatorVicsekPhaseVel_kuramotoSinc_two_sub {r : ℝ} (ω₀ K : ℝ)
    {x : Fin 2 → EuclideanSpace ℝ (Fin 2)} (θ ξ : Fin 2 → ℝ)
    (hd : 0 < ‖x 1 - x 0‖) (hr : ‖x 1 - x 0‖ ≤ r) :
    swarmalatorVicsekPhaseVel r ω₀ (fun d _ s ↦ kuramotoSincPhaseKernel K d s) x θ ξ 1 -
      swarmalatorVicsekPhaseVel r ω₀ (fun d _ s ↦ kuramotoSincPhaseKernel K d s) x θ ξ 0 =
        -(K * Real.sin (ξ 1 - ξ 0) / ‖x 1 - x 0‖) := by
  have hr₀ : 0 ≤ r := hd.le.trans hr
  have hu0 : interactionNeighborhood r x 0 = Finset.univ :=
    interactionNeighborhood_eq_univ_of_le (Fin.forall_fin_two.mpr ⟨by simpa using hr₀, hr⟩)
  have hu1 : interactionNeighborhood r x 1 = Finset.univ :=
    interactionNeighborhood_eq_univ_of_le
      (Fin.forall_fin_two.mpr ⟨by rwa [norm_sub_rev], by simpa using hr₀⟩)
  rw [swarmalatorVicsekPhaseVel_eq_global_of_eq_univ ω₀ _ θ ξ hu1,
    swarmalatorVicsekPhaseVel_eq_global_of_eq_univ ω₀ _ θ ξ hu0,
    globalSwarmalatorVicsekPhaseVel_def, globalSwarmalatorVicsekPhaseVel_def,
    sum_univ_erase_one_fin_two, sum_univ_erase_zero_fin_two,
    kuramotoSincPhaseKernel_mul_self, kuramotoSincPhaseKernel_mul_self,
    norm_sub_rev (x 0) (x 1), ← neg_sub (ξ 1) (ξ 0), Real.sin_neg]
  have hd0 : ‖x 1 - x 0‖ ≠ 0 := hd.ne'
  field_simp
  ring

/-- For `N = 2` interacting agents (`0 < ‖x 1 - x 0‖ ≤ r`) with distinct phases satisfying
`ξ 1 - ξ 0 ∈ (-π, π)`, positive coupling `K > 0` under `kuramotoSincPhaseKernel K` makes
`(ξ 1 - ξ 0) * (dot_ξ_1 - dot_ξ_0) < 0`, strictly contracting the phase difference. -/
theorem swarmalatorVicsekPhaseVel_kuramotoSinc_two_mul_neg_of_pos {r K : ℝ} (ω₀ : ℝ)
    {x : Fin 2 → EuclideanSpace ℝ (Fin 2)} (θ : Fin 2 → ℝ) {ξ : Fin 2 → ℝ}
    (hK : 0 < K) (hd : 0 < ‖x 1 - x 0‖) (hr : ‖x 1 - x 0‖ ≤ r)
    (hIoo : ξ 1 - ξ 0 ∈ Set.Ioo (-Real.pi) Real.pi) (hne : ξ 1 ≠ ξ 0) :
    (ξ 1 - ξ 0) *
      (swarmalatorVicsekPhaseVel r ω₀ (fun d _ s ↦ kuramotoSincPhaseKernel K d s) x θ ξ 1 -
        swarmalatorVicsekPhaseVel r ω₀
          (fun d _ s ↦ kuramotoSincPhaseKernel K d s) x θ ξ 0) < 0 := by
  rw [swarmalatorVicsekPhaseVel_kuramotoSinc_two_sub ω₀ K θ ξ hd hr]
  have hmul : 0 < (ξ 1 - ξ 0) * Real.sin (ξ 1 - ξ 0) :=
    mul_sin_pos_of_mem_Ioo hIoo (sub_ne_zero.mpr hne)
  have hpos : 0 < K * ((ξ 1 - ξ 0) * Real.sin (ξ 1 - ξ 0)) / ‖x 1 - x 0‖ :=
    div_pos (mul_pos hK hmul) hd
  have heq :
      (ξ 1 - ξ 0) * -(K * Real.sin (ξ 1 - ξ 0) / ‖x 1 - x 0‖) =
        -(K * ((ξ 1 - ξ 0) * Real.sin (ξ 1 - ξ 0)) / ‖x 1 - x 0‖) := by
    ring
  rw [heq]
  exact neg_lt_zero.mpr hpos

/-- For `N = 2` interacting agents (`0 < ‖x 1 - x 0‖ ≤ r`) with distinct phases satisfying
`ξ 1 - ξ 0 ∈ (-π, π)`, negative coupling `K < 0` under `kuramotoSincPhaseKernel K` makes
`0 < (ξ 1 - ξ 0) * (dot_ξ_1 - dot_ξ_0)`, strictly expanding the phase difference. -/
theorem swarmalatorVicsekPhaseVel_kuramotoSinc_two_mul_pos_of_neg {r K : ℝ} (ω₀ : ℝ)
    {x : Fin 2 → EuclideanSpace ℝ (Fin 2)} (θ : Fin 2 → ℝ) {ξ : Fin 2 → ℝ}
    (hK : K < 0) (hd : 0 < ‖x 1 - x 0‖) (hr : ‖x 1 - x 0‖ ≤ r)
    (hIoo : ξ 1 - ξ 0 ∈ Set.Ioo (-Real.pi) Real.pi) (hne : ξ 1 ≠ ξ 0) :
    0 < (ξ 1 - ξ 0) *
      (swarmalatorVicsekPhaseVel r ω₀ (fun d _ s ↦ kuramotoSincPhaseKernel K d s) x θ ξ 1 -
        swarmalatorVicsekPhaseVel r ω₀ (fun d _ s ↦ kuramotoSincPhaseKernel K d s) x θ ξ 0) := by
  rw [swarmalatorVicsekPhaseVel_kuramotoSinc_two_sub ω₀ K θ ξ hd hr]
  have hmul : 0 < (ξ 1 - ξ 0) * Real.sin (ξ 1 - ξ 0) :=
    mul_sin_pos_of_mem_Ioo hIoo (sub_ne_zero.mpr hne)
  have hneg : K * ((ξ 1 - ξ 0) * Real.sin (ξ 1 - ξ 0)) / ‖x 1 - x 0‖ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hK hmul) hd
  have heq :
      (ξ 1 - ξ 0) * -(K * Real.sin (ξ 1 - ξ 0) / ‖x 1 - x 0‖) =
        -(K * ((ξ 1 - ξ 0) * Real.sin (ξ 1 - ξ 0)) / ‖x 1 - x 0‖) := by
    ring
  rw [heq]
  exact neg_pos.mpr hneg

/-- Time derivative of the squared phase difference `(ξ t 1 - ξ t 0) ^ 2` along a two-agent
Swarmalator-Vicsek trajectory driven by `kuramotoSincPhaseKernel K` when
`0 < ‖x t 1 - x t 0‖ ≤ r`. -/
theorem hasDerivAt_phase_sub_sq_kuramotoSinc_two {r : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 2)} {ω₀ K : ℝ} {φE φθ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin 2 → ℝ}
    (h : IsSwarmalatorVicsekTrajectory r v₀ ω₀ φE φθ
      (fun d _ s ↦ kuramotoSincPhaseKernel K d s) x θ ξ)
    {t : ℝ} (hd : 0 < ‖x t 1 - x t 0‖) (hr : ‖x t 1 - x t 0‖ ≤ r) :
    HasDerivAt (fun τ ↦ (ξ τ 1 - ξ τ 0) ^ 2)
      (-(2 * K * ((ξ t 1 - ξ t 0) * Real.sin (ξ t 1 - ξ t 0)) / ‖x t 1 - x t 0‖)) t := by
  have h1 := (isSwarmalatorVicsekTrajectory_iff.mp h t 1).2.2
  have h0 := (isSwarmalatorVicsekTrajectory_iff.mp h t 0).2.2
  have hsub :
      HasDerivAt (fun τ ↦ ξ τ 1 - ξ τ 0)
        (-(K * Real.sin (ξ t 1 - ξ t 0) / ‖x t 1 - x t 0‖)) t := by
    convert h1.sub h0 using 1
    exact (swarmalatorVicsekPhaseVel_kuramotoSinc_two_sub ω₀ K (θ t) (ξ t) hd hr).symm
  have hmul := hsub.mul hsub
  have hfun :
      ((fun τ ↦ ξ τ 1 - ξ τ 0) * fun τ ↦ ξ τ 1 - ξ τ 0) = fun τ ↦ (ξ τ 1 - ξ τ 0) ^ 2 := by
    ext τ
    exact (sq (ξ τ 1 - ξ τ 0)).symm
  rw [hfun] at hmul
  convert hmul using 1
  ring

end PhaseCouplingComparison

end Papers.arxiv_2302_06732
