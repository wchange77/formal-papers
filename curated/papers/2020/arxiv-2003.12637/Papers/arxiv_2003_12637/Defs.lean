module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfaun Noorani, Yagiz Savas, Alec Koppel,
   John Baras, Ufuk Topcu, Brian M. Sadler, "Collaborative Beamforming Under Localization
   Errors: A Discrete Optimization Approach", arXiv:2003.12637 (v2),
   https://arxiv.org/abs/2003.12637. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Greedy
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Measure.AddCircle
public import TauCeti.Probability.Distributions.WrappedNormal.Density

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Collaborative Beamforming System Model, Wrapped Distributions, and Subset Selection

This module formalizes the collaborative transmission model, deterministic beamforming optimization,
Gaussian localization phase model, wrapped distributions, and risk-sensitive subset selection
problem from `arXiv:2003.12637v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2003_12637.IsFarField`, `Papers.arxiv_2003_12637.transmittedSignal`,
  `Papers.arxiv_2003_12637.receivedSignal`, `Papers.arxiv_2003_12637.receivedSignal_eq`,
  `Papers.arxiv_2003_12637.receivedSignal_eq_of_const_gain`,
  `Papers.arxiv_2003_12637.norm_sq_receivedSignal_noiseless`:
  far-field condition, collaborative transmission channel model, and equal-gain noiseless power
  identity.
- `Papers.arxiv_2003_12637.wrapTwoPi`, `Papers.arxiv_2003_12637.unwrappedPhaseOffset`,
  `Papers.arxiv_2003_12637.phaseOffset`, `Papers.arxiv_2003_12637.totalPhase`,
  `Papers.arxiv_2003_12637.arrayFactor`, `Papers.arxiv_2003_12637.beamformingGain`:
  phase offsets modulo $2\pi$, total phases, array factor, and beamforming gain.
- `Papers.arxiv_2003_12637.beamformingGain_eq_norm_sq_arrayFactor`,
  `Papers.arxiv_2003_12637.beamformingGain_le_sq_card`,
  `Papers.arxiv_2003_12637.beamformingGain_eq_sq_iff`,
  `Papers.arxiv_2003_12637.exists_beamformingGain_eq_sq_with_ne_totalPhase`,
  `Papers.arxiv_2003_12637.exists_beamformingGain_eq_sq_with_ne_totalPhase_zero_eta`,
  `Papers.arxiv_2003_12637.beamformingGain_optimalDeterministicPhase`,
  `Papers.arxiv_2003_12637.isGlobalMax_optimalDeterministicPhase`:
  deterministic array-factor identity, upper bound $N^2$, circular phase-alignment attainment
  criterion, and global deterministic maximizer in $[0, 2\pi)^N$.
- `Papers.arxiv_2003_12637.unwrappedPhaseMean`, `Papers.arxiv_2003_12637.effectiveError`,
  `Papers.arxiv_2003_12637.hasLaw_unwrappedPhaseOffset`: Gaussian law $\mathcal{N}(\varrho_i,
  \gamma_i)$ of the unwrapped geometric phase offset under 3D Gaussian agent positions.
- `Papers.arxiv_2003_12637.wrappedPDF`, `Papers.arxiv_2003_12637.map_wrapTwoPi_withDensity`,
  `Papers.arxiv_2003_12637.integral_cexp_nat_mul_wrapTwoPi`: wrapped probability density on
  $[0, 2\pi)$ and invariance of trigonometric moments under modulo-$2\pi$ wrapping.
- `Papers.arxiv_2003_12637.nominalPhase`, `Papers.arxiv_2003_12637.nominalBeamformingGain`,
  `Papers.arxiv_2003_12637.expectedGainClosedForm`,
  `Papers.arxiv_2003_12637.varianceGainClosedForm`,
  `Papers.arxiv_2003_12637.totalEffectiveError`,
  `Papers.arxiv_2003_12637.IsOptimalStochasticSelection`,
  `Papers.arxiv_2003_12637.IsOptimalGainSelection`,
  `Papers.arxiv_2003_12637.IsOptimalTotalErrorSelection`,
  `Papers.arxiv_2003_12637.greedySelect`,
  `Papers.arxiv_2003_12637.suboptimalityRatio`: nominal phase alignment, subset selection
  objectives, greedy prefix selection, and suboptimality ratio.

## Source correspondence

- `system_model_conf.tex` (Section II, Equations (1)–(2)): channel model, phase offset,
  total phase, array factor, and beamforming gain. Specializing $\eta = 0$, $\|r_c\| = 1$, and
  $\lambda_c = C / f_c$ recovers the exact two-term phase model of `arXiv:2003.12637v2`.
- `problem_statement_conf.tex` (Section III, Equations (3)–(5b)): deterministic gain maximization
  and Problem 1 (risk-sensitive subset selection).
- `dist_of_phi_conf.tex` (Section IV, Equations (6)–(10)): Gaussian unwrapped phase law and
  closed-form mean/variance expressions.
- `main_results_conf.tex` (Section V, Algorithm 1, Equations (11a)–(11b)) and
  `simulations_conf.tex` (Section VI): total effective error variance, minimum total error
  problem, Greedy algorithm, and suboptimality ratio.

## Formalization Notes

In `problem_statement_conf.tex:12-14` (Equation (3)), attainment of $G(S, \delta) = N^2$ is stated
with real equality $\Phi_i = \Phi_j$, whereas $\cos(\Phi_i - \Phi_j) = 1$ holds whenever total
phases agree modulo $2\pi$; `beamformingGain_eq_sq_iff` gives the exact circular characterization,
and `exists_beamformingGain_eq_sq_with_ne_totalPhase_zero_eta` witnesses strict real inequality at
$G([2], \delta) = 4$ with $\eta = 0$. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2003_12637

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

local instance instFactTwoPiPos : Fact (0 < 2 * π) := ⟨mul_pos two_pos pi_pos⟩

/-! ### 1. 3D Geometry, Channel Model, and Modulo-$2\pi$ Wrapping -/

/-- The far-field condition requiring every agent position $r_i \in \mathbb{R}^3$ to lie at
Euclidean distance at least $2 \lambda_c$ from the client $r_c \in \mathbb{R}^3$. -/
def IsFarField {ι : Type*} (r : ι → EuclideanSpace ℝ (Fin 3))
    (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ) : Prop :=
  ∀ i : ι, 2 * lam_c ≤ dist (r i) r_c

theorem isFarField_def {ι : Type*} (r : ι → EuclideanSpace ℝ (Fin 3))
    (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ) :
    IsFarField r r_c lam_c = ∀ i : ι, 2 * lam_c ≤ dist (r i) r_c := by
  rfl

@[simp]
theorem isFarField_iff {ι : Type*} {r : ι → EuclideanSpace ℝ (Fin 3)}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} :
    IsFarField r r_c lam_c ↔ ∀ i : ι, 2 * lam_c ≤ dist (r i) r_c := by
  rfl

/-- Signal $s_i(t) = \sqrt{P} e^{i \delta_i} m(t)$ transmitted by agent $i$ at time $t$. -/
noncomputable def transmittedSignal (P δ_i : ℝ) (m : ℝ → ℝ) (t : ℝ) : ℂ :=
  (√P : ℂ) * Complex.exp (Complex.I * (δ_i : ℂ)) * (m t : ℂ)

theorem transmittedSignal_def (P δ_i : ℝ) (m : ℝ → ℝ) (t : ℝ) :
    transmittedSignal P δ_i m t =
      (√P : ℂ) * Complex.exp (Complex.I * (δ_i : ℂ)) * (m t : ℂ) := by
  rfl

@[simp]
theorem transmittedSignal_apply (P δ_i : ℝ) (m : ℝ → ℝ) (t : ℝ) :
    transmittedSignal P δ_i m t =
      (√P : ℂ) * Complex.exp (Complex.I * (δ_i : ℂ)) * (m t : ℂ) := by
  rfl

/-- Baseband signal $r(t \mid S) = \sum_{i \in S} h_i s_i(t) e^{i \zeta_i} + n(t)$ received by
the client from subset $S$ with flat-fading gains $h_i = a_i e^{i \eta_i}$. -/
noncomputable def receivedSignal {ι : Type*} (S : Finset ι) (P : ℝ) (a δ ζ η : ι → ℝ)
    (m : ℝ → ℝ) (n : ℝ → ℂ) (t : ℝ) : ℂ :=
  (∑ i ∈ S, ((a i : ℂ) * Complex.exp (Complex.I * (η i : ℂ))) *
    transmittedSignal P (δ i) m t * Complex.exp (Complex.I * (ζ i : ℂ))) + n t

theorem receivedSignal_def {ι : Type*} (S : Finset ι) (P : ℝ) (a δ ζ η : ι → ℝ)
    (m : ℝ → ℝ) (n : ℝ → ℂ) (t : ℝ) :
    receivedSignal S P a δ ζ η m n t =
      (∑ i ∈ S, ((a i : ℂ) * Complex.exp (Complex.I * (η i : ℂ))) *
        transmittedSignal P (δ i) m t * Complex.exp (Complex.I * (ζ i : ℂ))) + n t := by
  rfl

/-- Algebraic expansion of the received signal combining channel, adjustment, and geometric
phases into $\delta_i + \zeta_i + \eta_i$. -/
theorem receivedSignal_eq {ι : Type*} (S : Finset ι) (P : ℝ) (a δ ζ η : ι → ℝ)
    (m : ℝ → ℝ) (n : ℝ → ℂ) (t : ℝ) :
    receivedSignal S P a δ ζ η m n t =
      (√P : ℂ) * (∑ i ∈ S, (a i : ℂ) *
        Complex.exp (Complex.I * ((δ i + ζ i + η i : ℝ) : ℂ)) * (m t : ℂ)) + n t := by
  rw [receivedSignal_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [transmittedSignal_apply]
  have hexp :
      Complex.exp (Complex.I * (η i : ℂ)) * Complex.exp (Complex.I * (δ i : ℂ)) *
          Complex.exp (Complex.I * (ζ i : ℂ)) =
        Complex.exp (Complex.I * ((δ i + ζ i + η i : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (a i : ℂ) * Complex.exp (Complex.I * (η i : ℂ)) *
        ((√P : ℂ) * Complex.exp (Complex.I * (δ i : ℂ)) * (m t : ℂ)) *
        Complex.exp (Complex.I * (ζ i : ℂ))
      = (√P : ℂ) * ((a i : ℂ) * (Complex.exp (Complex.I * (η i : ℂ)) *
          Complex.exp (Complex.I * (δ i : ℂ)) * Complex.exp (Complex.I * (ζ i : ℂ))) *
          (m t : ℂ)) := by ring
    _ = (√P : ℂ) * ((a i : ℂ) *
          Complex.exp (Complex.I * ((δ i + ζ i + η i : ℝ) : ℂ)) * (m t : ℂ)) := by rw [hexp]

/-- Canonical modulo-$2\pi$ representative $x \bmod 2\pi \in [0, 2\pi)$ obtained via the quotient
equivalence $\mathbb{R} / 2\pi\mathbb{Z} \simeq [0, 2\pi)$. -/
noncomputable def wrapTwoPi (x : ℝ) : ℝ :=
  (AddCircle.equivIco (2 * π) 0 (x : AddCircle (2 * π)) : ℝ)

theorem wrapTwoPi_def (x : ℝ) :
    wrapTwoPi x = (AddCircle.equivIco (2 * π) 0 (x : AddCircle (2 * π)) : ℝ) := by
  rfl

/-- Explicit fractional-part formula $x \bmod 2\pi = \mathrm{fract}(x / (2\pi)) \cdot (2\pi)$. -/
theorem wrapTwoPi_eq_fract_mul (x : ℝ) :
    wrapTwoPi x = Int.fract (x / (2 * π)) * (2 * π) := by
  rw [wrapTwoPi_def]
  exact AddCircle.coe_equivIco_mk_apply (p := 2 * π) x

/-- Every wrapped angle $x \bmod 2\pi$ lies in $[0, 2\pi)$. -/
theorem wrapTwoPi_mem_Ico (x : ℝ) : wrapTwoPi x ∈ Set.Ico 0 (2 * π) := by
  simpa [wrapTwoPi_def, zero_add] using (AddCircle.equivIco (2 * π) 0 (x : AddCircle (2 * π))).2

@[simp]
theorem wrapTwoPi_nonneg (x : ℝ) : 0 ≤ wrapTwoPi x := (wrapTwoPi_mem_Ico x).1

@[simp]
theorem wrapTwoPi_lt_two_pi (x : ℝ) : wrapTwoPi x < 2 * π := (wrapTwoPi_mem_Ico x).2

/-- Coercing $x \bmod 2\pi$ back to $\mathrm{AddCircle}(2\pi)$ recovers the class of $x$. -/
@[simp]
theorem coe_wrapTwoPi (x : ℝ) : (wrapTwoPi x : AddCircle (2 * π)) = (x : AddCircle (2 * π)) := by
  rw [wrapTwoPi_def]
  exact AddCircle.coe_equivIco (p := 2 * π) (a := 0) (y := (x : AddCircle (2 * π)))

/-- On $[0, 2\pi)$, modulo-$2\pi$ wrapping is the identity. -/
theorem wrapTwoPi_eq_self {x : ℝ} (hx : x ∈ Set.Ico 0 (2 * π)) : wrapTwoPi x = x := by
  have hx' : x ∈ Set.Ico 0 (0 + 2 * π) := by simpa using hx
  simpa [wrapTwoPi_def] using AddCircle.equivIco_coe_of_mem (p := 2 * π) (a := 0) hx'

@[simp]
theorem wrapTwoPi_zero : wrapTwoPi 0 = 0 :=
  wrapTwoPi_eq_self ⟨le_rfl, mul_pos two_pos pi_pos⟩

@[simp]
theorem wrapTwoPi_idem (x : ℝ) : wrapTwoPi (wrapTwoPi x) = wrapTwoPi x :=
  wrapTwoPi_eq_self (wrapTwoPi_mem_Ico x)

/-- Measurability of modulo-$2\pi$ wrapping $x \mapsto x \bmod 2\pi$. -/
theorem measurable_wrapTwoPi : Measurable wrapTwoPi := by
  unfold wrapTwoPi
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (2 * π) 0).measurable.comp AddCircle.measurable_mk')

/-- Every real $x$ differs from $x \bmod 2\pi$ by an integer multiple of $2\pi$. -/
theorem exists_int_mul_two_pi_wrapTwoPi (x : ℝ) :
    ∃ k : ℤ, wrapTwoPi x = x + (k : ℝ) * (2 * π) := by
  have hcoe : ((wrapTwoPi x - x : ℝ) : AddCircle (2 * π)) = 0 := by
    rw [AddCircle.coe_sub, coe_wrapTwoPi, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hcoe
  rcases hcoe with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hk' : (k : ℝ) * (2 * π) = wrapTwoPi x - x := by
    simpa [zsmul_eq_mul] using hk
  linarith

/-- Complex exponentials at integer harmonics are invariant under modulo-$2\pi$ wrapping. -/
@[simp]
theorem cexp_int_mul_wrapTwoPi (p : ℤ) (x : ℝ) :
    Complex.exp (Complex.I * ((p : ℂ) * (wrapTwoPi x : ℂ))) =
      Complex.exp (Complex.I * ((p : ℂ) * (x : ℂ))) := by
  rcases exists_int_mul_two_pi_wrapTwoPi x with ⟨k, hk⟩
  rw [hk]
  have hsplit :
      Complex.I * ((p : ℂ) * ((x + (k : ℝ) * (2 * π) : ℝ) : ℂ)) =
        Complex.I * ((p : ℂ) * (x : ℂ)) + ((p * k : ℤ) : ℂ) * (2 * ↑π * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp]
theorem cos_wrapTwoPi (x : ℝ) : Real.cos (wrapTwoPi x) = Real.cos x := by
  rcases exists_int_mul_two_pi_wrapTwoPi x with ⟨k, hk⟩
  rw [hk]
  simp

@[simp]
theorem sin_wrapTwoPi (x : ℝ) : Real.sin (wrapTwoPi x) = Real.sin x := by
  rcases exists_int_mul_two_pi_wrapTwoPi x with ⟨k, hk⟩
  rw [hk]
  simp

/-! ### 2. Phase Offset, Array Factor, Beamforming Gain, and Deterministic Optimum -/

/-- Unwrapped geometric phase offset
$\overline{\zeta}_i = -\frac{2\pi}{\lambda_c} \langle r_i, r_c / \|r_c\| \rangle$. -/
noncomputable def unwrappedPhaseOffset (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ)
    (r_i : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(2 * π / lam_c) * ⟪r_i, ‖r_c‖⁻¹ • r_c⟫_ℝ

theorem unwrappedPhaseOffset_def (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ)
    (r_i : EuclideanSpace ℝ (Fin 3)) :
    unwrappedPhaseOffset r_c lam_c r_i = -(2 * π / lam_c) * ⟪r_i, ‖r_c‖⁻¹ • r_c⟫_ℝ := by
  rfl

@[simp]
theorem unwrappedPhaseOffset_apply (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ)
    (r_i : EuclideanSpace ℝ (Fin 3)) :
    unwrappedPhaseOffset r_c lam_c r_i = -(2 * π / lam_c) * ⟪r_i, ‖r_c‖⁻¹ • r_c⟫_ℝ := by
  rfl

/-- Wrapped relative phase offset $\zeta_i = \overline{\zeta}_i \bmod 2\pi \in [0, 2\pi)$. -/
noncomputable def phaseOffset (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ)
    (r_i : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  wrapTwoPi (unwrappedPhaseOffset r_c lam_c r_i)

theorem phaseOffset_def (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ)
    (r_i : EuclideanSpace ℝ (Fin 3)) :
    phaseOffset r_c lam_c r_i = wrapTwoPi (unwrappedPhaseOffset r_c lam_c r_i) := by
  rfl

@[simp]
theorem phaseOffset_apply (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ)
    (r_i : EuclideanSpace ℝ (Fin 3)) :
    phaseOffset r_c lam_c r_i = wrapTwoPi (unwrappedPhaseOffset r_c lam_c r_i) := by
  rfl

/-- Total phase $\Phi_i = \delta_i + \zeta_i + \eta_i$ of agent $i$ at the client. -/
def totalPhase {ι : Type*} (δ ζ η : ι → ℝ) (i : ι) : ℝ :=
  δ i + ζ i + η i

theorem totalPhase_def {ι : Type*} (δ ζ η : ι → ℝ) :
    totalPhase δ ζ η = fun i ↦ δ i + ζ i + η i := by
  rfl

@[simp]
theorem totalPhase_apply {ι : Type*} (δ ζ η : ι → ℝ) (i : ι) :
    totalPhase δ ζ η i = δ i + ζ i + η i := by
  rfl

/-- Complex array factor $F(S, \delta) = \sum_{i \in S} e^{i (\delta_i + \zeta_i + \eta_i)}$. -/
noncomputable def arrayFactor {ι : Type*} (S : Finset ι) (δ ζ η : ι → ℝ) : ℂ :=
  ∑ i ∈ S, Complex.exp (Complex.I * (totalPhase δ ζ η i : ℂ))

theorem arrayFactor_def {ι : Type*} (S : Finset ι) (δ ζ η : ι → ℝ) :
    arrayFactor S δ ζ η = ∑ i ∈ S, Complex.exp (Complex.I * (totalPhase δ ζ η i : ℂ)) := by
  rfl

/-- Beamforming gain $G(S, \delta) = \sum_{i \in S} \sum_{j \in S} \cos(\Phi_i - \Phi_j)$. -/
noncomputable def beamformingGain {ι : Type*} (S : Finset ι) (δ ζ η : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, Real.cos (totalPhase δ ζ η i - totalPhase δ ζ η j)

theorem beamformingGain_def {ι : Type*} (S : Finset ι) (δ ζ η : ι → ℝ) :
    beamformingGain S δ ζ η =
      ∑ i ∈ S, ∑ j ∈ S, Real.cos (totalPhase δ ζ η i - totalPhase δ ζ η j) := by
  rfl

@[simp]
theorem beamformingGain_empty {ι : Type*} (δ ζ η : ι → ℝ) :
    beamformingGain (∅ : Finset ι) δ ζ η = 0 := by
  simp [beamformingGain_def]

@[simp]
theorem beamformingGain_singleton {ι : Type*} (i : ι) (δ ζ η : ι → ℝ) :
    beamformingGain ({i} : Finset ι) δ ζ η = 1 := by
  simp [beamformingGain_def]

/-- The beamforming gain equals the squared magnitude $\|F(S, \delta)\|^2$ of the array factor. -/
theorem beamformingGain_eq_norm_sq_arrayFactor {ι : Type*} (S : Finset ι) (δ ζ η : ι → ℝ) :
    beamformingGain S δ ζ η = ‖arrayFactor S δ ζ η‖ ^ 2 := by
  rw [beamformingGain_def, arrayFactor_def, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.re_sum, Complex.im_sum]
  have hre (i : ι) :
      (Complex.exp (Complex.I * (totalPhase δ ζ η i : ℂ))).re =
        Real.cos (totalPhase δ ζ η i) := by
    simpa [mul_comm] using Complex.exp_ofReal_mul_I_re (totalPhase δ ζ η i)
  have him (i : ι) :
      (Complex.exp (Complex.I * (totalPhase δ ζ η i : ℂ))).im =
        Real.sin (totalPhase δ ζ η i) := by
    simpa [mul_comm] using Complex.exp_ofReal_mul_I_im (totalPhase δ ζ η i)
  simp only [hre, him, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.cos_sub]
  ring

/-- Under Channel Assumption 5 ($a_i = a_0$ for all $i$), the received signal factors through the
array factor $F(S, \delta)$ as $\sqrt{P}\, a_0\, m(t)\, F(S, \delta) + n(t)$. -/
theorem receivedSignal_eq_of_const_gain {ι : Type*} (S : Finset ι) (P a₀ : ℝ) (δ ζ η : ι → ℝ)
    (m : ℝ → ℝ) (n : ℝ → ℂ) (t : ℝ) :
    receivedSignal S P (fun _ ↦ a₀) δ ζ η m n t =
      (√P : ℂ) * (a₀ : ℂ) * (m t : ℂ) * arrayFactor S δ ζ η + n t := by
  have hsum :
      (∑ i ∈ S, (a₀ : ℂ) * Complex.exp (Complex.I * ((δ i + ζ i + η i : ℝ) : ℂ)) * (m t : ℂ)) =
        ((a₀ : ℂ) * (m t : ℂ)) * arrayFactor S δ ζ η := by
    rw [arrayFactor_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [totalPhase_apply]
    ring
  rw [receivedSignal_eq, hsum]
  ring

/-- Under Channel Assumption 5 ($a_i = a_0$) and zero receiver noise ($n = 0$), the squared received
signal magnitude satisfies $\|r(t \mid S)\|^2 = P a_0^2 m(t)^2 G(S, \delta)$. -/
theorem norm_sq_receivedSignal_noiseless {ι : Type*} (S : Finset ι) {P : ℝ} (hP : 0 ≤ P)
    (a₀ : ℝ) (δ ζ η : ι → ℝ) (m : ℝ → ℝ) (t : ℝ) :
    ‖receivedSignal S P (fun _ ↦ a₀) δ ζ η m 0 t‖ ^ 2 =
      P * a₀ ^ 2 * m t ^ 2 * beamformingGain S δ ζ η := by
  rw [receivedSignal_eq_of_const_gain, Pi.zero_apply, add_zero,
    beamformingGain_eq_norm_sq_arrayFactor]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hP]

/-- Nonnegativity of the beamforming gain $G(S, \delta) \ge 0$. -/
theorem beamformingGain_nonneg {ι : Type*} (S : Finset ι) (δ ζ η : ι → ℝ) :
    0 ≤ beamformingGain S δ ζ η := by
  rw [beamformingGain_eq_norm_sq_arrayFactor]
  exact sq_nonneg _

/-- Deterministic upper bound $G(S, \delta) \le |S|^2$. -/
theorem beamformingGain_le_sq_card {ι : Type*} (S : Finset ι) (δ ζ η : ι → ℝ) :
    beamformingGain S δ ζ η ≤ (S.card : ℝ) ^ 2 := by
  rw [beamformingGain_def]
  calc
    (∑ i ∈ S, ∑ j ∈ S, Real.cos (totalPhase δ ζ η i - totalPhase δ ζ η j))
      ≤ ∑ _i ∈ S, ∑ _j ∈ S, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Real.cos_le_one _
    _ = (S.card : ℝ) ^ 2 := by
        simp [sq]

/-- Deterministic upper bound $G(S, \delta) \le N^2$ on a finite agent set of size $N$. -/
theorem beamformingGain_le_sq {N : ℕ} (S : Finset (Fin N)) (δ ζ η : Fin N → ℝ) :
    beamformingGain S δ ζ η ≤ (N : ℝ) ^ 2 := by
  refine (beamformingGain_le_sq_card S δ ζ η).trans ?_
  have hcardN : S.card ≤ N := by simpa using S.card_le_univ
  have hcard : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardN
  nlinarith [Nat.cast_nonneg (α := ℝ) S.card]

private lemma cos_eq_one_iff_coe_addCircle_eq {x y : ℝ} :
    Real.cos (x - y) = 1 ↔ (x : AddCircle (2 * π)) = (y : AddCircle (2 * π)) := by
  rw [Real.cos_eq_one_iff, ← sub_eq_zero (a := (x : AddCircle (2 * π))), ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul]
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hk' : (k : ℝ) * (2 * π) = x - y := by simpa [zsmul_eq_mul] using hk
    linarith

/-- The deterministic upper bound $G(S, \delta) = N^2$ is attained if and only if all $N$ agents
are selected ($S = \mathrm{univ}$) and all total phases coincide modulo $2\pi$. -/
theorem beamformingGain_eq_sq_iff {N : ℕ} (S : Finset (Fin N)) (δ ζ η : Fin N → ℝ) :
    beamformingGain S δ ζ η = (N : ℝ) ^ 2 ↔
      S = Finset.univ ∧
        ∀ i ∈ S, ∀ j ∈ S,
          (totalPhase δ ζ η i : AddCircle (2 * π)) =
            (totalPhase δ ζ η j : AddCircle (2 * π)) := by
  constructor
  · intro hEq
    have hcard_le : S.card ≤ N := by simpa using S.card_le_univ
    have hcard_eq : S.card = N := by
      by_contra hne
      have hlt : S.card < N := lt_of_le_of_ne hcard_le hne
      have hltR : (S.card : ℝ) < (N : ℝ) := by exact_mod_cast hlt
      have hsq : (S.card : ℝ) ^ 2 < (N : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
      linarith [beamformingGain_le_sq_card S δ ζ η]
    have hUniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard_eq)
    refine ⟨hUniv, ?_⟩
    have hsum_eq :
        ∑ i ∈ S, ∑ j ∈ S, Real.cos (totalPhase δ ζ η i - totalPhase δ ζ η j) =
          ∑ _i ∈ S, ∑ _j ∈ S, (1 : ℝ) := by
      rw [← beamformingGain_def, hEq]
      simp [hUniv, sq]
    intro i hi j hj
    have hrow :
        ∀ a ∈ S, ∑ b ∈ S, Real.cos (totalPhase δ ζ η a - totalPhase δ ζ η b) =
          ∑ _b ∈ S, (1 : ℝ) :=
      (Finset.sum_eq_sum_iff_of_le fun a _ ↦
        Finset.sum_le_sum fun b _ ↦ Real.cos_le_one _).1 hsum_eq
    have hcol :
        ∀ b ∈ S, Real.cos (totalPhase δ ζ η i - totalPhase δ ζ η b) = 1 :=
      (Finset.sum_eq_sum_iff_of_le fun b _ ↦ Real.cos_le_one _).1 (hrow i hi)
    exact cos_eq_one_iff_coe_addCircle_eq.1 (hcol j hj)
  · rintro ⟨rfl, halign⟩
    rw [beamformingGain_def]
    have hones :
        ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ j ∈ (Finset.univ : Finset (Fin N)),
          Real.cos (totalPhase δ ζ η i - totalPhase δ ζ η j) = 1 :=
      fun i hi j hj ↦ cos_eq_one_iff_coe_addCircle_eq.2 (halign i hi j hj)
    calc
      ∑ i ∈ (Finset.univ : Finset (Fin N)),
          ∑ j ∈ (Finset.univ : Finset (Fin N)),
            Real.cos (totalPhase δ ζ η i - totalPhase δ ζ η j)
        = ∑ _i ∈ (Finset.univ : Finset (Fin N)),
            ∑ _j ∈ (Finset.univ : Finset (Fin N)), (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hones i hi j hj
      _ = (N : ℝ) ^ 2 := by simp [sq]

/-- Even with $\delta_i, \zeta_i, \eta_i \in [0, 2\pi)$, attaining $G([N], \delta) = N^2$ requires
only modulo-$2\pi$ alignment of $\Phi_i = \delta_i + \zeta_i + \eta_i$, not literal real equality
$\Phi_i = \Phi_j$. -/
theorem exists_beamformingGain_eq_sq_with_ne_totalPhase :
    ∃ (δ ζ η : Fin 2 → ℝ),
      (∀ i, δ i ∈ Set.Ico 0 (2 * π)) ∧
      (∀ i, ζ i ∈ Set.Ico 0 (2 * π)) ∧
      (∀ i, η i ∈ Set.Ico 0 (2 * π)) ∧
      beamformingGain Finset.univ δ ζ η = ((2 : ℕ) : ℝ) ^ 2 ∧
      totalPhase δ ζ η 0 ≠ totalPhase δ ζ η 1 := by
  refine ⟨fun i ↦ if i.val = 0 then π else 0, fun i ↦ if i.val = 0 then π else 0, fun _ ↦ π,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Set.mem_Ico, ↓reduceIte, Nat.one_ne_zero] <;>
      constructor <;> linarith [pi_pos]
  · intro i; fin_cases i <;> simp only [Set.mem_Ico, ↓reduceIte, Nat.one_ne_zero] <;>
      constructor <;> linarith [pi_pos]
  · intro _; simp only [Set.mem_Ico]; constructor <;> linarith [pi_pos]
  · rw [beamformingGain_eq_sq_iff (N := 2)]
    refine ⟨rfl, fun i _ j _ ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp only [totalPhase_apply, ↓reduceIte, Nat.one_ne_zero]
    · rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨1, by rw [one_zsmul]; ring⟩
    · rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨-1, by rw [neg_one_zsmul]; ring⟩
  · simp only [totalPhase_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, add_zero]
    linarith [pi_pos]

/-- Two-term (`η = 0`) specialization matching `arXiv:2003.12637v2` (`problem_statement_conf.tex`
Equation (3)): even with $\delta_i, \zeta_i \in [0, 2\pi)$ and $\eta = 0$, attaining
$G([2], \delta) = 4$ does not require real equality $\Phi_0 = \Phi_1$. -/
theorem exists_beamformingGain_eq_sq_with_ne_totalPhase_zero_eta :
    ∃ (δ ζ : Fin 2 → ℝ),
      (∀ i, δ i ∈ Set.Ico 0 (2 * π)) ∧
      (∀ i, ζ i ∈ Set.Ico 0 (2 * π)) ∧
      beamformingGain Finset.univ δ ζ 0 = ((2 : ℕ) : ℝ) ^ 2 ∧
      totalPhase δ ζ 0 0 ≠ totalPhase δ ζ 0 1 := by
  refine ⟨fun i ↦ if i.val = 0 then π else 0, fun i ↦ if i.val = 0 then π else 0,
    ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Set.mem_Ico, ↓reduceIte, Nat.one_ne_zero] <;>
      constructor <;> linarith [pi_pos]
  · intro i; fin_cases i <;> simp only [Set.mem_Ico, ↓reduceIte, Nat.one_ne_zero] <;>
      constructor <;> linarith [pi_pos]
  · rw [beamformingGain_eq_sq_iff (N := 2)]
    refine ⟨rfl, fun i _ j _ ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp only [totalPhase_apply, Pi.zero_apply, add_zero, ↓reduceIte, Nat.one_ne_zero]
    · rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨1, by rw [one_zsmul]; ring⟩
    · rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨-1, by rw [neg_one_zsmul]; ring⟩
  · simp only [totalPhase_apply, Pi.zero_apply, Fin.val_zero, ↓reduceIte, Fin.val_one,
      one_ne_zero, add_zero]
    linarith [pi_pos]

/-- Deterministic phase-alignment control $\delta_i^\star = -(\zeta_i + \eta_i) \bmod 2\pi
\in [0, 2\pi)$. -/
noncomputable def optimalDeterministicPhase {ι : Type*} (ζ η : ι → ℝ) (i : ι) : ℝ :=
  wrapTwoPi (-(ζ i + η i))

theorem optimalDeterministicPhase_def {ι : Type*} (ζ η : ι → ℝ) :
    optimalDeterministicPhase ζ η = fun i ↦ wrapTwoPi (-(ζ i + η i)) := by
  rfl

@[simp]
theorem optimalDeterministicPhase_apply {ι : Type*} (ζ η : ι → ℝ) (i : ι) :
    optimalDeterministicPhase ζ η i = wrapTwoPi (-(ζ i + η i)) := by
  rfl

theorem optimalDeterministicPhase_mem_Ico {ι : Type*} (ζ η : ι → ℝ) (i : ι) :
    optimalDeterministicPhase ζ η i ∈ Set.Ico 0 (2 * π) :=
  wrapTwoPi_mem_Ico _

/-- Selecting all $N$ agents with $\delta^\star = (-(\zeta + \eta) \bmod 2\pi) \in [0, 2\pi)^N$
attains the global maximum $N^2$ of $G(S, \delta)$. -/
theorem beamformingGain_optimalDeterministicPhase {N : ℕ} (ζ η : Fin N → ℝ) :
    beamformingGain Finset.univ (optimalDeterministicPhase ζ η) ζ η = (N : ℝ) ^ 2 := by
  have hcos (i j : Fin N) :
      Real.cos (totalPhase (optimalDeterministicPhase ζ η) ζ η i -
        totalPhase (optimalDeterministicPhase ζ η) ζ η j) = 1 := by
    rw [cos_eq_one_iff_coe_addCircle_eq]
    have h0 (k : Fin N) :
        (totalPhase (optimalDeterministicPhase ζ η) ζ η k : AddCircle (2 * π)) = 0 := by
      rw [totalPhase_apply, optimalDeterministicPhase_apply, AddCircle.coe_add,
        AddCircle.coe_add, coe_wrapTwoPi, ← AddCircle.coe_add, ← AddCircle.coe_add]
      have hzero : -(ζ k + η k) + ζ k + η k = 0 := by ring
      rw [hzero, AddCircle.coe_zero]
    rw [h0 i, h0 j]
  calc
    beamformingGain Finset.univ (optimalDeterministicPhase ζ η) ζ η
      = ∑ i ∈ (Finset.univ : Finset (Fin N)),
          ∑ j ∈ (Finset.univ : Finset (Fin N)),
            Real.cos (totalPhase (optimalDeterministicPhase ζ η) ζ η i -
              totalPhase (optimalDeterministicPhase ζ η) ζ η j) :=
        beamformingGain_def _ _ _ _
    _ = ∑ _i ∈ (Finset.univ : Finset (Fin N)),
          ∑ _j ∈ (Finset.univ : Finset (Fin N)), (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcos i j
    _ = (N : ℝ) ^ 2 := by simp [sq]

/-- Global optimality of $([N], \delta^\star)$ for the deterministic problem
$\max_{S \subseteq [N],\, \delta \in [0, 2\pi)^N} G(S, \delta)$: every coordinate of $\delta^\star$
lies in $[0, 2\pi)$, and $G(S, \delta) \le G([N], \delta^\star)$ for all $S$ and $\delta$. -/
theorem isGlobalMax_optimalDeterministicPhase {N : ℕ} (ζ η : Fin N → ℝ) :
    (∀ i, optimalDeterministicPhase ζ η i ∈ Set.Ico 0 (2 * π)) ∧
      ∀ (S : Finset (Fin N)) (δ : Fin N → ℝ),
        beamformingGain S δ ζ η ≤
          beamformingGain Finset.univ (optimalDeterministicPhase ζ η) ζ η := by
  refine ⟨fun i ↦ optimalDeterministicPhase_mem_Ico ζ η i, fun S δ ↦ ?_⟩
  rw [beamformingGain_optimalDeterministicPhase]
  exact beamformingGain_le_sq S δ ζ η

/-! ### 3. Gaussian Unwrapped Phase Law and Wrapped Distributions -/

/-- Mean $\varrho_i = -\frac{2\pi}{\lambda_c} \langle \mu_i, r_c / \|r_c\| \rangle$ of the
unwrapped geometric phase offset under $\mathcal{N}(\mu_i, \Sigma_i)$. -/
noncomputable def unwrappedPhaseMean (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ)
    (μ_i : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(2 * π / lam_c) * ⟪μ_i, ‖r_c‖⁻¹ • r_c⟫_ℝ

theorem unwrappedPhaseMean_def (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ)
    (μ_i : EuclideanSpace ℝ (Fin 3)) :
    unwrappedPhaseMean r_c lam_c μ_i = -(2 * π / lam_c) * ⟪μ_i, ‖r_c‖⁻¹ • r_c⟫_ℝ := by
  rfl

@[simp]
theorem unwrappedPhaseMean_apply (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ)
    (μ_i : EuclideanSpace ℝ (Fin 3)) :
    unwrappedPhaseMean r_c lam_c μ_i = -(2 * π / lam_c) * ⟪μ_i, ‖r_c‖⁻¹ • r_c⟫_ℝ := by
  rfl

/-- Effective localization error
$\gamma_i = \frac{4\pi^2}{\|r_c\|^2 \lambda_c^2} \langle r_c, \Sigma_i r_c \rangle$ of agent $i$. -/
noncomputable def effectiveError (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ)
    (covMat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (4 * π ^ 2 / (‖r_c‖ ^ 2 * lam_c ^ 2)) * (r_c.ofLp ⬝ᵥ covMat *ᵥ r_c.ofLp)

theorem effectiveError_def (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ)
    (covMat : Matrix (Fin 3) (Fin 3) ℝ) :
    effectiveError r_c lam_c covMat =
      (4 * π ^ 2 / (‖r_c‖ ^ 2 * lam_c ^ 2)) * (r_c.ofLp ⬝ᵥ covMat *ᵥ r_c.ofLp) := by
  rfl

@[simp]
theorem effectiveError_apply (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ)
    (covMat : Matrix (Fin 3) (Fin 3) ℝ) :
    effectiveError r_c lam_c covMat =
      (4 * π ^ 2 / (‖r_c‖ ^ 2 * lam_c ^ 2)) * (r_c.ofLp ⬝ᵥ covMat *ᵥ r_c.ofLp) := by
  rfl

/-- For any positive-semidefinite covariance matrix, the effective localization error
$\gamma_i$ is nonnegative. -/
theorem effectiveError_nonneg (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ)
    {covMat : Matrix (Fin 3) (Fin 3) ℝ} (hcov : covMat.PosSemidef) :
    0 ≤ effectiveError r_c lam_c covMat := by
  rw [effectiveError_def]
  refine mul_nonneg ?_ (hcov.dotProduct_mulVec_nonneg r_c.ofLp)
  positivity

/-- Under $r_i \sim \mathcal{N}(\mu_i, \Sigma_i)$ with positive-semidefinite $\Sigma_i$, $r_c \ne
0$, and $\lambda_c \ne 0$, the unwrapped phase offset $\overline{\zeta}_i$ has the univariate
Gaussian law $\mathcal{N}(\varrho_i, \gamma_i)$. -/
theorem hasLaw_unwrappedPhaseOffset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r_i : Ω → EuclideanSpace ℝ (Fin 3)} {μ_i r_c : EuclideanSpace ℝ (Fin 3)}
    {covMat : Matrix (Fin 3) (Fin 3) ℝ} {lam_c : ℝ}
    (hr : HasLaw r_i (multivariateGaussian μ_i covMat) P) (hcov : covMat.PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    HasLaw (fun ω ↦ unwrappedPhaseOffset r_c lam_c (r_i ω))
      (gaussianReal (unwrappedPhaseMean r_c lam_c μ_i)
        (effectiveError r_c lam_c covMat).toNNReal) P := by
  let u : EuclideanSpace ℝ (Fin 3) := (-(2 * π / lam_c) * ‖r_c‖⁻¹) • r_c
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := innerSL ℝ u
  have hfun : (fun x ↦ unwrappedPhaseOffset r_c lam_c x) = L := by
    ext x
    simp only [unwrappedPhaseOffset_apply, L, u, innerSL_apply_apply, real_inner_comm,
      real_inner_smul_right]
    ring
  have hcomp : (fun ω ↦ unwrappedPhaseOffset r_c lam_c (r_i ω)) = L ∘ r_i := by
    ext ω
    exact congrFun hfun (r_i ω)
  have hmean : (multivariateGaussian μ_i covMat)[L] = unwrappedPhaseMean r_c lam_c μ_i := by
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id L,
      integral_id_multivariateGaussian]
    simpa [L] using (congrFun hfun μ_i).symm
  have hvar : Var[L; multivariateGaussian μ_i covMat] = effectiveError r_c lam_c covMat := by
    change Var[fun x ↦ ⟪u, x⟫_ℝ; multivariateGaussian μ_i covMat] = _
    rw [← covariance_self (by fun_prop),
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hcov]
    simp only [u, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, effectiveError_apply]
    have hnorm : ‖r_c‖ ≠ 0 := norm_ne_zero_iff.mpr hrc
    field_simp [hnorm, hlam]
    ring
  rw [hcomp]
  refine ⟨L.measurable.comp_aemeasurable hr.aemeasurable, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hr.aemeasurable,
    hr.map_eq, IsGaussian.map_eq_gaussianReal L, hmean, hvar]

/-- Wrapped probability density $g(y) = \sum_{m = -\infty}^{\infty} f(y + 2 m \pi)$ of period
$2\pi$ associated with a real density $f$. -/
noncomputable def wrappedPDF (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑' m : ℤ, f (y + 2 * (m : ℝ) * π)

theorem wrappedPDF_def (f : ℝ → ℝ) (y : ℝ) :
    wrappedPDF f y = ∑' m : ℤ, f (y + 2 * (m : ℝ) * π) := by
  rfl

@[simp]
theorem wrappedPDF_apply (f : ℝ → ℝ) (y : ℝ) :
    wrappedPDF f y = ∑' m : ℤ, f (y + 2 * (m : ℝ) * π) := by
  rfl

/-- Bridge between `wrappedPDF (gaussianPDFReal μ v)` and `TauCeti.Probability.wrappedNormalPDFReal`
scaled by $(2\pi)^{-1}$. -/
theorem wrappedPDF_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) (y : ℝ) :
    wrappedPDF (gaussianPDFReal μ v) y =
      (2 * π)⁻¹ * TauCeti.Probability.wrappedNormalPDFReal μ v y := by
  rw [TauCeti.Probability.wrappedNormalPDFReal_coe, ← mul_assoc,
    inv_mul_cancel₀ (mul_pos two_pos pi_pos).ne', one_mul, wrappedPDF_def]
  refine tsum_congr fun m ↦ congrArg (gaussianPDFReal μ v) ?_
  ring

/-- Pushing a real probability measure with nonnegative integrable density $f$ forward along
$x \mapsto (x \bmod 2\pi)$ yields the measure on $[0, 2\pi)$ with density `wrappedPDF f`. -/
theorem map_wrapTwoPi_withDensity {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).map wrapTwoPi =
      (volume.restrict (Set.Ico 0 (2 * π))).withDensity
        fun y ↦ ENNReal.ofReal (wrappedPDF f y) := by
  let gENN : ℝ → ℝ≥0∞ := fun y ↦ ∑' m : ℤ, ENNReal.ofReal (f (y + 2 * (m : ℝ) * π))
  have hemb : MeasurableEmbedding fun θ : AddCircle (2 * π) ↦
      (AddCircle.equivIco (2 * π) 0 θ : ℝ) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ico).comp
      (AddCircle.measurableEquivIco (2 * π) 0).measurableEmbedding
  have hcomp : wrapTwoPi =
      (fun θ : AddCircle (2 * π) ↦ (AddCircle.equivIco (2 * π) 0 θ : ℝ)) ∘
        ((↑) : ℝ → AddCircle (2 * π)) := rfl
  have hauto :
      QuotientAddGroup.automorphize (fun x ↦ ENNReal.ofReal (f x)) =
        gENN ∘ fun θ : AddCircle (2 * π) ↦ (AddCircle.equivIco (2 * π) 0 θ : ℝ) := by
    ext θ
    simp only [Function.comp_apply, gENN]
    have hθ : ((AddCircle.equivIco (2 * π) 0 θ : ℝ) : AddCircle (2 * π)) = θ :=
      AddCircle.coe_equivIco (p := 2 * π) (a := 0) (y := θ)
    conv_lhs => rw [← hθ]
    rw [AddCircle.automorphize_coe]
    refine tsum_congr fun m ↦ congrArg (ENNReal.ofReal ∘ f) ?_
    rw [zsmul_eq_mul]
    ring
  have hmap_enn :
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).map wrapTwoPi =
        (volume.restrict (Set.Ico 0 (2 * π))).withDensity gENN := by
    rw [hcomp, ← Measure.map_map hemb.measurable AddCircle.measurable_mk',
      AddCircle.map_coe_withDensity hf_meas.ennreal_ofReal, hauto,
      hemb.map_withDensity_comp, AddCircle.map_coe_equivIco_volume 0]
    simp only [zero_add]
  rw [hmap_enn]
  have hg_meas : Measurable gENN :=
    Measurable.tsum fun m ↦
      (hf_meas.comp (measurable_id.add_const _)).ennreal_ofReal
  have hfin : ∫⁻ y, gENN y ∂volume.restrict (Set.Ico 0 (2 * π)) < ⊤ := by
    have huniv :
        ∫⁻ y, gENN y ∂volume.restrict (Set.Ico 0 (2 * π)) =
          ((volume.restrict (Set.Ico 0 (2 * π))).withDensity gENN) Set.univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [huniv, ← hmap_enn, Measure.map_apply measurable_wrapTwoPi MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hf_int.lintegral_lt_top
  refine withDensity_congr_ae ?_
  filter_upwards [ae_lt_top hg_meas hfin.ne] with y hy
  have hsum : Summable fun m : ℤ ↦ f (y + 2 * (m : ℝ) * π) := by
    have hnn : Summable fun m : ℤ ↦ Real.toNNReal (f (y + 2 * (m : ℝ) * π)) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      simpa [gENN, ENNReal.ofReal] using hy.ne
    simpa [hf_nonneg] using NNReal.summable_coe.mpr hnn
  rw [wrappedPDF_apply, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hf_nonneg _) hsum]

/-- Trigonometric moments of a real random variable $X$ and its wrapped counterpart
$Y = X \bmod 2\pi$ coincide at every integer harmonic $p \in \mathbb{Z}$. -/
theorem integral_cexp_int_mul_wrapTwoPi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (p : ℤ) :
    ∫ ω, Complex.exp (Complex.I * ((p : ℂ) * (X ω : ℂ))) ∂P =
      ∫ ω, Complex.exp (Complex.I * ((p : ℂ) * (wrapTwoPi (X ω) : ℂ))) ∂P := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (cexp_int_mul_wrapTwoPi p (X ω)).symm

/-- Trigonometric moments of a real random variable $X$ and its wrapped counterpart
$Y = X \bmod 2\pi$ coincide at every natural harmonic $p \in \mathbb{N}$. -/
theorem integral_cexp_nat_mul_wrapTwoPi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (p : ℕ) :
    ∫ ω, Complex.exp (Complex.I * ((p : ℂ) * (X ω : ℂ))) ∂P =
      ∫ ω, Complex.exp (Complex.I * ((p : ℂ) * (wrapTwoPi (X ω) : ℂ))) ∂P := by
  simpa using integral_cexp_int_mul_wrapTwoPi P X (p : ℤ)

/-! ### 4. Subset Selection Formulations, Closed-Form Expressions, and Greedy Prefix -/

/-- Nominal phase-alignment parameter $\widetilde{\delta}_i = -(\varrho_i + \eta_i)$ aligning the
unwrapped mean phase $\varrho_i$ and channel phase $\eta_i$. -/
def nominalPhase {ι : Type*} (ϱ η : ι → ℝ) (i : ι) : ℝ :=
  -(ϱ i + η i)

theorem nominalPhase_def {ι : Type*} (ϱ η : ι → ℝ) :
    nominalPhase ϱ η = fun i ↦ -(ϱ i + η i) := by
  rfl

@[simp]
theorem nominalPhase_apply {ι : Type*} (ϱ η : ι → ℝ) (i : ι) :
    nominalPhase ϱ η i = -(ϱ i + η i) := by
  rfl

/-- Phase-adjustment expression $-(\mathbb{E}[\zeta_i] + \eta_i)$ formed using the linear
expectation of the modulo-$2\pi$ wrapped phase $\zeta_i \in [0, 2\pi)$ rather than the unwrapped
Gaussian mean $\varrho_i$ (analyzed in `ExpectedGainOptimality.lean` to show why the unwrapped
expectation is essential for expected-gain maximization). -/
noncomputable def literalNominalPhase {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ζ : ι → Ω → ℝ) (η : ι → ℝ) (i : ι) : ℝ :=
  -((∫ ω, ζ i ω ∂P) + η i)

theorem literalNominalPhase_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ζ : ι → Ω → ℝ) (η : ι → ℝ) :
    literalNominalPhase P ζ η = fun i ↦ -((∫ ω, ζ i ω ∂P) + η i) := by
  rfl

@[simp]
theorem literalNominalPhase_apply {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ζ : ι → Ω → ℝ) (η : ι → ℝ) (i : ι) :
    literalNominalPhase P ζ η i = -((∫ ω, ζ i ω ∂P) + η i) := by
  rfl

/-- Random beamforming gain $G(S, \delta)(\omega)$ induced by random phase offsets
$\zeta_i(\omega)$. -/
noncomputable def randomBeamformingGain {Ω ι : Type*} (S : Finset ι) (δ : ι → ℝ)
    (ζ : ι → Ω → ℝ) (η : ι → ℝ) (ω : Ω) : ℝ :=
  beamformingGain S δ (fun i ↦ ζ i ω) η

theorem randomBeamformingGain_def {Ω ι : Type*} (S : Finset ι) (δ : ι → ℝ)
    (ζ : ι → Ω → ℝ) (η : ι → ℝ) :
    randomBeamformingGain S δ ζ η = fun ω ↦ beamformingGain S δ (fun i ↦ ζ i ω) η := by
  rfl

@[simp]
theorem randomBeamformingGain_apply {Ω ι : Type*} (S : Finset ι) (δ : ι → ℝ)
    (ζ : ι → Ω → ℝ) (η : ι → ℝ) (ω : Ω) :
    randomBeamformingGain S δ ζ η ω = beamformingGain S δ (fun i ↦ ζ i ω) η := by
  rfl

/-- Nominal random beamforming gain $\overline{G}(S)(\omega) = G(S, \widetilde{\delta})(\omega)$
under nominal phase alignment $\widetilde{\delta}_i = -(\varrho_i + \eta_i)$. -/
noncomputable def nominalBeamformingGain {Ω ι : Type*} (S : Finset ι) (ϱ : ι → ℝ)
    (ζ : ι → Ω → ℝ) (η : ι → ℝ) (ω : Ω) : ℝ :=
  randomBeamformingGain S (nominalPhase ϱ η) ζ η ω

theorem nominalBeamformingGain_def {Ω ι : Type*} (S : Finset ι) (ϱ : ι → ℝ)
    (ζ : ι → Ω → ℝ) (η : ι → ℝ) :
    nominalBeamformingGain S ϱ ζ η = randomBeamformingGain S (nominalPhase ϱ η) ζ η := by
  rfl

@[simp]
theorem nominalBeamformingGain_apply {Ω ι : Type*} (S : Finset ι) (ϱ : ι → ℝ)
    (ζ : ι → Ω → ℝ) (η : ι → ℝ) (ω : Ω) :
    nominalBeamformingGain S ϱ ζ η ω =
      beamformingGain S (nominalPhase ϱ η) (fun i ↦ ζ i ω) η := by
  rfl

/-- Closed-form expected beamforming gain
$|S| + \sum_{i \in S} \sum_{j \in S \setminus \{i\}} \sqrt{v_i v_j}$ with
$v_i = \exp(-\gamma_i)$. -/
noncomputable def expectedGainClosedForm {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    (S : Finset ι) : ℝ :=
  (S.card : ℝ) +
    ∑ i ∈ S, ∑ j ∈ S.erase i, √(Real.exp (-γ i) * Real.exp (-γ j))

theorem expectedGainClosedForm_def {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) (S : Finset ι) :
    expectedGainClosedForm γ S =
      (S.card : ℝ) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, √(Real.exp (-γ i) * Real.exp (-γ j)) := by
  rfl

@[simp]
theorem expectedGainClosedForm_empty {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) :
    expectedGainClosedForm γ ∅ = 0 := by
  simp [expectedGainClosedForm_def]

@[simp]
theorem expectedGainClosedForm_singleton {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) (i : ι) :
    expectedGainClosedForm γ {i} = 1 := by
  simp [expectedGainClosedForm_def]

/-- Closed-form beamforming-gain variance
$\sum_{i \in S} \sum_{j \ne i} (1 - v_i v_j)^2 +
2 \sum_{i \in S} \sum_{j \ne i} \sum_{k \ne i, j} (1 - v_i)^2 \sqrt{v_j v_k}$
with $v_i = \exp(-\gamma_i)$. -/
noncomputable def varianceGainClosedForm {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    (S : Finset ι) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2) +
    2 * ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
      (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))

theorem varianceGainClosedForm_def {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) (S : Finset ι) :
    varianceGainClosedForm γ S =
      (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2) +
        2 * ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
          (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k)) := by
  rfl

@[simp]
theorem varianceGainClosedForm_empty {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) :
    varianceGainClosedForm γ ∅ = 0 := by
  simp [varianceGainClosedForm_def]

@[simp]
theorem varianceGainClosedForm_singleton {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) (i : ι) :
    varianceGainClosedForm γ {i} = 0 := by
  simp [varianceGainClosedForm_def]

/-- Nonnegativity of `varianceGainClosedForm γ S`. -/
theorem varianceGainClosedForm_nonneg {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) (S : Finset ι) :
    0 ≤ varianceGainClosedForm γ S := by
  rw [varianceGainClosedForm_def]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) ?_
  refine mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

/-- Total effective localization error $V(S) = \sum_{i \in S} \gamma_i$ of subset $S$. -/
def totalEffectiveError {ι : Type*} (γ : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, γ i

theorem totalEffectiveError_def {ι : Type*} (γ : ι → ℝ) (S : Finset ι) :
    totalEffectiveError γ S = ∑ i ∈ S, γ i := by
  rfl

@[simp]
theorem totalEffectiveError_apply {ι : Type*} (γ : ι → ℝ) (S : Finset ι) :
    totalEffectiveError γ S = ∑ i ∈ S, γ i := by
  rfl

theorem totalEffectiveError_empty {ι : Type*} (γ : ι → ℝ) :
    totalEffectiveError γ ∅ = 0 := by
  simp

theorem totalEffectiveError_singleton {ι : Type*} (γ : ι → ℝ) (i : ι) :
    totalEffectiveError γ {i} = γ i := by
  simp

/-- Measure-theoretic global optimality for Problem 1: $S^\star$ minimizes
$\mathrm{Var}(\overline{G}(S))$ among all subsets $S$ satisfying $\mathbb{E}[\overline{G}(S)] \ge
\Gamma$. -/
def IsOptimalStochasticSelection {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ϱ : ι → ℝ) (ζ : ι → Ω → ℝ) (η : ι → ℝ) (Γ : ℝ) (S_star : Finset ι) : Prop :=
  Γ ≤ (∫ ω, nominalBeamformingGain S_star ϱ ζ η ω ∂P) ∧
    ∀ S : Finset ι, Γ ≤ (∫ ω, nominalBeamformingGain S ϱ ζ η ω ∂P) →
      variance (nominalBeamformingGain S_star ϱ ζ η) P ≤
        variance (nominalBeamformingGain S ϱ ζ η) P

theorem isOptimalStochasticSelection_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ϱ : ι → ℝ) (ζ : ι → Ω → ℝ) (η : ι → ℝ) (Γ : ℝ) (S_star : Finset ι) :
    IsOptimalStochasticSelection P ϱ ζ η Γ S_star =
      (Γ ≤ (∫ ω, nominalBeamformingGain S_star ϱ ζ η ω ∂P) ∧
        ∀ S : Finset ι, Γ ≤ (∫ ω, nominalBeamformingGain S ϱ ζ η ω ∂P) →
          variance (nominalBeamformingGain S_star ϱ ζ η) P ≤
            variance (nominalBeamformingGain S ϱ ζ η) P) := by
  rfl

@[simp]
theorem isOptimalStochasticSelection_iff {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ϱ : ι → ℝ} {ζ : ι → Ω → ℝ} {η : ι → ℝ} {Γ : ℝ} {S_star : Finset ι} :
    IsOptimalStochasticSelection P ϱ ζ η Γ S_star ↔
      Γ ≤ (∫ ω, nominalBeamformingGain S_star ϱ ζ η ω ∂P) ∧
        ∀ S : Finset ι, Γ ≤ (∫ ω, nominalBeamformingGain S ϱ ζ η ω ∂P) →
          variance (nominalBeamformingGain S_star ϱ ζ η) P ≤
            variance (nominalBeamformingGain S ϱ ζ η) P := by
  rfl

/-- Closed-form global optimality for Problem 1: $S^\star$ minimizes `varianceGainClosedForm γ S`
subject to `Γ ≤ expectedGainClosedForm γ S`. -/
def IsOptimalGainSelection {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) (Γ : ℝ)
    (S_star : Finset ι) : Prop :=
  Γ ≤ expectedGainClosedForm γ S_star ∧
    ∀ S : Finset ι, Γ ≤ expectedGainClosedForm γ S →
      varianceGainClosedForm γ S_star ≤ varianceGainClosedForm γ S

theorem isOptimalGainSelection_def {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) (Γ : ℝ)
    (S_star : Finset ι) :
    IsOptimalGainSelection γ Γ S_star =
      (Γ ≤ expectedGainClosedForm γ S_star ∧
        ∀ S : Finset ι, Γ ≤ expectedGainClosedForm γ S →
          varianceGainClosedForm γ S_star ≤ varianceGainClosedForm γ S) := by
  rfl

@[simp]
theorem isOptimalGainSelection_iff {ι : Type*} [DecidableEq ι] {γ : ι → ℝ} {Γ : ℝ}
    {S_star : Finset ι} :
    IsOptimalGainSelection γ Γ S_star ↔
      Γ ≤ expectedGainClosedForm γ S_star ∧
        ∀ S : Finset ι, Γ ≤ expectedGainClosedForm γ S →
          varianceGainClosedForm γ S_star ≤ varianceGainClosedForm γ S := by
  rfl

/-- Global optimality for the minimum total effective error problem: $S'$ minimizes
$V(S) = \sum_{i \in S} \gamma_i$ subject to $\mathbb{E}[\overline{G}(S)] \ge \Gamma$. -/
def IsOptimalTotalErrorSelection {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) (Γ : ℝ)
    (S' : Finset ι) : Prop :=
  Γ ≤ expectedGainClosedForm γ S' ∧
    ∀ S : Finset ι, Γ ≤ expectedGainClosedForm γ S →
      totalEffectiveError γ S' ≤ totalEffectiveError γ S

theorem isOptimalTotalErrorSelection_def {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) (Γ : ℝ)
    (S' : Finset ι) :
    IsOptimalTotalErrorSelection γ Γ S' =
      (Γ ≤ expectedGainClosedForm γ S' ∧
        ∀ S : Finset ι, Γ ≤ expectedGainClosedForm γ S →
          totalEffectiveError γ S' ≤ totalEffectiveError γ S) := by
  rfl

@[simp]
theorem isOptimalTotalErrorSelection_iff {ι : Type*} [DecidableEq ι] {γ : ι → ℝ} {Γ : ℝ}
    {S' : Finset ι} :
    IsOptimalTotalErrorSelection γ Γ S' ↔
      Γ ≤ expectedGainClosedForm γ S' ∧
        ∀ S : Finset ι, Γ ≤ expectedGainClosedForm γ S →
          totalEffectiveError γ S' ≤ totalEffectiveError γ S := by
  rfl

/-- Auxiliary loop recursion for the Greedy subset selection algorithm along an ordering
$\sigma : \mathrm{Fin}\, N \simeq \iota$. -/
noncomputable def greedyPrefixFrom {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) : ℕ → Finset ι
  | 0 => chainPrefix σ (Fin.last N)
  | m + 1 =>
      let k : ℕ := N - (m + 1)
      if hk : k < N + 1 then
        let S := chainPrefix σ ⟨k, hk⟩
        if Γ ≤ expectedGainClosedForm γ S then S else greedyPrefixFrom σ γ Γ m
      else
        chainPrefix σ (Fin.last N)

@[simp]
theorem greedyPrefixFrom_zero {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) :
    greedyPrefixFrom σ γ Γ 0 = chainPrefix σ (Fin.last N) := by
  rfl

theorem greedyPrefixFrom_succ {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) (m : ℕ) :
    greedyPrefixFrom σ γ Γ (m + 1) =
      let k : ℕ := N - (m + 1)
      if hk : k < N + 1 then
        let S := chainPrefix σ ⟨k, hk⟩
        if Γ ≤ expectedGainClosedForm γ S then S else greedyPrefixFrom σ γ Γ m
      else
        chainPrefix σ (Fin.last N) := by
  rfl

/-- Greedy subset selection algorithm: starting from $S = \emptyset$ along a sorted ordering
$\sigma : \mathrm{Fin}\, N \simeq \iota$, iteratively adjoins $\sigma(k)$ while
$\mathbb{E}[\overline{G}(S)] < \Gamma$. -/
noncomputable def greedySelect {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) : Finset ι :=
  greedyPrefixFrom σ γ Γ N

theorem greedySelect_def {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) :
    greedySelect σ γ Γ = greedyPrefixFrom σ γ Γ N := by
  rfl

/-- Suboptimality ratio $\mathrm{SR} = \mathrm{Var}(\overline{G}(\overline{S})) /
\mathrm{Var}(\overline{G}(S^\star))$ of an algorithm output $\overline{S}$ relative to an optimal
subset $S^\star$ with positive variance. -/
noncomputable def suboptimalityRatio {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    (S_alg S_star : Finset ι) : ℝ :=
  varianceGainClosedForm γ S_alg / varianceGainClosedForm γ S_star

theorem suboptimalityRatio_def {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    (S_alg S_star : Finset ι) :
    suboptimalityRatio γ S_alg S_star =
      varianceGainClosedForm γ S_alg / varianceGainClosedForm γ S_star := by
  rfl

@[simp]
theorem suboptimalityRatio_apply {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    (S_alg S_star : Finset ι) :
    suboptimalityRatio γ S_alg S_star =
      varianceGainClosedForm γ S_alg / varianceGainClosedForm γ S_star := by
  rfl

end Papers.arxiv_2003_12637
