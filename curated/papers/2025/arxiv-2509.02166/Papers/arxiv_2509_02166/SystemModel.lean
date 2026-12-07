module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enzhi Zhou, Yue Xiao, Ziyue Liu, Sotiris A.
   Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Beamforming Design for
   Pinching Antenna Systems with Multiple Receive Antennas", arXiv:2509.02166 (v1),
   https://arxiv.org/abs/2509.02166. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Downlink Pinching Antenna System Model and Problem Formulation

This module formalizes Section II ("System Model and Problem Formulation") of
Zhou, Xiao, Liu, Tegos, Diamantoulakis, and Karagiannidis,
"Beamforming Design for Pinching Antenna Systems with Multiple Receive Antennas"
(`arXiv:2509.02166v1`), under standard Lean axioms.

## Main declarations

* `paPoint`, `uePoint`, `paPoint3D`, `uePoint3D`, `dist_paPoint_uePoint`,
  `dist_paPoint3D_uePoint3D`: 2D and 3D coordinates of pinching antennas (PAs) along the waveguide
  and user receive antennas, together with exact Euclidean distance formulas and 3D-to-2D geometric
  equivalence.
* `freeSpaceWavelength`, `guidedWavelength`, `pathLossConst`, `channelPhaseDelay`,
  `channelCoeff`, `aggregatedChannel`, `channelNormSq`: free-space and guided wavelengths,
  free-space path-loss constant $\eta$, phase delay $\theta_{m,n}$, per-antenna channel
  coefficients $h_{m,n}$, aggregated receive-antenna channels $h_m$, and total channel norm
  squared $\|\mathbf{h}\|^2$.
* `receivedSignal`, `mrcWeight`, `mrcCombinedSignal`, `mrcCombinedSignal_eq`, `mrc_snr_optimal`:
  downlink received signal vector, maximum ratio combining (MRC) weights and combined output,
  and Cauchy-Schwarz SNR optimality of MRC over all nonzero receive beamforming vectors.
* `IsCircularComplexGaussian`, `isCircularComplexGaussian_iff`, `isCircularComplexGaussian_re_im`,
  `isCircularComplexGaussian_iff_re_im`, `isCircularComplexGaussian_sum_unit`,
  `isCircularComplexGaussian_mrc_noise`: circularly symmetric complex Gaussian distribution
  $\mathcal{CN}(0, v)$ via `TauCeti.Probability.properComplexGaussianMeasure`, equivalence with
  independent $\mathcal{N}(0, v/2)$ real and imaginary parts, invariance under unit-norm complex
  linear combinations of independent components, and preservation of noise distribution
  $\tilde{w} \sim \mathcal{CN}(0, \sigma_n^2)$ under MRC.
* `transmitSnr`, `physicalReceivedSnr`, `paperEffectiveSnr`, `achievableRate`: transmit SNR,
  physical received SNR $(P / (N \sigma_n^2)) \|\mathbf{h}\|^2$, paper effective SNR
  $\|\mathbf{h}\|^2 (P / \sigma_n^2)$, achievable rate $\log_2(1 + \gamma)$, and strict
  monotonicity in $\|\mathbf{h}\|^2$.
* `IsFeasiblePlacement`, `IsOptimalPlacement`, `exists_isOptimalPlacement`,
  `channelNormSq_le_sum_pathLoss`, `channelNormSq_le_coherent_bound`: antenna placement
  problem (P1) with half-wavelength spacing and waveguide interval constraints, existence of an
  optimal placement, and coherent upper bounds on $\|\mathbf{h}\|^2$.

## Source correspondence

* 2D and 3D system geometry: Section II (`paPoint`, `uePoint`, `paPoint3D`, `uePoint3D`,
  `dist_paPoint_uePoint`, `dist_paPoint3D_uePoint3D`).
* Channel coefficient $h_{m,n}$ and phase delay $\theta_{m,n}$: Section II, Eq. (1)–(2)
  (`freeSpaceWavelength`, `guidedWavelength`, `pathLossConst`, `channelPhaseDelay`,
  `channelCoeff`, `norm_channelCoeff`).
* Downlink signal model and MRC combining: Section II, Eq. (3)–(4) (`aggregatedChannel`,
  `channelNormSq`, `receivedSignal`, `mrcWeight`, `mrcCombinedSignal`, `mrcCombinedSignal_eq`,
  `mrc_snr_optimal`, `IsCircularComplexGaussian`, `isCircularComplexGaussian_mrc_noise`).
* SNR, achievable rate, and problem (P1): Section II, Eq. (5a)–(5c) (`transmitSnr`,
  `physicalReceivedSnr`, `paperEffectiveSnr`, `achievableRate`, `IsFeasiblePlacement`,
  `IsOptimalPlacement`, `channelNormSq_le_sum_pathLoss`, `channelNormSq_le_coherent_bound`).

## Formalization Notes

* Following Eq. (4) in `arXiv:2509.02166v1`, the combined signal is
  $y = \sqrt{P/N}\|\mathbf{h}\| s + \tilde{w}$ with $\tilde{w} \sim \mathcal{CN}(0,\sigma_n^2)$, so
  the physical received SNR is $(\|\mathbf{h}\|^2 / N)(P / \sigma_n^2)$ (`physicalReceivedSnr`),
  whereas the text writes $\gamma = \|\mathbf{h}\|^2 \tilde{\gamma}$ (`paperEffectiveSnr`),
  omitting the $1 / N$ power-splitting factor (`physicalReceivedSnr_lt_paperEffectiveSnr`). For
  fixed $N > 0$, maximizing either SNR expression remains equivalent to maximizing
  $\|\mathbf{h}\|^2$.
-/

@[expose] public section

namespace Papers.arxiv_2509_02166

open scoped BigOperators ComplexOrder ENNReal Matrix NNReal
open MeasureTheory ProbabilityTheory

/-! ### 2D and 3D System Geometry -/

/-- 2D coordinate `(x, 0)` of a pinching antenna along the waveguide on the x-axis. -/
noncomputable def paPoint (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, 0]

/-- 2D coordinate `(xTilde, d)` of a user receive antenna at vertical distance `d`. -/
noncomputable def uePoint (xTilde d : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![xTilde, d]

/-- 3D coordinate `(x, 0, 0)` of a pinching antenna along the waveguide on the x-axis. -/
noncomputable def paPoint3D (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, 0, 0]

/-- 3D coordinate `(xTilde, y₀, z₀)` of a user receive antenna in 3D space. -/
noncomputable def uePoint3D (xTilde y₀ z₀ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![xTilde, y₀, z₀]

@[simp]
lemma paPoint_apply (x : ℝ) (i : Fin 2) : paPoint x i = ![x, 0] i := rfl

@[simp]
lemma uePoint_apply (xTilde d : ℝ) (i : Fin 2) : uePoint xTilde d i = ![xTilde, d] i := rfl

@[simp]
lemma paPoint3D_apply (x : ℝ) (i : Fin 3) : paPoint3D x i = ![x, 0, 0] i := rfl

@[simp]
lemma uePoint3D_apply (xTilde y₀ z₀ : ℝ) (i : Fin 3) :
    uePoint3D xTilde y₀ z₀ i = ![xTilde, y₀, z₀] i := rfl

/-- Exact 2D Euclidean distance between a pinching antenna at `(x, 0)` and a user antenna at
`(xTilde, d)`. -/
@[simp]
theorem dist_paPoint_uePoint (x xTilde d : ℝ) :
    dist (paPoint x) (uePoint xTilde d) = Real.sqrt ((xTilde - x) ^ 2 + d ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp [paPoint_apply, uePoint_apply, Real.dist_eq, sq_abs]
  ring

/-- 3D-to-2D distance equivalence: the distance between `(x, 0, 0)` and `(xTilde, y₀, z₀)` equals
the 2D distance between `(x, 0)` and `(xTilde, √(y₀² + z₀²))`. -/
theorem dist_paPoint3D_uePoint3D (x xTilde y₀ z₀ : ℝ) :
    dist (paPoint3D x) (uePoint3D xTilde y₀ z₀) =
      dist (paPoint x) (uePoint xTilde (Real.sqrt (y₀ ^ 2 + z₀ ^ 2))) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, dist_paPoint_uePoint]
  congr 1
  simp [paPoint3D_apply, uePoint3D_apply, Real.dist_eq, sq_abs,
    Real.sq_sqrt (by positivity : 0 ≤ y₀ ^ 2 + z₀ ^ 2)]
  ring

/-- Positivity of the 2D PA-to-user distance when the vertical separation `d` is positive. -/
lemma dist_paPoint_uePoint_pos {d : ℝ} (hd : 0 < d) (x xTilde : ℝ) :
    0 < dist (paPoint x) (uePoint xTilde d) := by
  rw [dist_paPoint_uePoint]
  positivity

/-! ### Wavelengths, Path-Loss, and Channel Model -/

/-- Free-space carrier wavelength `λ = c / fc`. -/
noncomputable def freeSpaceWavelength (c fc : ℝ) : ℝ := c / fc

/-- Guided wavelength `λ_g = λ / neff` inside a dielectric waveguide of effective refractive
index `neff`. -/
noncomputable def guidedWavelength (c fc neff : ℝ) : ℝ := freeSpaceWavelength c fc / neff

/-- Free-space path-loss constant `η = c² / (16 π² fc²)`. -/
noncomputable def pathLossConst (c fc : ℝ) : ℝ := c ^ 2 / (16 * Real.pi ^ 2 * fc ^ 2)

/-- Total phase delay `θ_{m,n}` accumulated over free-space propagation and waveguide feed
propagation. -/
noncomputable def channelPhaseDelay (c fc neff d xf x xTilde : ℝ) : ℝ :=
  (2 * Real.pi / freeSpaceWavelength c fc) * dist (paPoint x) (uePoint xTilde d) +
    (2 * Real.pi / guidedWavelength c fc neff) * (x - xf)

/-- Complex baseband channel coefficient `h_{m,n}` from the feed point through a pinching antenna
at `x` to a user antenna at `(xTilde, d)`. -/
noncomputable def channelCoeff (c fc neff d xf x xTilde : ℝ) : ℂ :=
  ((Real.sqrt (pathLossConst c fc) / dist (paPoint x) (uePoint xTilde d) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (channelPhaseDelay c fc neff d xf x xTilde : ℂ))

/-- Aggregated complex channel `h_m = ∑ n, h_{m,n}` from all `N` pinching antennas to the `m`-th
user receive antenna. -/
noncomputable def aggregatedChannel {N M : ℕ} (c fc neff d xf : ℝ)
    (x : Fin N → ℝ) (xTilde : Fin M → ℝ) (m : Fin M) : ℂ :=
  ∑ n : Fin N, channelCoeff c fc neff d xf (x n) (xTilde m)

/-- Squared Euclidean norm `‖h‖² = ∑ m, |h_m|²` of the aggregated multi-antenna channel vector. -/
noncomputable def channelNormSq {N M : ℕ} (c fc neff d xf : ℝ)
    (x : Fin N → ℝ) (xTilde : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, ‖aggregatedChannel c fc neff d xf x xTilde m‖ ^ 2

/- Definitional unfolding lemmas for wavelengths, path-loss, and channel model -/

/-- Definitional unfolding of `freeSpaceWavelength`. -/
theorem freeSpaceWavelength_def (c fc : ℝ) : freeSpaceWavelength c fc = c / fc := rfl

/-- Definitional unfolding of `guidedWavelength`. -/
theorem guidedWavelength_def (c fc neff : ℝ) :
    guidedWavelength c fc neff = freeSpaceWavelength c fc / neff := rfl

/-- Definitional unfolding of `pathLossConst`. -/
theorem pathLossConst_def (c fc : ℝ) :
    pathLossConst c fc = c ^ 2 / (16 * Real.pi ^ 2 * fc ^ 2) := rfl

/-- Definitional unfolding of `channelPhaseDelay`. -/
theorem channelPhaseDelay_def (c fc neff d xf x xTilde : ℝ) :
    channelPhaseDelay c fc neff d xf x xTilde =
      (2 * Real.pi / freeSpaceWavelength c fc) * dist (paPoint x) (uePoint xTilde d) +
        (2 * Real.pi / guidedWavelength c fc neff) * (x - xf) := rfl

/-- Definitional unfolding of `channelCoeff`. -/
theorem channelCoeff_def (c fc neff d xf x xTilde : ℝ) :
    channelCoeff c fc neff d xf x xTilde =
      ((Real.sqrt (pathLossConst c fc) / dist (paPoint x) (uePoint xTilde d) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (channelPhaseDelay c fc neff d xf x xTilde : ℂ)) := rfl

/-- Definitional unfolding of `aggregatedChannel`. -/
theorem aggregatedChannel_def {N M : ℕ} (c fc neff d xf : ℝ)
    (x : Fin N → ℝ) (xTilde : Fin M → ℝ) (m : Fin M) :
    aggregatedChannel c fc neff d xf x xTilde m =
      ∑ n : Fin N, channelCoeff c fc neff d xf (x n) (xTilde m) := rfl

/-- Definitional unfolding of `channelNormSq`. -/
theorem channelNormSq_def {N M : ℕ} (c fc neff d xf : ℝ)
    (x : Fin N → ℝ) (xTilde : Fin M → ℝ) :
    channelNormSq c fc neff d xf x xTilde =
      ∑ m : Fin M, ‖aggregatedChannel c fc neff d xf x xTilde m‖ ^ 2 := rfl

lemma freeSpaceWavelength_pos {c fc : ℝ} (hc : 0 < c) (hfc : 0 < fc) :
    0 < freeSpaceWavelength c fc :=
  div_pos hc hfc

lemma guidedWavelength_pos {c fc neff : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hneff : 0 < neff) :
    0 < guidedWavelength c fc neff :=
  div_pos (freeSpaceWavelength_pos hc hfc) hneff

lemma pathLossConst_nonneg (c fc : ℝ) : 0 ≤ pathLossConst c fc := by
  unfold pathLossConst
  positivity

lemma pathLossConst_pos {c fc : ℝ} (hc : 0 < c) (hfc : 0 < fc) : 0 < pathLossConst c fc := by
  unfold pathLossConst
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Explicit square-root form of the channel phase delay. -/
theorem channelPhaseDelay_eq_sqrt (c fc neff d xf x xTilde : ℝ) :
    channelPhaseDelay c fc neff d xf x xTilde =
      (2 * Real.pi / freeSpaceWavelength c fc) * Real.sqrt ((xTilde - x) ^ 2 + d ^ 2) +
        (2 * Real.pi / guidedWavelength c fc neff) * (x - xf) := by
  rw [channelPhaseDelay, dist_paPoint_uePoint]

/-- Modulus of a single pinching-antenna channel coefficient. -/
@[simp]
theorem norm_channelCoeff (c fc neff d xf x xTilde : ℝ) :
    ‖channelCoeff c fc neff d xf x xTilde‖ =
      Real.sqrt (pathLossConst c fc) / dist (paPoint x) (uePoint xTilde d) := by
  unfold channelCoeff
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) dist_nonneg)]
  have hexp : ‖Complex.exp (-Complex.I * (channelPhaseDelay c fc neff d xf x xTilde : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hexp, mul_one]

/-- Positivity of the per-antenna channel magnitude under positive physical parameters. -/
theorem norm_channelCoeff_pos {c fc d : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d)
    (neff xf x xTilde : ℝ) :
    0 < ‖channelCoeff c fc neff d xf x xTilde‖ := by
  rw [norm_channelCoeff]
  exact div_pos (Real.sqrt_pos.mpr (pathLossConst_pos hc hfc))
    (dist_paPoint_uePoint_pos hd x xTilde)

/-- Nonnegativity of the aggregated channel norm squared. -/
theorem channelNormSq_nonneg {N M : ℕ} (c fc neff d xf : ℝ)
    (x : Fin N → ℝ) (xTilde : Fin M → ℝ) :
    0 ≤ channelNormSq c fc neff d xf x xTilde :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Characterization of strict positivity of `channelNormSq`. -/
theorem channelNormSq_pos_iff {N M : ℕ} (c fc neff d xf : ℝ)
    (x : Fin N → ℝ) (xTilde : Fin M → ℝ) :
    0 < channelNormSq c fc neff d xf x xTilde ↔
      ∃ m : Fin M, aggregatedChannel c fc neff d xf x xTilde m ≠ 0 := by
  unfold channelNormSq
  constructor
  · intro hpos
    by_contra! hzero
    simp [hzero] at hpos
  · rintro ⟨m, hm⟩
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨m, Finset.mem_univ m, sq_pos_of_pos (norm_pos_iff.mpr hm)⟩

/-- Positivity of `channelNormSq` whenever at least one receive antenna has nonzero aggregated
channel. -/
theorem channelNormSq_pos {N M : ℕ} (c fc neff d xf : ℝ)
    (x : Fin N → ℝ) (xTilde : Fin M → ℝ)
    (hne : ∃ m : Fin M, aggregatedChannel c fc neff d xf x xTilde m ≠ 0) :
    0 < channelNormSq c fc neff d xf x xTilde :=
  (channelNormSq_pos_iff c fc neff d xf x xTilde).mpr hne

/-- For a single pinching antenna (`N = 1`) and `M ≥ 1` receive antennas, the aggregated channel
norm squared is strictly positive whenever `c, fc, d > 0`. -/
theorem channelNormSq_pos_of_single_pa {M : ℕ} (hM : 0 < M) {c fc d : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d) (neff xf : ℝ)
    (x : Fin 1 → ℝ) (xTilde : Fin M → ℝ) :
    0 < channelNormSq c fc neff d xf x xTilde := by
  apply channelNormSq_pos
  refine ⟨⟨0, hM⟩, ?_⟩
  simp only [aggregatedChannel, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  exact norm_ne_zero_iff.mp (norm_channelCoeff_pos hc hfc hd neff xf (x 0) (xTilde ⟨0, hM⟩)).ne'

/-! ### MRC Signal Model and Cauchy-Schwarz Optimality -/

/-- Received baseband signal `y_m = √(P / N) h_m s + w_m` at the `m`-th user receive antenna. -/
noncomputable def receivedSignal {M : ℕ} (P : ℝ) (N : ℕ) (h : Fin M → ℂ) (s : ℂ)
    (w : Fin M → ℂ) (m : Fin M) : ℂ :=
  Real.sqrt (P / N) * h m * s + w m

/-- Maximum ratio combining (MRC) weight `h_m^* / ‖h‖` at the `m`-th receive antenna. -/
noncomputable def mrcWeight {M : ℕ} (h : Fin M → ℂ) (m : Fin M) : ℂ :=
  star (h m) / Real.sqrt (∑ i : Fin M, ‖h i‖ ^ 2)

/-- MRC combined scalar output `y = ∑ m, (h_m^* / ‖h‖) y_m`. -/
noncomputable def mrcCombinedSignal {M : ℕ} (P : ℝ) (N : ℕ) (h : Fin M → ℂ) (s : ℂ)
    (w : Fin M → ℂ) : ℂ :=
  ∑ m : Fin M, mrcWeight h m * receivedSignal P N h s w m

/-- Definitional unfolding of `receivedSignal`. -/
theorem receivedSignal_def {M : ℕ} (P : ℝ) (N : ℕ) (h : Fin M → ℂ) (s : ℂ)
    (w : Fin M → ℂ) (m : Fin M) :
    receivedSignal P N h s w m = Real.sqrt (P / N) * h m * s + w m := rfl

/-- Definitional unfolding of `mrcWeight`. -/
theorem mrcWeight_def {M : ℕ} (h : Fin M → ℂ) (m : Fin M) :
    mrcWeight h m = star (h m) / Real.sqrt (∑ i : Fin M, ‖h i‖ ^ 2) := rfl

/-- Definitional unfolding of `mrcCombinedSignal`. -/
theorem mrcCombinedSignal_def {M : ℕ} (P : ℝ) (N : ℕ) (h : Fin M → ℂ) (s : ℂ)
    (w : Fin M → ℂ) :
    mrcCombinedSignal P N h s w =
      ∑ m : Fin M, mrcWeight h m * receivedSignal P N h s w m := rfl

private lemma sum_norm_sq_pos_of_exists_ne_zero {M : ℕ} {h : Fin M → ℂ} (hne : ∃ m, h m ≠ 0) :
    0 < ∑ i : Fin M, ‖h i‖ ^ 2 := by
  obtain ⟨m, hm⟩ := hne
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨m, Finset.mem_univ m, sq_pos_of_pos (norm_pos_iff.mpr hm)⟩

/-- The MRC combining weight vector has unit Euclidean norm whenever `h ≠ 0`. -/
theorem sum_norm_mrcWeight_sq {M : ℕ} {h : Fin M → ℂ} (hne : ∃ m, h m ≠ 0) :
    ∑ m : Fin M, ‖mrcWeight h m‖ ^ 2 = 1 := by
  have hS : 0 < ∑ i : Fin M, ‖h i‖ ^ 2 := sum_norm_sq_pos_of_exists_ne_zero hne
  have hsqrt : 0 < Real.sqrt (∑ i : Fin M, ‖h i‖ ^ 2) := Real.sqrt_pos.mpr hS
  simp only [mrcWeight, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hsqrt, div_pow, Real.sq_sqrt hS.le]
  rw [← Finset.sum_div, div_self hS.ne']

/-- Algebraic simplification of the MRC combined signal into desired signal plus post-processing
noise. -/
theorem mrcCombinedSignal_eq {M : ℕ} (P : ℝ) (N : ℕ) (h : Fin M → ℂ) (s : ℂ)
    (w : Fin M → ℂ) (hne : ∃ m, h m ≠ 0) :
    mrcCombinedSignal P N h s w =
      Real.sqrt (P / N) * Real.sqrt (∑ i : Fin M, ‖h i‖ ^ 2) * s +
        ∑ m : Fin M, mrcWeight h m * w m := by
  have hS : 0 < ∑ i : Fin M, ‖h i‖ ^ 2 := sum_norm_sq_pos_of_exists_ne_zero hne
  have hsqrt_ne : (Real.sqrt (∑ i : Fin M, ‖h i‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hS).ne'
  have hsum : ∑ m : Fin M, mrcWeight h m * h m = (Real.sqrt (∑ i : Fin M, ‖h i‖ ^ 2) : ℂ) := by
    simp only [mrcWeight, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_eq_iff hsqrt_ne]
    have hconj : ∀ m : Fin M, star (h m) * h m = ((‖h m‖ ^ 2 : ℝ) : ℂ) := by
      intro m
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    simp_rw [hconj, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Real.mul_self_sqrt hS.le]
  calc
    mrcCombinedSignal P N h s w
      = ∑ m : Fin M, (mrcWeight h m * h m * (Real.sqrt (P / N) * s) + mrcWeight h m * w m) := by
          unfold mrcCombinedSignal receivedSignal
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
    _ = (∑ m : Fin M, mrcWeight h m * h m) * (Real.sqrt (P / N) * s) +
          ∑ m : Fin M, mrcWeight h m * w m := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = Real.sqrt (P / N) * Real.sqrt (∑ i : Fin M, ‖h i‖ ^ 2) * s +
          ∑ m : Fin M, mrcWeight h m * w m := by
          rw [hsum]
          ring

/-- Cauchy-Schwarz optimality of MRC among all nonzero linear receive combiners `v : Fin M → ℂ`. -/
theorem mrc_snr_optimal {M : ℕ} {P σSq : ℝ} {N : ℕ} (hP : 0 < P) (hN : 0 < N) (hσ : 0 < σSq)
    (h v : Fin M → ℂ) (hv : 0 < ∑ m : Fin M, ‖v m‖ ^ 2) :
    ((P / N) * ‖∑ m : Fin M, star (v m) * h m‖ ^ 2) / (σSq * ∑ m : Fin M, ‖v m‖ ^ 2) ≤
      ((P / N) * ∑ m : Fin M, ‖h m‖ ^ 2) / σSq := by
  have hcs : ‖∑ m : Fin M, star (v m) * h m‖ ^ 2 ≤
      (∑ m : Fin M, ‖v m‖ ^ 2) * (∑ m : Fin M, ‖h m‖ ^ 2) := by
    have hinner : inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 h) =
        ∑ m : Fin M, star (v m) * h m := by
      rw [EuclideanSpace.inner_toLp_toLp]
      simp [dotProduct, mul_comm]
    have hnorm := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v) (WithLp.toLp 2 h)
    rw [hinner] at hnorm
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    exact hsq
  have hPN : 0 ≤ P / N := by positivity
  have hden : 0 < σSq * ∑ m : Fin M, ‖v m‖ ^ 2 := mul_pos hσ hv
  rw [div_le_div_iff₀ hden hσ]
  calc
    (P / N) * ‖∑ m : Fin M, star (v m) * h m‖ ^ 2 * σSq
      ≤ (P / N) * ((∑ m : Fin M, ‖v m‖ ^ 2) * (∑ m : Fin M, ‖h m‖ ^ 2)) * σSq := by
          gcongr
    _ = (P / N) * (∑ m : Fin M, ‖h m‖ ^ 2) * (σSq * ∑ m : Fin M, ‖v m‖ ^ 2) := by
          ring

/-- Equality in the MRC SNR bound when `v = h`, `h ≠ 0`, and `σSq ≠ 0`. -/
theorem mrc_snr_optimal_eq {M : ℕ} (P σSq : ℝ) (N : ℕ) {h : Fin M → ℂ} (hσ : σSq ≠ 0)
    (hne : ∃ m, h m ≠ 0) :
    ((P / N) * ‖∑ m : Fin M, star (h m) * h m‖ ^ 2) / (σSq * ∑ m : Fin M, ‖h m‖ ^ 2) =
      ((P / N) * ∑ m : Fin M, ‖h m‖ ^ 2) / σSq := by
  have _ := hσ
  have hS : 0 < ∑ m : Fin M, ‖h m‖ ^ 2 := sum_norm_sq_pos_of_exists_ne_zero hne
  have hconj : ∑ m : Fin M, star (h m) * h m = ((∑ m : Fin M, ‖h m‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ m : Fin M, star (h m) * h m = ((‖h m‖ ^ 2 : ℝ) : ℂ) := by
      intro m
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    simp_rw [hterm, ← Complex.ofReal_sum]
  rw [hconj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS]
  calc
    ((P / N) * (∑ m : Fin M, ‖h m‖ ^ 2) ^ 2) / (σSq * ∑ m : Fin M, ‖h m‖ ^ 2)
      = (((P / N) * ∑ m : Fin M, ‖h m‖ ^ 2) * ∑ m : Fin M, ‖h m‖ ^ 2) /
          (σSq * ∑ m : Fin M, ‖h m‖ ^ 2) := by ring
    _ = ((P / N) * ∑ m : Fin M, ‖h m‖ ^ 2) / σSq :=
          mul_div_mul_right _ _ hS.ne'

/-! ### Circular Complex Gaussian Noise -/

private lemma posSemidef_scalar_one {ι : Type*} [DecidableEq ι] (v : ℝ≥0) :
    (((v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  exact (Matrix.PosSemidef.one).smul (Complex.zero_le_real.mpr v.coe_nonneg)

/-- A complex random variable `W` has a circularly symmetric complex Gaussian distribution
`CN(0, v)` if `(fun ω (_ : Fin 1) ↦ W ω)` has law
`TauCeti.Probability.properComplexGaussianMeasure 0 (((v : ℝ) : ℂ) • 1)` under `P`. Equivalently,
its real and imaginary parts are independent real Gaussians with mean `0` and variance `v / 2`
(`isCircularComplexGaussian_iff_re_im`). -/
def IsCircularComplexGaussian {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℂ) (v : ℝ≥0)
    (P : Measure Ω) : Prop :=
  HasLaw (fun ω (_ : Fin 1) ↦ W ω)
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
      (((v : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P

/-- Unfolding characterization of `IsCircularComplexGaussian`. -/
theorem isCircularComplexGaussian_iff {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℂ) (v : ℝ≥0)
    (P : Measure Ω) :
    IsCircularComplexGaussian W v P ↔
      HasLaw (fun ω (_ : Fin 1) ↦ W ω)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
          (((v : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P :=
  Iff.rfl

private lemma eval_properComplexGaussianMeasure_one_eq_map_re_im (v : ℝ≥0) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (((v : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0) =
      ((gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))).map
        Complex.equivRealProdCLM.symm := by
  have hC : (((v : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef :=
    posSemidef_scalar_one v
  have hreim :=
    TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ) hC 0
  have hval : ((((v : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0).re / 2 = (v : ℝ) / 2 := by
    simp
  have hnn : ((v : ℝ) / 2).toNNReal = v / 2 := by
    ext
    simp [Real.coe_toNNReal', max_eq_left (by positivity : (0 : ℝ) ≤ (v : ℝ) / 2)]
  simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im, sub_zero, hval, hnn] at hreim
  have hreim' := congrArg (Measure.map Complex.equivRealProdCLM.symm) hreim
  rw [Measure.map_map Complex.equivRealProdCLM.symm.continuous.measurable (by fun_prop)] at hreim'
  simpa only [Function.comp_def, Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]
    using hreim'

/-- Any circularly symmetric complex Gaussian variable `W ~ CN(0, v)` has independent `N(0, v / 2)`
real and imaginary parts. -/
theorem isCircularComplexGaussian_re_im {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℂ} {v : ℝ≥0}
    {P : Measure Ω} (hW : IsCircularComplexGaussian W v P) :
    P.map (fun ω ↦ (W ω).re) = gaussianReal 0 (v / 2) ∧
      P.map (fun ω ↦ (W ω).im) = gaussianReal 0 (v / 2) ∧
      ProbabilityTheory.IndepFun (fun ω ↦ (W ω).re) (fun ω ↦ (W ω).im) P := by
  have _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hC : (((v : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef :=
    posSemidef_scalar_one v
  have hpair := hW.re_im_sub_eval_properComplexGaussianMeasure hC 0
  have hval : ((((v : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0).re / 2 = (v : ℝ) / 2 := by
    simp
  have hnn : ((v : ℝ) / 2).toNNReal = v / 2 := by
    ext
    simp [Real.coe_toNNReal', max_eq_left (by positivity : (0 : ℝ) ≤ (v : ℝ) / 2)]
  simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im, sub_zero, hval, hnn] at hpair
  have hW_meas : AEMeasurable W P :=
    (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable hW.aemeasurable
  have hre_meas : AEMeasurable (fun ω ↦ (W ω).re) P :=
    Complex.continuous_re.measurable.comp_aemeasurable hW_meas
  have him_meas : AEMeasurable (fun ω ↦ (W ω).im) P :=
    Complex.continuous_im.measurable.comp_aemeasurable hW_meas
  have hre : P.map (fun ω ↦ (W ω).re) = gaussianReal 0 (v / 2) := by
    have hfst := congrArg (Measure.map Prod.fst) hpair.map_eq
    rw [Measure.map_fst_prod, measure_univ, one_smul] at hfst
    have hcomp :=
      (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        (hre_meas.prodMk him_meas)).symm.trans hfst
    exact hcomp
  have him : P.map (fun ω ↦ (W ω).im) = gaussianReal 0 (v / 2) := by
    have hsnd := congrArg (Measure.map Prod.snd) hpair.map_eq
    rw [Measure.map_snd_prod, measure_univ, one_smul] at hsnd
    have hcomp :=
      (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (hre_meas.prodMk him_meas)).symm.trans hsnd
    exact hcomp
  refine ⟨hre, him, ?_⟩
  exact (indepFun_iff_hasLaw_prodMk_prod ⟨hre_meas, hre⟩ ⟨him_meas, him⟩).mpr hpair

/-- Equivalence between `IsCircularComplexGaussian W v P` and independent `N(0, v / 2)` real and
imaginary parts on a probability space for an a.e.-measurable random variable `W`. -/
theorem isCircularComplexGaussian_iff_re_im {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℂ}
    {v : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P] (hW_meas : AEMeasurable W P) :
    IsCircularComplexGaussian W v P ↔
      P.map (fun ω ↦ (W ω).re) = gaussianReal 0 (v / 2) ∧
        P.map (fun ω ↦ (W ω).im) = gaussianReal 0 (v / 2) ∧
        ProbabilityTheory.IndepFun (fun ω ↦ (W ω).re) (fun ω ↦ (W ω).im) P := by
  refine ⟨fun h ↦ isCircularComplexGaussian_re_im h, ?_⟩
  rintro ⟨hre, him, hind⟩
  have hre_meas : AEMeasurable (fun ω ↦ (W ω).re) P :=
    Complex.continuous_re.measurable.comp_aemeasurable hW_meas
  have him_meas : AEMeasurable (fun ω ↦ (W ω).im) P :=
    Complex.continuous_im.measurable.comp_aemeasurable hW_meas
  have hpair : HasLaw (fun ω ↦ ((W ω).re, (W ω).im))
      ((gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))) P :=
    (indepFun_iff_hasLaw_prodMk_prod ⟨hre_meas, hre⟩ ⟨him_meas, him⟩).mp hind
  have hW_law : HasLaw W
      (((gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))).map
        Complex.equivRealProdCLM.symm) P := by
    have hcomp :=
      (HasLaw.mk (Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable)
        rfl).fun_comp hpair
    simpa only [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using hcomp
  rw [← eval_properComplexGaussianMeasure_one_eq_map_re_im v] at hW_law
  have heq : (fun ω (_ : Fin 1) ↦ W ω) =
      (MeasurableEquiv.funUnique (Fin 1) ℂ).symm ∘ W := by
    ext ω i
    fin_cases i
    rfl
  refine ⟨by fun_prop, ?_⟩
  rw [heq, ← AEMeasurable.map_map_of_aemeasurable
    (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurable.aemeasurable hW_meas, hW_law.map_eq,
    Measure.map_map (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurable
      (measurable_pi_apply (0 : Fin 1))]
  have hfin1 :
      (((MeasurableEquiv.funUnique (Fin 1) ℂ).symm) ∘ (fun z : Fin 1 → ℂ ↦ z 0)) = id := by
    ext z i
    fin_cases i
    rfl
  rw [hfin1, Measure.map_id]

private lemma properComplexGaussianMeasure_scalar_one_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℝ≥0) :
    TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
        (((v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) =
      Measure.pi (fun _ : ι ↦
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
          (((v : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0)) := by
  set μ1 : Measure ℂ :=
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
      (((v : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0)
  have hpi1 : Measure.pi (fun _ : ι ↦ μ1) =
      (Measure.pi (fun _ : ι ↦ (gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2)))).map
        (fun p i ↦ Complex.equivRealProdCLM.symm (p i)) := by
    have hfactor : μ1 =
        ((gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))).map
          Complex.equivRealProdCLM.symm :=
      eval_properComplexGaussianMeasure_one_eq_map_re_im v
    simp_rw [hfactor]
    have hsigma : ∀ _ : ι, SigmaFinite
        (((gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))).map
          Complex.equivRealProdCLM.symm) := fun _ ↦ by
      rw [← eval_properComplexGaussianMeasure_one_eq_map_re_im v]
      infer_instance
    exact (Measure.pi_map_pi fun _ ↦
      Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable).symm
  let e : (ι → ℝ × ℝ) ≃ᵐ ((ι ⊕ ι → ℝ)) :=
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ ℝ)).symm
  have hpi_reim :
      (Measure.pi (fun _ : ι ↦ (gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2)))).map e =
        Measure.pi (fun _ : ι ⊕ ι ↦ gaussianReal 0 (v / 2)) := by
    have h1 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
      (fun _ ↦ gaussianReal 0 (v / 2)) (fun _ ↦ gaussianReal 0 (v / 2))).map_eq
    have h2 := (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : ι ⊕ ι ↦ gaussianReal 0 (v / 2))).map_eq
    dsimp [e]
    rw [MeasurableEquiv.coe_trans, ← Measure.map_map
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ ℝ)).symm.measurable
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).measurable, h1, h2]
  have hpi_real :
      (Measure.pi (fun _ : ι ⊕ ι ↦ gaussianReal 0 (v / 2))).map (WithLp.toLp 2) =
        multivariateGaussian (TauCeti.complexToRealEuclidean ι 0)
          (TauCeti.Probability.complexGaussianRealCovariance
            (((v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) := by
    have hcov :
        TauCeti.Probability.complexGaussianRealCovariance (((v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) =
          ((v : ℝ) / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
      ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij]
    have hscale :
        (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
            (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).map
          (fun x ↦ Real.sqrt ((v : ℝ) / 2) • x) =
          multivariateGaussian (TauCeti.complexToRealEuclidean ι 0)
            (TauCeti.Probability.complexGaussianRealCovariance
              (((v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) := by
      have h := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (ι ⊕ ι)) Matrix.PosSemidef.one
        (0 : EuclideanSpace ℝ (ι ⊕ ι)) (Real.sqrt ((v : ℝ) / 2))
      rw [Real.sq_sqrt (by positivity : 0 ≤ (v : ℝ) / 2), ← hcov] at h
      simpa using h
    have hone := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (ι ⊕ ι))
    simp only [PiLp.zero_apply] at hone
    have hpi_scale :
        (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map
          (fun x : ι ⊕ ι → ℝ ↦ fun j ↦ Real.sqrt ((v : ℝ) / 2) * x j) =
          Measure.pi (fun _ : ι ⊕ ι ↦ gaussianReal 0 (v / 2)) := by
      have hfactor_eq : ∀ _ : ι ⊕ ι,
          (gaussianReal 0 1).map (fun t ↦ Real.sqrt ((v : ℝ) / 2) * t) =
            gaussianReal 0 (v / 2) := fun _ ↦ by
        rw [gaussianReal_map_const_mul, mul_zero, mul_one]
        congr 1
        ext
        simp [div_pow, Real.sq_sqrt v.coe_nonneg]
      have hsigma : ∀ _ : ι ⊕ ι,
          SigmaFinite ((gaussianReal 0 1).map (fun t ↦ Real.sqrt ((v : ℝ) / 2) * t)) :=
        fun j ↦ by rw [hfactor_eq j]; infer_instance
      rw [Measure.pi_map_pi fun _ ↦ (measurable_const_mul _).aemeasurable]
      exact congrArg Measure.pi (funext hfactor_eq)
    rw [← hpi_scale, Measure.map_map (PiLp.continuous_toLp 2 _).measurable (by fun_prop),
      ← hscale, hone, Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable]
    congr 1
  have hcomp_eq :
      (fun p : ι → ℝ × ℝ ↦ fun i ↦ Complex.equivRealProdCLM.symm (p i)) =
        (TauCeti.complexToRealEuclidean ι).symm ∘ (WithLp.toLp 2) ∘ e := by
    funext p
    ext i
    simp only [Function.comp_apply, e, MeasurableEquiv.coe_trans,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Complex.equivRealProdCLM_symm_apply, TauCeti.complexToRealEuclidean_symm_apply]
    rfl
  rw [TauCeti.Probability.properComplexGaussianMeasure_def, hpi1, hcomp_eq,
    ← Measure.map_map (TauCeti.complexToRealEuclidean ι).symm.continuous.measurable (by fun_prop),
    ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable e.measurable, hpi_reim, hpi_real]

/-- Joint product law of independent circular complex Gaussian variables with common variance
`v : ℝ≥0`. -/
private lemma hasLaw_pi_of_isCircularComplexGaussian {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {v : ℝ≥0} {w : ι → Ω → ℂ}
    (hw : ∀ i, IsCircularComplexGaussian (w i) v P) (hindep : ProbabilityTheory.iIndepFun w P) :
    HasLaw (fun ω i ↦ w i ω)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
        (((v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) P := by
  have hmarginals : ∀ i : ι, HasLaw (w i)
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (((v : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0)) P := by
    intro i
    exact (HasLaw.mk (measurable_pi_apply (0 : Fin 1)).aemeasurable rfl).fun_comp (hw i)
  have hpi := hindep.hasLaw_pi hmarginals
  rwa [← properComplexGaussianMeasure_scalar_one_eq_pi v] at hpi

/-- A unit-norm `ℂ`-linear combination of independent circular complex Gaussian variables with
common variance `v : ℝ≥0` is circular complex Gaussian with variance `v`. -/
theorem isCircularComplexGaussian_sum_unit {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {v : ℝ≥0} {a : ι → ℂ} {w : ι → Ω → ℂ}
    (hw : ∀ i, IsCircularComplexGaussian (w i) v P)
    (hindep : ProbabilityTheory.iIndepFun w P)
    (hunit : ∑ i : ι, ‖a i‖ ^ 2 = 1) :
    IsCircularComplexGaussian (fun ω ↦ ∑ i : ι, a i * w i ω) v P := by
  classical
  have hjoint : HasLaw (fun ω i ↦ w i ω)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
        (((v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) P :=
    hasLaw_pi_of_isCircularComplexGaussian hw hindep
  have hC : (((v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := posSemidef_scalar_one v
  let L : Matrix (Fin 1) ι ℂ := Matrix.of fun _ i ↦ a i
  have haff := hjoint.affine_properComplexGaussianMeasure hC L 0
  have hfun : (fun ω ↦ L *ᵥ (fun i ↦ w i ω) + 0) =
      fun ω (_ : Fin 1) ↦ ∑ i : ι, a i * w i ω := by
    ext ω j
    simp [L, Matrix.mulVec, dotProduct]
  have hmean : L *ᵥ (0 : ι → ℂ) + 0 = 0 := by simp
  have hcov : L * (((v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) * Lᴴ =
      (((v : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext j k
    fin_cases j
    fin_cases k
    have hnorm : ∑ i : ι, a i * star (a i) = (1 : ℂ) := by
      have hterm : ∀ i : ι, a i * star (a i) = ((‖a i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      simp_rw [hterm, ← Complex.ofReal_sum, hunit, Complex.ofReal_one]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul]
    have hdot : ∑ i : ι, L 0 i * Lᴴ i 0 = (1 : ℂ) := by
      simpa [L, Matrix.conjTranspose_apply] using hnorm
    rw [show (⟨0, by decide⟩ : Fin 1) = 0 from rfl, hdot, mul_one]
  rw [hfun, hmean, hcov] at haff
  exact haff

/-- The MRC post-processing noise `w̃ = ∑ m, (h_m^* / ‖h‖) w_m` of independent circular complex
Gaussian antenna noises `w_m ~ CN(0, σSq)` is again `CN(0, σSq)` whenever `h ≠ 0`. -/
theorem isCircularComplexGaussian_mrc_noise {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {P : Measure Ω} {σSq : ℝ≥0} (h : Fin M → ℂ) (w : Fin M → Ω → ℂ)
    (hw : ∀ m, IsCircularComplexGaussian (w m) σSq P)
    (hindep : ProbabilityTheory.iIndepFun w P)
    (hne : ∃ m, h m ≠ 0) :
    IsCircularComplexGaussian (fun ω ↦ ∑ m : Fin M, mrcWeight h m * w m ω) σSq P :=
  isCircularComplexGaussian_sum_unit hw hindep (sum_norm_mrcWeight_sq hne)

/-! ### SNR, Achievable Rate, and Problem (P1) -/

/-- Transmit signal-to-noise ratio `γ̃ = P / σ_n²`. -/
noncomputable def transmitSnr (P σSq : ℝ) : ℝ := P / σSq

/-- Physical received SNR `(‖h‖² / N) (P / σ_n²)` of the MRC output signal. -/
noncomputable def physicalReceivedSnr (P σSq : ℝ) (N : ℕ) (hNormSq : ℝ) : ℝ :=
  (hNormSq / N) * transmitSnr P σSq

/-- Effective received SNR `γ = ‖h‖² (P / σ_n²)` as written in the paper's SNR expression. -/
noncomputable def paperEffectiveSnr (P σSq : ℝ) (hNormSq : ℝ) : ℝ :=
  hNormSq * transmitSnr P σSq

/-- Downlink achievable rate `R = log₂(1 + γ)` in bps/Hz. -/
noncomputable def achievableRate (γ : ℝ) : ℝ := Real.logb 2 (1 + γ)

/-- Definitional unfolding of `transmitSnr`. -/
theorem transmitSnr_def (P σSq : ℝ) : transmitSnr P σSq = P / σSq := rfl

/-- Definitional unfolding of `physicalReceivedSnr`. -/
theorem physicalReceivedSnr_def (P σSq : ℝ) (N : ℕ) (hNormSq : ℝ) :
    physicalReceivedSnr P σSq N hNormSq = (hNormSq / N) * transmitSnr P σSq := rfl

/-- Definitional unfolding of `paperEffectiveSnr`. -/
theorem paperEffectiveSnr_def (P σSq : ℝ) (hNormSq : ℝ) :
    paperEffectiveSnr P σSq hNormSq = hNormSq * transmitSnr P σSq := rfl

/-- Definitional unfolding of `achievableRate`. -/
theorem achievableRate_def (γ : ℝ) : achievableRate γ = Real.logb 2 (1 + γ) := rfl

/-- Strict monotonicity of `physicalReceivedSnr` in `‖h‖²`. -/
theorem physicalReceivedSnr_strictMono {P σSq : ℝ} {N : ℕ} (hP : 0 < P) (hσ : 0 < σSq)
    (hN : 0 < N) :
    StrictMono (physicalReceivedSnr P σSq N) := by
  intro a b hab
  unfold physicalReceivedSnr transmitSnr
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsnr : 0 < P / σSq := div_pos hP hσ
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hab hN') hsnr

/-- Equivalence between maximizing `physicalReceivedSnr` and maximizing channel norm squared
for fixed positive `P`, `σSq`, and `N`. -/
theorem physicalReceivedSnr_le_iff {P σSq a b : ℝ} {N : ℕ} (hP : 0 < P) (hσ : 0 < σSq)
    (hN : 0 < N) :
    physicalReceivedSnr P σSq N a ≤ physicalReceivedSnr P σSq N b ↔ a ≤ b :=
  (physicalReceivedSnr_strictMono hP hσ hN).le_iff_le

/-- Strict monotonicity of `paperEffectiveSnr` in `‖h‖²`. -/
theorem paperEffectiveSnr_strictMono {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq) :
    StrictMono (paperEffectiveSnr P σSq) := by
  intro a b hab
  unfold paperEffectiveSnr transmitSnr
  exact mul_lt_mul_of_pos_right hab (div_pos hP hσ)

/-- Strict monotonicity of `achievableRate` for nonnegative SNR `γ ≥ 0`. -/
theorem achievableRate_strictMonoOn :
    StrictMonoOn achievableRate (Set.Ici 0) := by
  intro a ha b hb hab
  unfold achievableRate
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha' : 0 < 1 + a := by linarith [Set.mem_Ici.mp ha]
  exact div_lt_div_of_pos_right (Real.log_lt_log ha' (by linarith)) hlog2

/-- Strict monotonicity of `achievableRate ∘ physicalReceivedSnr` for `0 ≤ hNormSq`. -/
theorem achievableRate_physicalReceivedSnr_strictMonoOn {P σSq : ℝ} {N : ℕ} (hP : 0 < P)
    (hσ : 0 < σSq) (hN : 0 < N) :
    StrictMonoOn (fun hNormSq ↦ achievableRate (physicalReceivedSnr P σSq N hNormSq))
      (Set.Ici 0) :=
  achievableRate_strictMonoOn.comp ((physicalReceivedSnr_strictMono hP hσ hN).strictMonoOn _)
    fun _ hx ↦ by
      simp only [Set.mem_Ici] at hx ⊢
      unfold physicalReceivedSnr transmitSnr
      positivity

/-- Equivalence between maximizing achievable rate and maximizing channel norm squared for
nonnegative channel norm squared and positive `P`, `σSq`, `N`. -/
theorem achievableRate_physicalReceivedSnr_le_iff {P σSq a b : ℝ} {N : ℕ} (hP : 0 < P)
    (hσ : 0 < σSq) (hN : 0 < N) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    achievableRate (physicalReceivedSnr P σSq N a) ≤
        achievableRate (physicalReceivedSnr P σSq N b) ↔ a ≤ b :=
  (achievableRate_physicalReceivedSnr_strictMonoOn hP hσ hN).le_iff_le ha hb

/-- Strict monotonicity of `achievableRate ∘ paperEffectiveSnr` for `0 ≤ hNormSq`. -/
theorem achievableRate_paperEffectiveSnr_strictMonoOn {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq) :
    StrictMonoOn (fun hNormSq ↦ achievableRate (paperEffectiveSnr P σSq hNormSq)) (Set.Ici 0) :=
  achievableRate_strictMonoOn.comp ((paperEffectiveSnr_strictMono hP hσ).strictMonoOn _)
    fun _ hx ↦ by
      simp only [Set.mem_Ici] at hx ⊢
      unfold paperEffectiveSnr transmitSnr
      positivity

/-- For `N ≥ 2` and `hNormSq > 0` (with `P, σSq > 0`), the physical received SNR is strictly
smaller than the paper's effective SNR expression due to the `1 / N` power-splitting factor. -/
theorem physicalReceivedSnr_lt_paperEffectiveSnr {P σSq hNormSq : ℝ} {N : ℕ}
    (hP : 0 < P) (hσ : 0 < σSq) (hN : 2 ≤ N) (hh : 0 < hNormSq) :
    physicalReceivedSnr P σSq N hNormSq < paperEffectiveSnr P σSq hNormSq := by
  unfold physicalReceivedSnr paperEffectiveSnr transmitSnr
  have hN1 : (1 : ℝ) < N := by have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
  exact mul_lt_mul_of_pos_right (div_lt_self hh hN1) (div_pos hP hσ)

/-- For `N ≥ 2` and `hNormSq > 0` (with `P, σSq > 0`), `physicalReceivedSnr` and
`paperEffectiveSnr` are distinct. -/
theorem physicalReceivedSnr_ne_paperEffectiveSnr {P σSq hNormSq : ℝ} {N : ℕ}
    (hP : 0 < P) (hσ : 0 < σSq) (hN : 2 ≤ N) (hh : 0 < hNormSq) :
    physicalReceivedSnr P σSq N hNormSq ≠ paperEffectiveSnr P σSq hNormSq :=
  (physicalReceivedSnr_lt_paperEffectiveSnr hP hσ hN hh).ne

/-- Feasibility predicate for pinching antenna placement along `[xf, xe]` with minimum inter-PA
spacing `lam / 2`. -/
def IsFeasiblePlacement (lam xf xe : ℝ) {N : ℕ} (x : Fin N → ℝ) : Prop :=
  (∀ (i : ℕ) (hi : i + 1 < N), lam / 2 ≤ x ⟨i + 1, hi⟩ - x ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
    (∀ n : Fin N, xf ≤ x n ∧ x n ≤ xe)

/-- Unfolding characterization of `IsFeasiblePlacement`. -/
theorem isFeasiblePlacement_iff (lam xf xe : ℝ) {N : ℕ} (x : Fin N → ℝ) :
    IsFeasiblePlacement lam xf xe x ↔
      (∀ (i : ℕ) (hi : i + 1 < N), lam / 2 ≤ x ⟨i + 1, hi⟩ - x ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
        (∀ n : Fin N, xf ≤ x n ∧ x n ≤ xe) := Iff.rfl

/-- Concrete feasible two-antenna witness (`N = 2`, `M = 1`, `c = 3e8`, `fc = 30e9`, `neff = 1.5`,
`d = 3`, `xf = 0`, `xe = 10`, `x = ![1, 5]`, `xTilde = ![1]`, `P = 1`, `σSq = 1`) on which
`IsFeasiblePlacement` holds, `x n > xf` for all `n`, and `physicalReceivedSnr` is strictly smaller
than `paperEffectiveSnr`. -/
theorem physicalReceivedSnr_lt_paperEffectiveSnr_two_pa_witness :
    let x : Fin 2 → ℝ := ![1, 5]
    let xTilde : Fin 1 → ℝ := ![1]
    IsFeasiblePlacement (freeSpaceWavelength (3e8) (3e10)) 0 10 x ∧
      (∀ n : Fin 2, 0 < x n) ∧
      physicalReceivedSnr 1 1 2 (channelNormSq (3e8) (3e10) (3 / 2) 3 0 x xTilde) <
        paperEffectiveSnr 1 1 (channelNormSq (3e8) (3e10) (3 / 2) 3 0 x xTilde) := by
  dsimp only
  refine ⟨⟨fun i hi ↦ ?_, fun n ↦ ?_⟩, fun n ↦ ?_, ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0; unfold freeSpaceWavelength; norm_num
  · fin_cases n <;> norm_num
  · fin_cases n <;> norm_num
  · refine physicalReceivedSnr_lt_paperEffectiveSnr one_pos one_pos (le_refl 2) ?_
    refine channelNormSq_pos _ _ _ _ _ _ _ ⟨0, ?_⟩
    rw [aggregatedChannel_def, Fin.sum_univ_two]
    intro hsum
    have htri := norm_add_le
      (channelCoeff (3e8) (3e10) (3 / 2) 3 0 (![1, 5] 0) (![1] 0) +
        channelCoeff (3e8) (3e10) (3 / 2) 3 0 (![1, 5] 1) (![1] 0))
      (-channelCoeff (3e8) (3e10) (3 / 2) 3 0 (![1, 5] 1) (![1] 0))
    rw [add_neg_cancel_right, hsum, norm_zero, zero_add, norm_neg, norm_channelCoeff,
      norm_channelCoeff, dist_paPoint_uePoint, dist_paPoint_uePoint] at htri
    have hη : 0 < Real.sqrt (pathLossConst (3e8) (3e10)) :=
      Real.sqrt_pos.mpr (pathLossConst_pos (by norm_num) (by norm_num))
    have hd0 : Real.sqrt (((![1] 0 : ℝ) - ![1, 5] 0) ^ 2 + 3 ^ 2) = 3 := by
      rw [show (((![1] 0 : ℝ) - ![1, 5] 0) ^ 2 + 3 ^ 2 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hd1 : Real.sqrt (((![1] 0 : ℝ) - ![1, 5] 1) ^ 2 + 3 ^ 2) = 5 := by
      rw [show (((![1] 0 : ℝ) - ![1, 5] 1) ^ 2 + 3 ^ 2 : ℝ) = 5 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hd0, hd1] at htri
    linarith

/-- Global optimality predicate for feasible pinching-antenna placement: `x` is feasible and
maximizes `channelNormSq` over all feasible placements. -/
def IsOptimalPlacement {N M : ℕ} (c fc neff d xf xe : ℝ)
    (xTilde : Fin M → ℝ) (x : Fin N → ℝ) : Prop :=
  IsFeasiblePlacement (freeSpaceWavelength c fc) xf xe x ∧
    ∀ x' : Fin N → ℝ, IsFeasiblePlacement (freeSpaceWavelength c fc) xf xe x' →
      channelNormSq c fc neff d xf x' xTilde ≤ channelNormSq c fc neff d xf x xTilde

/-- Unfolding characterization of `IsOptimalPlacement`. -/
theorem isOptimalPlacement_iff {N M : ℕ} (c fc neff d xf xe : ℝ)
    (xTilde : Fin M → ℝ) (x : Fin N → ℝ) :
    IsOptimalPlacement c fc neff d xf xe xTilde x ↔
      IsFeasiblePlacement (freeSpaceWavelength c fc) xf xe x ∧
        ∀ x' : Fin N → ℝ, IsFeasiblePlacement (freeSpaceWavelength c fc) xf xe x' →
          channelNormSq c fc neff d xf x' xTilde ≤ channelNormSq c fc neff d xf x xTilde :=
  Iff.rfl

/-- A feasible placement maximizes `channelNormSq` if and only if it maximizes the physical
received SNR (and achievable rate) for positive `P`, `σSq`, and `N`. -/
theorem isOptimalPlacement_iff_maximizes_snr {N M : ℕ} {c fc neff d xf xe P σSq : ℝ}
    (hP : 0 < P) (hσ : 0 < σSq) (hN : 0 < N) (xTilde : Fin M → ℝ) (x : Fin N → ℝ) :
    IsOptimalPlacement c fc neff d xf xe xTilde x ↔
      IsFeasiblePlacement (freeSpaceWavelength c fc) xf xe x ∧
        ∀ x' : Fin N → ℝ, IsFeasiblePlacement (freeSpaceWavelength c fc) xf xe x' →
          physicalReceivedSnr P σSq N (channelNormSq c fc neff d xf x' xTilde) ≤
            physicalReceivedSnr P σSq N (channelNormSq c fc neff d xf x xTilde) := by
  simp only [isOptimalPlacement_iff, physicalReceivedSnr_le_iff hP hσ hN]

/-- An optimal pinching-antenna placement also maximizes the physical received SNR and achievable
rate over all feasible placements. -/
theorem IsOptimalPlacement.maximizes_physicalReceivedSnr_and_rate {N M : ℕ}
    {c fc neff d xf xe P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq) (hN : 0 < N)
    {xTilde : Fin M → ℝ} {x : Fin N → ℝ} (hopt : IsOptimalPlacement c fc neff d xf xe xTilde x)
    {x' : Fin N → ℝ} (hx' : IsFeasiblePlacement (freeSpaceWavelength c fc) xf xe x') :
    physicalReceivedSnr P σSq N (channelNormSq c fc neff d xf x' xTilde) ≤
      physicalReceivedSnr P σSq N (channelNormSq c fc neff d xf x xTilde) ∧
    achievableRate (physicalReceivedSnr P σSq N (channelNormSq c fc neff d xf x' xTilde)) ≤
      achievableRate (physicalReceivedSnr P σSq N (channelNormSq c fc neff d xf x xTilde)) := by
  have hle := hopt.2 x' hx'
  have hsnr := (physicalReceivedSnr_strictMono hP hσ hN).monotone hle
  exact ⟨hsnr, (achievableRate_physicalReceivedSnr_strictMonoOn hP hσ hN).monotoneOn
    (channelNormSq_nonneg c fc neff d xf x' xTilde)
    (channelNormSq_nonneg c fc neff d xf x xTilde) hle⟩

/-- A feasible placement is monotone when the wavelength `lam` is nonnegative. -/
lemma isFeasiblePlacement_monotone {lam xf xe : ℝ} (hlam : 0 ≤ lam) {N : ℕ}
    {x : Fin N → ℝ} (hx : IsFeasiblePlacement lam xf xe x) : Monotone x := by
  intro ⟨i_val, hi_lt⟩ ⟨j_val, hj_lt⟩ hij
  change i_val ≤ j_val at hij
  induction j_val with
  | zero =>
    have hi0 : i_val = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0; exact le_rfl
  | succ k ih =>
    by_cases hik : i_val ≤ k
    · have hstep := hx.1 k hj_lt
      have hprev := ih (Nat.lt_of_succ_lt hj_lt) hik
      linarith
    · have heq : i_val = k + 1 := by omega
      subst heq; exact le_rfl

/-- Uniform `lam / 2`-spaced placement starting at `xf` is feasible whenever the waveguide length
`xe - xf` accommodates `(N - 1) * (lam / 2)`. -/
theorem exists_isFeasiblePlacement {lam xf xe : ℝ} (hlam : 0 ≤ lam) {N : ℕ}
    (hlen : xf + ((N - 1 : ℕ) : ℝ) * (lam / 2) ≤ xe) :
    ∃ x : Fin N → ℝ, IsFeasiblePlacement lam xf xe x := by
  refine ⟨fun n ↦ xf + (n : ℝ) * (lam / 2), fun i _ ↦ ?_, fun n ↦ ⟨?_, ?_⟩⟩
  · simp only [Nat.cast_add, Nat.cast_one]; linarith
  · have : (0 : ℝ) ≤ (n : ℝ) * (lam / 2) := by positivity
    linarith
  · have hn' : (n : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_pred_of_lt n.2)
    have hmul := mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ lam / 2)
    linarith

/-- Existence of a globally optimal feasible pinching-antenna placement on a compact nonempty
feasible region. -/
theorem exists_isOptimalPlacement {N M : ℕ} {c fc neff d xf xe : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d)
    (hlen : xf + ((N - 1 : ℕ) : ℝ) * (freeSpaceWavelength c fc / 2) ≤ xe)
    (xTilde : Fin M → ℝ) :
    ∃ x : Fin N → ℝ, IsOptimalPlacement c fc neff d xf xe xTilde x := by
  let lam := freeSpaceWavelength c fc
  have hlam : 0 ≤ lam := (freeSpaceWavelength_pos hc hfc).le
  let S : Set (Fin N → ℝ) := {x | IsFeasiblePlacement lam xf xe x}
  have hS_ne : S.Nonempty := exists_isFeasiblePlacement hlam hlen
  have hS_sub : S ⊆ Set.univ.pi (fun _ : Fin N ↦ Set.Icc xf xe) := fun _ hx n _ ↦ hx.2 n
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {x : Fin N → ℝ | ∀ (i : ℕ) (hi : i + 1 < N),
        lam / 2 ≤ x ⟨i + 1, hi⟩ - x ⟨i, Nat.lt_of_succ_lt hi⟩} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ ?_
      exact isClosed_le continuous_const ((continuous_apply _).sub (continuous_apply _))
    have h2 : IsClosed {x : Fin N → ℝ | ∀ n : Fin N, xf ≤ x n ∧ x n ≤ xe} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun n ↦ (isClosed_le continuous_const (continuous_apply n)).inter
        (isClosed_le (continuous_apply n) continuous_const)
    exact h1.inter h2
  have hS_compact : IsCompact S :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hS_closed hS_sub
  have hf_cont : Continuous (fun x : Fin N → ℝ ↦ channelNormSq c fc neff d xf x xTilde) := by
    unfold channelNormSq aggregatedChannel channelCoeff
    refine continuous_finsetSum Finset.univ fun m _ ↦
      Continuous.pow (Continuous.norm (continuous_finsetSum Finset.univ fun n _ ↦ ?_)) 2
    have hdist_cont : Continuous
        (fun x : Fin N → ℝ ↦ dist (paPoint (x n)) (uePoint (xTilde m) d)) := by
      simp_rw [dist_paPoint_uePoint]; fun_prop
    have hdist_ne : ∀ x : Fin N → ℝ, dist (paPoint (x n)) (uePoint (xTilde m) d) ≠ 0 :=
      fun x ↦ (dist_paPoint_uePoint_pos hd (x n) (xTilde m)).ne'
    have hphase_cont : Continuous (fun x : Fin N → ℝ ↦
        channelPhaseDelay c fc neff d xf (x n) (xTilde m)) := by
      unfold channelPhaseDelay
      exact (continuous_const.mul hdist_cont).add
        (continuous_const.mul ((continuous_apply n).sub continuous_const))
    exact (Complex.continuous_ofReal.comp (continuous_const.div hdist_cont hdist_ne)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hphase_cont)))
  obtain ⟨x, hxS, hxmax⟩ := hS_compact.exists_isMaxOn hS_ne hf_cont.continuousOn
  exact ⟨x, hxS, fun x' hx' ↦ hxmax hx'⟩

/-! ### Coherent Upper Bounds on Channel Gain -/

/-- Coherent-combining upper bound on `channelNormSq` in terms of the sum of inverse squared
distances. -/
theorem channelNormSq_le_sum_pathLoss {N M : ℕ} (c fc neff d xf : ℝ)
    (x : Fin N → ℝ) (xTilde : Fin M → ℝ) :
    channelNormSq c fc neff d xf x xTilde ≤
      (N : ℝ) * pathLossConst c fc *
        ∑ n : Fin N, ∑ m : Fin M, 1 / ((x n - xTilde m) ^ 2 + d ^ 2) := by
  have hterm : ∀ m : Fin M, ‖aggregatedChannel c fc neff d xf x xTilde m‖ ^ 2 ≤
      (N : ℝ) * pathLossConst c fc * ∑ n : Fin N, 1 / ((x n - xTilde m) ^ 2 + d ^ 2) := by
    intro m
    have hsq1 : ‖aggregatedChannel c fc neff d xf x xTilde m‖ ^ 2 ≤
        (∑ n : Fin N, ‖channelCoeff c fc neff d xf (x n) (xTilde m)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have hcs : (∑ n : Fin N, ‖channelCoeff c fc neff d xf (x n) (xTilde m)‖) ^ 2 ≤
        (N : ℝ) * ∑ n : Fin N, ‖channelCoeff c fc neff d xf (x n) (xTilde m)‖ ^ 2 := by
      let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      let v : EuclideanSpace ℝ (Fin N) :=
        WithLp.toLp 2 (fun n ↦ ‖channelCoeff c fc neff d xf (x n) (xTilde m)‖)
      have hinner : inner ℝ u v =
          ∑ n : Fin N, ‖channelCoeff c fc neff d xf (x n) (xTilde m)‖ := by
        simp [u, v, EuclideanSpace.inner_toLp_toLp, dotProduct]
      have hnorm := norm_inner_le_norm (𝕜 := ℝ) u v
      rw [hinner, Real.norm_eq_abs] at hnorm
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      rw [sq_abs, mul_pow, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      simpa [u, v, div_pow, sq_abs] using hsq
    have hcoeff_sq : ∀ n : Fin N,
        ‖channelCoeff c fc neff d xf (x n) (xTilde m)‖ ^ 2 =
          pathLossConst c fc * (1 / ((x n - xTilde m) ^ 2 + d ^ 2)) := by
      intro n
      rw [norm_channelCoeff, dist_paPoint_uePoint, div_pow,
        Real.sq_sqrt (pathLossConst_nonneg c fc),
        Real.sq_sqrt (by positivity : 0 ≤ (xTilde m - x n) ^ 2 + d ^ 2)]
      have hsub : (xTilde m - x n) ^ 2 = (x n - xTilde m) ^ 2 := by ring
      rw [hsub, div_eq_mul_one_div]
    calc
      ‖aggregatedChannel c fc neff d xf x xTilde m‖ ^ 2
        ≤ (N : ℝ) * ∑ n : Fin N, ‖channelCoeff c fc neff d xf (x n) (xTilde m)‖ ^ 2 :=
            hsq1.trans hcs
      _ = (N : ℝ) * pathLossConst c fc * ∑ n : Fin N, 1 / ((x n - xTilde m) ^ 2 + d ^ 2) := by
            simp_rw [hcoeff_sq]; rw [← Finset.mul_sum, mul_assoc]
  calc
    channelNormSq c fc neff d xf x xTilde
      ≤ ∑ m : Fin M, (N : ℝ) * pathLossConst c fc *
          ∑ n : Fin N, 1 / ((x n - xTilde m) ^ 2 + d ^ 2) := Finset.sum_le_sum fun m _ ↦ hterm m
    _ = (N : ℝ) * pathLossConst c fc *
          ∑ n : Fin N, ∑ m : Fin M, 1 / ((x n - xTilde m) ^ 2 + d ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]

/-- Uniform coherent upper bound `‖h‖² ≤ M N² η / d²` obtained by bounding every PA-to-user
distance from below by `d`. -/
theorem channelNormSq_le_coherent_bound {N M : ℕ} {c fc d : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d) (neff xf : ℝ)
    (x : Fin N → ℝ) (xTilde : Fin M → ℝ) :
    channelNormSq c fc neff d xf x xTilde ≤
      (M : ℝ) * (N : ℝ) ^ 2 * pathLossConst c fc / d ^ 2 := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have hη : 0 ≤ pathLossConst c fc := (pathLossConst_pos hc hfc).le
  have hsum_le : ∑ n : Fin N, ∑ m : Fin M, 1 / ((x n - xTilde m) ^ 2 + d ^ 2) ≤
      (N : ℝ) * ((M : ℝ) * (1 / d ^ 2)) := by
    calc
      ∑ n : Fin N, ∑ m : Fin M, 1 / ((x n - xTilde m) ^ 2 + d ^ 2)
        ≤ ∑ _n : Fin N, ∑ _m : Fin M, (1 / d ^ 2) :=
            Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun m _ ↦
              one_div_le_one_div_of_le hd2 (by linarith [sq_nonneg (x n - xTilde m)])
      _ = (N : ℝ) * ((M : ℝ) * (1 / d ^ 2)) := by simp
  calc
    channelNormSq c fc neff d xf x xTilde
      ≤ (N : ℝ) * pathLossConst c fc *
          ∑ n : Fin N, ∑ m : Fin M, 1 / ((x n - xTilde m) ^ 2 + d ^ 2) :=
          channelNormSq_le_sum_pathLoss c fc neff d xf x xTilde
    _ ≤ (N : ℝ) * pathLossConst c fc * ((N : ℝ) * ((M : ℝ) * (1 / d ^ 2))) := by gcongr
    _ = (M : ℝ) * (N : ℝ) ^ 2 * pathLossConst c fc / d ^ 2 := by ring

end Papers.arxiv_2509_02166
