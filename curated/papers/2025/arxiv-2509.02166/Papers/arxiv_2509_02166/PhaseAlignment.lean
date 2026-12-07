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
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2509_02166.CentralPlacement
public import Papers.arxiv_2509_02166.SystemModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Phase-Aligned Pinching Antenna Placement

This module formalizes Section III.B ("Placement of Other PAs") of
Zhou, Xiao, Liu, Tegos, Diamantoulakis, and Karagiannidis,
"Beamforming Design for Pinching Antenna Systems with Multiple Receive Antennas"
(`arXiv:2509.02166v1`), under standard Lean axioms.

## Main declarations

* `approxPathLoss`, `cumulativeApproxChannel`, `incrementalChannel`,
  `cumulativeApproxChannel_succ`, `perAntennaGain`, `totalIncrementalGain`,
  `perAntennaGain_cumulativeApproxChannel`, `totalIncrementalGain_cumulativeApproxChannel`,
  `norm_channelCoeff_sub_approx_le`, `norm_aggregatedChannel_sub_cumulativeApproxChannel_le`,
  `abs_channelNormSq_sub_sum_norm_cumulativeApproxChannel_sq_le`: path-loss-approximated
  sequential channel accumulation, incremental per-antenna update, total incremental gain, and
  quantitative $l_m$ approximation bounds relative to exact `aggregatedChannel` and
  `channelNormSq`.
* `wrapTwoPi`, `norm_incrementalChannel_sq_eq`, `norm_incrementalChannel_sq_le`,
  `norm_incrementalChannel_sq_eq_max_iff`, `norm_incrementalChannel_sq_eq_max_wrapTwoPi_iff`:
  principal-period phase wrapping in $[0, 2\pi)$, law-of-cosines channel gain expansion, and
  necessary and sufficient integer-multiple-$2\pi$ phase-alignment conditions.
* `refBoundary`, `spacing_of_step_bounds`, `literalRefBoundary`,
  `literalRefBoundary_violates_spacing`: neighbor-aware half-wavelength spacing boundaries,
  full $\lambda/2$ array spacing preservation, and a counterexample to the literal $x_{n-1}$ rule.
* `phaseDerivExact`, `phaseDerivApprox`, `phaseSecondDeriv`, `hasDerivAt_channelPhaseDelay`,
  `hasDerivAt_phaseDerivExact`, `linearizedPhase`, `channelPhaseDelay_taylor_bound`,
  `abs_phaseDerivExact_sub_approx_le`: exact first and second derivatives, strict phase
  monotonicity ($n_{\mathrm{eff}} \ge 1$), quadratic Taylor bound, and cubic slope bound.
* `candidatePosition`, `candidatePosition_solves_linearized`,
  `candidatePosition_unique_linearized`, `candidatePosition_ge_ref_iff`,
  `candidatePosition_le_ref_iff`, `candidatePosition_gt_ref_of_wrapped`,
  `candidatePosition_lt_ref_of_wrapped`: closed-form candidate PA positions and branch selection.
* `singleAntennaStepPosition`, `singleAntennaStepPosition_feasible`,
  `cluster_phase_misalignment_bound`, `totalIncrementalGain_sub_max_le_of_cluster`,
  `totalIncrementalGain_sub_max_le_of_covering`: single-antenna closed-form placement rule with
  strict $\lambda/2$ spacing and multi-antenna clustered phase misalignment and gain-loss bounds.

## Source correspondence

* Eq. (11)–(14): `approxPathLoss`, `cumulativeApproxChannel`, `incrementalChannel`,
  `cumulativeApproxChannel_succ`, `perAntennaGain`, `totalIncrementalGain`,
  `perAntennaGain_cumulativeApproxChannel`, `totalIncrementalGain_cumulativeApproxChannel`,
  `norm_aggregatedChannel_sub_cumulativeApproxChannel_le`,
  `abs_channelNormSq_sub_sum_norm_cumulativeApproxChannel_sq_le`.
* Eq. (15): `wrapTwoPi`, `norm_incrementalChannel_sq_eq`,
  `norm_incrementalChannel_sq_le`, `norm_incrementalChannel_sq_eq_max_iff`,
  `norm_incrementalChannel_sq_eq_max_wrapTwoPi_iff`.
* Eq. (16): `refBoundary`, `spacing_of_step_bounds`,
  `literalRefBoundary`, `literalRefBoundary_violates_spacing`.
* Proposition 1, Eq. (17)–(19): `phaseDerivExact`, `phaseDerivApprox`, `phaseSecondDeriv`,
  `linearizedPhase`, `channelPhaseDelay_taylor_bound`, `abs_phaseDerivExact_sub_approx_le`,
  `candidatePosition`, `candidatePosition_solves_linearized`,
  `candidatePosition_unique_linearized`, `candidatePosition_ge_ref_iff`,
  `candidatePosition_le_ref_iff`, `candidatePosition_unwrapped_lt_ref_counterexample`,
  `candidatePosition_unwrapped_channelPhaseDelay_lt_ref`,
  `candidatePosition_gt_ref_of_wrapped`, `candidatePosition_lt_ref_of_wrapped`.
* Remark 1 and Remark 2: `singleAntennaStepPosition`,
  `singleAntennaStepPosition_feasible`, `cluster_phase_misalignment_bound`,
  `totalIncrementalGain_sub_max_le_of_cluster`, `totalIncrementalGain_sub_max_le_of_covering`.

## Formalization Notes

* In Eq. (16) of `arXiv:2509.02166v1`, the feasible-region boundary
  $x_n^s = x_{n-1} + \mathrm{sgn}(n - N/2)\frac{\lambda}{2}$ references $x_{n-1}$ for all
  $n \ne N/2$. Under center-outward deployment, antennas with $n < N/2$ are placed from the
  center toward index $1$, so $x_{n-1}$ has not yet been placed (and is out of range for $n = 1$),
  and enforcing $x_n \le x_{n-1} - \lambda/2$ (or $x_n = x_{n-1} - \lambda/2$) violates
  $x_n - x_{n-1} \ge \lambda/2$ (`literalRefBoundary_violates_spacing`). Using the already-placed
  inward neighbor $x_{n+1}$ when $n < c_0$ (`refBoundary`) preserves $\lambda/2$ spacing across
  the entire array (`spacing_of_step_bounds`).
* In Eq. (18), the reference phase
  $\theta_{m,\pi(k)}^s$ is written without modulo-$2\pi$ wrapping, whereas the subsequent
  sign-selection rule states that $z > 0$ for $\pi(k) > N/2$ and $z < 0$ for $\pi(k) < N/2$.
  Without wrapping $\theta^s$, $z = 1$ places the candidate strictly below $x_{\pi(k)}^s$ whenever
  $x_{\pi(k)}^s - x_f \ge \lambda_g$ (`candidatePosition_unwrapped_lt_ref_counterexample` and
  `candidatePosition_unwrapped_channelPhaseDelay_lt_ref`). Wrapping both $\Theta_{m,k-1}$ and
  $\theta_{m,\pi(k)}^s$ into $[0, 2\pi)$ via `wrapTwoPi` shifts $z$ by an integer while ensuring
  $z > 0 \implies x > x_{\pi(k)}^s$ and $z < 0 \implies x < x_{\pi(k)}^s$
  (`candidatePosition_gt_ref_of_wrapped`, `candidatePosition_lt_ref_of_wrapped`).
-/

@[expose] public section

namespace Papers.arxiv_2509_02166

open scoped BigOperators Topology

/-! ### Approximated Path Loss and Cumulative Channel -/

/-- Approximated path-loss amplitude `l_m = √(η / ((xTildeM - xCenter)² + d²))` from the central
pinching antenna `xCenter` to a user receive antenna at `(xTildeM, d)`. -/
noncomputable def approxPathLoss (c fc d xCenter xTildeM : ℝ) : ℝ :=
  Real.sqrt (pathLossConst c fc / ((xTildeM - xCenter) ^ 2 + d ^ 2))

/-- Definitional unfolding of `approxPathLoss`. -/
theorem approxPathLoss_def (c fc d xCenter xTildeM : ℝ) :
    approxPathLoss c fc d xCenter xTildeM =
      Real.sqrt (pathLossConst c fc / ((xTildeM - xCenter) ^ 2 + d ^ 2)) := rfl

/-- Nonnegativity of `approxPathLoss`. -/
lemma approxPathLoss_nonneg (c fc d xCenter xTildeM : ℝ) :
    0 ≤ approxPathLoss c fc d xCenter xTildeM := Real.sqrt_nonneg _

/-- Positivity of `approxPathLoss` under positive physical parameters. -/
lemma approxPathLoss_pos {c fc d : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d)
    (xCenter xTildeM : ℝ) : 0 < approxPathLoss c fc d xCenter xTildeM := by
  unfold approxPathLoss; have := pathLossConst_pos hc hfc; positivity

/-- `approxPathLoss` equals the exact channel modulus at the central antenna `xCenter`. -/
theorem approxPathLoss_eq_norm_channelCoeff (c fc neff d xf xCenter xTildeM : ℝ) :
    approxPathLoss c fc d xCenter xTildeM = ‖channelCoeff c fc neff d xf xCenter xTildeM‖ := by
  rw [approxPathLoss, norm_channelCoeff, dist_paPoint_uePoint,
    Real.sqrt_div (pathLossConst_nonneg c fc)]

/-- Cumulative path-loss-approximated channel after deploying the first `k` pinching antennas
along permutation `π`. -/
noncomputable def cumulativeApproxChannel {N : ℕ} (c fc neff d xf xCenter : ℝ)
    (π : Fin N → Fin N) (x : Fin N → ℝ) (xTildeM : ℝ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k),
    (approxPathLoss c fc d xCenter xTildeM : ℂ) *
      Complex.exp (-Complex.I * (channelPhaseDelay c fc neff d xf (x (π i)) xTildeM : ℂ))

/-- One-step complex channel update `hPrev + l * exp(-j θ)` when adding a pinching antenna. -/
noncomputable def incrementalChannel (hPrev : ℂ) (l θ : ℝ) : ℂ :=
  hPrev + (l : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))

/-- Definitional unfolding of `cumulativeApproxChannel`. -/
theorem cumulativeApproxChannel_def {N : ℕ} (c fc neff d xf xCenter : ℝ)
    (π : Fin N → Fin N) (x : Fin N → ℝ) (xTildeM : ℝ) (k : ℕ) :
    cumulativeApproxChannel c fc neff d xf xCenter π x xTildeM k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k),
        (approxPathLoss c fc d xCenter xTildeM : ℂ) * Complex.exp
          (-Complex.I * (channelPhaseDelay c fc neff d xf (x (π i)) xTildeM : ℂ)) := rfl

/-- Definitional unfolding of `incrementalChannel`. -/
theorem incrementalChannel_def (hPrev : ℂ) (l θ : ℝ) :
    incrementalChannel hPrev l θ = hPrev + (l : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := rfl

/-- Before any pinching antenna is deployed (`k = 0`), the cumulative channel is zero. -/
@[simp]
theorem cumulativeApproxChannel_zero {N : ℕ} (c fc neff d xf xCenter : ℝ)
    (π : Fin N → Fin N) (x : Fin N → ℝ) (xTildeM : ℝ) :
    cumulativeApproxChannel c fc neff d xf xCenter π x xTildeM 0 = 0 := by
  simp [cumulativeApproxChannel]

/-- Deploying the `(k + 1)`-th pinching antenna `π ⟨k, hk⟩` updates `cumulativeApproxChannel` via
`incrementalChannel`. -/
theorem cumulativeApproxChannel_succ {N : ℕ} (c fc neff d xf xCenter : ℝ)
    (π : Fin N → Fin N) (x : Fin N → ℝ) (xTildeM : ℝ) {k : ℕ} (hk : k < N) :
    cumulativeApproxChannel c fc neff d xf xCenter π x xTildeM (k + 1) =
      incrementalChannel (cumulativeApproxChannel c fc neff d xf xCenter π x xTildeM k)
        (approxPathLoss c fc d xCenter xTildeM)
        (channelPhaseDelay c fc neff d xf (x (π ⟨k, hk⟩)) xTildeM) := by
  have hfilter : Finset.univ.filter (fun i : Fin N ↦ i.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin N ↦ i.1 < k)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  unfold cumulativeApproxChannel incrementalChannel
  rw [hfilter, Finset.sum_insert (by simp), add_comm]

/-- Amplitude factorization of `cumulativeApproxChannel` as `l_m` times the phasor sum norm. -/
theorem norm_cumulativeApproxChannel_eq {N : ℕ} (c fc neff d xf xCenter : ℝ)
    (π : Fin N → Fin N) (x : Fin N → ℝ) (xTildeM : ℝ) (k : ℕ) :
    ‖cumulativeApproxChannel c fc neff d xf xCenter π x xTildeM k‖ =
      approxPathLoss c fc d xCenter xTildeM * ‖∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k),
        Complex.exp (-Complex.I * (channelPhaseDelay c fc neff d xf (x (π i)) xTildeM : ℂ))‖ := by
  unfold cumulativeApproxChannel
  rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (approxPathLoss_nonneg c fc d xCenter xTildeM)]

/-- Per-antenna incremental channel gain `g_{m,k} = ‖hPrev + l * exp(-j θ)‖²`. -/
noncomputable def perAntennaGain (hPrev : ℂ) (l θ : ℝ) : ℝ := ‖incrementalChannel hPrev l θ‖ ^ 2

/-- Definitional unfolding of `perAntennaGain`. -/
theorem perAntennaGain_def (hPrev : ℂ) (l θ : ℝ) :
    perAntennaGain hPrev l θ = ‖incrementalChannel hPrev l θ‖ ^ 2 := rfl

/-- Total incremental channel gain `G_k = ∑ m, g_{m,k}` summed across `M` receive antennas. -/
noncomputable def totalIncrementalGain {M : ℕ} (hPrev : Fin M → ℂ) (l θ : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, perAntennaGain (hPrev m) (l m) (θ m)

/-- Definitional unfolding of `totalIncrementalGain`. -/
theorem totalIncrementalGain_def {M : ℕ} (hPrev : Fin M → ℂ) (l θ : Fin M → ℝ) :
    totalIncrementalGain hPrev l θ = ∑ m : Fin M, perAntennaGain (hPrev m) (l m) (θ m) := rfl

/-- Nonnegativity of `perAntennaGain`. -/
lemma perAntennaGain_nonneg (hPrev : ℂ) (l θ : ℝ) : 0 ≤ perAntennaGain hPrev l θ := sq_nonneg _

/-- Nonnegativity of `totalIncrementalGain`. -/
lemma totalIncrementalGain_nonneg {M : ℕ} (hPrev : Fin M → ℂ) (l θ : Fin M → ℝ) :
    0 ≤ totalIncrementalGain hPrev l θ := Finset.sum_nonneg fun _ _ ↦ perAntennaGain_nonneg _ _ _

/-- At step `k < N`, `perAntennaGain` equals `‖cumulativeApproxChannel ... (k + 1)‖ ^ 2`. -/
theorem perAntennaGain_cumulativeApproxChannel {N : ℕ} (c fc neff d xf xCenter : ℝ)
    (π : Fin N → Fin N) (x : Fin N → ℝ) (xTildeM : ℝ) {k : ℕ} (hk : k < N) :
    perAntennaGain (cumulativeApproxChannel c fc neff d xf xCenter π x xTildeM k)
      (approxPathLoss c fc d xCenter xTildeM)
      (channelPhaseDelay c fc neff d xf (x (π ⟨k, hk⟩)) xTildeM) =
      ‖cumulativeApproxChannel c fc neff d xf xCenter π x xTildeM (k + 1)‖ ^ 2 :=
  (cumulativeApproxChannel_succ c fc neff d xf xCenter π x xTildeM hk).symm ▸ rfl

/-- At step `k < N`, `totalIncrementalGain` equals the sum of squared norms of
`cumulativeApproxChannel` at step `k + 1`. -/
theorem totalIncrementalGain_cumulativeApproxChannel {N M : ℕ} (c fc neff d xf xCenter : ℝ)
    (π : Fin N → Fin N) (x : Fin N → ℝ) (xTilde : Fin M → ℝ) {k : ℕ} (hk : k < N) :
    totalIncrementalGain
      (fun m ↦ cumulativeApproxChannel c fc neff d xf xCenter π x (xTilde m) k)
      (fun m ↦ approxPathLoss c fc d xCenter (xTilde m))
      (fun m ↦ channelPhaseDelay c fc neff d xf (x (π ⟨k, hk⟩)) (xTilde m)) =
      ∑ m : Fin M, ‖cumulativeApproxChannel c fc neff d xf xCenter π x (xTilde m) (k + 1)‖ ^ 2 :=
  Finset.sum_congr rfl fun m _ ↦
    perAntennaGain_cumulativeApproxChannel c fc neff d xf xCenter π x (xTilde m) hk

private lemma d_le_dist_paPoint_uePoint (d y xTildeM : ℝ) :
    d ≤ dist (paPoint y) (uePoint xTildeM d) :=
  dist_paPoint_uePoint y xTildeM d ▸
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (xTildeM - y)])

private lemma norm_channelCoeff_le_div_d {d : ℝ} (hd : 0 < d) (c fc neff xf y xTildeM : ℝ) :
    ‖channelCoeff c fc neff d xf y xTildeM‖ ≤ Real.sqrt (pathLossConst c fc) / d :=
  norm_channelCoeff c fc neff d xf y xTildeM ▸ div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
    hd (d_le_dist_paPoint_uePoint d y xTildeM)

/-- Per-antenna Eq. (11) amplitude approximation error between the exact channel coefficient
`channelCoeff` at `y` and its central-PA path-loss approximation around `xCenter`. -/
theorem norm_channelCoeff_sub_approx_le {c fc d : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d)
    (neff xf xCenter y xTildeM : ℝ) :
    ‖channelCoeff c fc neff d xf y xTildeM -
      (approxPathLoss c fc d xCenter xTildeM : ℂ) *
        Complex.exp (-Complex.I * (channelPhaseDelay c fc neff d xf y xTildeM : ℂ))‖ ≤
      Real.sqrt (pathLossConst c fc) * |y - xCenter| / d ^ 2 := by
  have hη : 0 ≤ Real.sqrt (pathLossConst c fc) :=
    (Real.sqrt_pos.mpr (pathLossConst_pos hc hfc)).le
  set r₁ := dist (paPoint y) (uePoint xTildeM d)
  set r₀ := dist (paPoint xCenter) (uePoint xTildeM d)
  have hr₁ : d ≤ r₁ := d_le_dist_paPoint_uePoint d y xTildeM
  have hr₀ : d ≤ r₀ := d_le_dist_paPoint_uePoint d xCenter xTildeM
  have hr₁_ne : r₁ ≠ 0 := (hd.trans_le hr₁).ne'; have hr₀_ne : r₀ ≠ 0 := (hd.trans_le hr₀).ne'
  have hexp : ‖Complex.exp (-Complex.I * (channelPhaseDelay c fc neff d xf y xTildeM : ℂ))‖ = 1 :=
    by simp [Complex.norm_exp]
  rw [channelCoeff_def, ← sub_mul, ← Complex.ofReal_sub, norm_mul, hexp, mul_one,
    Complex.norm_real, Real.norm_eq_abs,
    show approxPathLoss c fc d xCenter xTildeM = Real.sqrt (pathLossConst c fc) / r₀ by
      rw [approxPathLoss_eq_norm_channelCoeff c fc neff d xf xCenter xTildeM, norm_channelCoeff],
    show Real.sqrt (pathLossConst c fc) / r₁ - Real.sqrt (pathLossConst c fc) / r₀ =
      Real.sqrt (pathLossConst c fc) * ((r₀ - r₁) / (r₁ * r₀)) by field_simp,
    abs_mul, abs_of_nonneg hη, abs_div, abs_of_pos (mul_pos (hd.trans_le hr₁) (hd.trans_le hr₀))]
  have hdist_pa : dist (paPoint xCenter) (paPoint y) = |y - xCenter| := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [paPoint_apply, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs, abs_sub_comm]
  have hdiff_le : |r₀ - r₁| ≤ |y - xCenter| :=
    hdist_pa ▸ abs_dist_sub_le (paPoint xCenter) (paPoint y) (uePoint xTildeM d)
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left
    (div_le_div₀ (abs_nonneg _) hdiff_le (sq_pos_of_pos hd) (by nlinarith)) hη

/-- Partial-sum Eq. (11) error bound comparing the first `k` exact `channelCoeff` terms along
order `π` with `cumulativeApproxChannel`. -/
theorem norm_partialChannel_sub_cumulativeApproxChannel_le {N : ℕ} {c fc d : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d) (neff xf xCenter : ℝ)
    (π : Fin N → Fin N) (x : Fin N → ℝ) (xTildeM : ℝ) (k : ℕ) :
    ‖(∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k),
        channelCoeff c fc neff d xf (x (π i)) xTildeM) -
      cumulativeApproxChannel c fc neff d xf xCenter π x xTildeM k‖ ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k),
        Real.sqrt (pathLossConst c fc) * |x (π i) - xCenter| / d ^ 2 := by
  unfold cumulativeApproxChannel; rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ norm_channelCoeff_sub_approx_le hc hfc hd neff xf xCenter _ _)

/-- Full-array Eq. (11) channel approximation bound comparing exact `aggregatedChannel` against
`cumulativeApproxChannel ... N` for any permutation `π : Equiv.Perm (Fin N)`. -/
theorem norm_aggregatedChannel_sub_cumulativeApproxChannel_le {N M : ℕ} {c fc d : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d) (neff xf xCenter : ℝ)
    (π : Equiv.Perm (Fin N)) (x : Fin N → ℝ) (xTilde : Fin M → ℝ) (m : Fin M) :
    ‖aggregatedChannel c fc neff d xf x xTilde m -
      cumulativeApproxChannel c fc neff d xf xCenter π x (xTilde m) N‖ ≤
      ∑ n : Fin N, Real.sqrt (pathLossConst c fc) * |x n - xCenter| / d ^ 2 := by
  have hpart := norm_partialChannel_sub_cumulativeApproxChannel_le hc hfc hd neff xf xCenter
    π x (xTilde m) N
  rw [Finset.filter_true_of_mem fun i _ ↦ i.2,
    Equiv.sum_comp π (fun n ↦ channelCoeff c fc neff d xf (x n) (xTilde m)),
    Equiv.sum_comp π (fun n ↦ Real.sqrt (pathLossConst c fc) * |x n - xCenter| / d ^ 2)] at hpart
  exact hpart

/-- Uniform PA-spread Eq. (11) bound when every pinching antenna satisfies
`|x n - xCenter| ≤ R`. -/
theorem norm_aggregatedChannel_sub_cumulativeApproxChannel_le_of_spread {N M : ℕ}
    {c fc d R : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d) (neff xf xCenter : ℝ)
    (π : Equiv.Perm (Fin N)) (x : Fin N → ℝ) (xTilde : Fin M → ℝ)
    (hSpread : ∀ n : Fin N, |x n - xCenter| ≤ R) (m : Fin M) :
    ‖aggregatedChannel c fc neff d xf x xTilde m -
      cumulativeApproxChannel c fc neff d xf xCenter π x (xTilde m) N‖ ≤
      (N : ℝ) * (Real.sqrt (pathLossConst c fc) * R / d ^ 2) :=
  (norm_aggregatedChannel_sub_cumulativeApproxChannel_le hc hfc hd neff xf xCenter
    π x xTilde m).trans <| by
      simpa using Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hSpread n) (Real.sqrt_nonneg (pathLossConst c fc)))
        (sq_nonneg d)

/-- Quantitative squared-norm error bound between exact `channelNormSq` and the Eq. (11)
path-loss-approximated channel norm squared at step `N`. -/
theorem abs_channelNormSq_sub_sum_norm_cumulativeApproxChannel_sq_le {N M : ℕ}
    {c fc d : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d) (neff xf xCenter : ℝ)
    (π : Equiv.Perm (Fin N)) (x : Fin N → ℝ) (xTilde : Fin M → ℝ) :
    |channelNormSq c fc neff d xf x xTilde -
      ∑ m : Fin M, ‖cumulativeApproxChannel c fc neff d xf xCenter π x (xTilde m) N‖ ^ 2| ≤
      (M : ℝ) * (2 * (N : ℝ) * Real.sqrt (pathLossConst c fc) / d) *
        (∑ n : Fin N, Real.sqrt (pathLossConst c fc) * |x n - xCenter| / d ^ 2) := by
  rw [channelNormSq_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ m : Fin M,
      |‖aggregatedChannel c fc neff d xf x xTilde m‖ ^ 2 -
        ‖cumulativeApproxChannel c fc neff d xf xCenter π x (xTilde m) N‖ ^ 2| ≤
        (2 * (N : ℝ) * Real.sqrt (pathLossConst c fc) / d) *
          (∑ n : Fin N, Real.sqrt (pathLossConst c fc) * |x n - xCenter| / d ^ 2) := by
    intro m
    set hE := aggregatedChannel c fc neff d xf x xTilde m
    set hA := cumulativeApproxChannel c fc neff d xf xCenter π x (xTilde m) N
    have h1 : ‖hE‖ ≤ (N : ℝ) * (Real.sqrt (pathLossConst c fc) / d) :=
      (norm_sum_le _ _).trans <| by
        simpa using Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦
          norm_channelCoeff_le_div_d hd c fc neff xf (x n) (xTilde m)
    have h2 : ‖hA‖ ≤ (N : ℝ) * (Real.sqrt (pathLossConst c fc) / d) := by
      rw [norm_cumulativeApproxChannel_eq]
      have hp : ‖∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < N),
          Complex.exp (-Complex.I *
            (channelPhaseDelay c fc neff d xf (x (π i)) (xTilde m) : ℂ))‖ ≤ (N : ℝ) :=
        (norm_sum_le _ _).trans <| by
          rw [Finset.filter_true_of_mem fun i _ ↦ i.2]; simp [Complex.norm_exp]
      exact (mul_le_mul ((approxPathLoss_eq_norm_channelCoeff c fc neff d xf xCenter
          (xTilde m)).symm ▸ norm_channelCoeff_le_div_d hd c fc neff xf xCenter (xTilde m))
        hp (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hdiff : |‖hE‖ - ‖hA‖| ≤
        ∑ n : Fin N, Real.sqrt (pathLossConst c fc) * |x n - xCenter| / d ^ 2 :=
      (abs_norm_sub_norm_le hE hA).trans
        (norm_aggregatedChannel_sub_cumulativeApproxChannel_le hc hfc hd neff xf xCenter π x
          xTilde m)
    rw [show ‖hE‖ ^ 2 - ‖hA‖ ^ 2 = (‖hE‖ - ‖hA‖) * (‖hE‖ + ‖hA‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    exact mul_le_mul ((add_le_add h1 h2).trans_eq (by ring)) hdiff (abs_nonneg _) (by positivity)
  simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using
    Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hterm m

/-- Uniform PA-spread error bound comparing `channelNormSq` with the squared norm of
`cumulativeApproxChannel` at step `N`. -/
theorem abs_channelNormSq_sub_sum_norm_cumulativeApproxChannel_sq_le_of_spread {N M : ℕ}
    {c fc d R : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d) (neff xf xCenter : ℝ)
    (π : Equiv.Perm (Fin N)) (x : Fin N → ℝ) (xTilde : Fin M → ℝ)
    (hSpread : ∀ n : Fin N, |x n - xCenter| ≤ R) :
    |channelNormSq c fc neff d xf x xTilde -
      ∑ m : Fin M, ‖cumulativeApproxChannel c fc neff d xf xCenter π x (xTilde m) N‖ ^ 2| ≤
      2 * (M : ℝ) * (N : ℝ) ^ 2 * pathLossConst c fc * R / d ^ 3 := by
  have hsum : ∑ n : Fin N, Real.sqrt (pathLossConst c fc) * |x n - xCenter| / d ^ 2 ≤
      (N : ℝ) * (Real.sqrt (pathLossConst c fc) * R / d ^ 2) := by
    simpa using Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hSpread n) (Real.sqrt_nonneg (pathLossConst c fc)))
      (sq_nonneg d)
  refine (abs_channelNormSq_sub_sum_norm_cumulativeApproxChannel_sq_le hc hfc hd neff xf xCenter
    π x xTilde).trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  calc (M : ℝ) * (2 * (N : ℝ) * Real.sqrt (pathLossConst c fc) / d) *
        ((N : ℝ) * (Real.sqrt (pathLossConst c fc) * R / d ^ 2))
    _ = 2 * (M : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (pathLossConst c fc) ^ 2 * R / d ^ 3 := by ring
    _ = _ := by rw [Real.sq_sqrt (pathLossConst_nonneg c fc)]

/-- Direct approximation bound connecting `channelNormSq` to the final-step `totalIncrementalGain`
(`k = N - 1`, `0 < N`) under uniform PA spread `|x n - xCenter| ≤ R`. -/
theorem abs_channelNormSq_sub_totalIncrementalGain_le_of_spread {N M : ℕ} (hN : 0 < N)
    {c fc d R : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d) (neff xf xCenter : ℝ)
    (π : Equiv.Perm (Fin N)) (x : Fin N → ℝ) (xTilde : Fin M → ℝ)
    (hSpread : ∀ n : Fin N, |x n - xCenter| ≤ R) :
    |channelNormSq c fc neff d xf x xTilde -
      totalIncrementalGain
        (fun m ↦ cumulativeApproxChannel c fc neff d xf xCenter π x (xTilde m) (N - 1))
        (fun m ↦ approxPathLoss c fc d xCenter (xTilde m))
        (fun m ↦ channelPhaseDelay c fc neff d xf
          (x (π ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)) (xTilde m))| ≤
      2 * (M : ℝ) * (N : ℝ) ^ 2 * pathLossConst c fc * R / d ^ 3 := by
  rw [totalIncrementalGain_cumulativeApproxChannel c fc neff d xf xCenter π x xTilde
    (Nat.sub_lt hN zero_lt_one), show N - 1 + 1 = N by omega]
  exact abs_channelNormSq_sub_sum_norm_cumulativeApproxChannel_sq_le_of_spread hc hfc hd neff xf
    xCenter π x xTilde hSpread

/-! ### Phase Wrapping, Law of Cosines, and Phase-Alignment Condition -/

/-- Principal-period representative `Θ mod 2π` in `[0, 2π)`. -/
noncomputable def wrapTwoPi (Θ : ℝ) : ℝ := Θ - 2 * Real.pi * ↑⌊Θ / (2 * Real.pi)⌋

/-- Definitional unfolding of `wrapTwoPi`. -/
theorem wrapTwoPi_def (Θ : ℝ) : wrapTwoPi Θ = Θ - 2 * Real.pi * ↑⌊Θ / (2 * Real.pi)⌋ := rfl

/-- Nonnegativity of `wrapTwoPi Θ`. -/
theorem wrapTwoPi_nonneg (Θ : ℝ) : 0 ≤ wrapTwoPi Θ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hm := (mul_le_mul_iff_of_pos_left h2pi).mpr (Int.floor_le (Θ / (2 * Real.pi)))
  rw [mul_div_cancel₀ _ h2pi.ne'] at hm; unfold wrapTwoPi; linarith

/-- Strict upper bound `wrapTwoPi Θ < 2π`. -/
theorem wrapTwoPi_lt (Θ : ℝ) : wrapTwoPi Θ < 2 * Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hm := (mul_lt_mul_iff_of_pos_left h2pi).mpr (Int.lt_floor_add_one (Θ / (2 * Real.pi)))
  rw [mul_div_cancel₀ _ h2pi.ne'] at hm; unfold wrapTwoPi; linarith

/-- `Θ` and `wrapTwoPi Θ` differ by an integer multiple of `2π`. -/
theorem exists_int_sub_wrapTwoPi (Θ : ℝ) :
    ∃ z : ℤ, Θ - wrapTwoPi Θ = 2 * (z : ℝ) * Real.pi :=
  ⟨⌊Θ / (2 * Real.pi)⌋, by unfold wrapTwoPi; ring⟩

/-- Congruence modulo `2π` with `Θ` is equivalent to congruence modulo `2π` with
`wrapTwoPi Θ`. -/
theorem exists_int_sub_iff_wrapTwoPi (Θ θ : ℝ) :
    (∃ z : ℤ, θ - Θ = 2 * (z : ℝ) * Real.pi) ↔
      (∃ z : ℤ, θ - wrapTwoPi Θ = 2 * (z : ℝ) * Real.pi) :=
  let ⟨z₀, hz₀⟩ := exists_int_sub_wrapTwoPi Θ
  ⟨fun ⟨z, hz⟩ ↦ ⟨z + z₀, by push_cast; linarith⟩,
   fun ⟨z, hz⟩ ↦ ⟨z - z₀, by push_cast; linarith⟩⟩

/-- Polar representation of an arbitrary complex number `z` in the negative-exponent convention
`‖z‖ * exp(-j Θ)` with `Θ ∈ [0, 2π)`. -/
theorem exists_polar_neg_I (z : ℂ) :
    ∃ Θ : ℝ, 0 ≤ Θ ∧ Θ < 2 * Real.pi ∧
      z = (‖z‖ : ℂ) * Complex.exp (-Complex.I * (Θ : ℂ)) := by
  refine ⟨wrapTwoPi (-Complex.arg z), wrapTwoPi_nonneg _, wrapTwoPi_lt _, ?_⟩
  have harg : -Complex.I * (wrapTwoPi (-Complex.arg z) : ℂ) =
      Complex.arg z * Complex.I +
        ((⌊-Complex.arg z / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    unfold wrapTwoPi; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.norm_mul_exp_arg_mul_I]

/-- Law of cosines expansion for the squared modulus of `incrementalChannel`. -/
theorem norm_incrementalChannel_sq_eq (κ l Θ θ : ℝ) :
    ‖incrementalChannel ((κ : ℂ) * Complex.exp (-Complex.I * (Θ : ℂ))) l θ‖ ^ 2 =
      κ ^ 2 + l ^ 2 + 2 * κ * l * Real.cos (θ - Θ) := by
  have hfactor : incrementalChannel ((κ : ℂ) * Complex.exp (-Complex.I * (Θ : ℂ))) l θ =
      Complex.exp (-Complex.I * (Θ : ℂ)) *
        ((κ : ℂ) + (l : ℂ) * Complex.exp (-Complex.I * ((θ - Θ : ℝ) : ℂ))) := by
    unfold incrementalChannel
    rw [show -Complex.I * (θ : ℂ) = -Complex.I * (Θ : ℂ) + -Complex.I * ((θ - Θ : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_add]; ring
  have hw_eq : (κ : ℂ) + (l : ℂ) * Complex.exp (-Complex.I * ((θ - Θ : ℝ) : ℂ)) =
      ((κ + l * Real.cos (θ - Θ) : ℝ) : ℂ) + ((-(l * Real.sin (θ - Θ)) : ℝ) : ℂ) * Complex.I := by
    rw [show -Complex.I * ((θ - Θ : ℝ) : ℂ) = ((-(θ - Θ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hnorm_unit : ‖Complex.exp (-Complex.I * (Θ : ℂ))‖ = 1 := by simp [Complex.norm_exp]
  rw [hfactor, norm_mul, hnorm_unit, one_mul, hw_eq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add_mul_I]
  linear_combination l ^ 2 * Real.cos_sq_add_sin_sq (θ - Θ)

/-- Coherent upper bound `‖κ exp(-j Θ) + l exp(-j θ)‖² ≤ (κ + l)²` for `0 ≤ κ` and `0 ≤ l`. -/
theorem norm_incrementalChannel_sq_le {κ l : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ l) (Θ θ : ℝ) :
    ‖incrementalChannel ((κ : ℂ) * Complex.exp (-Complex.I * (Θ : ℂ))) l θ‖ ^ 2 ≤
      (κ + l) ^ 2 := by
  rw [norm_incrementalChannel_sq_eq]; nlinarith [Real.cos_le_one (θ - Θ), mul_nonneg hκ hl]

/-- Necessary and sufficient phase-alignment condition for achieving `(κ + l)²`
(`0 < κ, 0 < l`). -/
theorem norm_incrementalChannel_sq_eq_max_iff {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) (Θ θ : ℝ) :
    ‖incrementalChannel ((κ : ℂ) * Complex.exp (-Complex.I * (Θ : ℂ))) l θ‖ ^ 2 =
      (κ + l) ^ 2 ↔ ∃ z : ℤ, θ - Θ = 2 * (z : ℝ) * Real.pi := by
  rw [norm_incrementalChannel_sq_eq]
  have hkl : 2 * κ * l ≠ 0 := by positivity
  rw [show (κ ^ 2 + l ^ 2 + 2 * κ * l * Real.cos (θ - Θ) = (κ + l) ^ 2) ↔
      Real.cos (θ - Θ) = 1 by
    rw [← sub_eq_zero, show κ ^ 2 + l ^ 2 + 2 * κ * l * Real.cos (θ - Θ) - (κ + l) ^ 2 =
      2 * κ * l * (Real.cos (θ - Θ) - 1) by ring, mul_eq_zero, or_iff_right hkl, sub_eq_zero],
    Real.cos_eq_one_iff]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by linarith⟩, fun ⟨z, hz⟩ ↦ ⟨z, by linarith⟩⟩

/-- Wrapped form of the phase-alignment condition using `wrapTwoPi Θ`. -/
theorem norm_incrementalChannel_sq_eq_max_wrapTwoPi_iff {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l)
    (Θ θ : ℝ) :
    ‖incrementalChannel ((κ : ℂ) * Complex.exp (-Complex.I * (Θ : ℂ))) l θ‖ ^ 2 =
      (κ + l) ^ 2 ↔ ∃ z : ℤ, θ - wrapTwoPi Θ = 2 * (z : ℝ) * Real.pi :=
  (norm_incrementalChannel_sq_eq_max_iff hκ hl Θ θ).trans (exists_int_sub_iff_wrapTwoPi Θ θ)

/-- Quadratic bound on per-antenna gain loss in terms of phase misalignment from `Θ + 2 z π`. -/
theorem perAntennaGain_sub_max_le {κ l : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ l) (Θ θ : ℝ) (z : ℤ) :
    (κ + l) ^ 2 - perAntennaGain ((κ : ℂ) * Complex.exp (-Complex.I * (Θ : ℂ))) l θ ≤
      κ * l * (θ - (Θ + 2 * (z : ℝ) * Real.pi)) ^ 2 := by
  unfold perAntennaGain; rw [norm_incrementalChannel_sq_eq]
  set φ : ℝ := θ - (Θ + 2 * (z : ℝ) * Real.pi)
  have hcos : Real.cos (θ - Θ) = Real.cos φ := by
    rw [show θ - Θ = φ + (z : ℝ) * (2 * Real.pi) by dsimp [φ]; ring,
      Real.cos_add_int_mul_two_pi]
  have hhalf : 1 - Real.cos φ = 2 * Real.sin (φ / 2) ^ 2 := by
    have hsq := Real.sin_sq_eq_half_sub (φ / 2)
    rw [mul_div_cancel₀ φ two_ne_zero] at hsq; linarith
  have hsin_le : Real.sin (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (φ / 2)), ← sq_abs (φ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := φ / 2)) 2
  have hkl : 0 ≤ κ * l := mul_nonneg hκ hl
  rw [hcos, show (κ + l) ^ 2 - (κ ^ 2 + l ^ 2 + 2 * κ * l * Real.cos φ) =
      2 * (κ * l) * (1 - Real.cos φ) by ring, hhalf]
  nlinarith

/-! ### Feasible Region Boundaries and Spacing Preservation -/

/-- Neighbor-aware feasible-region boundary `x_n^s` for deploying pinching antenna `n`:
`xPrev + λ / 2` to the right of `centerIndex N`, and `xPrev - λ / 2` to the left. -/
noncomputable def refBoundary (lam : ℝ) (N : ℕ) (xPrev : ℝ) (n : Fin N) : ℝ :=
  if centerIndex N < n.1 then xPrev + lam / 2 else xPrev - lam / 2

/-- Definitional unfolding of `refBoundary`. -/
theorem refBoundary_def (lam : ℝ) (N : ℕ) (xPrev : ℝ) (n : Fin N) :
    refBoundary lam N xPrev n =
      if centerIndex N < n.1 then xPrev + lam / 2 else xPrev - lam / 2 := rfl

/-- Simplification of `refBoundary` to the right of the center index. -/
theorem refBoundary_of_gt_centerIndex {lam : ℝ} {N : ℕ} (xPrev : ℝ) {n : Fin N}
    (hgt : centerIndex N < n.1) : refBoundary lam N xPrev n = xPrev + lam / 2 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hgt h

/-- Simplification of `refBoundary` to the left of the center index. -/
theorem refBoundary_of_lt_centerIndex {lam : ℝ} {N : ℕ} (xPrev : ℝ) {n : Fin N}
    (hlt : n.1 < centerIndex N) : refBoundary lam N xPrev n = xPrev - lam / 2 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le)

/-- Any index strictly below `centerIndex N` has a valid successor `n.1 + 1 < N`. -/
lemma succ_lt_of_lt_centerIndex {N : ℕ} {n : Fin N} (hlt : n.1 < centerIndex N) :
    n.1 + 1 < N := by
  have hn := n.2; have hc : centerIndex N = (N - 1) / 2 := rfl; omega

private lemma exists_pos_step_placementOrder {N : ℕ} (m : Fin N) (hm : m.1 ≠ centerIndex N) :
    ∃ k : Fin N, 0 < k.1 ∧ placementOrder N k = m := by
  have hN : 0 < N := Nat.zero_lt_of_lt m.2
  refine ⟨(placementOrderPerm N).symm m, ?_, ?_⟩
  · by_contra hk0
    have h0 := placementOrder_zero N hN
    rw [← show (placementOrderPerm N).symm m = ⟨0, hN⟩ from
        Fin.ext (Nat.eq_zero_of_not_pos hk0), ← placementOrderPerm_apply,
      (placementOrderPerm N).apply_symm_apply] at h0
    exact hm h0
  · rw [← placementOrderPerm_apply]; exact (placementOrderPerm N).apply_symm_apply m

private lemma spacing_rel_of_step_bounds {N : ℕ} (lam : ℝ) (x : Fin N → ℝ)
    (R : ℝ → ℝ → Prop)
    (hR_gt : ∀ a b : ℝ, R (a + lam / 2) b → R (lam / 2) (b - a))
    (hR_lt : ∀ a b : ℝ, R a (b - lam / 2) → R (lam / 2) (b - a))
    (hStep : ∀ (k : Fin N), 0 < k.1 →
      let n := placementOrder N k
      (centerIndex N < n.1 → R (refBoundary lam N (x ⟨n.1 - 1, by omega⟩) n) (x n)) ∧
      (∀ (hlt : n.1 < centerIndex N),
        R (x n) (refBoundary lam N (x ⟨n.1 + 1, succ_lt_of_lt_centerIndex hlt⟩) n))) :
    ∀ (i : ℕ) (hi : i + 1 < N), R (lam / 2) (x ⟨i + 1, hi⟩ - x ⟨i, Nat.lt_of_succ_lt hi⟩) := by
  intro i hi
  by_cases hci : centerIndex N ≤ i
  · obtain ⟨k, hk_pos, hk_eq⟩ := exists_pos_step_placementOrder ⟨i + 1, hi⟩ (by dsimp; omega)
    have hval : (placementOrder N k).1 = i + 1 := congr_arg Fin.val hk_eq
    have hb := (hStep k hk_pos).1 (by omega)
    rw [refBoundary_of_gt_centerIndex _ (by omega), congr_arg x (Fin.ext (by dsimp only; omega) :
        (⟨(placementOrder N k).1 - 1, by omega⟩ : Fin N) = ⟨i, Nat.lt_of_succ_lt hi⟩),
      congr_arg x hk_eq] at hb
    exact hR_gt _ _ hb
  · push Not at hci
    obtain ⟨k, hk_pos, hk_eq⟩ :=
      exists_pos_step_placementOrder ⟨i, Nat.lt_of_succ_lt hi⟩ (by dsimp; omega)
    have hval : (placementOrder N k).1 = i := congr_arg Fin.val hk_eq
    have hb := (hStep k hk_pos).2 (by omega)
    rw [refBoundary_of_lt_centerIndex _ (by omega), congr_arg x (Fin.ext (by dsimp only; omega) :
        (⟨(placementOrder N k).1 + 1, succ_lt_of_lt_centerIndex (by omega)⟩ : Fin N) =
          ⟨i + 1, hi⟩), congr_arg x hk_eq] at hb
    exact hR_lt _ _ hb

/-- If every antenna placed after step `0` respects the inward neighbor-aware boundary
`refBoundary`, then adjacent pinching antennas satisfy `x_{i+1} - x_i ≥ λ / 2`. -/
theorem spacing_of_step_bounds {N : ℕ} (lam : ℝ) (x : Fin N → ℝ)
    (hStep : ∀ (k : Fin N), 0 < k.1 →
      let n := placementOrder N k
      (centerIndex N < n.1 → refBoundary lam N (x ⟨n.1 - 1, by omega⟩) n ≤ x n) ∧
      (∀ (hlt : n.1 < centerIndex N),
        x n ≤ refBoundary lam N (x ⟨n.1 + 1, succ_lt_of_lt_centerIndex hlt⟩) n)) :
    ∀ (i : ℕ) (hi : i + 1 < N), lam / 2 ≤ x ⟨i + 1, hi⟩ - x ⟨i, Nat.lt_of_succ_lt hi⟩ :=
  spacing_rel_of_step_bounds lam x (· ≤ ·) (fun _ _ h ↦ by linarith) (fun _ _ h ↦ by linarith)
    hStep

/-- Strict spacing variant of `spacing_of_step_bounds` when each sequential step strictly clears
its inward neighbor boundary. -/
theorem strict_spacing_of_step_bounds {N : ℕ} (lam : ℝ) (x : Fin N → ℝ)
    (hStep : ∀ (k : Fin N), 0 < k.1 →
      let n := placementOrder N k
      (centerIndex N < n.1 → refBoundary lam N (x ⟨n.1 - 1, by omega⟩) n < x n) ∧
      (∀ (hlt : n.1 < centerIndex N),
        x n < refBoundary lam N (x ⟨n.1 + 1, succ_lt_of_lt_centerIndex hlt⟩) n)) :
    ∀ (i : ℕ) (hi : i + 1 < N), lam / 2 < x ⟨i + 1, hi⟩ - x ⟨i, Nat.lt_of_succ_lt hi⟩ :=
  spacing_rel_of_step_bounds lam x (· < ·) (fun _ _ h ↦ by linarith) (fun _ _ h ↦ by linarith)
    hStep

/-- Full feasibility `IsFeasiblePlacement` from inward neighbor step bounds and waveguide endpoint
bounds `[xf, xe]`. -/
theorem isFeasiblePlacement_of_step_bounds {N : ℕ} (lam xf xe : ℝ) (x : Fin N → ℝ)
    (hStep : ∀ (k : Fin N), 0 < k.1 →
      let n := placementOrder N k
      (centerIndex N < n.1 → refBoundary lam N (x ⟨n.1 - 1, by omega⟩) n ≤ x n) ∧
      (∀ (hlt : n.1 < centerIndex N),
        x n ≤ refBoundary lam N (x ⟨n.1 + 1, succ_lt_of_lt_centerIndex hlt⟩) n))
    (hBox : ∀ n : Fin N, xf ≤ x n ∧ x n ≤ xe) :
    IsFeasiblePlacement lam xf xe x := ⟨spacing_of_step_bounds lam x hStep, hBox⟩

/-- Literal single-neighbor boundary formula `x_{n-1} + sgn(n - N / 2) * (λ / 2)`. -/
noncomputable def literalRefBoundary (lam : ℝ) (N : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  x (n - 1) +
    (if (N : ℝ) / 2 < (n : ℝ) then 1 else if (n : ℝ) < (N : ℝ) / 2 then -1 else 0) * (lam / 2)

/-- Definitional unfolding of `literalRefBoundary`. -/
theorem literalRefBoundary_def (lam : ℝ) (N : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    literalRefBoundary lam N x n = x (n - 1) + (if (N : ℝ) / 2 < (n : ℝ) then 1 else
      if (n : ℝ) < (N : ℝ) / 2 then -1 else 0) * (lam / 2) := rfl

/-- Counterexample for `N = 6` and `n = 2`: imposing `x 2 ≤ literalRefBoundary lam 6 x 2` yields
`x 2 ≤ x 1 - λ / 2`, which violates `λ / 2 ≤ x 2 - x 1` whenever `0 < lam`. -/
theorem literalRefBoundary_violates_spacing {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ℝ)
    (hx : x 2 ≤ literalRefBoundary lam 6 x 2) : x 2 - x 1 < lam / 2 := by
  unfold literalRefBoundary at hx; norm_num at hx; linarith

/-- Even at equality `x 2 = literalRefBoundary lam 6 x 2` (for `N = 6`, `0 < lam`), the spacing
constraint `λ / 2 ≤ x 2 - x 1` fails. -/
theorem literalRefBoundary_violates_spacing_at_eq {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ℝ)
    (hx : x 2 = literalRefBoundary lam 6 x 2) : ¬ (lam / 2 ≤ x 2 - x 1) := by
  have := literalRefBoundary_violates_spacing hlam x hx.le; linarith

/-! ### Phase Derivatives, Taylor Approximation, and Candidate Positions -/

/-- Exact first derivative `θ'_{m,n}(x)` of `channelPhaseDelay` wrt PA position `x`. -/
noncomputable def phaseDerivExact (c fc neff d x xTildeM : ℝ) : ℝ :=
  (2 * Real.pi / freeSpaceWavelength c fc) *
      ((x - xTildeM) / dist (paPoint x) (uePoint xTildeM d)) +
    (2 * Real.pi / guidedWavelength c fc neff)

/-- Small-lateral-offset approximation of the phase derivative evaluated at `xRef`, replacing
`dist (paPoint xRef) (uePoint xTildeM d)` with `d`. -/
noncomputable def phaseDerivApprox (c fc neff d xRef xTildeM : ℝ) : ℝ :=
  (2 * Real.pi / freeSpaceWavelength c fc) * ((xRef - xTildeM) / d) +
    (2 * Real.pi / guidedWavelength c fc neff)

/-- Exact second derivative `θ''_{m,n}(x)` of `channelPhaseDelay` with respect to `x`. -/
noncomputable def phaseSecondDeriv (c fc d x xTildeM : ℝ) : ℝ :=
  (2 * Real.pi / freeSpaceWavelength c fc) * (d ^ 2 / dist (paPoint x) (uePoint xTildeM d) ^ 3)

private lemma hasDerivAt_planar_dist {d : ℝ} (hd : 0 < d) (xTildeM x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt ((xTildeM - y) ^ 2 + d ^ 2))
      ((x - xTildeM) / Real.sqrt ((xTildeM - x) ^ 2 + d ^ 2)) x := by
  have hrad : HasDerivAt (fun y : ℝ ↦ (xTildeM - y) ^ 2 + d ^ 2)
      (2 * (xTildeM - x) ^ 1 * (-1)) x :=
    (((by simpa using (hasDerivAt_id x).const_sub xTildeM :
      HasDerivAt (fun y : ℝ ↦ xTildeM - y) (-1) x).pow 2).add_const (d ^ 2))
  have hsqrt_ne : Real.sqrt ((xTildeM - x) ^ 2 + d ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  refine (hrad.sqrt (by positivity)).congr_deriv ?_; field_simp; ring

/-- Differentiability of `channelPhaseDelay` in `x` with derivative `phaseDerivExact`. -/
theorem hasDerivAt_channelPhaseDelay (c fc neff d xf xTildeM : ℝ)
    (hc : 0 < c) (hfc : 0 < fc) (hneff : 0 < neff) (hd : 0 < d) (x : ℝ) :
    HasDerivAt (fun y ↦ channelPhaseDelay c fc neff d xf y xTildeM)
      (phaseDerivExact c fc neff d x xTildeM) x := by
  have hlam : freeSpaceWavelength c fc ≠ 0 := (freeSpaceWavelength_pos hc hfc).ne'
  have hneff_ne : neff ≠ 0 := hneff.ne'
  have heq : (fun y ↦ channelPhaseDelay c fc neff d xf y xTildeM) =
      fun y ↦ (2 * Real.pi / freeSpaceWavelength c fc) *
        (Real.sqrt ((xTildeM - y) ^ 2 + d ^ 2) + neff * (y - xf)) := by
    ext y; rw [channelPhaseDelay_eq_sqrt, guidedWavelength_def]; field_simp
  rw [heq]
  have h1 := ((hasDerivAt_planar_dist hd xTildeM x).add
    (((hasDerivAt_id x).sub_const xf).const_mul neff)).const_mul
    (2 * Real.pi / freeSpaceWavelength c fc)
  refine h1.congr_deriv ?_
  unfold phaseDerivExact; rw [guidedWavelength_def, dist_paPoint_uePoint]; field_simp

/-- Differentiability of `phaseDerivExact` in `x` with derivative `phaseSecondDeriv`. -/
theorem hasDerivAt_phaseDerivExact (c fc neff d xTildeM : ℝ)
    (hc : 0 < c) (hfc : 0 < fc) (hneff : 0 < neff) (hd : 0 < d) (x : ℝ) :
    HasDerivAt (fun y ↦ phaseDerivExact c fc neff d y xTildeM)
      (phaseSecondDeriv c fc d x xTildeM) x := by
  have hlam : freeSpaceWavelength c fc ≠ 0 := (freeSpaceWavelength_pos hc hfc).ne'
  have hneff_ne : neff ≠ 0 := hneff.ne'
  have heq : (fun y ↦ phaseDerivExact c fc neff d y xTildeM) =
      fun y ↦ (2 * Real.pi / freeSpaceWavelength c fc) *
        ((y - xTildeM) / Real.sqrt ((xTildeM - y) ^ 2 + d ^ 2) + neff) := by
    ext y; unfold phaseDerivExact; rw [guidedWavelength_def, dist_paPoint_uePoint]; field_simp
  rw [heq]
  have hden_ne : Real.sqrt ((xTildeM - x) ^ 2 + d ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hdiv := ((hasDerivAt_id x).sub_const xTildeM).div (hasDerivAt_planar_dist hd xTildeM x)
    hden_ne
  refine ((hdiv.add_const neff).const_mul (2 * Real.pi / freeSpaceWavelength c fc)).congr_deriv ?_
  unfold phaseSecondDeriv; rw [dist_paPoint_uePoint]
  have hsq : Real.sqrt ((xTildeM - x) ^ 2 + d ^ 2) ^ 2 = (xTildeM - x) ^ 2 + d ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hpow3 : Real.sqrt ((xTildeM - x) ^ 2 + d ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 hden_ne
  dsimp only [id]; field_simp; rw [hsq]; ring

/-- Strict positivity of `phaseDerivExact` whenever `0 < c`, `0 < fc`, `0 < d`, and `1 ≤ neff`. -/
theorem phaseDerivExact_pos {c fc neff d : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d)
    (hneff : 1 ≤ neff) (x xTildeM : ℝ) : 0 < phaseDerivExact c fc neff d x xTildeM := by
  unfold phaseDerivExact; rw [dist_paPoint_uePoint]
  have hlam := freeSpaceWavelength_pos hc hfc
  have hk0 : 0 < 2 * Real.pi / freeSpaceWavelength c fc := by positivity
  have hr : 0 < Real.sqrt ((xTildeM - x) ^ 2 + d ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs_lt : |x - xTildeM| < Real.sqrt ((xTildeM - x) ^ 2 + d ^ 2) :=
    Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos hd])
  have hquot : -1 < (x - xTildeM) / Real.sqrt ((xTildeM - x) ^ 2 + d ^ 2) := by
    rw [lt_div_iff₀ hr]; linarith [(neg_le_abs (x - xTildeM)).trans_lt habs_lt]
  have hneff_pos : 0 < neff := by linarith
  rw [show (2 * Real.pi / freeSpaceWavelength c fc) *
      ((x - xTildeM) / Real.sqrt ((xTildeM - x) ^ 2 + d ^ 2)) +
      (2 * Real.pi / guidedWavelength c fc neff) = (2 * Real.pi / freeSpaceWavelength c fc) *
      ((x - xTildeM) / Real.sqrt ((xTildeM - x) ^ 2 + d ^ 2) + neff) by
    rw [guidedWavelength_def]; field_simp]
  exact mul_pos hk0 (by linarith)

/-- Uniform upper bound on `|phaseDerivExact|` across all PA coordinates `x`. -/
theorem phaseDerivExact_abs_le {c fc neff d : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hneff : 0 < neff)
    (hd : 0 < d) (x xTildeM : ℝ) :
    |phaseDerivExact c fc neff d x xTildeM| ≤
      2 * Real.pi / freeSpaceWavelength c fc + 2 * Real.pi / guidedWavelength c fc neff := by
  unfold phaseDerivExact; rw [dist_paPoint_uePoint]
  have hlam := freeSpaceWavelength_pos hc hfc; have hlamg := guidedWavelength_pos hc hfc hneff
  have hk0 : 0 ≤ 2 * Real.pi / freeSpaceWavelength c fc := by positivity
  have hkg : 0 ≤ 2 * Real.pi / guidedWavelength c fc neff := by positivity
  have hr : 0 < Real.sqrt ((xTildeM - x) ^ 2 + d ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdiv_le : |(x - xTildeM) / Real.sqrt ((xTildeM - x) ^ 2 + d ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hr]; refine (div_le_one hr).mpr ?_
    exact Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt (by nlinarith [sq_nonneg d])
  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hk0, abs_of_nonneg hkg]; nlinarith)

/-- Positivity of `phaseDerivApprox` whenever `1 ≤ neff` and `|xRef - xTildeM| < d`. -/
theorem phaseDerivApprox_pos_of_abs_lt {c fc neff d : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d)
    (hneff : 1 ≤ neff) {xRef xTildeM : ℝ} (hNear : |xRef - xTildeM| < d) :
    0 < phaseDerivApprox c fc neff d xRef xTildeM := by
  unfold phaseDerivApprox
  have hlam := freeSpaceWavelength_pos hc hfc; have hneff_pos : 0 < neff := by linarith
  have hk0 : 0 < 2 * Real.pi / freeSpaceWavelength c fc := by positivity
  have hquot : -1 < (xRef - xTildeM) / d := by rw [lt_div_iff₀ hd]; linarith [(abs_lt.mp hNear).1]
  rw [show (2 * Real.pi / freeSpaceWavelength c fc) * ((xRef - xTildeM) / d) +
      (2 * Real.pi / guidedWavelength c fc neff) =
      (2 * Real.pi / freeSpaceWavelength c fc) * ((xRef - xTildeM) / d + neff) by
    rw [guidedWavelength_def]; field_simp]
  exact mul_pos hk0 (by linarith)

/-- Strict positivity of `phaseSecondDeriv` under positive physical parameters. -/
theorem phaseSecondDeriv_pos {c fc d : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d)
    (x xTildeM : ℝ) : 0 < phaseSecondDeriv c fc d x xTildeM := by
  unfold phaseSecondDeriv
  have := freeSpaceWavelength_pos hc hfc; have := dist_paPoint_uePoint_pos hd x xTildeM
  positivity

/-- Uniform upper bound `phaseSecondDeriv c fc d x xTildeM ≤ (2π / λ) / d`. -/
theorem phaseSecondDeriv_le {c fc d : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d)
    (x xTildeM : ℝ) :
    phaseSecondDeriv c fc d x xTildeM ≤ (2 * Real.pi / freeSpaceWavelength c fc) / d := by
  unfold phaseSecondDeriv; have hlam := freeSpaceWavelength_pos hc hfc
  have hk0 : 0 ≤ 2 * Real.pi / freeSpaceWavelength c fc := by positivity
  have hfrac := div_le_div_of_nonneg_left (sq_nonneg d) (pow_pos hd 3)
    (pow_le_pow_left₀ hd.le (d_le_dist_paPoint_uePoint d x xTildeM) 3)
  exact (mul_le_mul_of_nonneg_left hfrac hk0).trans_eq (by field_simp)

/-- First-order Taylor linearization `θ_s + θ' * (x - xRef)` of channel phase around `xRef`. -/
def linearizedPhase (θs θ' xRef x : ℝ) : ℝ := θs + θ' * (x - xRef)

/-- Quadratic Lagrange remainder bound for the first-order Taylor expansion of
`channelPhaseDelay` around `xRef`. -/
theorem channelPhaseDelay_taylor_bound {c fc neff d : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hneff : 0 < neff) (hd : 0 < d) (xf xRef x xTildeM : ℝ) :
    |channelPhaseDelay c fc neff d xf x xTildeM -
        linearizedPhase (channelPhaseDelay c fc neff d xf xRef xTildeM)
          (phaseDerivExact c fc neff d xRef xTildeM) xRef x| ≤
      (Real.pi / (freeSpaceWavelength c fc * d)) * (x - xRef) ^ 2 := by
  have hlam := freeSpaceWavelength_pos hc hfc
  rcases eq_or_ne xRef x with rfl | hx
  · simp [linearizedPhase]
  · let f : ℝ → ℝ := fun y ↦ channelPhaseDelay c fc neff d xf y xTildeM
    let f' : ℝ → ℝ := fun y ↦ phaseDerivExact c fc neff d y xTildeM
    have hf_deriv := hasDerivAt_channelPhaseDelay c fc neff d xf xTildeM hc hfc hneff hd
    have hf'_deriv := hasDerivAt_phaseDerivExact c fc neff d xTildeM hc hfc hneff hd
    have hrad_ne : ∀ y : ℝ, (xTildeM - y) ^ 2 + d ^ 2 ≠ 0 := fun y ↦ by positivity
    have hcd2 : ContDiff ℝ 2 f := by
      rw [show f = fun y ↦ (2 * Real.pi / freeSpaceWavelength c fc) *
          Real.sqrt ((xTildeM - y) ^ 2 + d ^ 2) + (2 * Real.pi / guidedWavelength c fc neff) *
          (y - xf) by ext y; exact channelPhaseDelay_eq_sqrt c fc neff d xf y xTildeM]
      fun_prop (disch := assumption)
    have hu := uniqueDiffOn_uIcc hx
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange hx
      (hcd2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffOn
      ((hcd2.contDiffOn.differentiableOn_iteratedDerivWithin
        (by norm_num : (1 : WithTop ℕ∞) < 2) hu).mono Set.Ioo_subset_Icc_self)
    have htaylor : taylorWithinEval f 1 (Set.uIcc xRef x) xRef x =
        linearizedPhase (f xRef) (f' xRef) xRef x := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
        iteratedDerivWithin_zero, Nat.factorial_one, pow_one, smul_eq_mul,
        iteratedDerivWithin_one]
      rw [(hf_deriv xRef).hasDerivWithinAt.derivWithin (hu xRef Set.left_mem_uIcc)]
      unfold linearizedPhase; ring
    have hiter2 :
        iteratedDerivWithin 2 f (Set.uIcc xRef x) ξ = phaseSecondDeriv c fc d ξ xTildeM := by
      rw [iteratedDerivWithin_succ]
      have h_sub : Set.uIoo xRef x ⊆ Set.uIcc xRef x := Set.Ioo_subset_Icc_self
      have h_ev : iteratedDerivWithin 1 f (Set.uIcc xRef x) =ᶠ[𝓝 ξ] f' := by
        filter_upwards [Ioo_mem_nhds hξ_mem.1 hξ_mem.2] with y hy
        rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds
          (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) h_sub), (hf_deriv y).deriv]
      exact ((hf'_deriv ξ).hasDerivWithinAt.congr_of_eventuallyEq
        (h_ev.filter_mono nhdsWithin_le_nhds) h_ev.self_of_nhds).derivWithin (hu ξ (h_sub hξ_mem))
    rw [htaylor, hiter2] at hξ_eq
    change |f x - linearizedPhase (f xRef) (f' xRef) xRef x| ≤ _
    rw [hξ_eq, show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial], abs_div, abs_mul,
      abs_of_pos (phaseSecondDeriv_pos hc hfc hd ξ xTildeM), abs_of_nonneg (sq_nonneg _),
      abs_of_pos two_pos]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (phaseSecondDeriv_le hc hfc hd ξ xTildeM) (sq_nonneg _)) two_pos.le).trans_eq
      (by field_simp)

/-- Cubic error bound between `phaseDerivExact` and `phaseDerivApprox` at `xRef`. -/
theorem abs_phaseDerivExact_sub_approx_le {c fc neff d : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hneff : 0 < neff) (hd : 0 < d) (xRef xTildeM : ℝ) :
    |phaseDerivExact c fc neff d xRef xTildeM - phaseDerivApprox c fc neff d xRef xTildeM| ≤
      (Real.pi / freeSpaceWavelength c fc) * (|xRef - xTildeM| ^ 3 / d ^ 3) := by
  unfold phaseDerivExact phaseDerivApprox; rw [dist_paPoint_uePoint]
  have hlam := freeSpaceWavelength_pos hc hfc; have hlamg := guidedWavelength_pos hc hfc hneff
  have hk0 : 0 ≤ 2 * Real.pi / freeSpaceWavelength c fc := by positivity
  set r := Real.sqrt ((xTildeM - xRef) ^ 2 + d ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hd_le_r : d ≤ r := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (xTildeM - xRef)])
  have hdiff_id : 1 / r - 1 / d = -((xRef - xTildeM) ^ 2 / (r * d * (r + d))) := by
    have hrd : r * d * (r + d) ≠ 0 := by positivity
    have hr_sq : r ^ 2 = (xTildeM - xRef) ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
    field_simp; linear_combination -hr_sq
  have hinv_le : |1 / r - 1 / d| ≤ |xRef - xTildeM| ^ 2 / (2 * d ^ 3) := by
    rw [hdiff_id, abs_neg, abs_of_nonneg (by positivity), sq_abs]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      ((show 2 * d ^ 3 = (d * d) * (2 * d) by ring) ▸ mul_le_mul
        (mul_le_mul_of_nonneg_right hd_le_r hd.le) (by linarith) (by positivity) (by positivity))
  rw [show ((2 * Real.pi / freeSpaceWavelength c fc) * ((xRef - xTildeM) / r) +
      (2 * Real.pi / guidedWavelength c fc neff)) - ((2 * Real.pi / freeSpaceWavelength c fc) *
      ((xRef - xTildeM) / d) + (2 * Real.pi / guidedWavelength c fc neff)) =
      (2 * Real.pi / freeSpaceWavelength c fc) * ((xRef - xTildeM) * (1 / r - 1 / d)) by
    field_simp; ring, abs_mul, abs_mul, abs_of_nonneg hk0]
  calc (2 * Real.pi / freeSpaceWavelength c fc) * (|xRef - xTildeM| * |1 / r - 1 / d|)
    ≤ (2 * Real.pi / freeSpaceWavelength c fc) *
        (|xRef - xTildeM| * (|xRef - xTildeM| ^ 2 / (2 * d ^ 3))) := by gcongr
    _ = (Real.pi / freeSpaceWavelength c fc) * (|xRef - xTildeM| ^ 3 / d ^ 3) := by field_simp

/-- Closed-form per-antenna candidate PA position solving the linearized phase-alignment
equation for integer index `z : ℤ`. -/
noncomputable def candidatePosition (θBar θs θ' xRef : ℝ) (z : ℤ) : ℝ :=
  (θBar + 2 * (z : ℝ) * Real.pi - θs) / θ' + xRef

/-- Definitional unfolding of `phaseDerivExact`. -/
theorem phaseDerivExact_def (c fc neff d x xTildeM : ℝ) :
    phaseDerivExact c fc neff d x xTildeM = (2 * Real.pi / freeSpaceWavelength c fc) *
      ((x - xTildeM) / dist (paPoint x) (uePoint xTildeM d)) +
      (2 * Real.pi / guidedWavelength c fc neff) := rfl

/-- Definitional unfolding of `phaseDerivApprox`. -/
theorem phaseDerivApprox_def (c fc neff d xRef xTildeM : ℝ) :
    phaseDerivApprox c fc neff d xRef xTildeM =
      (2 * Real.pi / freeSpaceWavelength c fc) * ((xRef - xTildeM) / d) +
        (2 * Real.pi / guidedWavelength c fc neff) := rfl

/-- Definitional unfolding of `phaseSecondDeriv`. -/
theorem phaseSecondDeriv_def (c fc d x xTildeM : ℝ) :
    phaseSecondDeriv c fc d x xTildeM = (2 * Real.pi / freeSpaceWavelength c fc) *
      (d ^ 2 / dist (paPoint x) (uePoint xTildeM d) ^ 3) := rfl

/-- Definitional unfolding of `linearizedPhase`. -/
theorem linearizedPhase_def (θs θ' xRef x : ℝ) :
    linearizedPhase θs θ' xRef x = θs + θ' * (x - xRef) := rfl

/-- Definitional unfolding of `candidatePosition`. -/
theorem candidatePosition_def (θBar θs θ' xRef : ℝ) (z : ℤ) :
    candidatePosition θBar θs θ' xRef z = (θBar + 2 * (z : ℝ) * Real.pi - θs) / θ' + xRef := rfl

/-- Shifting the integer phase-alignment index by `⌊θRaw / (2π)⌋` equates unwrapped and
`wrapTwoPi`-wrapped `candidatePosition` values. -/
theorem candidatePosition_eq_wrapTwoPi (θBar θRaw θ' xRef : ℝ) (z : ℤ) :
    candidatePosition θBar θRaw θ' xRef z =
      candidatePosition θBar (wrapTwoPi θRaw) θ' xRef (z - ⌊θRaw / (2 * Real.pi)⌋) := by
  unfold candidatePosition wrapTwoPi; push_cast; ring_nf

/-- `candidatePosition` solves the linearized phase-alignment equation
`linearizedPhase = θBar + 2 z π` whenever `θ' ≠ 0`. -/
theorem candidatePosition_solves_linearized (θBar θs θ' xRef : ℝ) (hθ' : θ' ≠ 0) (z : ℤ) :
    linearizedPhase θs θ' xRef (candidatePosition θBar θs θ' xRef z) =
      θBar + 2 * (z : ℝ) * Real.pi := by
  unfold linearizedPhase candidatePosition; rw [add_sub_cancel_right, mul_div_cancel₀ _ hθ']; ring

/-- Uniqueness of `candidatePosition` as the solution to the linearized phase-alignment equation
for a fixed integer `z : ℤ` when `θ' ≠ 0`. -/
theorem candidatePosition_unique_linearized (θBar θs θ' xRef : ℝ) (hθ' : θ' ≠ 0)
    (x : ℝ) (z : ℤ) :
    linearizedPhase θs θ' xRef x = θBar + 2 * (z : ℝ) * Real.pi ↔
      x = candidatePosition θBar θs θ' xRef z := by
  unfold linearizedPhase candidatePosition
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_sub_cancel_right, mul_div_cancel₀ _ hθ']; ring⟩
  have hdiv := (eq_div_iff hθ').mpr
    (by linarith : (x - xRef) * θ' = θBar + 2 * (z : ℝ) * Real.pi - θs)
  linarith

/-- Characterization of `xRef ≤ candidatePosition` for positive slope `0 < θ'`. -/
theorem candidatePosition_ge_ref_iff (θBar θs θ' xRef : ℝ) (hθ' : 0 < θ') (z : ℤ) :
    xRef ≤ candidatePosition θBar θs θ' xRef z ↔ θs ≤ θBar + 2 * (z : ℝ) * Real.pi := by
  unfold candidatePosition
  rw [← sub_le_iff_le_add, sub_self, le_div_iff₀ hθ', zero_mul, sub_nonneg]

/-- Characterization of `candidatePosition ≤ xRef` for positive slope `0 < θ'`. -/
theorem candidatePosition_le_ref_iff (θBar θs θ' xRef : ℝ) (hθ' : 0 < θ') (z : ℤ) :
    candidatePosition θBar θs θ' xRef z ≤ xRef ↔ θBar + 2 * (z : ℝ) * Real.pi ≤ θs := by
  unfold candidatePosition
  rw [← le_sub_iff_add_le, sub_self, div_le_iff₀ hθ', zero_mul, sub_nonpos]

/-- Characterization of `xRef < candidatePosition` for positive slope `0 < θ'`. -/
theorem candidatePosition_gt_ref_iff (θBar θs θ' xRef : ℝ) (hθ' : 0 < θ') (z : ℤ) :
    xRef < candidatePosition θBar θs θ' xRef z ↔ θs < θBar + 2 * (z : ℝ) * Real.pi := by
  unfold candidatePosition; rw [← sub_lt_iff_lt_add, sub_self, lt_div_iff₀ hθ', zero_mul, sub_pos]

/-- Characterization of `candidatePosition < xRef` for positive slope `0 < θ'`. -/
theorem candidatePosition_lt_ref_iff (θBar θs θ' xRef : ℝ) (hθ' : 0 < θ') (z : ℤ) :
    candidatePosition θBar θs θ' xRef z < xRef ↔ θBar + 2 * (z : ℝ) * Real.pi < θs := by
  unfold candidatePosition; rw [← lt_sub_iff_add_lt, sub_self, div_lt_iff₀ hθ', zero_mul, sub_neg]

/-- Counterexample showing that without wrapping `θs` modulo `2π`, taking `z = 1` with `0 < θ'`
can place `candidatePosition` strictly to the left of `xRef` (e.g. `θBar = 0, θs = 3π`). -/
theorem candidatePosition_unwrapped_lt_ref_counterexample {θ' : ℝ} (hθ' : 0 < θ') (xRef : ℝ) :
    candidatePosition 0 (3 * Real.pi) θ' xRef 1 < xRef := by
  rw [candidatePosition_lt_ref_iff 0 (3 * Real.pi) θ' xRef hθ' 1]
  push_cast; linarith [Real.pi_pos]

/-- Concrete Section III.B physical-parameter counterexample (`c = 3e8`, `fc = 30e9`,
`neff = 3 / 2`, `d = 4`, `xf = 0`, `xRef = 10 + λ / 2`, `xTilde0 = 9.9`, placing the 5th PA of an
`N = 8` array centered at `x_4 = 10`): for any accumulated phase `Θ`, setting `z = 1` with wrapped
`wrapTwoPi Θ` and unwrapped `channelPhaseDelay` places `candidatePosition` strictly to the left of
`xRef` under both `phaseDerivExact` and `phaseDerivApprox`. -/
theorem candidatePosition_unwrapped_channelPhaseDelay_lt_ref (Θ : ℝ) :
    let xRef := refBoundary (freeSpaceWavelength (3e8) (3e10)) 8 10 ⟨4, by decide⟩
    let θs := channelPhaseDelay (3e8) (3e10) (3 / 2) 4 0 xRef 9.9
    candidatePosition (wrapTwoPi Θ) θs
        (phaseDerivExact (3e8) (3e10) (3 / 2) 4 xRef 9.9) xRef 1 < xRef ∧
      candidatePosition (wrapTwoPi Θ) θs
        (phaseDerivApprox (3e8) (3e10) (3 / 2) 4 xRef 9.9) xRef 1 < xRef := by
  dsimp only
  set xRef := refBoundary (freeSpaceWavelength (3e8) (3e10)) 8 10 ⟨4, by decide⟩
  set θs := channelPhaseDelay (3e8) (3e10) (3 / 2) 4 0 xRef 9.9
  have hlam : freeSpaceWavelength (3e8) (3e10) = 1 / 100 := by
    rw [freeSpaceWavelength_def]; norm_num
  have hlamg : guidedWavelength (3e8) (3e10) (3 / 2) = 1 / 150 := by
    rw [guidedWavelength_def, hlam]; norm_num
  have hxRef : xRef = 2001 / 200 := by
    dsimp only [xRef]; rw [refBoundary_of_gt_centerIndex 10 (by decide), hlam]; norm_num
  have hθs : 4 * Real.pi < θs := by
    dsimp only [θs]; rw [channelPhaseDelay_eq_sqrt, hlam, hlamg, hxRef]
    nlinarith [Real.pi_pos, Real.sqrt_nonneg (((9.9 : ℝ) - 2001 / 200) ^ 2 + 4 ^ 2)]
  have hlt : wrapTwoPi Θ + 2 * ((1 : ℤ) : ℝ) * Real.pi < θs := by
    push_cast; linarith [wrapTwoPi_lt Θ]
  have hexact : 0 < phaseDerivExact (3e8) (3e10) (3 / 2) 4 xRef 9.9 :=
    phaseDerivExact_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) xRef 9.9
  have happrox : 0 < phaseDerivApprox (3e8) (3e10) (3 / 2) 4 xRef 9.9 :=
    phaseDerivApprox_pos_of_abs_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hxRef]; norm_num)
  exact ⟨(candidatePosition_lt_ref_iff _ _ _ _ hexact 1).mpr hlt,
    (candidatePosition_lt_ref_iff _ _ _ _ happrox 1).mpr hlt⟩

/-- When both phases are wrapped into `[0, 2π)` via `wrapTwoPi` and `0 < θ'`, every positive
integer index `0 < z` yields a candidate strictly to the right of `xRef`. -/
theorem candidatePosition_gt_ref_of_wrapped (Θ θs θ' xRef : ℝ) (hθ' : 0 < θ')
    {z : ℤ} (hz : 0 < z) :
    xRef < candidatePosition (wrapTwoPi Θ) (wrapTwoPi θs) θ' xRef z := by
  rw [candidatePosition_gt_ref_iff _ _ _ _ hθ']
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  nlinarith [wrapTwoPi_nonneg Θ, wrapTwoPi_lt θs, Real.pi_pos]

/-- When both phases are wrapped into `[0, 2π)` via `wrapTwoPi` and `0 < θ'`, every negative
integer index `z < 0` yields a candidate strictly to the left of `xRef`. -/
theorem candidatePosition_lt_ref_of_wrapped (Θ θs θ' xRef : ℝ) (hθ' : 0 < θ')
    {z : ℤ} (hz : z < 0) :
    candidatePosition (wrapTwoPi Θ) (wrapTwoPi θs) θ' xRef z < xRef := by
  rw [candidatePosition_lt_ref_iff _ _ _ _ hθ']
  have hz1 : (z : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast Int.le_sub_one_of_lt hz
  nlinarith [wrapTwoPi_lt Θ, wrapTwoPi_nonneg θs, Real.pi_pos]

/-! ### Single-Antenna Closed-Form Placement and Multi-Antenna Cluster Bounds -/

/-- Closed-form single-receive-antenna PA step position using `z = 1` for `n > centerIndex N` and
`z = -1` for `n < centerIndex N` with wrapped reference phase `wrapTwoPi`. -/
noncomputable def singleAntennaStepPosition {N : ℕ} (c fc neff d xf Θ xPrev xTilde0 : ℝ)
    (n : Fin N) : ℝ :=
  let xRef := refBoundary (freeSpaceWavelength c fc) N xPrev n
  let θs := wrapTwoPi (channelPhaseDelay c fc neff d xf xRef xTilde0)
  let θ' := phaseDerivApprox c fc neff d xRef xTilde0
  let z : ℤ := if centerIndex N < n.1 then 1 else -1
  candidatePosition (wrapTwoPi Θ) θs θ' xRef z

/-- Definitional unfolding of `singleAntennaStepPosition`. -/
theorem singleAntennaStepPosition_def {N : ℕ} (c fc neff d xf Θ xPrev xTilde0 : ℝ)
    (n : Fin N) :
    singleAntennaStepPosition c fc neff d xf Θ xPrev xTilde0 n =
      let xRef := refBoundary (freeSpaceWavelength c fc) N xPrev n
      let θs := wrapTwoPi (channelPhaseDelay c fc neff d xf xRef xTilde0)
      let θ' := phaseDerivApprox c fc neff d xRef xTilde0
      let z : ℤ := if centerIndex N < n.1 then 1 else -1
      candidatePosition (wrapTwoPi Θ) θs θ' xRef z := rfl

/-- Strict half-wavelength spacing preservation of `singleAntennaStepPosition` whenever the
approximated phase slope at `refBoundary` is positive. -/
theorem singleAntennaStepPosition_feasible {N : ℕ} {c fc neff d xf Θ xPrev xTilde0 : ℝ}
    {n : Fin N}
    (hθ' : 0 < phaseDerivApprox c fc neff d
      (refBoundary (freeSpaceWavelength c fc) N xPrev n) xTilde0) :
    (centerIndex N < n.1 →
      xPrev + freeSpaceWavelength c fc / 2 <
        singleAntennaStepPosition c fc neff d xf Θ xPrev xTilde0 n) ∧
    (n.1 < centerIndex N →
      singleAntennaStepPosition c fc neff d xf Θ xPrev xTilde0 n <
        xPrev - freeSpaceWavelength c fc / 2) :=
  ⟨fun hgt ↦ by
    simp only [singleAntennaStepPosition, hgt, ↓reduceIte]
    rw [← refBoundary_of_gt_centerIndex xPrev hgt]
    exact candidatePosition_gt_ref_of_wrapped Θ _ _ _ hθ' (by decide),
   fun hlt ↦ by
    simp only [singleAntennaStepPosition, not_lt.mpr hlt.le, ↓reduceIte]
    rw [← refBoundary_of_lt_centerIndex xPrev hlt]
    exact candidatePosition_lt_ref_of_wrapped Θ _ _ _ hθ' (by decide)⟩

/-- Strict half-wavelength spacing preservation of `singleAntennaStepPosition` under the
small-lateral-offset condition `|refBoundary - xTilde0| < d` and `1 ≤ neff`. -/
theorem singleAntennaStepPosition_feasible_of_near {N : ℕ} {c fc neff d xf Θ xPrev xTilde0 : ℝ}
    {n : Fin N} (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d) (hneff : 1 ≤ neff)
    (hNear : |refBoundary (freeSpaceWavelength c fc) N xPrev n - xTilde0| < d) :
    (centerIndex N < n.1 →
      xPrev + freeSpaceWavelength c fc / 2 <
        singleAntennaStepPosition c fc neff d xf Θ xPrev xTilde0 n) ∧
    (n.1 < centerIndex N →
      singleAntennaStepPosition c fc neff d xf Θ xPrev xTilde0 n <
        xPrev - freeSpaceWavelength c fc / 2) :=
  singleAntennaStepPosition_feasible (phaseDerivApprox_pos_of_abs_lt hc hfc hd hneff hNear)

/-- Full-array strict `λ / 2` spacing for any sequential placement generated by
`singleAntennaStepPosition` from inward neighbors. -/
theorem singleAntennaPlacement_strict_spacing {N : ℕ} (c fc neff d xf xTilde0 : ℝ)
    (Θ : Fin N → ℝ) (x : Fin N → ℝ)
    (hStep : ∀ (k : Fin N), 0 < k.1 →
      let n := placementOrder N k
      (centerIndex N < n.1 →
        x n = singleAntennaStepPosition c fc neff d xf (Θ k) (x ⟨n.1 - 1, by omega⟩) xTilde0 n ∧
          0 < phaseDerivApprox c fc neff d
            (refBoundary (freeSpaceWavelength c fc) N (x ⟨n.1 - 1, by omega⟩) n) xTilde0) ∧
      (∀ (hlt : n.1 < centerIndex N),
        x n = singleAntennaStepPosition c fc neff d xf (Θ k)
            (x ⟨n.1 + 1, succ_lt_of_lt_centerIndex hlt⟩) xTilde0 n ∧
          0 < phaseDerivApprox c fc neff d
            (refBoundary (freeSpaceWavelength c fc) N
              (x ⟨n.1 + 1, succ_lt_of_lt_centerIndex hlt⟩) n) xTilde0)) :
    ∀ (i : ℕ) (hi : i + 1 < N),
      freeSpaceWavelength c fc / 2 < x ⟨i + 1, hi⟩ - x ⟨i, Nat.lt_of_succ_lt hi⟩ :=
  strict_spacing_of_step_bounds (freeSpaceWavelength c fc) x fun k hk ↦
    ⟨fun hgt ↦ let ⟨hEq, hθ'⟩ := (hStep k hk).1 hgt
      hEq ▸ refBoundary_of_gt_centerIndex (lam := freeSpaceWavelength c fc) _ hgt ▸
        (singleAntennaStepPosition_feasible hθ').1 hgt,
     fun hlt ↦ let ⟨hEq, hθ'⟩ := (hStep k hk).2 hlt
      hEq ▸ refBoundary_of_lt_centerIndex (lam := freeSpaceWavelength c fc) _ hlt ▸
        (singleAntennaStepPosition_feasible hθ').2 hlt⟩

/-- Linearized and exact phase misalignment bounds at any placement coordinate `x` lying within
distance `δ` of per-antenna candidate positions `x_m`. -/
theorem cluster_phase_misalignment_bound {M : ℕ} {c fc neff d xf xRef δ : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hneff : 0 < neff) (hd : 0 < d)
    (xTilde θBar : Fin M → ℝ) (z : Fin M → ℤ) (x : ℝ)
    (hθ' : ∀ m : Fin M, phaseDerivApprox c fc neff d xRef (xTilde m) ≠ 0)
    (hDist : ∀ m : Fin M,
      |x - candidatePosition (θBar m)
        (wrapTwoPi (channelPhaseDelay c fc neff d xf xRef (xTilde m)))
        (phaseDerivApprox c fc neff d xRef (xTilde m)) xRef (z m)| ≤ δ) :
    ∀ m : Fin M,
      |linearizedPhase (wrapTwoPi (channelPhaseDelay c fc neff d xf xRef (xTilde m)))
          (phaseDerivApprox c fc neff d xRef (xTilde m)) xRef x -
        (θBar m + 2 * (z m : ℝ) * Real.pi)| ≤
        |phaseDerivApprox c fc neff d xRef (xTilde m)| * δ ∧
      |channelPhaseDelay c fc neff d xf x (xTilde m) -
        (θBar m + 2 * ((z m +
          ⌊channelPhaseDelay c fc neff d xf xRef (xTilde m) / (2 * Real.pi)⌋ : ℤ) : ℝ) *
          Real.pi)| ≤
        |phaseDerivApprox c fc neff d xRef (xTilde m)| * δ +
          (Real.pi / (freeSpaceWavelength c fc * d)) * (x - xRef) ^ 2 +
          (Real.pi / freeSpaceWavelength c fc) * (|xRef - xTilde m| ^ 3 / d ^ 3) *
            |x - xRef| := by
  intro m
  set θRaw := channelPhaseDelay c fc neff d xf xRef (xTilde m)
  set θs := wrapTwoPi θRaw
  set θ' := phaseDerivApprox c fc neff d xRef (xTilde m)
  set θ'E := phaseDerivExact c fc neff d xRef (xTilde m)
  set z₀ : ℤ := ⌊θRaw / (2 * Real.pi)⌋
  have hsol := candidatePosition_solves_linearized (θBar m) θs θ' xRef (hθ' m) (z m)
  have hlin : |linearizedPhase θs θ' xRef x - (θBar m + 2 * (z m : ℝ) * Real.pi)| ≤ |θ'| * δ := by
    rw [show linearizedPhase θs θ' xRef x - (θBar m + 2 * (z m : ℝ) * Real.pi) =
        θ' * (x - candidatePosition (θBar m) θs θ' xRef (z m)) by
      rw [← hsol]; unfold linearizedPhase; ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (hDist m) (abs_nonneg θ')
  refine ⟨hlin, ?_⟩
  have hwrap : θRaw - θs = 2 * (z₀ : ℝ) * Real.pi := by dsimp [θs, wrapTwoPi, z₀]; ring
  have hsm : |(θ'E - θ') * (x - xRef)| ≤
      (Real.pi / freeSpaceWavelength c fc) * (|xRef - xTilde m| ^ 3 / d ^ 3) * |x - xRef| :=
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right
      (abs_phaseDerivExact_sub_approx_le hc hfc hneff hd xRef (xTilde m)) (abs_nonneg _))
  set e1 := channelPhaseDelay c fc neff d xf x (xTilde m) - linearizedPhase θRaw θ'E xRef x
  set e2 := (θ'E - θ') * (x - xRef)
  set e3 := linearizedPhase θs θ' xRef x - (θBar m + 2 * (z m : ℝ) * Real.pi)
  rw [show channelPhaseDelay c fc neff d xf x (xTilde m) -
      (θBar m + 2 * ((z m + z₀ : ℤ) : ℝ) * Real.pi) = e1 + e2 + e3 by
    dsimp only [e1, e2, e3]; unfold linearizedPhase; push_cast; linarith [hwrap]]
  linarith [abs_add_le (e1 + e2) e3, abs_add_le e1 e2,
    channelPhaseDelay_taylor_bound hc hfc hneff hd xf xRef x (xTilde m), hsm, hlin]

/-- Total incremental channel-gain loss relative to ideal coherent combining is bounded
quadratically by the cluster radius `δ`, Taylor curvature error, and derivative-approximation
error. -/
theorem totalIncrementalGain_sub_max_le_of_cluster {M : ℕ} {c fc neff d xf xRef δ : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hneff : 0 < neff) (hd : 0 < d)
    {κ l : Fin M → ℝ} (hκ : ∀ m : Fin M, 0 ≤ κ m) (hl : ∀ m : Fin M, 0 ≤ l m)
    (xTilde θBar : Fin M → ℝ) (z : Fin M → ℤ) (x : ℝ)
    (hθ' : ∀ m : Fin M, phaseDerivApprox c fc neff d xRef (xTilde m) ≠ 0)
    (hDist : ∀ m : Fin M,
      |x - candidatePosition (θBar m)
        (wrapTwoPi (channelPhaseDelay c fc neff d xf xRef (xTilde m)))
        (phaseDerivApprox c fc neff d xRef (xTilde m)) xRef (z m)| ≤ δ) :
    ∑ m : Fin M, (κ m + l m) ^ 2 -
      totalIncrementalGain (fun m ↦ (κ m : ℂ) * Complex.exp (-Complex.I * (θBar m : ℂ))) l
        (fun m ↦ channelPhaseDelay c fc neff d xf x (xTilde m)) ≤
      ∑ m : Fin M, κ m * l m *
        (|phaseDerivApprox c fc neff d xRef (xTilde m)| * δ +
          (Real.pi / (freeSpaceWavelength c fc * d)) * (x - xRef) ^ 2 +
          (Real.pi / freeSpaceWavelength c fc) * (|xRef - xTilde m| ^ 3 / d ^ 3) *
            |x - xRef|) ^ 2 := by
  have hmis := cluster_phase_misalignment_bound hc hfc hneff hd xTilde θBar z x hθ' hDist
  unfold totalIncrementalGain; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  set z' : ℤ := z m + ⌊channelPhaseDelay c fc neff d xf xRef (xTilde m) / (2 * Real.pi)⌋
  have hsq : (channelPhaseDelay c fc neff d xf x (xTilde m) -
      (θBar m + 2 * (z' : ℝ) * Real.pi)) ^ 2 ≤
      (|phaseDerivApprox c fc neff d xRef (xTilde m)| * δ +
        (Real.pi / (freeSpaceWavelength c fc * d)) * (x - xRef) ^ 2 +
        (Real.pi / freeSpaceWavelength c fc) * (|xRef - xTilde m| ^ 3 / d ^ 3) *
          |x - xRef|) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hmis m).2 2
  exact (perAntennaGain_sub_max_le (hκ m) (hl m) (θBar m) _ z').trans
    (mul_le_mul_of_nonneg_left hsq (mul_nonneg (hκ m) (hl m)))

/-- Covering-midpoint incremental gain-loss bridge for arbitrary accumulated complex channels
`hPrev : Fin M → ℂ`: whenever `x` lies within distance `δ` of some integer-indexed
`phaseDerivApprox`-candidate position for every receive antenna `m`, the loss relative to
`∑ m, (‖hPrev m‖ + l m) ^ 2` is bounded by the quadratic misalignment bound. -/
theorem totalIncrementalGain_sub_max_le_of_covering {M : ℕ} {c fc neff d xf xRef δ : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hneff : 0 < neff) (hd : 0 < d)
    (hPrev : Fin M → ℂ) {l : Fin M → ℝ} (hl : ∀ m : Fin M, 0 ≤ l m)
    (xTilde : Fin M → ℝ) (x : ℝ)
    (hθ' : ∀ m : Fin M, phaseDerivApprox c fc neff d xRef (xTilde m) ≠ 0)
    (hCov : ∀ m : Fin M, ∃ z : ℤ,
      |x - candidatePosition (Classical.choose (exists_polar_neg_I (hPrev m)))
        (channelPhaseDelay c fc neff d xf xRef (xTilde m))
        (phaseDerivApprox c fc neff d xRef (xTilde m)) xRef z| ≤ δ) :
    ∑ m : Fin M, (‖hPrev m‖ + l m) ^ 2 -
      totalIncrementalGain hPrev l (fun m ↦ channelPhaseDelay c fc neff d xf x (xTilde m)) ≤
      ∑ m : Fin M, ‖hPrev m‖ * l m *
        (|phaseDerivApprox c fc neff d xRef (xTilde m)| * δ +
          (Real.pi / (freeSpaceWavelength c fc * d)) * (x - xRef) ^ 2 +
          (Real.pi / freeSpaceWavelength c fc) * (|xRef - xTilde m| ^ 3 / d ^ 3) *
            |x - xRef|) ^ 2 := by
  let θBar : Fin M → ℝ := fun m ↦ Classical.choose (exists_polar_neg_I (hPrev m))
  let z : Fin M → ℤ := fun m ↦ Classical.choose (hCov m) -
    ⌊channelPhaseDelay c fc neff d xf xRef (xTilde m) / (2 * Real.pi)⌋
  conv_lhs => rhs; rw [show hPrev = fun m ↦ (‖hPrev m‖ : ℂ) *
    Complex.exp (-Complex.I * (θBar m : ℂ)) from
      funext fun m ↦ (exists_polar_neg_I (hPrev m)).choose_spec.2.2]
  exact totalIncrementalGain_sub_max_le_of_cluster hc hfc hneff hd (fun _ ↦ norm_nonneg _) hl
    xTilde θBar z x hθ' fun m ↦ by
      rw [← candidatePosition_eq_wrapTwoPi]; exact (hCov m).choose_spec

/-- Direct Lipschitz variation bound on exact channel phase delay between any point `x` and
candidate positions `xCand m` with `|x - xCand m| ≤ δ`. -/
theorem cluster_exact_phase_variation_bound {M : ℕ} {c fc neff d xf δ : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hneff : 0 < neff) (hd : 0 < d)
    (xTilde xCand : Fin M → ℝ) (x : ℝ) (hDist : ∀ m : Fin M, |x - xCand m| ≤ δ) :
    ∀ m : Fin M,
      |channelPhaseDelay c fc neff d xf x (xTilde m) -
        channelPhaseDelay c fc neff d xf (xCand m) (xTilde m)| ≤
        (2 * Real.pi / freeSpaceWavelength c fc +
          2 * Real.pi / guidedWavelength c fc neff) * δ := by
  intro m
  set K := 2 * Real.pi / freeSpaceWavelength c fc + 2 * Real.pi / guidedWavelength c fc neff
  have hK : 0 ≤ K := by
    have := freeSpaceWavelength_pos hc hfc; have := guidedWavelength_pos hc hfc hneff; positivity
  have hLip : ∀ {a b : ℝ}, a < b →
      |channelPhaseDelay c fc neff d xf b (xTilde m) -
        channelPhaseDelay c fc neff d xf a (xTilde m)| ≤ K * |b - a| := fun {a b} hab ↦ by
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope _ _ hab
      (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_channelPhaseDelay c fc neff d xf (xTilde m) hc hfc hneff hd y).continuousAt))
      fun y _ ↦ hasDerivAt_channelPhaseDelay c fc neff d xf (xTilde m) hc hfc hneff hd y
    rw [(div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hξ.symm, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (phaseDerivExact_abs_le hc hfc hneff hd ξ (xTilde m)) (abs_nonneg _)
  rcases lt_trichotomy x (xCand m) with h | rfl | h
  · rw [abs_sub_comm]; exact (hLip h).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hDist m) hK)
  · rw [sub_self, abs_zero]; exact mul_nonneg hK ((abs_nonneg _).trans (hDist m))
  · exact (hLip h).trans (mul_le_mul_of_nonneg_left (hDist m) hK)

end Papers.arxiv_2509_02166
