module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Gelsleichter Probst Curtarelli,
   Stephan Paul, and Anderson Wedderhoff Spengler, "Direction-of-Arrival and Noise Covariance
   Matrix joint estimation for beamforming", arXiv:2511.10639 (v1),
   https://arxiv.org/abs/2511.10639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2511_10639.BroadbandVariances
public import Papers.arxiv_2511_10639.DoaApproximations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Alternating NCM–DoA Minimization and Multi-Bin Physical Non-Vacuity

Formalizes Section 3.3 (Algorithm 2) of Curtarelli, Paul, and
Spengler, *"Direction-of-Arrival and Noise Covariance Matrix joint estimation for beamforming"*
(`arXiv:2511.10639v1`), proved under standard Lean axioms:

1. **Gradient-descent strict decrease**: callback-free strict decrease of `doaBroadbandCost` along
   negative azimuth and elevation partial derivatives whenever non-stationary
   (`exists_pos_step_doaBroadbandCost_theta_lt`, `exists_pos_step_doaBroadbandCost_phi_lt`).
2. **Unconditional broadband variance update**: `updateVariancesForDoa` defined via
   `generalConstrainedVariances` so that nonnegativity (`updateVariancesForDoa_nonneg`), global
   orthant optimality (`updateVariancesForDoa_cost_le`), and binwise agreement with
   `constrainedVariances` on full-rank bins (`updateVariancesForDoa_eq_constrainedVariances`) hold
   across all `K` frequency bins (including the singular DC bin `k = 0`) without any `PosDef`
   assumption on `gramMatrix`.
3. **Alternating minimization monotonicity, strict descent, and physical `K = 2` non-vacuity**:
   monotone broadband cost decrease and strict positive definiteness (`0 < ε`) of `modeledNCM` on
   each alternating iteration (`alternatingMinStep_cost_le`,
   `alternatingMinStep_planarArray_cost_le`), strict decrease prior to azimuth stationarity
   (`exists_step_doaBroadbandCost_lt_of_approxGradTheta_ne_zero`), and a concrete multi-bin
   (`K = 2`: `k = 0` DC bin + `k = 1` AC bin) physical planar `SensorArray 2` witness
   `exists_planar_two_bin_alternatingMin_instance` jointly inhabiting both theorems.

## Main declarations

- `Papers.arxiv_2511_10639.exists_pos_step_doaBroadbandCost_theta_lt`,
  `Papers.arxiv_2511_10639.exists_pos_step_doaBroadbandCost_phi_lt`.
- `Papers.arxiv_2511_10639.updateVariancesForDoa`,
  `Papers.arxiv_2511_10639.updateVariancesForDoa_eq_constrainedVariances`,
  `Papers.arxiv_2511_10639.updateVariancesForDoa_nonneg`,
  `Papers.arxiv_2511_10639.updateVariancesForDoa_cost_le`.
- `Papers.arxiv_2511_10639.alternatingMinStep_cost_le`,
  `Papers.arxiv_2511_10639.alternatingMinStep_planarArray_cost_le`,
  `Papers.arxiv_2511_10639.exists_step_doaBroadbandCost_lt_of_approxGradTheta_ne_zero`,
  `Papers.arxiv_2511_10639.exists_planar_two_bin_alternatingMin_instance`.

## Source correspondence

- `parts/3.DoaEstimation.tex` (`arXiv:2511.10639v1`): global alternating minimization scheme
  (`\label{alg:global_minim_scheme}`, lines 204–221).

## Formalization Notes

None in this module; uses the exact prefactor `-(8π f₀ / (K c))` from `DoaGradient.lean` and the
rank-free active-set variance minimizer `generalConstrainedVariances` from `BroadbandVariances.lean`
so singular frequency bins such as `k = 0` require no `gramMatrix.PosDef` assumption.
-/

public section

open Complex Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2511_10639

/-! ### 1. Gradient descent strict decrease -/

private lemma exists_pos_step_lt_of_hasDerivAt_ne_zero {f : ℝ → ℝ} {x d : ℝ}
    (hd : HasDerivAt f d x) (hne : d ≠ 0) :
    ∃ η > 0, f (x - η * d) < f x := by
  have hg : HasDerivAt (fun η : ℝ ↦ x - η * d) (-d) 0 := by
    simpa [sub_eq_add_neg] using
      ((hasDerivAt_id (0 : ℝ)).mul_const d).neg.const_add x
  have h0 : x - (0 : ℝ) * d = x := by ring
  have hd0 : HasDerivAt f d (x - (0 : ℝ) * d) := by simpa [h0] using hd
  have hcomp := hd0.comp (0 : ℝ) hg
  have hneg : d * -d < 0 := by nlinarith [sq_pos_of_ne_zero hne]
  have htend := hcomp.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp htend
  have hη_pos : 0 < δ / 2 := half_pos hδ_pos
  refine ⟨δ / 2, hη_pos, ?_⟩
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, hη_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact half_lt_self hδ_pos
  have hslope : (δ / 2)⁻¹ * (f (x - (0 + δ / 2) * d) - f (x - 0 * d)) < 0 := by
    simpa [Function.comp_def, smul_eq_mul] using hball hmem
  have hmul := mul_neg_of_pos_of_neg hη_pos hslope
  rw [← mul_assoc, mul_inv_cancel₀ hη_pos.ne', one_mul, zero_add, h0] at hmul
  linarith

/-- Whenever the exact azimuth partial derivative of `doaBroadbandCost` is nonzero, a positive
gradient-descent step `θ - η g_θ` strictly decreases `doaBroadbandCost`. -/
theorem exists_pos_step_doaBroadbandCost_theta_lt {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ)
    (hg : -(4 * Real.pi * f₀ / ((K : ℝ) * c)) *
      (∑ i : Fin M, ∑ j : Fin M, doaF1 θ φ (ψ i j) (lam i j) *
        doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j) ≠ 0) :
    ∃ η > 0,
      doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs
        (θ - η * (-(4 * Real.pi * f₀ / ((K : ℝ) * c)) *
          ∑ i : Fin M, ∑ j : Fin M, doaF1 θ φ (ψ i j) (lam i j) *
            doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j)) φ <
        doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ :=
  exists_pos_step_lt_of_hasDerivAt_ne_zero
    (hasDerivAt_doaBroadbandCost_theta Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ) hg

/-- Whenever the exact elevation partial derivative of `doaBroadbandCost` is nonzero, a positive
gradient-descent step `φ - η g_φ` strictly decreases `doaBroadbandCost`. -/
theorem exists_pos_step_doaBroadbandCost_phi_lt {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ)
    (hg : -(4 * Real.pi * f₀ / ((K : ℝ) * c)) *
      (∑ i : Fin M, ∑ j : Fin M, doaF2 θ φ (ψ i j) (lam i j) *
        doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j) ≠ 0) :
    ∃ η > 0,
      doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ
        (φ - η * (-(4 * Real.pi * f₀ / ((K : ℝ) * c)) *
          ∑ i : Fin M, ∑ j : Fin M, doaF2 θ φ (ψ i j) (lam i j) *
            doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j)) <
        doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ :=
  exists_pos_step_lt_of_hasDerivAt_ne_zero
    (hasDerivAt_doaBroadbandCost_phi Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ) hg

/-! ### 2. Unconditional broadband variance update and alternating minimization -/

/-- Variance-update map computing the orthant-constrained optimal bin variances `k ↦ σ†[k]` for a
given DoA `(θ, φ)` via `generalConstrainedVariances`, valid on both nonsingular and singular
frequency bins (including DC bin `k = 0`). -/
noncomputable def updateVariancesForDoa {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (θ φ : ℝ) : Fin K → SourceTag → ℝ :=
  fun k ↦ generalConstrainedVariances (Ry k) (barRx k)
    (binRelBarRp k.1 f₀ K c r ψ lam θ φ) (barRγ k) (barRv k) ε

theorem updateVariancesForDoa_def {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (θ φ : ℝ) (k : Fin K) :
    updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ lam ε θ φ k =
      generalConstrainedVariances (Ry k) (barRx k)
        (binRelBarRp k.1 f₀ K c r ψ lam θ φ) (barRγ k) (barRv k) ε := by rfl

/-- On any individual frequency bin `k` whose `gramMatrix` is strictly positive definite,
`updateVariancesForDoa` agrees identically with `constrainedVariances`. -/
theorem updateVariancesForDoa_eq_constrainedVariances {M K : ℕ}
    {Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ} (f₀ c : ℝ)
    {r ψ lam : Fin M → Fin M → ℝ} (ε : ℝ) (θ φ : ℝ) {k : Fin K}
    (hAk : (gramMatrix (barRx k) (binRelBarRp k.1 f₀ K c r ψ lam θ φ)
      (barRγ k) (barRv k)).PosDef) :
    updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ lam ε θ φ k =
      constrainedVariances (Ry k) (barRx k)
        (binRelBarRp k.1 f₀ K c r ψ lam θ φ) (barRγ k) (barRv k) ε :=
  generalConstrainedVariances_eq_constrainedVariances hAk ε

/-- `updateVariancesForDoa` produces nonnegative variances across all frequency bins with zero
rank or positive-definiteness assumptions. -/
theorem updateVariancesForDoa_nonneg {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (θ φ : ℝ) :
    ∀ k z, 0 ≤ updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ lam ε θ φ k z :=
  fun k z ↦ (isMinOn_nonneg_generalConstrainedVariances (Ry k) (barRx k)
    (binRelBarRp k.1 f₀ K c r ψ lam θ φ) (barRγ k) (barRv k) ε).1 z

/-- Updating variances via `updateVariancesForDoa` globally minimizes `doaBroadbandCost` over all
nonnegative variance arrays at fixed `(θ, φ)` with zero `PosDef` assumptions. -/
theorem updateVariancesForDoa_cost_le {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) {σs : Fin K → SourceTag → ℝ} (θ φ : ℝ)
    (hσs : ∀ k z, 0 ≤ σs k z) :
    doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε
        (updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ lam ε θ φ) θ φ ≤
      doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ := by
  rw [doaBroadbandCost_def, doaBroadbandCost_def]
  exact broadbandCost_generalConstrainedVariances_le Ry barRx
    (fun k ↦ binRelBarRp k.1 f₀ K c r ψ lam θ φ) barRγ barRv ε hσs

/-- Monotone descent and NCM positive definiteness of one full alternating minimization step:
updating variances via `updateVariancesForDoa` at `(θ, φ)`, stepping to `(θ', φ')` without
increasing cost, and refreshing `updateVariancesForDoa` at `(θ', φ')` yields nonnegative variances,
nonincreasing `doaBroadbandCost`, and strictly positive-definite modeled NCM across all bins. -/
theorem alternatingMinStep_cost_le {M K : ℕ}
    {Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ} (f₀ c : ℝ)
    {r ψ lam : Fin M → Fin M → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hγ : ∀ k : Fin K, (barRγ k).PosSemidef)
    {σs : Fin K → SourceTag → ℝ} {θ φ θ' φ' : ℝ} (hσs : ∀ k z, 0 ≤ σs k z)
    (hRp_psd : ∀ k : Fin K, (binRelBarRp k.1 f₀ K c r ψ lam θ' φ').PosSemidef)
    (hdoa : doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε
        (updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ lam ε θ φ) θ' φ' ≤
      doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε
        (updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ lam ε θ φ) θ φ) :
    let σs' := updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ lam ε θ' φ'
    (∀ k z, 0 ≤ σs' k z) ∧
      doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs' θ' φ' ≤
        doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ ∧
      ∀ k : Fin K,
        (modeledNCM (binRelBarRp k.1 f₀ K c r ψ lam θ' φ') (barRγ k)
          (σs' k .interferer) (σs' k .isotropic) (σs' k .white) ε).PosDef := by
  let σs_mid := updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ lam ε θ φ
  let σs' := updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ lam ε θ' φ'
  have hmid_nn : ∀ k z, 0 ≤ σs_mid k z :=
    updateVariancesForDoa_nonneg Ry barRx barRγ barRv f₀ c r ψ lam ε θ φ
  have hσs'_nn : ∀ k z, 0 ≤ σs' k z :=
    updateVariancesForDoa_nonneg Ry barRx barRγ barRv f₀ c r ψ lam ε θ' φ'
  have hc1 : doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs' θ' φ' ≤
      doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs_mid θ' φ' :=
    updateVariancesForDoa_cost_le Ry barRx barRγ barRv f₀ c r ψ lam ε θ' φ' hmid_nn
  have hc2 : doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs_mid θ φ ≤
      doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ :=
    updateVariancesForDoa_cost_le Ry barRx barRγ barRv f₀ c r ψ lam ε θ φ hσs
  have hncm : ∀ k : Fin K,
      (modeledNCM (binRelBarRp k.1 f₀ K c r ψ lam θ' φ') (barRγ k)
        (σs' k .interferer) (σs' k .isotropic) (σs' k .white) ε).PosDef := fun k ↦
    posDef_modeledNCM (hRp_psd k) (hγ k) (hσs'_nn k .interferer)
      (hσs'_nn k .isotropic) (hσs'_nn k .white) hε
  exact ⟨hσs'_nn, hc1.trans (hdoa.trans hc2), hncm⟩

/-- Planar `SensorArray` specialization of `alternatingMinStep_cost_le`: on any planar array `arr`
with 2D relative polar coordinates `(r, ψ)`, `binRelBarRp` equals `outerSelf (binSteeringVec ...)`
(hence automatically positive semidefinite), yielding a strictly positive-definite modeled NCM
across all `K` frequency bins (including DC bin `k = 0`). -/
theorem alternatingMinStep_planarArray_cost_le {M K : ℕ} {arr : SensorArray M}
    (hpl : arr.IsPlanar) {Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (f₀ c : ℝ) {r ψ : Fin M → Fin M → ℝ}
    (hdx : ∀ i j : Fin M,
      (arr.sensors i).radius * Real.cos (arr.sensors i).azimuth -
        (arr.sensors j).radius * Real.cos (arr.sensors j).azimuth = r i j * Real.cos (ψ i j))
    (hdy : ∀ i j : Fin M,
      (arr.sensors i).radius * Real.sin (arr.sensors i).azimuth -
        (arr.sensors j).radius * Real.sin (arr.sensors j).azimuth = r i j * Real.sin (ψ i j))
    {ε : ℝ} (hε : 0 < ε) (hγ : ∀ k : Fin K, (barRγ k).PosSemidef)
    {σs : Fin K → SourceTag → ℝ} {θ φ θ' φ' : ℝ} (hσs : ∀ k z, 0 ≤ σs k z)
    (hdoa : doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ 0 ε
        (updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ 0 ε θ φ) θ' φ' ≤
      doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ 0 ε
        (updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ 0 ε θ φ) θ φ) :
    let σs' := updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ 0 ε θ' φ'
    (∀ k z, 0 ≤ σs' k z) ∧
      doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ 0 ε σs' θ' φ' ≤
        doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ 0 ε σs θ φ ∧
      ∀ k : Fin K,
        (modeledNCM (outerSelf (binSteeringVec arr k.1 f₀ K c θ' φ')) (barRγ k)
          (σs' k .interferer) (σs' k .isotropic) (σs' k .white) ε).PosDef := by
  have hRp_psd : ∀ k : Fin K, (binRelBarRp k.1 f₀ K c r ψ 0 θ' φ').PosSemidef := fun k ↦ by
    rw [← outerSelf_binSteeringVec_eq_binRelBarRp_of_planar hpl k.1 f₀ K c r ψ hdx hdy θ' φ']
    exact posSemidef_outerSelf _
  have hstep := alternatingMinStep_cost_le f₀ c hε hγ hσs hRp_psd hdoa
  refine ⟨hstep.1, hstep.2.1, fun k ↦ ?_⟩
  rw [outerSelf_binSteeringVec_eq_binRelBarRp_of_planar hpl k.1 f₀ K c r ψ hdx hdy θ' φ']
  exact hstep.2.2 k

/-- Callback-free strict progress before stationarity on a planar array across all `K` bins:
whenever `0 < f₀`, `0 < K`, `0 < c`, `cos φ ≠ 0`, and `approxGradTheta` at the updated variances is
nonzero, there exists an updated azimuth `θ'` that strictly decreases `doaBroadbandCost` below any
initial nonnegative `(σs, θ, φ)`. -/
theorem exists_step_doaBroadbandCost_lt_of_approxGradTheta_ne_zero {M K : ℕ}
    {Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ} {f₀ c : ℝ}
    (hf₀ : 0 < f₀) (hK : 0 < K) (hc : 0 < c)
    {r ψ : Fin M → Fin M → ℝ} (hdiag : ∀ i, r i i = 0)
    (hr : ∀ i j, i < j → r j i = r i j) (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi)
    (hRy : ∀ k, (Ry k).IsHermitian) (hRx : ∀ k, (barRx k).IsHermitian)
    (hRγ : ∀ k, (barRγ k).IsHermitian) (hRv : ∀ k, (barRv k).IsHermitian)
    (ε : ℝ) {σs : Fin K → SourceTag → ℝ} (hσs : ∀ k z, 0 ≤ σs k z)
    (θ : ℝ) {φ : ℝ} (hcos : Real.cos φ ≠ 0)
    (hgrad : approxGradTheta Ry barRx barRγ barRv f₀ c r ψ 0 ε
      (updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ 0 ε θ φ) θ φ ≠ 0) :
    ∃ θ' : ℝ,
      doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ 0 ε
          (updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ 0 ε θ φ) θ' φ <
        doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ 0 ε σs θ φ := by
  let σs_mid := updateVariancesForDoa Ry barRx barRγ barRv f₀ c r ψ 0 ε θ φ
  have hd := hasDerivAt_doaLagrangian_theta_paired_planar Ry barRx barRγ barRv f₀ c r ψ hdiag hr
    hψ hRy hRx hRγ hRv ε σs_mid 0 0 θ φ
  simp only [doaLagrangian_zero_zeta] at hd
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hd_ne : -(8 * Real.pi * f₀ / ((K : ℝ) * c)) * Real.cos φ *
      approxGradTheta Ry barRx barRγ barRv f₀ c r ψ 0 ε σs_mid θ φ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) Real.pi_ne_zero) hf₀.ne') (mul_ne_zero hKpos.ne' hc.ne')))
      hcos) hgrad
  obtain ⟨η, _, hlt⟩ := exists_pos_step_lt_of_hasDerivAt_ne_zero hd hd_ne
  exact ⟨_, hlt.trans_le
    (updateVariancesForDoa_cost_le Ry barRx barRγ barRv f₀ c r ψ 0 ε θ φ hσs)⟩

/-! ### 3. Concrete `K = 2` (DC + AC) physical planar `SensorArray 2` joint non-vacuity -/

/-- Joint multi-bin (`K = 2`, including DC bin `k = 0` and AC bin `k = 1`) physical `SensorArray 2`
witness instantiating both `exists_step_doaBroadbandCost_lt_of_approxGradTheta_ne_zero` and
`alternatingMinStep_planarArray_cost_le` simultaneously under all standing geometric and covariance
assumptions (`arr.IsPlanar`, `arr.sensors 0 = ⟨0, 0, 0⟩`, `0 ≤ radius`, `barRx` from
`binSteeringVec`, `barRγ` from `sphericalIsotropicCov`, `barRv = 1`, `Ry ≻ 0`, `0 < ε`). -/
theorem exists_planar_two_bin_alternatingMin_instance :
    ∃ (arr : SensorArray 2) (Ry barRx barRγ barRv : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (r ψ : Fin 2 → Fin 2 → ℝ) (σs : Fin 2 → SourceTag → ℝ) (θ_d φ_d ε θ φ θ' : ℝ),
      arr.IsPlanar ∧ arr.sensors 0 = ⟨0, 0, 0⟩ ∧ (∀ m, 0 ≤ (arr.sensors m).radius) ∧
      0 < r 0 1 ∧ 0 < ε ∧ Real.cos φ ≠ 0 ∧
      (∀ i j, arr.euclideanPos i - arr.euclideanPos j =
        (⟨r i j, ψ i j, 0⟩ : SphericalCoord).toEuclideanPos) ∧
      (∀ k, barRx k = outerSelf (binSteeringVec arr k.1 343 2 343 θ_d φ_d)) ∧
      (∀ k, barRγ k = sphericalIsotropicCov arr (waveNumberBin k.1 343 2 343)) ∧
      (∀ k, barRv k = 1) ∧ (∀ k, (Ry k).PosDef) ∧ (∀ k, (barRγ k).PosSemidef) ∧
      (∀ k z, 0 ≤ σs k z) ∧
      approxGradTheta Ry barRx barRγ barRv 343 343 r ψ 0 ε
        (updateVariancesForDoa Ry barRx barRγ barRv 343 343 r ψ 0 ε θ φ) θ φ ≠ 0 ∧
      doaBroadbandCost Ry barRx barRγ barRv 343 343 r ψ 0 ε
          (updateVariancesForDoa Ry barRx barRγ barRv 343 343 r ψ 0 ε θ' φ) θ' φ <
        doaBroadbandCost Ry barRx barRγ barRv 343 343 r ψ 0 ε σs θ φ ∧
      ∀ k : Fin 2,
        (modeledNCM (outerSelf (binSteeringVec arr k.1 343 2 343 θ' φ)) (barRγ k)
          (updateVariancesForDoa Ry barRx barRγ barRv 343 343 r ψ 0 ε θ' φ k .interferer)
          (updateVariancesForDoa Ry barRx barRγ barRv 343 343 r ψ 0 ε θ' φ k .isotropic)
          (updateVariancesForDoa Ry barRx barRγ barRv 343 343 r ψ 0 ε θ' φ k .white) ε).PosDef := by
  let arr : SensorArray 2 := ⟨![⟨0, 0, 0⟩, ⟨1, Real.pi, 0⟩]⟩
  let r : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
  let ψ : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![Real.pi, 0]]
  let barRx : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun k ↦ outerSelf (binSteeringVec arr k.1 343 2 343 (Real.pi / 2) 0)
  let barRγ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun k ↦ sphericalIsotropicCov arr (waveNumberBin k.1 343 2 343)
  let Ry : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦
    outerSelf ![1, Complex.I] + outerSelf ![1, -1] +
      (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hpl : arr.IsPlanar := (SensorArray.isPlanar_iff arr).mpr fun m ↦ by fin_cases m <;> rfl
  have hdisp : ∀ i j, arr.euclideanPos i - arr.euclideanPos j =
      (⟨r i j, ψ i j, 0⟩ : SphericalCoord).toEuclideanPos := fun i j ↦ by
    ext m; fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [SensorArray.euclideanPos_def, SphericalCoord.toEuclideanPos_def, arr, r, ψ]
  have hdx : ∀ i j : Fin 2,
      (arr.sensors i).radius * Real.cos (arr.sensors i).azimuth -
        (arr.sensors j).radius * Real.cos (arr.sensors j).azimuth = r i j * Real.cos (ψ i j) :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [arr, r, ψ]
  have hdy : ∀ i j : Fin 2,
      (arr.sensors i).radius * Real.sin (arr.sensors i).azimuth -
        (arr.sensors j).radius * Real.sin (arr.sensors j).azimuth = r i j * Real.sin (ψ i j) :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [arr, r, ψ]
  have hdiag : ∀ i, r i i = 0 := fun i ↦ by fin_cases i <;> rfl
  have hr : ∀ i j, i < j → r j i = r i j := fun i j _ ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ψ]
  have hwn0 : waveNumberBin 0 343 2 343 = 0 := by simp [waveNumberBin_def]
  have hwn1 : waveNumberBin 1 343 2 343 = Real.pi := by rw [waveNumberBin_def]; norm_num; ring
  have hdist : ‖arr.euclideanPos 0 - arr.euclideanPos 1‖ = 1 := by
    have hsq : ‖arr.euclideanPos 0 - arr.euclideanPos 1‖ ^ 2 = 1 := by
      rw [hdisp 0 1, PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three, r, ψ]
    nlinarith [norm_nonneg (arr.euclideanPos 0 - arr.euclideanPos 1)]
  have hRγ1 : barRγ 1 = 1 := by
    dsimp only [barRγ, Fin.val_one]; rw [hwn1]
    ext i j; fin_cases i <;> fin_cases j
    · simp
    · simp only [Fin.zero_eta, Fin.mk_one, sphericalIsotropicCov_apply]
      rw [hdist, mul_one, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]; simp
    · simp only [Fin.zero_eta, Fin.mk_one, sphericalIsotropicCov_apply]
      rw [norm_sub_rev, hdist, mul_one, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
      simp
    · simp
  have hRγ_psd : ∀ k, (barRγ k).PosSemidef := fun k ↦ by
    fin_cases k
    · dsimp only [Fin.zero_eta, barRγ, Fin.val_zero]
      rw [hwn0, sphericalIsotropicCov_zero]
      exact posSemidef_outerSelf _
    · rw [Fin.mk_one, hRγ1]
      exact Matrix.PosSemidef.one
  have hRy_pos : ∀ k, (Ry k).PosDef := fun _ ↦
    Matrix.PosDef.posSemidef_add ((posSemidef_outerSelf _).add (posSemidef_outerSelf _))
      (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by norm_num)))
  have hRx1 : barRx 1 = outerSelf ![1, 1] := by
    dsimp only [barRx, Fin.val_one]; congr 1; ext m; fin_cases m
    · simp [steeringVec_def, arr]
    · simp only [Fin.mk_one, binSteeringVec_apply, steeringVec_def, arr, Matrix.cons_val_one,
        Matrix.cons_val_zero, sub_zero, Real.cos_zero, mul_one]
      rw [show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
      simp
  have hRp1 : binRelBarRp 1 343 2 343 r ψ 0 (Real.pi / 3) 0 = outerSelf ![1, Complex.I] := by
    have h01 : relBarRpEntry (waveNumberBin 1 343 2 343) (r 0 1) (ψ 0 1) 0 (Real.pi / 3) 0 =
        -Complex.I := by
      rw [relBarRpEntry_def, hwn1, show r 0 1 = 1 from rfl, show ψ 0 1 = 0 from rfl, sub_zero,
        sub_zero, Real.cos_pi_div_three, Real.cos_zero, ← Complex.ofReal_neg,
        show -(Real.pi * 1 * (1 / 2) * 1 : ℝ) = -(Real.pi / 2) by ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      simp
    have h10 : relBarRpEntry (waveNumberBin 1 343 2 343) (r 1 0) (ψ 1 0) 0 (Real.pi / 3) 0 =
        Complex.I := by
      rw [relBarRpEntry_def, hwn1, show r 1 0 = 1 from rfl, show ψ 1 0 = Real.pi from rfl, sub_zero,
        Real.cos_sub_pi, Real.cos_pi_div_three, Real.cos_zero, ← Complex.ofReal_neg,
        show -(Real.pi * 1 * -(1 / 2) * 1 : ℝ) = Real.pi / 2 by ring,
        Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    ext i j; fin_cases i <;> fin_cases j
    · simp [binRelBarRp_apply, relBarRpEntry_def, r]
    · simp only [Fin.zero_eta, Fin.mk_one, binRelBarRp_apply, Pi.zero_apply, h01, outerSelf_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; simp
    · simp only [Fin.zero_eta, Fin.mk_one, binRelBarRp_apply, Pi.zero_apply, h10, outerSelf_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; simp
    · simp [binRelBarRp_apply, relBarRpEntry_def, r]
  have hcost1_eq : ∀ τ : SourceTag → ℝ,
      freqCost (Ry 1) (barRx 1) (binRelBarRp 1 343 2 343 r ψ 0 (Real.pi / 3) 0)
        (barRγ 1) 1 1 τ =
      2 * (τ .desired + τ .interferer + τ .isotropic + τ .white - 4) ^ 2 +
        2 * (τ .desired + 1) ^ 2 + 2 * (1 - τ .interferer) ^ 2 := fun τ ↦ by
    rw [freqCost_def, hRx1, hRp1, hRγ1, Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Fin.sum_univ_two, modelResidual_def, shiftedObsCov_def, sum_sourceTag,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, outerSelf_apply,
      sourceMatrices_desired, sourceMatrices_interferer, sourceMatrices_isotropic,
      sourceMatrices_white, Ry, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.zero_re,
      Complex.zero_im, Complex.neg_re, Complex.neg_im, smul_eq_mul]
    norm_num; ring
  let σ₁ := updateVariancesForDoa Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1 (Real.pi / 3) 0 1
  have hσ₁_opt := isMinOn_nonneg_generalConstrainedVariances (Ry 1) (barRx 1)
    (binRelBarRp 1 343 2 343 r ψ 0 (Real.pi / 3) 0) (barRγ 1) 1 1
  let τ₀ : SourceTag → ℝ := fun
    | .desired => 0
    | .interferer => 1
    | .isotropic => 0
    | .white => 3
  have hτ₀_nn : ∀ z, 0 ≤ τ₀ z := fun z ↦ by cases z <;> norm_num [τ₀]
  have hle_two : freqCost (Ry 1) (barRx 1) (binRelBarRp 1 343 2 343 r ψ 0 (Real.pi / 3) 0)
      (barRγ 1) 1 1 σ₁ ≤ 2 := by
    have hle := hσ₁_opt.2 τ₀ hτ₀_nn
    rw [hcost1_eq τ₀] at hle
    norm_num [τ₀] at hle
    exact hle
  have hσ₁_des_nn : 0 ≤ σ₁ .desired := hσ₁_opt.1 .desired
  have hσ₁_vals : σ₁ .desired = 0 ∧ σ₁ .interferer = 1 := by
    rw [hcost1_eq σ₁] at hle_two
    constructor <;> nlinarith [sq_nonneg (σ₁ .desired + σ₁ .interferer + σ₁ .isotropic +
      σ₁ .white - 4), sq_nonneg (1 - σ₁ .interferer)]
  have hgrad_ne : approxGradTheta Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1
      (updateVariancesForDoa Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1 (Real.pi / 3) 0)
      (Real.pi / 3) 0 ≠ 0 := by
    have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
    have hrel01 : relBarRpEntry (waveNumberBin 1 343 2 343) (r 0 1) (ψ 0 1) 0 (Real.pi / 3) 0 =
        -Complex.I := by
      have h := congrArg (fun M ↦ M 0 1) hRp1
      simpa [binRelBarRp_apply, outerSelf_apply] using h
    have hres01 : modelResidual (Ry 1) (barRx 1)
        (binRelBarRp 1 343 2 343 r ψ 0 (Real.pi / 3) 0) (barRγ 1) 1 1 σ₁ 0 1 = 1 := by
      rw [hRx1, hRp1, hRγ1, modelResidual_def, shiftedObsCov_def, sum_sourceTag]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        outerSelf_apply, sourceMatrices_desired, sourceMatrices_interferer,
        sourceMatrices_isotropic, sourceMatrices_white, hσ₁_vals.1, hσ₁_vals.2, Ry,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Complex.star_def, smul_eq_mul]
      simp
    have hG01 : doaPairG Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1
        (updateVariancesForDoa Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1 (Real.pi / 3) 0)
        (Real.pi / 3) 0 0 1 = -1 := by
      rw [doaPairG_def, Fin.sum_univ_two]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Fin.val_one, Nat.cast_one, one_mul,
        zero_add, Pi.zero_apply]
      change r 0 1 * (σ₁ .interferer * (star (modelResidual (Ry 1) (barRx 1)
        (binRelBarRp 1 343 2 343 r ψ 0 (Real.pi / 3) 0) (barRγ 1) 1 1 σ₁ 0 1) *
        relBarRpEntry (waveNumberBin 1 343 2 343) (r 0 1) (ψ 0 1) 0 (Real.pi / 3) 0).im) = -1
      rw [hσ₁_vals.2, hres01, hrel01, show r 0 1 = 1 from rfl]
      simp
    rw [approxGradTheta_def, Fin.sum_univ_two, hf0, hf1, Finset.sum_singleton, Finset.sum_empty,
      add_zero, show ψ 0 1 = 0 from rfl, Pi.zero_apply, Pi.zero_apply, sub_zero, Real.cos_zero,
      mul_one, Real.sin_pi_div_three, hG01]
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  let σs₀ : Fin 2 → SourceTag → ℝ := fun _ _ ↦ 1
  have hσs_nn : ∀ k z, 0 ≤ σs₀ k z := fun _ _ ↦ zero_le_one
  have hmid_nn := updateVariancesForDoa_nonneg Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1
    (Real.pi / 3) 0
  obtain ⟨θ', hlt_mid⟩ := exists_step_doaBroadbandCost_lt_of_approxGradTheta_ne_zero
    (by norm_num) (by norm_num) (by norm_num) hdiag hr hψ
    (fun k ↦ (hRy_pos k).isHermitian) (fun _ ↦ isHermitian_outerSelf _)
    (fun _ ↦ isHermitian_sphericalIsotropicCov _ _) (fun _ ↦ Matrix.isHermitian_one)
    1 hmid_nn (Real.pi / 3) (by simp) hgrad_ne
  have hstep := alternatingMinStep_planarArray_cost_le hpl 343 343 hdx hdy
    (by norm_num : (0 : ℝ) < 1) hRγ_psd hσs_nn hlt_mid.le
  have hc1 := updateVariancesForDoa_cost_le Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1 θ' 0
    hmid_nn
  have hc2 := updateVariancesForDoa_cost_le Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1
    (Real.pi / 3) 0 hσs_nn
  exact ⟨arr, Ry, barRx, barRγ, fun _ ↦ 1, r, ψ, σs₀, Real.pi / 2, 0, 1,
    Real.pi / 3, 0, θ', hpl, rfl, fun m ↦ by fin_cases m <;> simp [arr], by simp [r],
    by norm_num, by simp, hdisp, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hRy_pos, hRγ_psd,
    hσs_nn, hgrad_ne, (hc1.trans_lt hlt_mid).trans_le hc2, hstep.2.2⟩

end Papers.arxiv_2511_10639
