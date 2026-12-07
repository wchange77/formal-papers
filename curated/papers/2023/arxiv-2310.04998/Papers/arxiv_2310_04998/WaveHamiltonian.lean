module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Jose E. Castillo, "High
   Order Mimetic Symplectic Methods For Hamiltonian Systems", arXiv:2310.04998 (v1),
   https://arxiv.org/abs/2310.04998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04998.MimeticContinuum
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Wave Equation Energy Stability and Canonical Hamiltonian Systems

This module formalizes Sections 2.1 ("Wave Equation And Energy Stability", Eqs. 8–20) and 2.2
("Hamiltonian Systems", Eqs. 21–25) of Srinivasan and Castillo, *High Order Mimetic Symplectic
Methods For Hamiltonian Systems* (`arXiv:2310.04998v1`), under standard Lean axioms.

## Main declarations

- Continuum 1D two-way wave energy balance and conservation (Section 2.1):
  - `Papers.«arxiv-2310.04998».continuumWaveEnergy`
  - `Papers.«arxiv-2310.04998».continuumWaveEnergy_nonneg`
  - `Papers.«arxiv-2310.04998».continuumWaveEnergy_eq_zero_iff`
  - `Papers.«arxiv-2310.04998».ut_boundary_eq_zero_of_dirichlet`
  - `Papers.«arxiv-2310.04998».hasDerivAt_continuumWaveEnergy`
  - `Papers.«arxiv-2310.04998».hasDerivAt_continuumWaveEnergy_eq_zero`
- Semi-discrete mimetic wave system, energy balance, and self-adjointness (Section 2.1):
  - `Papers.«arxiv-2310.04998».mimeticLaplacian`
  - `Papers.«arxiv-2310.04998».discreteWaveEnergy`
  - `Papers.«arxiv-2310.04998».discreteWaveEnergy_nonneg`
  - `Papers.«arxiv-2310.04998».discreteWaveEnergy_eq_zero_iff`
  - `Papers.«arxiv-2310.04998».hasDerivAt_discreteWaveEnergy`
  - `Papers.«arxiv-2310.04998».hasDerivAt_discreteWaveEnergy_eq_zero`
  - `Papers.«arxiv-2310.04998».quadInner_mimeticLaplacian_symm`
- Canonical Hamiltonian systems, discrete gradients, and symplectic matrix form (Section 2.2):
  - `Papers.«arxiv-2310.04998».hasDerivAt_separableHamiltonian_eq_zero`
  - `Papers.«arxiv-2310.04998».canonicalSymplecticForm2D`
  - `Papers.«arxiv-2310.04998».hasDerivAt_canonicalSymplecticForm2D_eq_zero`
  - `Papers.«arxiv-2310.04998».discreteWaveGradV`, `Papers.«arxiv-2310.04998».discreteWaveGradU`
  - `Papers.«arxiv-2310.04998».inv_q_smul_discreteWaveGradV`
  - `Papers.«arxiv-2310.04998».inv_q_smul_discreteWaveGradU`
  - `Papers.«arxiv-2310.04998».symplecticJ`
  - `Papers.«arxiv-2310.04998».symplecticJ_mem_symplecticGroup`
  - `Papers.«arxiv-2310.04998».semidiscrete_wave_hamiltonian_ode_interior`

## Source correspondence

- `SymplecticMethods_Report.tex`, Section 2.1 ("Wave Equation And Energy Stability", lines
  148–199, Eqs. 8–20) and Section 2.2 ("Hamiltonian Systems", lines 200–227, Eqs. 21–25).
-/

public section

namespace Papers.arxiv_2310_04998

open MeasureTheory Set Filter Matrix
open scoped Topology Interval

/-! ### Part 1: Continuum 1D Two-Way Wave Equation and Energy Stability (Section 2.1) -/

/-- Continuum wave energy (Hamiltonian) $\mathcal{H}(u, v) = \frac{1}{2} \int_0^1 \left[(u_t)^2
+ (\nabla u)^2\right] \mathrm{d}x$ on the unit interval $[0, 1]$. -/
noncomputable def continuumWaveEnergy (ut ux : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, (ut x ^ 2 + ux x ^ 2)

theorem continuumWaveEnergy_def (ut ux : ℝ → ℝ) :
    continuumWaveEnergy ut ux =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, (ut x ^ 2 + ux x ^ 2) := by rfl

/-- Nonnegativity of the continuum wave energy $\mathcal{H}(u, v) \ge 0$. -/
theorem continuumWaveEnergy_nonneg (ut ux : ℝ → ℝ) :
    0 ≤ continuumWaveEnergy ut ux := by
  rw [continuumWaveEnergy_def]
  refine mul_nonneg (by norm_num) ?_
  refine intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ ?_
  exact add_nonneg (sq_nonneg (ut x)) (sq_nonneg (ux x))

/-- For continuous velocity and spatial gradient fields on $[0, 1]$, vanishing continuum wave
energy characterizes identical vanishing of both fields on $[0, 1]$. -/
theorem continuumWaveEnergy_eq_zero_iff {ut ux : ℝ → ℝ}
    (hut : ContinuousOn ut (Icc (0 : ℝ) 1)) (hux : ContinuousOn ux (Icc (0 : ℝ) 1)) :
    continuumWaveEnergy ut ux = 0 ↔ ∀ x ∈ Icc (0 : ℝ) 1, ut x = 0 ∧ ux x = 0 := by
  rw [continuumWaveEnergy_def, mul_eq_zero]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [hhalf, false_or]
  have hcont : ContinuousOn (fun x ↦ ut x ^ 2 + ux x ^ 2) (Icc (0 : ℝ) 1) :=
    (hut.pow 2).add (hux.pow 2)
  have hnonneg : ∀ x : ℝ, 0 ≤ ut x ^ 2 + ux x ^ 2 :=
    fun x ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hint : IntervalIntegrable (fun x ↦ ut x ^ 2 + ux x ^ 2) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  constructor
  · intro h_int
    by_contra! h_ex
    rcases h_ex with ⟨x₀, hx₀, hne⟩
    have hx₀_pos : 0 < ut x₀ ^ 2 + ux x₀ ^ 2 := by
      refine lt_of_le_of_ne (hnonneg x₀) fun heq0 ↦ ?_
      have hut0 : ut x₀ ^ 2 = 0 := by nlinarith [sq_nonneg (ut x₀), sq_nonneg (ux x₀)]
      have hux0 : ux x₀ ^ 2 = 0 := by nlinarith [sq_nonneg (ut x₀), sq_nonneg (ux x₀)]
      exact hne (sq_eq_zero_iff.mp hut0) (sq_eq_zero_iff.mp hux0)
    have hex_ioo : ∃ y ∈ Ioo (0 : ℝ) 1, 0 < ut y ^ 2 + ux y ^ 2 := by
      by_contra! hall_ioo
      have hx₀_clos : x₀ ∈ closure (Ioo (0 : ℝ) 1) := by
        rwa [closure_Ioo (zero_ne_one' ℝ)]
      have hcont_at : ContinuousWithinAt (fun x ↦ ut x ^ 2 + ux x ^ 2) (Ioo (0 : ℝ) 1) x₀ :=
        (hcont x₀ hx₀).mono Ioo_subset_Icc_self
      have hmem0 : ut x₀ ^ 2 + ux x₀ ^ 2 ∈ closure ({0} : Set ℝ) :=
        hcont_at.mem_closure hx₀_clos fun y hy ↦
          show ut y ^ 2 + ux y ^ 2 ∈ ({0} : Set ℝ) from le_antisymm (hall_ioo y hy) (hnonneg y)
      rw [closure_singleton, mem_singleton_iff] at hmem0
      linarith
    rcases hex_ioo with ⟨y, hy, hy_pos⟩
    have hy_cont : ContinuousAt (fun x ↦ ut x ^ 2 + ux x ^ 2) y :=
      hcont.continuousAt (Icc_mem_nhds hy.1 hy.2)
    have hnhds : ∀ᶠ z in 𝓝 y, 0 < ut z ^ 2 + ux z ^ 2 :=
      hy_cont.eventually (Ioi_mem_nhds hy_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
    let a := max 0 (y - δ / 2)
    let b := min 1 (y + δ / 2)
    have hab : a < b := by
      simp only [a, b, max_lt_iff, lt_min_iff]
      refine ⟨⟨zero_lt_one, by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith⟩⟩
    have hsub_uIcc : [[a, b]] ⊆ [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (le_max_left 0 _) (min_le_left 1 _)
    have hpos_ab : ∀ z ∈ Ioo a b, 0 < ut z ^ 2 + ux z ^ 2 := by
      intro z hz
      refine hδ ?_
      rw [Real.dist_eq, abs_lt]
      have ha_le : y - δ / 2 ≤ a := le_max_right _ _
      have hb_le : b ≤ y + δ / 2 := min_le_right _ _
      constructor <;> linarith [hz.1, hz.2]
    have h_int_pos : 0 < ∫ x in a..b, (ut x ^ 2 + ux x ^ 2) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hint.mono_set hsub_uIcc) hpos_ab hab
    have h_mono := intervalIntegral.integral_mono_interval (le_max_left 0 _) hab.le
      (min_le_left 1 _) (Filter.Eventually.of_forall hnonneg) hint
    linarith
  · intro h
    have hcongr : (∫ x in (0 : ℝ)..1, (ut x ^ 2 + ux x ^ 2)) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      rcases h x hx with ⟨h1, h2⟩
      simp [h1, h2]
    rw [hcongr, intervalIntegral.integral_zero]

/-- Homogeneous Dirichlet boundary conditions $u(s, 0) = u(s, 1) = 0$ for $s$ near $t$ force the
time derivative $u_t$ to vanish at both endpoints $x = 0$ and $x = 1$. -/
theorem ut_boundary_eq_zero_of_dirichlet {u ut : ℝ → ℝ → ℝ} {t : ℝ}
    (hbc : ∀ᶠ s in 𝓝 t, u s 0 = 0 ∧ u s 1 = 0)
    (hut0 : HasDerivAt (fun s ↦ u s 0) (ut t 0) t)
    (hut1 : HasDerivAt (fun s ↦ u s 1) (ut t 1) t) :
    ut t 0 = 0 ∧ ut t 1 = 0 := by
  have heq0 : (fun s ↦ u s 0) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := hbc.mono fun _ h ↦ h.1
  have heq1 : (fun s ↦ u s 1) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := hbc.mono fun _ h ↦ h.2
  have h0 : HasDerivAt (fun s ↦ u s 0) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq0
  have h1 : HasDerivAt (fun s ↦ u s 1) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq1
  exact ⟨hut0.unique h0, hut1.unique h1⟩

/-- Continuum integration-by-parts energy step (Eq. 16): for smooth fields on $[0, 1]$ satisfying
$u_{tt} = u_{xx} + \mathcal{F}$ and $u_{xt} = (u_t)_x$,
$\int_0^1 u_t (u_{tt} - \mathcal{F})\,\mathrm{d}x = u_x(t, 1) u_t(t, 1) - u_x(t, 0) u_t(t, 0)
- \int_0^1 u_x u_{xt}\,\mathrm{d}x$. -/
theorem continuum_wave_energy_ibp {ut utt ux uxt F : ℝ → ℝ → ℝ} (t : ℝ)
    (huxx : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (ux t) (utt t x - F t x) x)
    (huxt : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (ut t) (uxt t x) x)
    (huxx_int : IntervalIntegrable (fun x ↦ utt t x - F t x) volume 0 1)
    (huxt_int : IntervalIntegrable (uxt t) volume 0 1) :
    (∫ x in (0 : ℝ)..1, ut t x * (utt t x - F t x)) =
      ux t 1 * ut t 1 - ux t 0 * ut t 0 - ∫ x in (0 : ℝ)..1, ux t x * uxt t x := by
  have huIcc : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  have hibp := integration_by_parts_unitInterval huxt huxx huxt_int huxx_int
  have h1 : (∫ x in (0 : ℝ)..1, ut t x * deriv (ux t) x) =
      ∫ x in (0 : ℝ)..1, ut t x * (utt t x - F t x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    rw [(huxx x hx).deriv]
  have h2 : (∫ x in (0 : ℝ)..1, deriv (ut t) x * ux t x) =
      ∫ x in (0 : ℝ)..1, ux t x * uxt t x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    rw [(huxt x hx).deriv, mul_comm]
  rw [h1, h2] at hibp
  linarith

/-- Continuum wave energy balance law (Eqs. 14, 16, 18): for a smooth solution of the forced 1D
two-way wave equation $u_{tt} = u_{xx} + \mathcal{F}$ on $[0, 1]$ with homogeneous Dirichlet
boundary conditions $u(s, 0) = u(s, 1) = 0$, the rate of change of the wave energy equals the
external power input $\int_0^1 u_t(t, x) \mathcal{F}(t, x)\,\mathrm{d}x$. -/
theorem hasDerivAt_continuumWaveEnergy {u ut utt ux uxt F : ℝ → ℝ → ℝ} {t : ℝ}
    (hbc : ∀ᶠ s in 𝓝 t, u s 0 = 0 ∧ u s 1 = 0)
    (hut0 : HasDerivAt (fun s ↦ u s 0) (ut t 0) t)
    (hut1 : HasDerivAt (fun s ↦ u s 1) (ut t 1) t)
    (huxx : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (ux t) (utt t x - F t x) x)
    (huxt : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (ut t) (uxt t x) x)
    (hut_t : ∀ s ∈ Icc (t - 1) (t + 1), ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ ut τ x) (utt s x) s)
    (hux_t : ∀ s ∈ Icc (t - 1) (t + 1), ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ ux τ x) (uxt s x) s)
    (hut_cont : ContinuousOn (Function.uncurry ut) (Icc (t - 1) (t + 1) ×ˢ Icc (0 : ℝ) 1))
    (hutt_cont : ContinuousOn (Function.uncurry utt) (Icc (t - 1) (t + 1) ×ˢ Icc (0 : ℝ) 1))
    (hux_cont : ContinuousOn (Function.uncurry ux) (Icc (t - 1) (t + 1) ×ˢ Icc (0 : ℝ) 1))
    (huxt_cont : ContinuousOn (Function.uncurry uxt) (Icc (t - 1) (t + 1) ×ˢ Icc (0 : ℝ) 1))
    (hF_cont : ContinuousOn (F t) (Icc (0 : ℝ) 1)) :
    HasDerivAt (fun s ↦ continuumWaveEnergy (ut s) (ux s))
      (∫ x in (0 : ℝ)..1, ut t x * F t x) t := by
  let S : Set ℝ := Ioo (t - 1) (t + 1)
  let K : Set ℝ := Icc (t - 1) (t + 1)
  let I : Set ℝ := Icc (0 : ℝ) 1
  have hS_nhds : S ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have htK : t ∈ K := ⟨by linarith, by linarith⟩
  have hSK : S ⊆ K := Ioo_subset_Icc_self
  let integrand : ℝ → ℝ → ℝ := fun s x ↦ ut s x ^ 2 + ux s x ^ 2
  let dIntegrand : ℝ → ℝ → ℝ := fun s x ↦ 2 * (ut s x * utt s x + ux s x * uxt s x)
  have hd_cont : ContinuousOn (Function.uncurry dIntegrand) (K ×ˢ I) := by
    refine continuousOn_const.mul ?_
    exact (hut_cont.mul hutt_cont).add (hux_cont.mul huxt_cont)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hd_cont
  have huIoc : Ι (0 : ℝ) 1 = Ioc (0 : ℝ) 1 := uIoc_of_le zero_le_one
  have hslice : ∀ {g : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry g) (K ×ˢ I) →
      ∀ s ∈ K, ContinuousOn (g s) I := by
    intro g hg s hs
    exact hg.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hs, hx⟩
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (integrand s) (volume.restrict (Ι 0 1)) := by
    refine Filter.Eventually.mono hS_nhds fun s hs ↦ ?_
    have hsK : s ∈ K := hSK hs
    have hcont_s : ContinuousOn (integrand s) I :=
      ((hslice hut_cont s hsK).pow 2).add ((hslice hux_cont s hsK).pow 2)
    rw [huIoc]
    exact (hcont_s.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (integrand t) volume 0 1 :=
    (((hslice hut_cont t htK).pow 2).add
      ((hslice hux_cont t htK).pow 2)).intervalIntegrable_of_Icc zero_le_one
  have hF'_meas : AEStronglyMeasurable (dIntegrand t) (volume.restrict (Ι 0 1)) := by
    rw [huIoc]
    exact ((hslice hd_cont t htK).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 → ∀ s ∈ S, ‖dIntegrand s x‖ ≤ C := by
    refine Filter.Eventually.of_forall fun x hx s hs ↦ ?_
    rw [huIoc] at hx
    exact hC (s, x) ⟨hSK hs, Ioc_subset_Icc_self hx⟩
  have h_diff : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 →
      ∀ s ∈ S, HasDerivAt (fun τ ↦ integrand τ x) (dIntegrand s x) s := by
    refine Filter.Eventually.of_forall fun x hx s hs ↦ ?_
    rw [huIoc] at hx
    have hxI : x ∈ I := Ioc_subset_Icc_self hx
    have hsK : s ∈ K := hSK hs
    have hsum := ((hut_t s hsK x hxI).pow 2).add ((hux_t s hsK x hxI).pow 2)
    have heq : ((2 : ℕ) : ℝ) * ut s x ^ (2 - 1) * utt s x +
        ((2 : ℕ) : ℝ) * ux s x ^ (2 - 1) * uxt s x = dIntegrand s x := by
      dsimp [dIntegrand]
      norm_num
      ring
    rwa [heq] at hsum
  have hparam := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hS_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have hhalf := hparam.const_mul (1 / 2 : ℝ)
  have hut_t0 : ContinuousOn (ut t) I := hslice hut_cont t htK
  have hutt_t0 : ContinuousOn (utt t) I := hslice hutt_cont t htK
  have hux_t0 : ContinuousOn (ux t) I := hslice hux_cont t htK
  have huxt_t0 : ContinuousOn (uxt t) I := hslice huxt_cont t htK
  have huxx_int : IntervalIntegrable (fun x ↦ utt t x - F t x) volume 0 1 :=
    (hutt_t0.sub hF_cont).intervalIntegrable_of_Icc zero_le_one
  have huxt_int : IntervalIntegrable (uxt t) volume 0 1 :=
    huxt_t0.intervalIntegrable_of_Icc zero_le_one
  have hibp := continuum_wave_energy_ibp t huxx huxt huxx_int huxt_int
  obtain ⟨hut_bc0, hut_bc1⟩ := ut_boundary_eq_zero_of_dirichlet hbc hut0 hut1
  rw [hut_bc0, hut_bc1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hint1 : IntervalIntegrable (fun x ↦ ut t x * utt t x) volume 0 1 :=
    (hut_t0.mul hutt_t0).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun x ↦ ux t x * uxt t x) volume 0 1 :=
    (hux_t0.mul huxt_t0).intervalIntegrable_of_Icc zero_le_one
  have hintF : IntervalIntegrable (fun x ↦ ut t x * F t x) volume 0 1 :=
    (hut_t0.mul hF_cont).intervalIntegrable_of_Icc zero_le_one
  have hsplit : (∫ x in (0 : ℝ)..1, ut t x * (utt t x - F t x)) =
      (∫ x in (0 : ℝ)..1, ut t x * utt t x) - ∫ x in (0 : ℝ)..1, ut t x * F t x := by
    have hfun : (fun x ↦ ut t x * (utt t x - F t x)) =
        fun x ↦ ut t x * utt t x - ut t x * F t x := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_sub hint1 hintF]
  have hderiv_eq : (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, dIntegrand t x) =
      ∫ x in (0 : ℝ)..1, ut t x * F t x := by
    have hd_pull : (∫ x in (0 : ℝ)..1, dIntegrand t x) =
        2 * ((∫ x in (0 : ℝ)..1, ut t x * utt t x) + ∫ x in (0 : ℝ)..1, ux t x * uxt t x) := by
      dsimp [dIntegrand]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2]
    rw [hd_pull]
    linarith
  rwa [hderiv_eq] at hhalf

/-- Continuum Hamiltonian conservation (Eq. 20): when the external source term vanishes
($\mathcal{F}(t, \cdot) = 0$), the continuum wave energy $\mathcal{H}(u, u_t)$ has zero time
derivative. -/
theorem hasDerivAt_continuumWaveEnergy_eq_zero {u ut utt ux uxt F : ℝ → ℝ → ℝ} {t : ℝ}
    (hbc : ∀ᶠ s in 𝓝 t, u s 0 = 0 ∧ u s 1 = 0)
    (hut0 : HasDerivAt (fun s ↦ u s 0) (ut t 0) t)
    (hut1 : HasDerivAt (fun s ↦ u s 1) (ut t 1) t)
    (huxx : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (ux t) (utt t x - F t x) x)
    (huxt : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (ut t) (uxt t x) x)
    (hut_t : ∀ s ∈ Icc (t - 1) (t + 1), ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ ut τ x) (utt s x) s)
    (hux_t : ∀ s ∈ Icc (t - 1) (t + 1), ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ ux τ x) (uxt s x) s)
    (hut_cont : ContinuousOn (Function.uncurry ut) (Icc (t - 1) (t + 1) ×ˢ Icc (0 : ℝ) 1))
    (hutt_cont : ContinuousOn (Function.uncurry utt) (Icc (t - 1) (t + 1) ×ˢ Icc (0 : ℝ) 1))
    (hux_cont : ContinuousOn (Function.uncurry ux) (Icc (t - 1) (t + 1) ×ˢ Icc (0 : ℝ) 1))
    (huxt_cont : ContinuousOn (Function.uncurry uxt) (Icc (t - 1) (t + 1) ×ˢ Icc (0 : ℝ) 1))
    (hF_zero : F t = 0) :
    HasDerivAt (fun s ↦ continuumWaveEnergy (ut s) (ux s)) 0 t := by
  have hF_cont : ContinuousOn (F t) (Icc (0 : ℝ) 1) := by
    rw [hF_zero]
    exact continuousOn_const
  have h := hasDerivAt_continuumWaveEnergy hbc hut0 hut1 huxx huxt hut_t hux_t
    hut_cont hutt_cont hux_cont huxt_cont hF_cont
  have hzero : (∫ x in (0 : ℝ)..1, ut t x * F t x) = 0 := by
    simp [hF_zero]
  rwa [hzero] at h

/-! ### Part 2: Semi-Discrete Mimetic Wave System and Discrete Energy Stability -/

/-- Mimetic discrete Laplacian $\mathbf{L} = \hat{\mathbf{D}} \mathbf{G} \in
\mathbb{R}^{(N+2) \times (N+2)}$ (Eq. 22). -/
def mimeticLaplacian {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  augmentDiv D * G

theorem mimeticLaplacian_def {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) :
    mimeticLaplacian D G = augmentDiv D * G := by rfl

@[simp, grind =]
theorem mimeticLaplacian_mulVec {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u : Fin (N + 2) → ℝ) :
    mimeticLaplacian D G *ᵥ u = augmentDiv D *ᵥ (G *ᵥ u) := by
  rw [mimeticLaplacian_def, Matrix.mulVec_mulVec]

@[simp]
theorem mimeticLaplacian_mulVec_zero {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u : Fin (N + 2) → ℝ) :
    (mimeticLaplacian D G *ᵥ u) 0 = 0 := by
  rw [mimeticLaplacian_mulVec, augmentDiv_mulVec_zero]

@[simp]
theorem mimeticLaplacian_mulVec_last {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u : Fin (N + 2) → ℝ) :
    (mimeticLaplacian D G *ᵥ u) (Fin.last (N + 1)) = 0 := by
  rw [mimeticLaplacian_mulVec, augmentDiv_mulVec_last]

theorem isDirichletVec_mimeticLaplacian_mulVec {N : ℕ} (D : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u : Fin (N + 2) → ℝ) :
    IsDirichletVec (mimeticLaplacian D G *ᵥ u) :=
  ⟨mimeticLaplacian_mulVec_zero D G u, mimeticLaplacian_mulVec_last D G u⟩

/-- Discrete mimetic wave energy (Hamiltonian) $\mathbf{H}(\mathbf{u}, \mathbf{v}) =
\frac{1}{2} \left( \langle \mathbf{v}, \mathbf{v} \rangle_Q + \langle \mathbf{G}\mathbf{u},
\mathbf{G}\mathbf{u} \rangle_P \right)$ (Eq. 20). -/
noncomputable def discreteWaveEnergy {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u v : Fin (N + 2) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (quadInner q v v + quadInner p (G *ᵥ u) (G *ᵥ u))

theorem discreteWaveEnergy_def {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u v : Fin (N + 2) → ℝ) :
    discreteWaveEnergy q p G u v =
      (1 / 2 : ℝ) * (quadInner q v v + quadInner p (G *ᵥ u) (G *ᵥ u)) := by rfl

/-- Nonnegativity of the discrete mimetic wave energy for nonnegative quadrature weights. -/
theorem discreteWaveEnergy_nonneg {N : ℕ} {q : Fin (N + 2) → ℝ} {p : Fin (N + 1) → ℝ}
    (hq : ∀ k, 0 ≤ q k) (hp : ∀ j, 0 ≤ p j)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u v : Fin (N + 2) → ℝ) :
    0 ≤ discreteWaveEnergy q p G u v := by
  rw [discreteWaveEnergy_def]
  exact mul_nonneg (by norm_num)
    (add_nonneg (quadInner_self_nonneg hq v) (quadInner_self_nonneg hp (G *ᵥ u)))

/-- For strictly positive quadrature weights and a gradient operator with trivial Dirichlet
kernel, vanishing discrete wave energy characterizes $(\mathbf{u}, \mathbf{v}) = (0, 0)$. -/
theorem discreteWaveEnergy_eq_zero_iff {N : ℕ} {q : Fin (N + 2) → ℝ} {p : Fin (N + 1) → ℝ}
    (hq : ∀ k, 0 < q k) (hp : ∀ j, 0 < p j)
    {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hG_ker : ∀ w : Fin (N + 2) → ℝ, IsDirichletVec w → G *ᵥ w = 0 → w = 0)
    {u v : Fin (N + 2) → ℝ} (hu : IsDirichletVec u) :
    discreteWaveEnergy q p G u v = 0 ↔ u = 0 ∧ v = 0 := by
  rw [discreteWaveEnergy_def, mul_eq_zero]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [hhalf, false_or]
  rw [add_eq_zero_iff_of_nonneg (quadInner_self_nonneg (fun k ↦ (hq k).le) v)
    (quadInner_self_nonneg (fun j ↦ (hp j).le) (G *ᵥ u))]
  rw [quadInner_self_eq_zero_iff hq, quadInner_self_eq_zero_iff hp]
  constructor
  · rintro ⟨hv, hGu⟩
    exact ⟨hG_ker u hu hGu, hv⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, Matrix.mulVec_zero G⟩

/-- General semi-discrete mimetic wave energy balance with boundary operator $\hat{\mathbf{B}}$
(Eqs. 15, 17): for $\mathbf{u}_{tt} = \hat{\mathbf{D}}\mathbf{G}\mathbf{u} + F$,
$\frac{\mathrm{d}}{\mathrm{d}t}\mathbf{H}(\mathbf{u}, \mathbf{u}_t) =
\langle \hat{\mathbf{B}}\mathbf{G}\mathbf{u}, \mathbf{u}_t \rangle +
\langle \mathbf{u}_t, F \rangle_Q$. -/
theorem hasDerivAt_discreteWaveEnergy {N : ℕ}
    (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin N) (Fin (N + 1)) ℝ) (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    {u ut utt F : ℝ → Fin (N + 2) → ℝ} {t : ℝ}
    (hu : ∀ k, HasDerivAt (fun s ↦ u s k) (ut t k) t)
    (hut : ∀ k, HasDerivAt (fun s ↦ ut s k) (utt t k) t)
    (hpde : utt t = mimeticLaplacian D G *ᵥ u t + F t) :
    HasDerivAt (fun s ↦ discreteWaveEnergy q p G (u s) (ut s))
      (dotProduct (mimeticBoundaryOp q p D G *ᵥ (G *ᵥ u t)) (ut t) +
        quadInner q (ut t) (F t)) t := by
  have hGu : ∀ j : Fin (N + 1),
      HasDerivAt (fun s ↦ (G *ᵥ u s) j) ((G *ᵥ ut t) j) t := by
    intro j
    simp only [Matrix.mulVec, dotProduct]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (hu k).const_mul (G j k)
  have hkin := hasDerivAt_half_quadInner_self q (u' := utt) hut
  have hpot := hasDerivAt_half_quadInner_self p (u' := fun _ ↦ G *ᵥ ut t) hGu
  have hsum := hkin.fun_add hpot
  have hfun : (fun s ↦ (1 / 2 : ℝ) * quadInner q (ut s) (ut s) +
      (1 / 2 : ℝ) * quadInner p (G *ᵥ u s) (G *ᵥ u s)) =
      fun s ↦ discreteWaveEnergy q p G (u s) (ut s) := by
    ext s
    rw [discreteWaveEnergy_def]
    ring
  rw [hfun] at hsum
  have hgauss := discrete_gauss_divergence_mimetic q p D G (G *ᵥ u t) (ut t)
  have hderiv_eq : quadInner q (ut t) (utt t) + quadInner p (G *ᵥ u t) (G *ᵥ ut t) =
      dotProduct (mimeticBoundaryOp q p D G *ᵥ (G *ᵥ u t)) (ut t) +
        quadInner q (ut t) (F t) := by
    rw [hpde, quadInner_add_right, mimeticLaplacian_mulVec,
      quadInner_comm q (ut t) (augmentDiv D *ᵥ (G *ᵥ u t))]
    linarith
  rwa [hderiv_eq] at hsum

/-- Discrete Hamiltonian conservation under interior duality and homogeneous Dirichlet boundary
conditions when $F = 0$ (Eq. 19, lines 191–196). -/
theorem hasDerivAt_discreteWaveEnergy_eq_zero {N : ℕ}
    {q : Fin (N + 2) → ℝ} {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin N) (Fin (N + 1)) ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hInt : HasInteriorDuality q p D G)
    {u ut utt F : ℝ → Fin (N + 2) → ℝ} {t : ℝ}
    (hu : ∀ k, HasDerivAt (fun s ↦ u s k) (ut t k) t)
    (hut : ∀ k, HasDerivAt (fun s ↦ ut s k) (utt t k) t)
    (hpde : utt t = mimeticLaplacian D G *ᵥ u t + F t)
    (hut_dir : IsDirichletVec (ut t))
    (hF : F t = 0) :
    HasDerivAt (fun s ↦ discreteWaveEnergy q p G (u s) (ut s)) 0 t := by
  have h := hasDerivAt_discreteWaveEnergy q p D G hu hut hpde
  have hb0 := dotProduct_mimeticBoundaryOp_mulVec_eq_zero_of_dirichlet hInt (G *ᵥ u t) hut_dir
  rw [hb0, hF, quadInner_zero_right, add_zero] at h
  exact h

/-- Self-adjointness of the mimetic Laplacian $\mathbf{L} = \hat{\mathbf{D}}\mathbf{G}$ with
respect to $\langle \cdot, \cdot \rangle_Q$ on homogeneous Dirichlet vectors under interior
duality. -/
theorem quadInner_mimeticLaplacian_symm {N : ℕ}
    {q : Fin (N + 2) → ℝ} {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin N) (Fin (N + 1)) ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hInt : HasInteriorDuality q p D G)
    {u w : Fin (N + 2) → ℝ} (hu : IsDirichletVec u) (hw : IsDirichletVec w) :
    quadInner q (mimeticLaplacian D G *ᵥ u) w = quadInner q u (mimeticLaplacian D G *ᵥ w) := by
  rw [mimeticLaplacian_mulVec, quadInner_augmentDiv_eq_neg_of_dirichlet hInt (G *ᵥ u) hw,
    quadInner_comm p (G *ᵥ u) (G *ᵥ w),
    ← quadInner_augmentDiv_eq_neg_of_dirichlet hInt (G *ᵥ w) hu,
    ← mimeticLaplacian_mulVec, quadInner_comm]

/-- Negative semidefiniteness of the mimetic Laplacian $\mathbf{L} = \hat{\mathbf{D}}\mathbf{G}$
with respect to $\langle \cdot, \cdot \rangle_Q$ on Dirichlet vectors for nonnegative weights
$p \ge 0$. -/
theorem quadInner_mimeticLaplacian_self_nonpos {N : ℕ}
    {q : Fin (N + 2) → ℝ} {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin N) (Fin (N + 1)) ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hInt : HasInteriorDuality q p D G) (hp : ∀ j, 0 ≤ p j)
    {u : Fin (N + 2) → ℝ} (hu : IsDirichletVec u) :
    quadInner q (mimeticLaplacian D G *ᵥ u) u ≤ 0 := by
  rw [mimeticLaplacian_mulVec, quadInner_augmentDiv_eq_neg_of_dirichlet hInt (G *ᵥ u) hu]
  exact neg_nonpos.mpr (quadInner_self_nonneg hp (G *ᵥ u))

/-! ### Part 3: Canonical Hamiltonian Systems and Symplectic ODE Form (Section 2.2) -/

/-- Exact Hamiltonian conservation along a separable canonical Hamiltonian flow
$p_t = -\partial_q \mathcal{H}(p, q)$, $q_t = \partial_p \mathcal{H}(p, q)$ with
$\mathcal{H}(p, q) = \mathcal{T}(p) + \mathcal{V}(q)$ (Eq. 21). -/
theorem hasDerivAt_separableHamiltonian_eq_zero {T V p q T' V' pt qt : ℝ → ℝ} {t : ℝ}
    (hT : HasDerivAt T (T' (p t)) (p t))
    (hV : HasDerivAt V (V' (q t)) (q t))
    (hp : HasDerivAt p (pt t) t)
    (hq : HasDerivAt q (qt t) t)
    (hham_p : pt t = -V' (q t))
    (hham_q : qt t = T' (p t)) :
    HasDerivAt (fun s ↦ T (p s) + V (q s)) 0 t := by
  have hTp : HasDerivAt (fun s ↦ T (p s)) (T' (p t) * pt t) t := hT.comp t hp
  have hVq : HasDerivAt (fun s ↦ V (q s)) (V' (q t) * qt t) t := hV.comp t hq
  have hsum := hTp.fun_add hVq
  have hzero : T' (p t) * pt t + V' (q t) * qt t = 0 := by
    rw [hham_p, hham_q]
    ring
  rwa [hzero] at hsum

/-- Canonical symplectic 2-form $\omega((\delta p_1, \delta q_1), (\delta p_2, \delta q_2)) =
\delta p_1 \delta q_2 - \delta p_2 \delta q_1$ (Section 2.2, footnote 1). -/
def canonicalSymplecticForm2D (ξ₁ ξ₂ : ℝ × ℝ) : ℝ :=
  ξ₁.1 * ξ₂.2 - ξ₂.1 * ξ₁.2

theorem canonicalSymplecticForm2D_def (ξ₁ ξ₂ : ℝ × ℝ) :
    canonicalSymplecticForm2D ξ₁ ξ₂ = ξ₁.1 * ξ₂.2 - ξ₂.1 * ξ₁.2 := by rfl

@[simp, grind =]
theorem canonicalSymplecticForm2D_apply (p₁ q₁ p₂ q₂ : ℝ) :
    canonicalSymplecticForm2D (p₁, q₁) (p₂, q₂) = p₁ * q₂ - p₂ * q₁ := by rfl

theorem canonicalSymplecticForm2D_swap (ξ₁ ξ₂ : ℝ × ℝ) :
    canonicalSymplecticForm2D ξ₂ ξ₁ = -canonicalSymplecticForm2D ξ₁ ξ₂ := by
  simp only [canonicalSymplecticForm2D_def]
  ring

@[simp]
theorem canonicalSymplecticForm2D_self (ξ : ℝ × ℝ) :
    canonicalSymplecticForm2D ξ ξ = 0 := by
  simp only [canonicalSymplecticForm2D_def]
  ring

/-- Conservation of the canonical symplectic 2-form $\mathrm{d}p \wedge \mathrm{d}q$ along
linearized variations of a separable Hamiltonian system
$\delta p_t = -\mathcal{V}''(q)\,\delta q$, $\delta q_t = \mathcal{T}''(p)\,\delta p$
(Section 2.2, lines 202–204). -/
theorem hasDerivAt_canonicalSymplecticForm2D_eq_zero
    {δp₁ δq₁ δp₂ δq₂ δp₁' δq₁' δp₂' δq₂' : ℝ → ℝ} {t T'' V'' : ℝ}
    (hp₁ : HasDerivAt δp₁ (δp₁' t) t)
    (hq₁ : HasDerivAt δq₁ (δq₁' t) t)
    (hp₂ : HasDerivAt δp₂ (δp₂' t) t)
    (hq₂ : HasDerivAt δq₂ (δq₂' t) t)
    (hlin_p₁ : δp₁' t = -V'' * δq₁ t)
    (hlin_q₁ : δq₁' t = T'' * δp₁ t)
    (hlin_p₂ : δp₂' t = -V'' * δq₂ t)
    (hlin_q₂ : δq₂' t = T'' * δp₂ t) :
    HasDerivAt (fun s ↦ canonicalSymplecticForm2D (δp₁ s, δq₁ s) (δp₂ s, δq₂ s)) 0 t := by
  have h1 := hp₁.mul hq₂
  have h2 := hp₂.mul hq₁
  have hsub := h1.sub h2
  have hzero : δp₁' t * δq₂ t + δp₁ t * δq₂' t - (δp₂' t * δq₁ t + δp₂ t * δq₁' t) = 0 := by
    rw [hlin_p₁, hlin_q₁, hlin_p₂, hlin_q₂]
    ring
  rwa [hzero] at hsub

/-- Velocity gradient $\nabla_{\mathbf{v}} \mathbf{H}(\mathbf{u}, \mathbf{v}) = Q \mathbf{v}$
of the discrete wave energy (Eq. 23). -/
def discreteWaveGradV {N : ℕ} (q : Fin (N + 2) → ℝ) (v : Fin (N + 2) → ℝ) :
    Fin (N + 2) → ℝ :=
  Matrix.diagonal q *ᵥ v

theorem discreteWaveGradV_def {N : ℕ} (q : Fin (N + 2) → ℝ) (v : Fin (N + 2) → ℝ) :
    discreteWaveGradV q v = Matrix.diagonal q *ᵥ v := by rfl

@[simp, grind =]
theorem discreteWaveGradV_apply {N : ℕ} (q : Fin (N + 2) → ℝ) (v : Fin (N + 2) → ℝ)
    (k : Fin (N + 2)) :
    discreteWaveGradV q v k = q k * v k := by
  simp [discreteWaveGradV, Matrix.mulVec_diagonal]

/-- Directional derivative identity confirming $\nabla_{\mathbf{v}} \mathbf{H}(\mathbf{u},
\mathbf{v}) = Q\mathbf{v}$ as the gradient of `discreteWaveEnergy` with respect to $\mathbf{v}$. -/
theorem hasDerivAt_discreteWaveEnergy_v {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u v δv : Fin (N + 2) → ℝ) :
    HasDerivAt (fun s : ℝ ↦ discreteWaveEnergy q p G u (v + s • δv))
      (dotProduct (discreteWaveGradV q v) δv) 0 := by
  have hv : ∀ k : Fin (N + 2), HasDerivAt (fun s : ℝ ↦ (v + s • δv) k) (δv k) 0 := by
    intro k
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δv k)).const_add (v k)
  have h1 := hasDerivAt_half_quadInner_self q (u' := fun _ ↦ δv) hv
  have h2 := hasDerivAt_const (0 : ℝ) ((1 / 2 : ℝ) * quadInner p (G *ᵥ u) (G *ᵥ u))
  have hsum := h1.fun_add h2
  have hfun : (fun s : ℝ ↦ (1 / 2 : ℝ) * quadInner q (v + s • δv) (v + s • δv) +
      (1 / 2 : ℝ) * quadInner p (G *ᵥ u) (G *ᵥ u)) =
      fun s : ℝ ↦ discreteWaveEnergy q p G u (v + s • δv) := by
    ext s
    rw [discreteWaveEnergy_def]
    ring
  rw [hfun, add_zero] at hsum
  have heq : quadInner q (v + (0 : ℝ) • δv) δv = dotProduct (discreteWaveGradV q v) δv := by
    simp only [zero_smul, add_zero, quadInner_apply, dotProduct, discreteWaveGradV_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rwa [heq] at hsum

/-- Displacement gradient $\nabla_{\mathbf{u}} \mathbf{H}(\mathbf{u}, \mathbf{v}) =
\mathbf{G}^T P \mathbf{G} \mathbf{u}$ of the discrete wave energy (Eq. 24). -/
def discreteWaveGradU {N : ℕ} (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u : Fin (N + 2) → ℝ) :
    Fin (N + 2) → ℝ :=
  Gᵀ *ᵥ (Matrix.diagonal p *ᵥ (G *ᵥ u))

theorem discreteWaveGradU_def {N : ℕ} (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u : Fin (N + 2) → ℝ) :
    discreteWaveGradU p G u = Gᵀ *ᵥ (Matrix.diagonal p *ᵥ (G *ᵥ u)) := by rfl

@[simp, grind =]
theorem discreteWaveGradU_apply {N : ℕ} (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u : Fin (N + 2) → ℝ)
    (k : Fin (N + 2)) :
    discreteWaveGradU p G u k = ∑ j : Fin (N + 1), G j k * (p j * (G *ᵥ u) j) := by
  simp [discreteWaveGradU, Matrix.mulVec, dotProduct, Matrix.diagonal]

/-- Directional derivative identity confirming $\nabla_{\mathbf{u}} \mathbf{H}(\mathbf{u},
\mathbf{v}) = \mathbf{G}^T P \mathbf{G} \mathbf{u}$ as the gradient of `discreteWaveEnergy`
with respect to $\mathbf{u}$. -/
theorem hasDerivAt_discreteWaveEnergy_u {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u δu v : Fin (N + 2) → ℝ) :
    HasDerivAt (fun s : ℝ ↦ discreteWaveEnergy q p G (u + s • δu) v)
      (dotProduct (discreteWaveGradU p G u) δu) 0 := by
  have hGu : ∀ j : Fin (N + 1),
      HasDerivAt (fun s : ℝ ↦ (G *ᵥ (u + s • δu)) j) ((G *ᵥ δu) j) 0 := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hk : HasDerivAt (fun s : ℝ ↦ u k + s * δu k) (δu k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δu k)).const_add (u k)
    simpa [mul_add, mul_left_comm] using hk.const_mul (G j k)
  have h1 := hasDerivAt_const (0 : ℝ) ((1 / 2 : ℝ) * quadInner q v v)
  have h2 := hasDerivAt_half_quadInner_self p (u' := fun _ ↦ G *ᵥ δu) hGu
  have hsum := h1.fun_add h2
  have hfun : (fun s : ℝ ↦ (1 / 2 : ℝ) * quadInner q v v +
      (1 / 2 : ℝ) * quadInner p (G *ᵥ (u + s • δu)) (G *ᵥ (u + s • δu))) =
      fun s : ℝ ↦ discreteWaveEnergy q p G (u + s • δu) v := by
    ext s
    rw [discreteWaveEnergy_def]
    ring
  rw [hfun, zero_add] at hsum
  have heq : quadInner p (G *ᵥ (u + (0 : ℝ) • δu)) (G *ᵥ δu) =
      dotProduct (discreteWaveGradU p G u) δu := by
    simp only [zero_smul, add_zero, quadInner_apply, dotProduct, discreteWaveGradU_apply,
      Matrix.mulVec]
    calc ∑ j : Fin (N + 1), (∑ k : Fin (N + 2), G j k * u k) * p j *
          ∑ k : Fin (N + 2), G j k * δu k
      _ = ∑ j : Fin (N + 1), ∑ k : Fin (N + 2),
            G j k * (p j * ∑ m : Fin (N + 2), G j m * u m) * δu k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      _ = ∑ k : Fin (N + 2),
            (∑ j : Fin (N + 1), G j k * (p j * ∑ m : Fin (N + 2), G j m * u m)) * δu k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
  rwa [heq] at hsum

/-- Weighted velocity gradient identity $Q^{-1} \nabla_{\mathbf{v}} \mathbf{H}(\mathbf{u},
\mathbf{v}) = \mathbf{v}$ (Eq. 23). -/
theorem inv_q_smul_discreteWaveGradV {N : ℕ} {q : Fin (N + 2) → ℝ} (hq : ∀ k, q k ≠ 0)
    (v : Fin (N + 2) → ℝ) :
    q⁻¹ • discreteWaveGradV q v = v := by
  ext k
  simp [hq k]

/-- Weighted displacement gradient identity with boundary operator $\hat{\mathbf{B}}$:
$Q^{-1} \nabla_{\mathbf{u}} \mathbf{H}(\mathbf{u}, \mathbf{v}) = -\mathbf{L}\mathbf{u} +
Q^{-1} \hat{\mathbf{B}}\mathbf{G}\mathbf{u}$ (Eq. 24). -/
theorem inv_q_smul_discreteWaveGradU {N : ℕ} {q : Fin (N + 2) → ℝ} (hq : ∀ k, q k ≠ 0)
    (p : Fin (N + 1) → ℝ) (D : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u : Fin (N + 2) → ℝ) :
    q⁻¹ • discreteWaveGradU p G u =
      -(mimeticLaplacian D G *ᵥ u) +
        q⁻¹ • (mimeticBoundaryOp q p D G *ᵥ (G *ᵥ u)) := by
  ext k
  simp only [smul_eq_mul, Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.neg_apply,
    discreteWaveGradU_apply, mimeticLaplacian_mulVec, Matrix.mulVec, dotProduct,
    mimeticBoundaryOp_apply]
  have hsplit : (∑ j : Fin (N + 1), (q k * augmentDiv D k j + G j k * p j) * (G *ᵥ u) j) =
      q k * (∑ j : Fin (N + 1), augmentDiv D k j * (G *ᵥ u) j) +
        ∑ j : Fin (N + 1), G j k * (p j * (G *ᵥ u) j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp only [Matrix.mulVec, dotProduct] at hsplit
  rw [hsplit, mul_add, inv_mul_cancel_left₀ (hq k)]
  ring

/-- Under interior duality, $Q^{-1} \nabla_{\mathbf{u}} \mathbf{H}(\mathbf{u}, \mathbf{v})$
agrees with $-\mathbf{L}\mathbf{u}$ at every interior cell center $i \in \{0, \dots, N-1\}$
(Eq. 24). -/
theorem interiorExtract_inv_q_smul_discreteWaveGradU {N : ℕ}
    {q : Fin (N + 2) → ℝ} (hq : ∀ k, q k ≠ 0) {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin N) (Fin (N + 1)) ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hInt : HasInteriorDuality q p D G) (u : Fin (N + 2) → ℝ) :
    interiorExtract (q⁻¹ • discreteWaveGradU p G u) =
      interiorExtract (-(mimeticLaplacian D G *ᵥ u)) := by
  ext i
  rw [inv_q_smul_discreteWaveGradU hq p D G u]
  simp only [interiorExtract_apply, Pi.add_apply, smul_eq_mul, Pi.mul_apply, Pi.inv_apply]
  have hb : (mimeticBoundaryOp q p D G *ᵥ (G *ᵥ u)) i.castSucc.succ = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hInt i j, zero_mul]
  rw [hb, mul_zero, add_zero]

/-- Under interior duality, $Q^{-1} \nabla_{\mathbf{u}} \mathbf{H}(\mathbf{u}, \mathbf{v})$
agrees with $-\mathbf{L}\mathbf{u}$ in the $\langle \cdot, \cdot \rangle_Q$ pairing against
every homogeneous Dirichlet test vector. -/
theorem quadInner_inv_q_smul_discreteWaveGradU_of_dirichlet {N : ℕ}
    {q : Fin (N + 2) → ℝ} (hq : ∀ k, q k ≠ 0) {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin N) (Fin (N + 1)) ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hInt : HasInteriorDuality q p D G) (u : Fin (N + 2) → ℝ)
    {w : Fin (N + 2) → ℝ} (hw : IsDirichletVec w) :
    quadInner q (q⁻¹ • discreteWaveGradU p G u) w =
      quadInner q (-(mimeticLaplacian D G *ᵥ u)) w := by
  rw [inv_q_smul_discreteWaveGradU hq p D G u, quadInner_add_left]
  have hb0 : quadInner q (q⁻¹ • (mimeticBoundaryOp q p D G *ᵥ (G *ᵥ u))) w = 0 := by
    have hdot := dotProduct_mimeticBoundaryOp_mulVec_eq_zero_of_dirichlet hInt (G *ᵥ u) hw
    simp only [quadInner_apply, dotProduct] at hdot ⊢
    have hsimp : ∀ k : Fin (N + 2),
        (q⁻¹ • (mimeticBoundaryOp q p D G *ᵥ (G *ᵥ u))) k * q k * w k =
          (mimeticBoundaryOp q p D G *ᵥ (G *ᵥ u)) k * w k := fun k ↦ by
      simp only [smul_eq_mul, Pi.mul_apply, Pi.inv_apply]
      calc (q k)⁻¹ * (mimeticBoundaryOp q p D G *ᵥ (G *ᵥ u)) k * q k * w k
        _ = ((q k)⁻¹ * q k) * ((mimeticBoundaryOp q p D G *ᵥ (G *ᵥ u)) k * w k) := by ring
        _ = (mimeticBoundaryOp q p D G *ᵥ (G *ᵥ u)) k * w k := by
          rw [inv_mul_cancel₀ (hq k), one_mul]
    simp_rw [hsimp]
    exact hdot
  rw [hb0, add_zero]

/-- When the mimetic boundary operator vanishes ($\hat{\mathbf{B}} = 0$, i.e., exact global
duality $Q\hat{\mathbf{D}} = -\mathbf{G}^T P$), $Q^{-1}\nabla_{\mathbf{u}}\mathbf{H} =
-\mathbf{L}\mathbf{u}$ holds globally on $\mathbb{R}^{N+2}$ (Eq. 24). -/
theorem inv_q_smul_discreteWaveGradU_of_mimeticBoundaryOp_eq_zero {N : ℕ}
    {q : Fin (N + 2) → ℝ} (hq : ∀ k, q k ≠ 0) {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin N) (Fin (N + 1)) ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hB : mimeticBoundaryOp q p D G = 0) (u : Fin (N + 2) → ℝ) :
    q⁻¹ • discreteWaveGradU p G u = -(mimeticLaplacian D G *ᵥ u) := by
  rw [inv_q_smul_discreteWaveGradU hq p D G u, hB, Matrix.zero_mulVec, smul_zero, add_zero]

/-- Canonical block symplectic structure matrix $\mathcal{J} = \begin{pmatrix} 0 & I \\ -I & 0
\end{pmatrix} \in \mathbb{R}^{2m \times 2m}$ (Eq. 25). -/
def symplecticJ (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem symplecticJ_def (m : ℕ) :
    symplecticJ m = Matrix.fromBlocks 0 1 (-1) 0 := by rfl

@[simp, grind =]
theorem symplecticJ_apply_inl_inl (m : ℕ) (i j : Fin m) :
    symplecticJ m (Sum.inl i) (Sum.inl j) = 0 := by
  simp [symplecticJ]

@[simp, grind =]
theorem symplecticJ_apply_inl_inr (m : ℕ) (i j : Fin m) :
    symplecticJ m (Sum.inl i) (Sum.inr j) = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  simp [symplecticJ]

@[simp, grind =]
theorem symplecticJ_apply_inr_inl (m : ℕ) (i j : Fin m) :
    symplecticJ m (Sum.inr i) (Sum.inl j) = -(1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  simp [symplecticJ]

@[simp, grind =]
theorem symplecticJ_apply_inr_inr (m : ℕ) (i j : Fin m) :
    symplecticJ m (Sum.inr i) (Sum.inr j) = 0 := by
  simp [symplecticJ]

/-- Relation between `symplecticJ m` (in `(u, v)` coordinates) and Mathlib's `Matrix.J`
(in `(p, q)` coordinates): $\mathcal{J} = -J$. -/
theorem symplecticJ_eq_neg_J (m : ℕ) :
    symplecticJ m = -Matrix.J (Fin m) ℝ := by
  rw [symplecticJ_def, Matrix.J, Matrix.fromBlocks_neg]
  simp

/-- Skew-symmetry $\mathcal{J}^T = -\mathcal{J}$. -/
theorem symplecticJ_transpose (m : ℕ) :
    (symplecticJ m)ᵀ = -symplecticJ m := by
  rw [symplecticJ_eq_neg_J, Matrix.transpose_neg, Matrix.J_transpose, neg_neg]

/-- Complex-structure identity $\mathcal{J}^2 = -I$. -/
theorem symplecticJ_sq (m : ℕ) :
    symplecticJ m * symplecticJ m = -1 := by
  rw [symplecticJ_eq_neg_J, neg_mul_neg, Matrix.J_squared]

/-- Membership of $\mathcal{J}$ in the symplectic group $\mathrm{Sp}(2m, \mathbb{R})$. -/
theorem symplecticJ_mem_symplecticGroup (m : ℕ) :
    symplecticJ m ∈ Matrix.symplecticGroup (Fin m) ℝ := by
  rw [symplecticJ_eq_neg_J]
  exact SymplecticGroup.neg_mem (SymplecticGroup.J_mem (Fin m) ℝ)

/-- Block action $\mathcal{J} \begin{pmatrix} u \\ v \end{pmatrix} =
\begin{pmatrix} v \\ -u \end{pmatrix}$. -/
@[simp]
theorem symplecticJ_mulVec (m : ℕ) (u v : Fin m → ℝ) :
    symplecticJ m *ᵥ Sum.elim u v = Sum.elim v (-u) := by
  rw [symplecticJ_def, Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec, Matrix.one_mulVec]

/-- Canonical Hamiltonian ODE form of the semi-discrete mimetic wave system (Eq. 25):
when $\mathbf{u}_t = \mathbf{v}$ and $\mathbf{v}_t = \mathbf{L}\mathbf{u}$, the phase vector
$(\mathbf{u}_t, \mathbf{v}_t)$ satisfies
$\begin{pmatrix} \mathbf{u}_t \\ \mathbf{v}_t \end{pmatrix} =
\mathcal{J} Q^{-1} \nabla_{\mathbf{u},\mathbf{v}} \mathbf{H}(\mathbf{u}, \mathbf{v})$
at every interior cell center under interior duality (and globally when $\hat{\mathbf{B}} = 0$).
-/
theorem semidiscrete_wave_hamiltonian_ode_interior {N : ℕ}
    {q : Fin (N + 2) → ℝ} (hq : ∀ k, q k ≠ 0) {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin N) (Fin (N + 1)) ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hInt : HasInteriorDuality q p D G)
    {u v ut vt : Fin (N + 2) → ℝ}
    (hu_ode : ut = v) (hv_ode : vt = mimeticLaplacian D G *ᵥ u) :
    (∀ i : Fin N,
      Sum.elim ut vt (Sum.inl i.castSucc.succ) =
        (symplecticJ (N + 2) *ᵥ
          Sum.elim (q⁻¹ • discreteWaveGradU p G u) (q⁻¹ • discreteWaveGradV q v))
          (Sum.inl i.castSucc.succ)) ∧
    (∀ i : Fin N,
      Sum.elim ut vt (Sum.inr i.castSucc.succ) =
        (symplecticJ (N + 2) *ᵥ
          Sum.elim (q⁻¹ • discreteWaveGradU p G u) (q⁻¹ • discreteWaveGradV q v))
          (Sum.inr i.castSucc.succ)) := by
  rw [symplecticJ_mulVec, inv_q_smul_discreteWaveGradV hq v]
  have hint := interiorExtract_inv_q_smul_discreteWaveGradU hq hInt u
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp [hu_ode]
  · have hi := congrFun hint i
    simp only [interiorExtract_apply, Pi.neg_apply] at hi
    simp only [Sum.elim_inr, Pi.neg_apply, hv_ode, hi, neg_neg]

/-- Global canonical Hamiltonian ODE identity (Eq. 25) when $\hat{\mathbf{B}} = 0$:
$\begin{pmatrix} \mathbf{u}_t \\ \mathbf{v}_t \end{pmatrix} =
\mathcal{J} Q^{-1} \nabla_{\mathbf{u},\mathbf{v}} \mathbf{H}(\mathbf{u}, \mathbf{v})$. -/
theorem semidiscrete_wave_hamiltonian_ode {N : ℕ}
    {q : Fin (N + 2) → ℝ} (hq : ∀ k, q k ≠ 0) {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin N) (Fin (N + 1)) ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ}
    (hB : mimeticBoundaryOp q p D G = 0)
    {u v ut vt : Fin (N + 2) → ℝ}
    (hu_ode : ut = v) (hv_ode : vt = mimeticLaplacian D G *ᵥ u) :
    Sum.elim ut vt =
      symplecticJ (N + 2) *ᵥ
        Sum.elim (q⁻¹ • discreteWaveGradU p G u) (q⁻¹ • discreteWaveGradV q v) := by
  rw [symplecticJ_mulVec, inv_q_smul_discreteWaveGradV hq v,
    inv_q_smul_discreteWaveGradU_of_mimeticBoundaryOp_eq_zero hq hB u, neg_neg, hu_ode, hv_ode]

attribute [nolint defsWithUnderscore] continuumWaveEnergy mimeticLaplacian discreteWaveEnergy
  canonicalSymplecticForm2D discreteWaveGradV discreteWaveGradU symplecticJ

end Papers.arxiv_2310_04998
