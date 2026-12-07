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
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Papers.arxiv_2302_06732.CuckerSmaleFlocking
public import Papers.arxiv_2302_06732.VicsekRegimes

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Free-Energy Dissipation, Collective-Behavior Predicates, and Concurrent Emergence

Formalization of the radial attraction-repulsion potential and exact free-energy dissipation law,
asymptotic collective-behavior predicates (collision-freeness, spatial clustering, velocity and
heading flocking, and phase synchronization), Kuramoto order-parameter convergence, and explicit
multi-agent trajectories exhibiting concurrent emergence of clustering, flocking, and
synchronization for the Swarmalator-Vicsek and Swarmalator-Cucker-Smale systems of Gerew and Zhong
(`arXiv:2302.06732v1`, Sections 1–4):

1. **Radial swarmalator potential and exact Cucker-Smale free-energy dissipation**: the pairwise
   attraction-repulsion potential $V(r, s) = (A + J \cos s) r - B \log r$ whose radial derivative at
   $r > 0$ satisfies $\partial_r V(r, s) = r \, \phi^E_{A,B,J}(r, s)$, differentiation along smooth
   non-colliding Euclidean curves, the total kinetic-plus-interaction free energy
   $\mathcal{E}_{A,B,J}(\mathbf{x}, \mathbf{v}, \boldsymbol{\xi})$, and the exact dissipation law
   $\frac{d}{dt} \mathcal{E}_{A,B,J} = -(2 N)^{-1} \sum_{i \ne j} \phi^{\mathbf{v}}_{ij}
   \|\mathbf{v}_j - \mathbf{v}_i\|^2 \le 0$ along collision-free Swarmalator-Cucker-Smale
   trajectories with constant pairwise phase differences.
2. **Collective-behavior predicates and Kuramoto order-parameter bridge**: trajectory-level
   predicates `IsCollisionFree`, `IsSpatiallyClustered`, `IsVelocityFlocking`, `IsHeadingFlocking`,
   and `IsPhaseSynchronizing`, convergence of planar unit heading differences under
   `IsHeadingFlocking`, convergence of `Dynamics.kuramotoOrderParam` to $1$ under
   `IsPhaseSynchronizing`, and bridges from global Vicsek heading alignment and bounded-diameter or
   $\beta = 0$ Cucker-Smale alignment to these predicates.
3. **Three-agent equilateral concurrent-emergence witnesses ($N = 3$)**: explicit planar equilateral
   configuration `equilateralConfig` at the exact attraction-repulsion balance side length
   $\ell = B / (A + J)$ ($B > 0$, $A + J > 0$), giving collision-free co-moving clustered,
   flocking, and phase-synchronized solutions of both the local Swarmalator-Vicsek ODE (for every
   interaction radius $r \ge B / (A + J)$ under both `kuramotoSincPhaseKernel` and
   `literalPhaseKernel`) and the Swarmalator-Cucker-Smale ODE.
4. **Two-agent non-stationary exponentially converging witness ($N = 2$)**: explicit smooth planar
   trajectory `(twoAgentCSPos H, twoAgentCSVel H, twoAgentCSPhase K)` starting with orthogonal
   spatial separation $(0, 1)$, opposite horizontal velocities $(\pm 1, 0)$, and distinct initial
   phases $0$ and $\pi / 2$ with Kuramoto order parameter strictly below $1$, yet satisfying the
   coupled Swarmalator-Cucker-Smale ODE and concurrently achieving `IsCollisionFree`,
   `IsSpatiallyClustered`, `IsVelocityFlocking`, `IsPhaseSynchronizing`, and asymptotic convergence
   of the Kuramoto order parameter to $1$.

## Main declarations

- `Papers.arxiv_2302_06732.pairwiseSwarmalatorPotential`,
  `Papers.arxiv_2302_06732.pairwiseSwarmalatorPotential_neg_phase`,
  `Papers.arxiv_2302_06732.hasDerivAt_pairwiseSwarmalatorPotential`,
  `Papers.arxiv_2302_06732.hasDerivAt_pairwiseSwarmalatorPotential_dist`,
  `Papers.arxiv_2302_06732.swarmalatorCSFreeEnergy`,
  `Papers.arxiv_2302_06732.hasDerivAt_swarmalatorCSFreeEnergy`,
  `Papers.arxiv_2302_06732.antitone_swarmalatorCSFreeEnergy`,
  `Papers.arxiv_2302_06732.antitone_swarmalatorCSFreeEnergy_cuckerSmaleWeight`:
  pairwise radial swarmalator potential, Euclidean distance chain rule, total Cucker-Smale free
  energy, exact velocity-alignment dissipation identity, and monotonicity along trajectories.
- `Papers.arxiv_2302_06732.IsCollisionFree`, `Papers.arxiv_2302_06732.IsSpatiallyClustered`,
  `Papers.arxiv_2302_06732.IsVelocityFlocking`, `Papers.arxiv_2302_06732.IsHeadingFlocking`,
  `Papers.arxiv_2302_06732.IsPhaseSynchronizing`, `Papers.arxiv_2302_06732.norm_headingVec_sub_le`,
  `Papers.arxiv_2302_06732.tendsto_headingVec_sub_of_isHeadingFlocking`,
  `Papers.arxiv_2302_06732.tendsto_kuramotoOrderParam_one_of_isPhaseSynchronizing`,
  `Papers.arxiv_2302_06732.isHeadingFlocking_of_global_unitHeadingKernel`,
  `Papers.arxiv_2302_06732.isVelocityFlocking_cuckerSmaleWeight_of_isSpatiallyClustered`,
  `Papers.arxiv_2302_06732.isVelocityFlocking_and_isSpatiallyClustered_of_zero_beta`:
  collective-behavior predicates, planar heading-vector Lipschitz bound, Kuramoto order-parameter
  convergence, and bridges from Vicsek and Cucker-Smale flocking regimes.
- `Papers.arxiv_2302_06732.equilateralConfig`, `Papers.arxiv_2302_06732.norm_equilateralConfig_sub`,
  `Papers.arxiv_2302_06732.concurrent_emergence_equilateral_vicsek`,
  `Papers.arxiv_2302_06732.concurrent_emergence_equilateral_vicsek_spatialKernel`,
  `Papers.arxiv_2302_06732.concurrent_emergence_equilateral_cuckerSmale`,
  `Papers.arxiv_2302_06732.concurrent_emergence_equilateral_cuckerSmale_spatialKernel`:
  three-agent equilateral configuration and exact co-moving concurrent-emergence trajectories.
- `Papers.arxiv_2302_06732.twoAgentCSPos`, `Papers.arxiv_2302_06732.twoAgentCSVel`,
  `Papers.arxiv_2302_06732.twoAgentCSPhase`,
  `Papers.arxiv_2302_06732.kuramotoOrderParam_twoAgentCSPhase_zero_lt_one`,
  `Papers.arxiv_2302_06732.isSwarmalatorCSTrajectory_twoAgentCS`,
  `Papers.arxiv_2302_06732.concurrent_emergence_twoAgentCS`:
  non-stationary two-agent Cucker-Smale trajectory converging exponentially to simultaneous
  clustering, flocking, and synchronization.

## Source correspondence

- `final.tex`:
  - Concurrent clustering, flocking, and synchronization concepts (Abstract, Section 1, lines 48,
    54, 65–74; Section 4, lines 321–324):
    `IsCollisionFree`, `IsSpatiallyClustered`, `IsVelocityFlocking`, `IsHeadingFlocking`,
    `IsPhaseSynchronizing`, `tendsto_headingVec_sub_of_isHeadingFlocking`,
    `tendsto_kuramotoOrderParam_one_of_isPhaseSynchronizing`.
  - Homogeneous Swarmalator-Vicsek ODE (Eq. (1), Section 2.1, lines 83–96) and concrete kernels
    (Section 3.1, lines 125–132, 218–238):
    `isHeadingFlocking_of_global_unitHeadingKernel`, `equilateralConfig`,
    `norm_equilateralConfig_sub`, `concurrent_emergence_equilateral_vicsek`,
    `concurrent_emergence_equilateral_vicsek_spatialKernel`.
  - Swarmalator-Cucker-Smale ODE (Eq. (3), Section 2.2, lines 106–114) and stationary/moving
    states (Section 3.2, lines 284–319):
    `pairwiseSwarmalatorPotential`, `swarmalatorCSFreeEnergy`,
    `hasDerivAt_swarmalatorCSFreeEnergy`, `antitone_swarmalatorCSFreeEnergy`,
    `isVelocityFlocking_cuckerSmaleWeight_of_isSpatiallyClustered`,
    `isVelocityFlocking_and_isSpatiallyClustered_of_zero_beta`,
    `concurrent_emergence_equilateral_cuckerSmale`,
    `concurrent_emergence_equilateral_cuckerSmale_spatialKernel`,
    `twoAgentCSPos`, `twoAgentCSVel`, `twoAgentCSPhase`, `concurrent_emergence_twoAgentCS`.
-/

@[expose] public section

namespace Papers.arxiv_2302_06732

/-! ### Private analytical and finite-sum helpers -/

section Helpers

private lemma hasDerivAt_norm_sub {d : ℕ}
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin d)} {v₁ v₂ : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hy₁ : HasDerivAt y₁ v₁ t) (hy₂ : HasDerivAt y₂ v₂ t) (hne : y₂ t ≠ y₁ t) :
    HasDerivAt (fun τ ↦ ‖y₂ τ - y₁ τ‖)
      (@inner ℝ _ _ (y₂ t - y₁ t) (v₂ - v₁) / ‖y₂ t - y₁ t‖) t := by
  have hpos : 0 < ‖y₂ t - y₁ t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsq : HasDerivAt (fun τ ↦ ‖y₂ τ - y₁ τ‖ ^ 2)
      (2 * @inner ℝ _ _ (y₂ t - y₁ t) (v₂ - v₁)) t := (hy₂.sub hy₁).norm_sq
  have hsqrt := hsq.sqrt (sq_pos_of_pos hpos).ne'
  have hfun : (fun τ ↦ Real.sqrt (‖y₂ τ - y₁ τ‖ ^ 2)) = fun τ ↦ ‖y₂ τ - y₁ τ‖ :=
    funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hfun, Real.sqrt_sq hpos.le] at hsqrt
  convert hsqrt using 1
  field_simp [hpos.ne']

private lemma sum_univ_erase_zero_fin_two {E : Type*} [AddCommMonoid E] (f : Fin 2 → E) :
    (∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, f j) = f 1 := by
  have h : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [h, Finset.sum_singleton]

private lemma sum_univ_erase_one_fin_two {E : Type*} [AddCommMonoid E] (f : Fin 2 → E) :
    (∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 1, f j) = f 0 := by
  have h : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [h, Finset.sum_singleton]

private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (-c * τ)) (-c * Real.exp (-c * t)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ -c * τ) (-c) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (-c)
  convert (Real.hasDerivAt_exp (-c * t)).comp t hlin using 1
  · ext τ; simp [neg_mul]
  · ring

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun t : ℝ ↦ c * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
  have he : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(c * t))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hfun : (fun t : ℝ ↦ Real.exp (-c * t)) = fun t : ℝ ↦ Real.exp (-(c * t)) :=
    funext fun _ ↦ by rw [neg_mul]
  rwa [hfun]

end Helpers

/-! ### Pairwise radial swarmalator potential and Cucker-Smale free-energy dissipation -/

section FreeEnergyDissipation

/-- Pairwise attraction-repulsion radial potential `(A + J * cos s) * r - B * log r` at distance
`r` and phase difference `s`, with attraction amplitude `A`, short-range logarithmic repulsion
amplitude `B`, and phase-similarity coupling `J`. For `r > 0`, its radial derivative equals
`r * spatialKernelAB A B J r s`. -/
noncomputable def pairwiseSwarmalatorPotential (A B J r s : ℝ) : ℝ :=
  (A + J * Real.cos s) * r - B * Real.log r

@[simp, grind =]
theorem pairwiseSwarmalatorPotential_zero_dist (A B J s : ℝ) :
    pairwiseSwarmalatorPotential A B J 0 s = 0 := by simp [pairwiseSwarmalatorPotential]

@[simp, grind =]
theorem pairwiseSwarmalatorPotential_one_dist (A B J s : ℝ) :
    pairwiseSwarmalatorPotential A B J 1 s = A + J * Real.cos s := by
  simp [pairwiseSwarmalatorPotential]

@[simp, grind =]
theorem pairwiseSwarmalatorPotential_zero_repulsion (A J r s : ℝ) :
    pairwiseSwarmalatorPotential A 0 J r s = (A + J * Real.cos s) * r := by
  simp [pairwiseSwarmalatorPotential]

/-- Evenness of `pairwiseSwarmalatorPotential` in the phase difference `s`. -/
@[simp, grind =]
theorem pairwiseSwarmalatorPotential_neg_phase (A B J r s : ℝ) :
    pairwiseSwarmalatorPotential A B J r (-s) = pairwiseSwarmalatorPotential A B J r s := by
  simp [pairwiseSwarmalatorPotential]

@[simp, grind =]
theorem pairwiseSwarmalatorPotential_add_two_pi (A B J r s : ℝ) :
    pairwiseSwarmalatorPotential A B J r (s + 2 * Real.pi) =
      pairwiseSwarmalatorPotential A B J r s := by
  simp [pairwiseSwarmalatorPotential, Real.cos_add_two_pi]

/-- At any positive distance `r > 0`, the derivative of `pairwiseSwarmalatorPotential A B J · s`
with respect to distance equals `r * spatialKernelAB A B J r s`. -/
theorem hasDerivAt_pairwiseSwarmalatorPotential {A B J r : ℝ} (hr : 0 < r) (s : ℝ) :
    HasDerivAt (fun ρ ↦ pairwiseSwarmalatorPotential A B J ρ s)
      (r * spatialKernelAB A B J r s) r := by
  have hlin : HasDerivAt (fun ρ : ℝ ↦ (A + J * Real.cos s) * ρ) (A + J * Real.cos s) r := by
    simpa [mul_one] using (hasDerivAt_id r).const_mul (A + J * Real.cos s)
  have hlog : HasDerivAt (fun ρ : ℝ ↦ B * Real.log ρ) (B * r⁻¹) r :=
    (Real.hasDerivAt_log hr.ne').const_mul B
  have hsub : HasDerivAt (fun ρ ↦ pairwiseSwarmalatorPotential A B J ρ s)
      ((A + J * Real.cos s) - B * r⁻¹) r := hlin.sub hlog
  convert hsub using 1
  rw [spatialKernelAB_def]
  field_simp [hr.ne']

/-- Time derivative of `pairwiseSwarmalatorPotential A B J ‖y₂ τ - y₁ τ‖ s` along differentiable
curves `y₁, y₂` in `EuclideanSpace ℝ (Fin d)` at a non-collision time `y₂ t ≠ y₁ t`. -/
theorem hasDerivAt_pairwiseSwarmalatorPotential_dist {d : ℕ} (A B J s : ℝ)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin d)} {v₁ v₂ : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hy₁ : HasDerivAt y₁ v₁ t) (hy₂ : HasDerivAt y₂ v₂ t) (hne : y₂ t ≠ y₁ t) :
    HasDerivAt (fun τ ↦ pairwiseSwarmalatorPotential A B J ‖y₂ τ - y₁ τ‖ s)
      (spatialKernelAB A B J ‖y₂ t - y₁ t‖ s * @inner ℝ _ _ (y₂ t - y₁ t) (v₂ - v₁)) t := by
  have hpos : 0 < ‖y₂ t - y₁ t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hrad := hasDerivAt_pairwiseSwarmalatorPotential (A := A) (B := B) (J := J) hpos s
  convert hrad.comp t (hasDerivAt_norm_sub hy₁ hy₂ hne) using 1
  · rfl
  · field_simp [hpos.ne']

/-- Total kinetic-plus-interaction free energy of an `N`-agent Swarmalator-Cucker-Smale state
`(x, v, ξ)` in `EuclideanSpace ℝ (Fin d)` with spatial kernel parameters `(A, B, J)`. -/
noncomputable def swarmalatorCSFreeEnergy {N d : ℕ} (A B J : ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (∑ i : Fin N, ‖v i‖ ^ 2) +
    (2 * (N : ℝ))⁻¹ *
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        pairwiseSwarmalatorPotential A B J ‖x j - x i‖ (ξ j - ξ i)

/-- Explicit sum decomposition of `swarmalatorCSFreeEnergy`. -/
theorem swarmalatorCSFreeEnergy_def {N d : ℕ} (A B J : ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) :
    swarmalatorCSFreeEnergy A B J x v ξ =
      (2 : ℝ)⁻¹ * (∑ i : Fin N, ‖v i‖ ^ 2) +
        (2 * (N : ℝ))⁻¹ *
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            pairwiseSwarmalatorPotential A B J ‖x j - x i‖ (ξ j - ξ i) := rfl

@[simp, grind =]
theorem swarmalatorCSFreeEnergy_zero {d : ℕ} (A B J : ℝ)
    (x v : Fin 0 → EuclideanSpace ℝ (Fin d)) (ξ : Fin 0 → ℝ) :
    swarmalatorCSFreeEnergy A B J x v ξ = 0 := by simp [swarmalatorCSFreeEnergy_def]

/-- Uniform spatial translation invariance of `swarmalatorCSFreeEnergy`. -/
@[simp]
theorem swarmalatorCSFreeEnergy_add_const_pos {N d : ℕ} (A B J : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) :
    swarmalatorCSFreeEnergy A B J (fun i ↦ x i + c) v ξ = swarmalatorCSFreeEnergy A B J x v ξ := by
  simp [swarmalatorCSFreeEnergy_def, add_sub_add_right_eq_sub]

/-- Uniform phase-shift invariance of `swarmalatorCSFreeEnergy`. -/
@[simp]
theorem swarmalatorCSFreeEnergy_add_const_phase {N d : ℕ} (A B J : ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (c : ℝ) :
    swarmalatorCSFreeEnergy A B J x v (fun i ↦ ξ i + c) = swarmalatorCSFreeEnergy A B J x v ξ := by
  simp [swarmalatorCSFreeEnergy_def, add_sub_add_right_eq_sub]

/-- Exact free-energy dissipation identity: along any collision-free Swarmalator-Cucker-Smale
trajectory driven by `spatialKernelAB A B J` and a phase-even velocity-alignment kernel `φv` whose
pairwise phase differences `ξ τ j - ξ τ i` remain constant in time, the time derivative of
`swarmalatorCSFreeEnergy` equals the negative pairwise velocity-alignment dissipation rate. -/
theorem hasDerivAt_swarmalatorCSFreeEnergy {N d : ℕ} {A B J : ℝ}
    {φv φξ : ℝ → ℝ → ℝ → ℝ} {ω : Fin N → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorCSTrajectory (fun r _ s ↦ spatialKernelAB A B J r s) φv φξ ω x v ξ)
    (hφv : ∀ r w s, φv r w (-s) = φv r w s)
    (hcoll : ∀ s : ℝ, Pairwise fun i j ↦ x s i ≠ x s j)
    (hξ : ∀ s : ℝ, ∀ i j : Fin N, ξ s j - ξ s i = ξ 0 j - ξ 0 i) (t : ℝ) :
    HasDerivAt (fun τ ↦ swarmalatorCSFreeEnergy A B J (x τ) (v τ) (ξ τ))
      (-((2 * (N : ℝ))⁻¹ *
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            φv ‖x t j - x t i‖ ‖v t j - v t i‖ (ξ t j - ξ t i) * ‖v t j - v t i‖ ^ 2)) t := by
  have hfun : (fun τ ↦ swarmalatorCSFreeEnergy A B J (x τ) (v τ) (ξ τ)) = fun τ ↦
      (2 : ℝ)⁻¹ * (∑ i : Fin N, ‖v τ i‖ ^ 2) + (2 * (N : ℝ))⁻¹ *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          pairwiseSwarmalatorPotential A B J ‖x τ j - x τ i‖ (ξ 0 j - ξ 0 i) := by
    ext τ
    rw [swarmalatorCSFreeEnergy_def]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hξ τ i j]
  rw [hfun]
  have hkin : HasDerivAt (fun τ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin N, ‖v τ i‖ ^ 2)
      ((2 : ℝ)⁻¹ * ∑ i : Fin N, 2 * @inner ℝ _ _ (v t i)
        (swarmalatorCSVelAccel (fun r _ s ↦ spatialKernelAB A B J r s) φv (x t) (v t) (ξ t) i)) t :=
    (HasDerivAt.fun_sum fun i _ ↦ (isSwarmalatorCSTrajectory_iff.mp h t i).2.1.norm_sq).const_mul
      (2 : ℝ)⁻¹
  have hpot : HasDerivAt
      (fun τ ↦ (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        pairwiseSwarmalatorPotential A B J ‖x τ j - x τ i‖ (ξ 0 j - ξ 0 i))
      ((2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        spatialKernelAB A B J ‖x t j - x t i‖ (ξ t j - ξ t i) *
          @inner ℝ _ _ (x t j - x t i) (v t j - v t i)) t := by
    refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j hj ↦ ?_).const_mul (2 * (N : ℝ))⁻¹
    have hd := hasDerivAt_pairwiseSwarmalatorPotential_dist A B J (ξ 0 j - ξ 0 i)
      (isSwarmalatorCSTrajectory_iff.mp h t i).1 (isSwarmalatorCSTrajectory_iff.mp h t j).1
      (hcoll t (Finset.mem_erase.mp hj).1)
    rw [hξ t i j]
    exact hd
  have hpwr := sum_inner_vel_swarmalatorCSVelAccel
    (φE := fun r _ s ↦ spatialKernelAB A B J r s) (φv := φv)
    (fun r _ s ↦ spatialKernelAB_neg_phase A B J r s) hφv (x t) (v t) (ξ t)
  convert hkin.add hpot using 1
  rw [← Finset.mul_sum]
  have hhalf : (2 : ℝ)⁻¹ * (2 * ∑ i : Fin N, @inner ℝ _ _ (v t i)
      (swarmalatorCSVelAccel (fun r _ s ↦ spatialKernelAB A B J r s) φv (x t) (v t) (ξ t) i)) =
      ∑ i : Fin N, @inner ℝ _ _ (v t i)
        (swarmalatorCSVelAccel (fun r _ s ↦ spatialKernelAB A B J r s) φv (x t) (v t) (ξ t) i) := by
    ring
  rw [hhalf, hpwr]
  ring

/-- Free-energy monotonicity: if `φv` is phase-even and everywhere nonnegative, then
`swarmalatorCSFreeEnergy A B J (x t) (v t) (ξ t)` is nonincreasing (`Antitone`) in time along any
collision-free Swarmalator-Cucker-Smale trajectory with constant pairwise phase differences. -/
theorem antitone_swarmalatorCSFreeEnergy {N d : ℕ} {A B J : ℝ}
    {φv φξ : ℝ → ℝ → ℝ → ℝ} {ω : Fin N → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorCSTrajectory (fun r _ s ↦ spatialKernelAB A B J r s) φv φξ ω x v ξ)
    (hφv_even : ∀ r w s, φv r w (-s) = φv r w s) (hφv_nonneg : ∀ r w s, 0 ≤ φv r w s)
    (hcoll : ∀ t : ℝ, Pairwise fun i j ↦ x t i ≠ x t j)
    (hξ : ∀ t : ℝ, ∀ i j : Fin N, ξ t j - ξ t i = ξ 0 j - ξ 0 i) :
    Antitone (fun t ↦ swarmalatorCSFreeEnergy A B J (x t) (v t) (ξ t)) := by
  have hd := hasDerivAt_swarmalatorCSFreeEnergy h hφv_even hcoll hξ
  refine antitone_of_deriv_nonpos (fun t ↦ (hd t).differentiableAt) fun t ↦ ?_
  rw [(hd t).deriv]
  refine neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr (by positivity)) ?_)
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (hφv_nonneg _ _ _) (sq_nonneg _)

/-- Specialization of `antitone_swarmalatorCSFreeEnergy` to the canonical Cucker-Smale alignment
weight `cuckerSmaleWeight H β` with nonnegative coupling strength `0 ≤ H`. -/
theorem antitone_swarmalatorCSFreeEnergy_cuckerSmaleWeight {N d : ℕ} {A B J H β : ℝ}
    {φξ : ℝ → ℝ → ℝ → ℝ} {ω : Fin N → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ} (hH : 0 ≤ H)
    (h : IsSwarmalatorCSTrajectory (fun r _ s ↦ spatialKernelAB A B J r s)
      (fun r _ _ ↦ cuckerSmaleWeight H β r) φξ ω x v ξ)
    (hcoll : ∀ t : ℝ, Pairwise fun i j ↦ x t i ≠ x t j)
    (hξ : ∀ t : ℝ, ∀ i j : Fin N, ξ t j - ξ t i = ξ 0 j - ξ 0 i) :
    Antitone (fun t ↦ swarmalatorCSFreeEnergy A B J (x t) (v t) (ξ t)) :=
  antitone_swarmalatorCSFreeEnergy h (fun _ _ _ ↦ rfl)
    (fun r _ _ ↦ cuckerSmaleWeight_nonneg hH r) hcoll hξ

end FreeEnergyDissipation

/-! ### Collective-behavior predicates and Kuramoto order-parameter bridge -/

section CollectiveBehaviors

/-- A spatial trajectory `x` of `N` agents in `EuclideanSpace ℝ (Fin d)` is collision-free if
distinct agents occupy distinct positions at every time `t : ℝ`. -/
def IsCollisionFree {N d : ℕ} (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : ℝ, Pairwise fun i j ↦ x t i ≠ x t j

/-- A spatial trajectory `x` of `N` agents in `EuclideanSpace ℝ (Fin d)` is spatially clustered on
`[0, ∞)` if all pairwise agent distances remain uniformly bounded by some `D ≥ 0` for all
`t ≥ 0`. -/
def IsSpatiallyClustered {N d : ℕ} (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ D ≥ 0, ∀ t ≥ 0, ∀ i j : Fin N, ‖x t j - x t i‖ ≤ D

/-- A velocity trajectory `v` of `N` agents in `EuclideanSpace ℝ (Fin d)` exhibits asymptotic
velocity flocking if every pairwise velocity difference converges to `0` as `t → ∞`. -/
def IsVelocityFlocking {N d : ℕ} (v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i j : Fin N, Filter.Tendsto (fun t ↦ v t j - v t i) Filter.atTop (nhds 0)

/-- A scalar heading-angle trajectory `θ` of `N` planar agents exhibits asymptotic heading
flocking if every pairwise heading difference converges to `0` as `t → ∞`. -/
def IsHeadingFlocking {N : ℕ} (θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, Filter.Tendsto (fun t ↦ θ t j - θ t i) Filter.atTop (nhds 0)

/-- A scalar phase trajectory `ξ` of `N` oscillators exhibits asymptotic phase synchronization if
every pairwise phase difference converges to `0` as `t → ∞`. -/
def IsPhaseSynchronizing {N : ℕ} (ξ : ℝ → Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, Filter.Tendsto (fun t ↦ ξ t j - ξ t i) Filter.atTop (nhds 0)

@[simp, grind =]
theorem isCollisionFree_iff {N d : ℕ} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsCollisionFree x ↔ ∀ t : ℝ, Pairwise fun i j ↦ x t i ≠ x t j := Iff.rfl

@[simp, grind =]
theorem isSpatiallyClustered_iff {N d : ℕ} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsSpatiallyClustered x ↔ ∃ D ≥ 0, ∀ t ≥ 0, ∀ i j : Fin N, ‖x t j - x t i‖ ≤ D := Iff.rfl

@[simp, grind =]
theorem isVelocityFlocking_iff {N d : ℕ} {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsVelocityFlocking v ↔
      ∀ i j : Fin N, Filter.Tendsto (fun t ↦ v t j - v t i) Filter.atTop (nhds 0) := Iff.rfl

@[simp, grind =]
theorem isHeadingFlocking_iff {N : ℕ} {θ : ℝ → Fin N → ℝ} :
    IsHeadingFlocking θ ↔
      ∀ i j : Fin N, Filter.Tendsto (fun t ↦ θ t j - θ t i) Filter.atTop (nhds 0) := Iff.rfl

@[simp, grind =]
theorem isPhaseSynchronizing_iff {N : ℕ} {ξ : ℝ → Fin N → ℝ} :
    IsPhaseSynchronizing ξ ↔
      ∀ i j : Fin N, Filter.Tendsto (fun t ↦ ξ t j - ξ t i) Filter.atTop (nhds 0) := Iff.rfl

/-- Uniform time-dependent spatial translations preserve `IsCollisionFree`. -/
theorem isCollisionFree_add_const {N d : ℕ} (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (c : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsCollisionFree (fun t i ↦ x t i + c t) ↔ IsCollisionFree x := by
  simp [isCollisionFree_iff, Pairwise]

/-- Uniform time-dependent spatial translations preserve `IsSpatiallyClustered`. -/
theorem isSpatiallyClustered_add_const {N d : ℕ} (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (c : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsSpatiallyClustered (fun t i ↦ x t i + c t) ↔ IsSpatiallyClustered x := by
  simp [isSpatiallyClustered_iff, add_sub_add_right_eq_sub]

/-- Any spatially uniform velocity trajectory `fun t _ ↦ u t` satisfies `IsVelocityFlocking`. -/
theorem isVelocityFlocking_uniform {N d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsVelocityFlocking (N := N) (fun t _ ↦ u t) := by
  rw [isVelocityFlocking_iff]; intro _ _; simp

/-- Any spatially uniform heading trajectory `fun t _ ↦ ϑ t` satisfies `IsHeadingFlocking`. -/
theorem isHeadingFlocking_uniform {N : ℕ} (ϑ : ℝ → ℝ) :
    IsHeadingFlocking (N := N) (fun t _ ↦ ϑ t) := by
  rw [isHeadingFlocking_iff]; intro _ _; simp

/-- Any spatially uniform phase trajectory `fun t _ ↦ ψ t` satisfies `IsPhaseSynchronizing`. -/
theorem isPhaseSynchronizing_uniform {N : ℕ} (ψ : ℝ → ℝ) :
    IsPhaseSynchronizing (N := N) (fun t _ ↦ ψ t) := by
  rw [isPhaseSynchronizing_iff]; intro _ _; simp

/-- Sharp `1`-Lipschitz chord-vs-arc bound for the planar unit heading vector:
`‖headingVec α - headingVec β‖ ≤ |α - β|` for all angles `α β : ℝ`. -/
theorem norm_headingVec_sub_le (α β : ℝ) :
    ‖headingVec α - headingVec β‖ ≤ |α - β| := by
  have hsq : ‖headingVec α - headingVec β‖ ^ 2 ≤ |α - β| ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, headingVec_apply_zero, headingVec_apply_one, Real.norm_eq_abs,
      sq_abs]
    linarith [Real.cos_sq_add_sin_sq α, Real.cos_sq_add_sin_sq β, Real.cos_sub α β,
      @Real.one_sub_sq_div_two_le_cos (α - β)]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (abs_nonneg _)] at hsqrt

/-- Asymptotic heading-angle consensus (`IsHeadingFlocking θ`) implies asymptotic alignment of the
planar unit velocity heading vectors `headingVec (θ t j) - headingVec (θ t i) → 0`. -/
theorem tendsto_headingVec_sub_of_isHeadingFlocking {N : ℕ} {θ : ℝ → Fin N → ℝ}
    (hθ : IsHeadingFlocking θ) (i j : Fin N) :
    Filter.Tendsto (fun t ↦ headingVec (θ t j) - headingVec (θ t i)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have habs : Filter.Tendsto (fun t ↦ |θ t j - θ t i|) Filter.atTop (nhds 0) := by
    simpa using (isHeadingFlocking_iff.mp hθ i j).norm
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ norm_headingVec_sub_le (θ t j) (θ t i)) habs

/-- For any nonempty oscillator ensemble (`0 < N`), asymptotic phase synchronization
(`IsPhaseSynchronizing ξ`) drives the scalar Kuramoto order parameter `Dynamics.kuramotoOrderParam`
to `1` as `t → ∞`. -/
theorem tendsto_kuramotoOrderParam_one_of_isPhaseSynchronizing {N : ℕ} (hN : 0 < N)
    {ξ : ℝ → Fin N → ℝ} (hξ : IsPhaseSynchronizing ξ) :
    Filter.Tendsto (fun t ↦ Dynamics.kuramotoOrderParam N (ξ t)) Filter.atTop (nhds 1) := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hrewrite : (fun t ↦ Dynamics.kuramotoOrderParam N (ξ t)) = fun t ↦
      ‖((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * ((ξ t j - ξ t i₀ : ℝ) : ℂ))‖ := by
    ext t
    rw [← Dynamics.kuramotoOrderParam_add_const N (ξ t) (-ξ t i₀),
      Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def]
    simp only [← sub_eq_add_neg]
  rw [hrewrite]
  have hterm : ∀ j : Fin N,
      Filter.Tendsto (fun t ↦ Complex.exp (Complex.I * ((ξ t j - ξ t i₀ : ℝ) : ℂ)))
        Filter.atTop (nhds (1 : ℂ)) := fun j ↦ by
    have hcont : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using
      (hcont.tendsto 0).comp (isPhaseSynchronizing_iff.mp hξ i₀ j)
  have hsum : ∀ s : Finset (Fin N),
      Filter.Tendsto (fun t ↦ ∑ j ∈ s, Complex.exp (Complex.I * ((ξ t j - ξ t i₀ : ℝ) : ℂ)))
        Filter.atTop (nhds (∑ _j ∈ s, (1 : ℂ))) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih => simp_rw [Finset.sum_cons]; exact (hterm j).add ih
  have hmean := (hsum Finset.univ).const_mul ((N : ℝ)⁻¹ : ℂ)
  have hval : ‖(((N : ℝ)⁻¹ : ℂ) * ∑ _j : Fin N, (1 : ℂ))‖ = 1 := by
    have h1 : (((N : ℝ)⁻¹ : ℂ) * ∑ _j : Fin N, (1 : ℂ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      exact inv_mul_cancel₀ hN0
    rw [h1, norm_one]
  rw [← hval]
  exact hmean.norm

/-- Along any Swarmalator-Vicsek trajectory with `unitHeadingKernel` whose interaction
neighborhoods equal the full population `Finset.univ` at all times, `IsHeadingFlocking θ` holds. -/
theorem isHeadingFlocking_of_global_unitHeadingKernel {N : ℕ} {r : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 2)} {ω₀ : ℝ} {φE φξ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorVicsekTrajectory r v₀ ω₀ φE unitHeadingKernel φξ x θ ξ)
    (huniv : ∀ t i, interactionNeighborhood r (x t) i = Finset.univ) :
    IsHeadingFlocking θ :=
  isHeadingFlocking_iff.mpr (tendsto_heading_sub_zero_of_global_unitHeadingKernel h huniv)

/-- Spatial clustering implies velocity flocking for pure-alignment Swarmalator-Cucker-Smale
trajectories driven by `cuckerSmaleWeight H β` with `0 < H` and `0 ≤ β`. -/
theorem isVelocityFlocking_cuckerSmaleWeight_of_isSpatiallyClustered {N d : ℕ}
    {φξ : ℝ → ℝ → ℝ → ℝ} {ω : Fin N → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    {H β : ℝ} (hH : 0 < H) (hβ : 0 ≤ β)
    (h : IsSwarmalatorCSTrajectory (fun _ _ _ ↦ 0) (fun r _ _ ↦ cuckerSmaleWeight H β r)
      φξ ω x v ξ) (hx : IsSpatiallyClustered x) :
    IsVelocityFlocking v := by
  obtain ⟨D, _, hdiam⟩ := isSpatiallyClustered_iff.mp hx
  exact isVelocityFlocking_iff.mpr (tendsto_vel_sub_zero_cuckerSmaleWeight_of_diam_le hH hβ h hdiam)

/-- In the global all-to-all Cucker-Smale alignment regime (`β = 0`, `0 < H`) with zero spatial
force (`φE = 0`), every trajectory simultaneously satisfies `IsVelocityFlocking v` and
`IsSpatiallyClustered x`. -/
theorem isVelocityFlocking_and_isSpatiallyClustered_of_zero_beta {N d : ℕ}
    {φξ : ℝ → ℝ → ℝ → ℝ} {ω : Fin N → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    {H : ℝ} (hH : 0 < H)
    (h : IsSwarmalatorCSTrajectory (fun _ _ _ ↦ 0) (fun r _ _ ↦ cuckerSmaleWeight H 0 r)
      φξ ω x v ξ) :
    IsVelocityFlocking v ∧ IsSpatiallyClustered x := by
  refine ⟨isVelocityFlocking_iff.mpr (tendsto_vel_sub_zero_cuckerSmaleWeight_zero_beta hH h), ?_⟩
  rw [isSpatiallyClustered_iff]
  let D₀ : ℝ := ∑ a : Fin N, ∑ b : Fin N, ‖x 0 b - x 0 a‖
  have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨D₀ + Real.sqrt (2 * velVariance (v 0)) / H,
    add_nonneg hD₀ (div_nonneg (Real.sqrt_nonneg _) hH.le), fun t ht i j ↦ ?_⟩
  have hle0 : ‖x 0 j - x 0 i‖ ≤ D₀ :=
    (Finset.single_le_sum (f := fun b ↦ ‖x 0 b - x 0 i‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a ↦ ∑ b : Fin N, ‖x 0 b - x 0 a‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
  exact (norm_pos_sub_le_of_zero_beta hH h ht i j).trans (add_le_add_left hle0 _)

end CollectiveBehaviors

/-! ### Three-agent equilateral co-moving concurrent-emergence witnesses (`N = 3`) -/

section EquilateralConcurrentEmergence

/-- Planar equilateral triangle configuration of three agents in `EuclideanSpace ℝ (Fin 2)` with
side length parameter `ℓ : ℝ`, placing agents `0, 1, 2` at `(0, 0)`, `(ℓ, 0)`, and
`(ℓ / 2, √3 / 2 * ℓ)`. -/
noncomputable def equilateralConfig (ℓ : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![ℓ, 0], WithLp.toLp 2 ![ℓ / 2, Real.sqrt 3 / 2 * ℓ]]

/-- Explicit vector-literal formula for `equilateralConfig`. -/
theorem equilateralConfig_def (ℓ : ℝ) :
    equilateralConfig ℓ = ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![ℓ, 0],
      WithLp.toLp 2 ![ℓ / 2, Real.sqrt 3 / 2 * ℓ]] := rfl

@[simp, grind =]
theorem equilateralConfig_zero (ℓ : ℝ) : equilateralConfig ℓ 0 = 0 := by
  ext k; fin_cases k <;> simp [equilateralConfig]

@[simp, grind =]
theorem equilateralConfig_one_apply_zero (ℓ : ℝ) : equilateralConfig ℓ 1 0 = ℓ := rfl

@[simp, grind =]
theorem equilateralConfig_one_apply_one (ℓ : ℝ) : equilateralConfig ℓ 1 1 = 0 := rfl

@[simp, grind =]
theorem equilateralConfig_two_apply_zero (ℓ : ℝ) : equilateralConfig ℓ 2 0 = ℓ / 2 := rfl

@[simp, grind =]
theorem equilateralConfig_two_apply_one (ℓ : ℝ) :
    equilateralConfig ℓ 2 1 = Real.sqrt 3 / 2 * ℓ := rfl

/-- Every pair of distinct vertices in `equilateralConfig ℓ` (`0 ≤ ℓ`) sits at exact Euclidean
separation `ℓ`. -/
theorem norm_equilateralConfig_sub {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {i j : Fin 3} (hij : i ≠ j) :
    ‖equilateralConfig ℓ j - equilateralConfig ℓ i‖ = ℓ := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : (∑ k : Fin 2, ‖(equilateralConfig ℓ j - equilateralConfig ℓ i) k‖ ^ 2) = ℓ ^ 2 := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
         dsimp [equilateralConfig]
         nlinarith [hs3])
  rw [EuclideanSpace.norm_eq, hsq, Real.sqrt_sq hℓ]

private lemma isCollisionFree_equilateralConfig_drift {ℓ : ℝ} (hℓ : 0 < ℓ)
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsCollisionFree (fun t i ↦ equilateralConfig ℓ i + c t) := by
  rw [isCollisionFree_add_const, isCollisionFree_iff]
  intro _ i j hij hsame
  have hnorm := norm_equilateralConfig_sub hℓ.le hij
  rw [hsame, sub_self, norm_zero] at hnorm
  exact hℓ.ne hnorm

private lemma isSpatiallyClustered_equilateralConfig_drift {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsSpatiallyClustered (fun t i ↦ equilateralConfig ℓ i + c t) := by
  rw [isSpatiallyClustered_add_const, isSpatiallyClustered_iff]
  refine ⟨ℓ, hℓ, fun _ _ i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simpa using hℓ
  · rw [norm_equilateralConfig_sub hℓ hij]

private lemma spatialKernelAB_equilateral_zero {A B J : ℝ} (hB : 0 < B) (hAJ : 0 < A + J) :
    spatialKernelAB A B J (B / (A + J)) 0 = 0 := by
  have hnum : A + J * Real.cos 0 ≠ 0 := by rw [Real.cos_zero, mul_one]; exact hAJ.ne'
  exact (spatialKernelAB_eq_zero_iff (div_pos hB hAJ) hnum).mpr (by rw [Real.cos_zero, mul_one])

/-- Three-agent concurrent-emergence theorem for the Swarmalator-Vicsek model: for `0 < B`,
`0 < A + J`, and any interaction radius `r ≥ B / (A + J)`, the co-moving equilateral configuration
of side length `B / (A + J)` with common heading `θ₀` and rotating synchronized phase
`ξ₀ + ω₀ * t` has full three-agent interaction neighborhoods, solves the Swarmalator-Vicsek ODE
for every phase coupling `K : ℝ` under both `kuramotoSincPhaseKernel K` and
`literalPhaseKernel K`, and concurrently satisfies `IsCollisionFree`, `IsSpatiallyClustered`,
`IsHeadingFlocking`, `IsPhaseSynchronizing`, and unit Kuramoto order parameter. -/
theorem concurrent_emergence_equilateral_vicsek {A B J r : ℝ}
    (hB : 0 < B) (hAJ : 0 < A + J) (hr : B / (A + J) ≤ r)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ ξ₀ ω₀ K : ℝ) :
    let x : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      fun t i ↦ equilateralConfig (B / (A + J)) i + t • (v₀ + headingVec θ₀)
    let θ : ℝ → Fin 3 → ℝ := fun _ _ ↦ θ₀
    let ξ : ℝ → Fin 3 → ℝ := fun t _ ↦ ξ₀ + ω₀ * t
    (∀ t : ℝ, ∀ i : Fin 3, interactionNeighborhood r (x t) i = Finset.univ) ∧
      IsSwarmalatorVicsekTrajectory r v₀ ω₀
        (fun d _ s ↦ spatialKernelAB A B J d s) unitHeadingKernel
        (fun d _ s ↦ kuramotoSincPhaseKernel K d s) x θ ξ ∧
      IsSwarmalatorVicsekTrajectory r v₀ ω₀
        (fun d _ s ↦ spatialKernelAB A B J d s) unitHeadingKernel
        (fun d _ s ↦ literalPhaseKernel K d s) x θ ξ ∧
      IsCollisionFree x ∧ IsSpatiallyClustered x ∧ IsHeadingFlocking θ ∧
      IsPhaseSynchronizing ξ ∧ ∀ t : ℝ, Dynamics.kuramotoOrderParam 3 (ξ t) = 1 := by
  let ℓ : ℝ := B / (A + J)
  have hℓ : 0 < ℓ := div_pos hB hAJ
  let x : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun t i ↦ equilateralConfig ℓ i + t • (v₀ + headingVec θ₀)
  let θ : ℝ → Fin 3 → ℝ := fun _ _ ↦ θ₀
  let ξ : ℝ → Fin 3 → ℝ := fun t _ ↦ ξ₀ + ω₀ * t
  have huniv : ∀ t : ℝ, ∀ i : Fin 3, interactionNeighborhood r (x t) i = Finset.univ := by
    intro t i
    rw [interactionNeighborhood_add_const]
    refine interactionNeighborhood_eq_univ_of_le fun j ↦ ?_
    by_cases hij : i = j
    · subst hij; simpa using hℓ.le.trans hr
    · rw [norm_equilateralConfig_sub hℓ.le hij]; exact hr
  have htraj : ∀ φξ : ℝ → ℝ → ℝ → ℝ,
      IsSwarmalatorVicsekTrajectory r v₀ ω₀
        (fun d _ s ↦ spatialKernelAB A B J d s) unitHeadingKernel φξ x θ ξ := by
    intro φξ
    rw [isSwarmalatorVicsekTrajectory_iff]
    intro t i
    refine ⟨?_, ?_, ?_⟩
    · have hpos : swarmalatorVicsekPosVel r v₀ (fun d _ s ↦ spatialKernelAB A B J d s)
          (x t) (θ t) (ξ t) i = v₀ + headingVec θ₀ := by
        rw [swarmalatorVicsekPosVel_eq_sum_erase]
        have hsum0 : (∑ j ∈ (interactionNeighborhood r (x t) i).erase i,
            spatialKernelAB A B J ‖x t j - x t i‖ (ξ t j - ξ t i) • (x t j - x t i)) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hdist : ‖x t j - x t i‖ = ℓ := by
            simpa [x, add_sub_add_right_eq_sub] using norm_equilateralConfig_sub hℓ.le hji.symm
          rw [hdist, sub_self (ξ t j), spatialKernelAB_equilateral_zero hB hAJ, zero_smul]
        rw [hsum0, smul_zero, add_zero]
      rw [hpos]
      have hlin : HasDerivAt (fun s : ℝ ↦ s • (v₀ + headingVec θ₀)) (v₀ + headingVec θ₀) t := by
        simpa [one_smul] using (hasDerivAt_id t).smul_const (v₀ + headingVec θ₀)
      simpa [x] using hlin.const_add (equilateralConfig ℓ i)
    · have hhead : swarmalatorVicsekHeadingVel r unitHeadingKernel (x t) (θ t) (ξ t) i = 0 := by
        rw [swarmalatorVicsekHeadingVel_def]; simp [θ]
      rw [hhead]; exact hasDerivAt_const t θ₀
    · have hph : swarmalatorVicsekPhaseVel r ω₀ φξ (x t) (θ t) (ξ t) i = ω₀ := by
        rw [swarmalatorVicsekPhaseVel_def]; simp [ξ]
      rw [hph]
      have hlin : HasDerivAt (fun s : ℝ ↦ ω₀ * s) ω₀ t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul ω₀
      simpa [ξ] using hlin.const_add ξ₀
  exact ⟨huniv, htraj _, htraj _, isCollisionFree_equilateralConfig_drift hℓ _,
    isSpatiallyClustered_equilateralConfig_drift hℓ.le _, isHeadingFlocking_uniform _,
    isPhaseSynchronizing_uniform _,
    fun t ↦ Dynamics.kuramotoOrderParam_const (by norm_num) (ξ₀ + ω₀ * t)⟩

/-- Specialization of `concurrent_emergence_equilateral_vicsek` to the unit-amplitude kernel
`spatialKernel J` (`A = B = 1`) for `J ∈ Set.Ioc (-1) 1` at equilibrium side length
`1 / (1 + J)`. -/
theorem concurrent_emergence_equilateral_vicsek_spatialKernel {J r : ℝ}
    (hJ : J ∈ Set.Ioc (-1) 1) (hr : 1 / (1 + J) ≤ r)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ ξ₀ ω₀ K : ℝ) :
    let x : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      fun t i ↦ equilateralConfig (1 / (1 + J)) i + t • (v₀ + headingVec θ₀)
    let θ : ℝ → Fin 3 → ℝ := fun _ _ ↦ θ₀
    let ξ : ℝ → Fin 3 → ℝ := fun t _ ↦ ξ₀ + ω₀ * t
    (∀ t : ℝ, ∀ i : Fin 3, interactionNeighborhood r (x t) i = Finset.univ) ∧
      IsSwarmalatorVicsekTrajectory r v₀ ω₀
        (fun d _ s ↦ spatialKernel J d s) unitHeadingKernel
        (fun d _ s ↦ kuramotoSincPhaseKernel K d s) x θ ξ ∧
      IsSwarmalatorVicsekTrajectory r v₀ ω₀
        (fun d _ s ↦ spatialKernel J d s) unitHeadingKernel
        (fun d _ s ↦ literalPhaseKernel K d s) x θ ξ ∧
      IsCollisionFree x ∧ IsSpatiallyClustered x ∧ IsHeadingFlocking θ ∧
      IsPhaseSynchronizing ξ ∧ ∀ t : ℝ, Dynamics.kuramotoOrderParam 3 (ξ t) = 1 := by
  have hker : (fun d (_ : ℝ) s ↦ spatialKernel J d s) = fun d _ s ↦ spatialKernelAB 1 1 J d s := by
    ext d _ s; exact spatialKernel_def J d s
  rw [hker]
  exact concurrent_emergence_equilateral_vicsek zero_lt_one (by linarith [hJ.1]) hr v₀ θ₀ ξ₀ ω₀ K

/-- Three-agent concurrent-emergence theorem for the Swarmalator-Cucker-Smale model: for `0 < B`
and `0 < A + J`, the co-moving equilateral configuration of side length `B / (A + J)` with common
velocity `v₀` and rotating synchronized phase `ξ₀ + ω₀ * t` solves the Swarmalator-Cucker-Smale ODE
under `spatialKernelAB A B J`, `cuckerSmaleWeight H β`, and `kuramotoSincPhaseKernel K` for all
parameters `H β K : ℝ`, and concurrently satisfies `IsCollisionFree`, `IsSpatiallyClustered`,
`IsVelocityFlocking`, `IsPhaseSynchronizing`, and unit Kuramoto order parameter. -/
theorem concurrent_emergence_equilateral_cuckerSmale {A B J : ℝ}
    (hB : 0 < B) (hAJ : 0 < A + J)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (ξ₀ ω₀ H β K : ℝ) :
    let x : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      fun t i ↦ equilateralConfig (B / (A + J)) i + t • v₀
    let v : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ v₀
    let ξ : ℝ → Fin 3 → ℝ := fun t _ ↦ ξ₀ + ω₀ * t
    IsSwarmalatorCSTrajectory (fun d _ s ↦ spatialKernelAB A B J d s)
        (fun d _ _ ↦ cuckerSmaleWeight H β d) (fun d _ s ↦ kuramotoSincPhaseKernel K d s)
        (fun _ ↦ ω₀) x v ξ ∧
      IsCollisionFree x ∧ IsSpatiallyClustered x ∧ IsVelocityFlocking v ∧
      IsPhaseSynchronizing ξ ∧ ∀ t : ℝ, Dynamics.kuramotoOrderParam 3 (ξ t) = 1 := by
  let ℓ : ℝ := B / (A + J)
  have hℓ : 0 < ℓ := div_pos hB hAJ
  let x : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun t i ↦ equilateralConfig ℓ i + t • v₀
  let v : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ v₀
  let ξ : ℝ → Fin 3 → ℝ := fun t _ ↦ ξ₀ + ω₀ * t
  have htraj : IsSwarmalatorCSTrajectory (fun d _ s ↦ spatialKernelAB A B J d s)
      (fun d _ _ ↦ cuckerSmaleWeight H β d) (fun d _ s ↦ kuramotoSincPhaseKernel K d s)
      (fun _ ↦ ω₀) x v ξ := by
    rw [isSwarmalatorCSTrajectory_iff]
    intro t i
    refine ⟨?_, ?_, ?_⟩
    · have hlin : HasDerivAt (fun s : ℝ ↦ s • v₀) v₀ t := by
        simpa [one_smul] using (hasDerivAt_id t).smul_const v₀
      simpa [x, v] using hlin.const_add (equilateralConfig ℓ i)
    · have haccel : swarmalatorCSVelAccel (fun d _ s ↦ spatialKernelAB A B J d s)
          (fun d _ _ ↦ cuckerSmaleWeight H β d) (x t) (v t) (ξ t) i = 0 := by
        rw [swarmalatorCSVelAccel_def]
        have hsum0 : (∑ j ∈ Finset.univ.erase i,
            (spatialKernelAB A B J ‖x t j - x t i‖ (ξ t j - ξ t i) • (x t j - x t i) +
              cuckerSmaleWeight H β ‖x t j - x t i‖ • (v t j - v t i))) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hdist : ‖x t j - x t i‖ = ℓ := by
            simpa [x, add_sub_add_right_eq_sub] using norm_equilateralConfig_sub hℓ.le hji.symm
          rw [hdist, sub_self (ξ t j), sub_self v₀, spatialKernelAB_equilateral_zero hB hAJ,
            zero_smul, smul_zero, add_zero]
        rw [hsum0, smul_zero]
      rw [haccel]; exact hasDerivAt_const t v₀
    · have hph : swarmalatorCSPhaseVel (fun d _ s ↦ kuramotoSincPhaseKernel K d s) (fun _ ↦ ω₀)
          (x t) (v t) (ξ t) i = ω₀ := by
        rw [swarmalatorCSPhaseVel_def]; simp [ξ]
      rw [hph]
      have hlin : HasDerivAt (fun s : ℝ ↦ ω₀ * s) ω₀ t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul ω₀
      simpa [ξ] using hlin.const_add ξ₀
  exact ⟨htraj, isCollisionFree_equilateralConfig_drift hℓ _,
    isSpatiallyClustered_equilateralConfig_drift hℓ.le _, isVelocityFlocking_uniform _,
    isPhaseSynchronizing_uniform _,
    fun t ↦ Dynamics.kuramotoOrderParam_const (by norm_num) (ξ₀ + ω₀ * t)⟩

/-- Specialization of `concurrent_emergence_equilateral_cuckerSmale` to `spatialKernel J`
(`A = B = 1`) for `J ∈ Set.Ioc (-1) 1` at equilibrium side length `1 / (1 + J)`. -/
theorem concurrent_emergence_equilateral_cuckerSmale_spatialKernel {J : ℝ}
    (hJ : J ∈ Set.Ioc (-1) 1) (v₀ : EuclideanSpace ℝ (Fin 2)) (ξ₀ ω₀ H β K : ℝ) :
    let x : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      fun t i ↦ equilateralConfig (1 / (1 + J)) i + t • v₀
    let v : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ v₀
    let ξ : ℝ → Fin 3 → ℝ := fun t _ ↦ ξ₀ + ω₀ * t
    IsSwarmalatorCSTrajectory (fun d _ s ↦ spatialKernel J d s)
        (fun d _ _ ↦ cuckerSmaleWeight H β d) (fun d _ s ↦ kuramotoSincPhaseKernel K d s)
        (fun _ ↦ ω₀) x v ξ ∧
      IsCollisionFree x ∧ IsSpatiallyClustered x ∧ IsVelocityFlocking v ∧
      IsPhaseSynchronizing ξ ∧ ∀ t : ℝ, Dynamics.kuramotoOrderParam 3 (ξ t) = 1 := by
  have hker : (fun d (_ : ℝ) s ↦ spatialKernel J d s) = fun d _ s ↦ spatialKernelAB 1 1 J d s := by
    ext d _ s; exact spatialKernel_def J d s
  rw [hker]
  exact concurrent_emergence_equilateral_cuckerSmale zero_lt_one (by linarith [hJ.1]) v₀ ξ₀ ω₀ H β K

end EquilateralConcurrentEmergence

/-! ### Two-agent non-stationary exponentially converging Cucker-Smale witness (`N = 2`) -/

section NonStationaryConcurrentEmergence

/-- Planar position trajectory of the non-stationary two-agent Swarmalator-Cucker-Smale witness at
alignment rate `H`: agent `0` moves along `((1 - exp (-H * t)) / H, 0)` and agent `1` moves along
`(-(1 - exp (-H * t)) / H, 1)` at constant vertical separation `1`. -/
noncomputable def twoAgentCSPos (H t : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(1 - Real.exp (-H * t)) / H, 0],
    WithLp.toLp 2 ![-(1 - Real.exp (-H * t)) / H, 1]]

/-- Planar velocity trajectory of the non-stationary two-agent Swarmalator-Cucker-Smale witness at
alignment rate `H`: opposite horizontal velocities `(±exp (-H * t), 0)` decaying exponentially to
zero. -/
noncomputable def twoAgentCSVel (H t : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![Real.exp (-H * t), 0], WithLp.toLp 2 ![-Real.exp (-H * t), 0]]

/-- Phase trajectory of the non-stationary two-agent Swarmalator-Cucker-Smale witness at phase
coupling rate `K`: phases `π / 4 ∓ (π / 4) * exp (-K * t)` starting at `0` and `π / 2` and
converging exponentially to the common phase `π / 4`. -/
noncomputable def twoAgentCSPhase (K t : ℝ) : Fin 2 → ℝ :=
  ![Real.pi / 4 - Real.pi / 4 * Real.exp (-K * t), Real.pi / 4 + Real.pi / 4 * Real.exp (-K * t)]

/-- Explicit vector-literal formula for `twoAgentCSPos`. -/
theorem twoAgentCSPos_def (H t : ℝ) :
    twoAgentCSPos H t = ![WithLp.toLp 2 ![(1 - Real.exp (-H * t)) / H, 0],
      WithLp.toLp 2 ![-(1 - Real.exp (-H * t)) / H, 1]] := rfl

/-- Explicit vector-literal formula for `twoAgentCSVel`. -/
theorem twoAgentCSVel_def (H t : ℝ) :
    twoAgentCSVel H t =
      ![WithLp.toLp 2 ![Real.exp (-H * t), 0], WithLp.toLp 2 ![-Real.exp (-H * t), 0]] := rfl

/-- Explicit vector-literal formula for `twoAgentCSPhase`. -/
theorem twoAgentCSPhase_def (K t : ℝ) :
    twoAgentCSPhase K t = ![Real.pi / 4 - Real.pi / 4 * Real.exp (-K * t),
      Real.pi / 4 + Real.pi / 4 * Real.exp (-K * t)] := rfl

@[simp, grind =]
theorem twoAgentCSPos_zero_time_zero (H : ℝ) : twoAgentCSPos H 0 0 = 0 := by
  ext k; fin_cases k <;> simp [twoAgentCSPos]

@[simp, grind =]
theorem twoAgentCSPos_zero_time_one (H : ℝ) : twoAgentCSPos H 0 1 = WithLp.toLp 2 ![0, 1] := by
  ext k; fin_cases k <;> simp [twoAgentCSPos]

@[simp, grind =]
theorem twoAgentCSVel_zero_time_zero (H : ℝ) : twoAgentCSVel H 0 0 = WithLp.toLp 2 ![1, 0] := by
  ext k; fin_cases k <;> simp [twoAgentCSVel]

@[simp, grind =]
theorem twoAgentCSVel_zero_time_one (H : ℝ) : twoAgentCSVel H 0 1 = WithLp.toLp 2 ![-1, 0] := by
  ext k; fin_cases k <;> simp [twoAgentCSVel]

@[simp, grind =]
theorem twoAgentCSPhase_zero_time_zero (K : ℝ) : twoAgentCSPhase K 0 0 = 0 := by
  simp [twoAgentCSPhase]

@[simp, grind =]
theorem twoAgentCSPhase_zero_time_one (K : ℝ) : twoAgentCSPhase K 0 1 = Real.pi / 2 := by
  simp only [twoAgentCSPhase, mul_zero, Real.exp_zero, mul_one, Matrix.cons_val_one,
    Matrix.cons_val_zero]; ring

/-- At `t = 0`, the two agents in `twoAgentCSVel H` have distinct opposite horizontal velocities
`(-1, 0) ≠ (1, 0)`. -/
theorem twoAgentCSVel_zero_ne (H : ℝ) : twoAgentCSVel H 0 1 ≠ twoAgentCSVel H 0 0 := by
  intro h
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
  norm_num [twoAgentCSVel] at h0

/-- At `t = 0`, the two agents in `twoAgentCSPhase K` have distinct initial phases `π / 2 ≠ 0`. -/
theorem twoAgentCSPhase_zero_ne (K : ℝ) : twoAgentCSPhase K 0 1 ≠ twoAgentCSPhase K 0 0 := by
  rw [twoAgentCSPhase_zero_time_one, twoAgentCSPhase_zero_time_zero]
  linarith [Real.pi_pos]

/-- At `t = 0`, the initial phase configuration `twoAgentCSPhase K 0 = ![0, π / 2]` has Kuramoto
order parameter strictly less than `1` (specifically `√2 / 2 < 1`). -/
theorem kuramotoOrderParam_twoAgentCSPhase_zero_lt_one (K : ℝ) :
    Dynamics.kuramotoOrderParam 2 (twoAgentCSPhase K 0) < 1 := by
  rw [Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def, Fin.sum_univ_two,
    twoAgentCSPhase_zero_time_zero, twoAgentCSPhase_zero_time_one]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]; simp
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp]
  have h1I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    have hform : (1 : ℂ) + Complex.I = ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I := by simp
    rw [hform, Complex.norm_add_mul_I]; norm_num
  have hinv : ‖(((2 : ℕ) : ℝ)⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [norm_mul, h1I, hinv]
  linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]

/-- Global collision-freeness of `twoAgentCSPos H` across all `t : ℝ` due to constant unit vertical
separation in the second coordinate. -/
theorem isCollisionFree_twoAgentCSPos (H : ℝ) : IsCollisionFree (twoAgentCSPos H) := by
  rw [isCollisionFree_iff]
  intro t i j hij hsame
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hsame
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [twoAgentCSPos] at h1

/-- Exponential phase synchronization of `twoAgentCSPhase K` for positive coupling `0 < K`. -/
theorem isPhaseSynchronizing_twoAgentCSPhase {K : ℝ} (hK : 0 < K) :
    IsPhaseSynchronizing (twoAgentCSPhase K) := by
  rw [isPhaseSynchronizing_iff]
  have hexp := tendsto_exp_neg_mul_atTop hK
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simp, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, by simp⟩⟩
  · have hsub : (fun t ↦ twoAgentCSPhase K t 1 - twoAgentCSPhase K t 0) =
        fun t ↦ Real.pi / 2 * Real.exp (-K * t) := by ext t; dsimp [twoAgentCSPhase]; ring
    rw [hsub]; simpa using hexp.const_mul (Real.pi / 2)
  · have hsub : (fun t ↦ twoAgentCSPhase K t 0 - twoAgentCSPhase K t 1) =
        fun t ↦ -(Real.pi / 2) * Real.exp (-K * t) := by ext t; dsimp [twoAgentCSPhase]; ring
    rw [hsub]; simpa using hexp.const_mul (-(Real.pi / 2))

/-- For `0 < H` and any `K : ℝ`, `(twoAgentCSPos H, twoAgentCSVel H, twoAgentCSPhase K)` is an
exact trajectory of the two-agent Swarmalator-Cucker-Smale ODE with zero spatial force, global
alignment weight `cuckerSmaleWeight H 0`, constant phase coupling `K`, and zero natural
frequencies. -/
theorem isSwarmalatorCSTrajectory_twoAgentCS {H : ℝ} (hH : 0 < H) (K : ℝ) :
    IsSwarmalatorCSTrajectory (fun _ _ _ ↦ 0) (fun d _ _ ↦ cuckerSmaleWeight H 0 d)
      (fun _ _ _ ↦ K) (fun _ ↦ 0)
      (twoAgentCSPos H) (twoAgentCSVel H) (twoAgentCSPhase K) := by
  rw [isSwarmalatorCSTrajectory_iff]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  intro t
  have hf : HasDerivAt (fun s ↦ (1 - Real.exp (-H * s)) / H) (Real.exp (-H * t)) t := by
    convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_exp_neg_mul H t)).div_const H) using 1
    field_simp [hH.ne']; ring
  refine Fin.forall_fin_two.mpr ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have hp : (fun s ↦ twoAgentCSPos H s 0) = fun s ↦ ((1 - Real.exp (-H * s)) / H) • e₀ := by
      ext s k; fin_cases k <;> simp [twoAgentCSPos, e₀]
    rw [hp]; convert hf.smul_const e₀ using 1; ext k; fin_cases k <;> simp [twoAgentCSVel, e₀]
  · have hv : (fun s ↦ twoAgentCSVel H s 0) = fun s ↦ Real.exp (-H * s) • e₀ := by
      ext s k; fin_cases k <;> simp [twoAgentCSVel, e₀]
    rw [hv, swarmalatorCSVelAccel_def, sum_univ_erase_zero_fin_two, cuckerSmaleWeight_zero_beta]
    convert (hasDerivAt_exp_neg_mul H t).smul_const e₀ using 1
    ext k; revert k; refine Fin.forall_fin_two.mpr ⟨?_, by simp [twoAgentCSVel, e₀]⟩
    simp only [twoAgentCSVel, e₀, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply,
      PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring
  · rw [show (fun s ↦ twoAgentCSPhase K s 0) =
      fun s ↦ Real.pi / 4 - Real.pi / 4 * Real.exp (-K * s) from rfl,
      swarmalatorCSPhaseVel_def, sum_univ_erase_zero_fin_two]
    convert (hasDerivAt_const t (Real.pi / 4)).sub
      ((hasDerivAt_exp_neg_mul K t).const_mul (Real.pi / 4)) using 1
    dsimp [twoAgentCSPhase]; ring
  · have hp : (fun s ↦ twoAgentCSPos H s 1) =
        fun s ↦ (-((1 - Real.exp (-H * s)) / H)) • e₀ + e₁ := by
      ext s k; revert k; refine Fin.forall_fin_two.mpr ⟨?_, by simp [twoAgentCSPos, e₀, e₁]⟩
      simp only [twoAgentCSPos, e₀, e₁, Matrix.cons_val_one, Matrix.cons_val_zero,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hp]; convert (hf.neg.smul_const e₀).add_const e₁ using 1
    ext k; fin_cases k <;> simp [twoAgentCSVel, e₀]
  · have hv : (fun s ↦ twoAgentCSVel H s 1) = fun s ↦ (-Real.exp (-H * s)) • e₀ := by
      ext s k; fin_cases k <;> simp [twoAgentCSVel, e₀]
    rw [hv, swarmalatorCSVelAccel_def, sum_univ_erase_one_fin_two, cuckerSmaleWeight_zero_beta]
    convert (hasDerivAt_exp_neg_mul H t).neg.smul_const e₀ using 1
    ext k; revert k; refine Fin.forall_fin_two.mpr ⟨?_, by simp [twoAgentCSVel, e₀]⟩
    simp only [twoAgentCSVel, e₀, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply,
      PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring
  · rw [show (fun s ↦ twoAgentCSPhase K s 1) =
      fun s ↦ Real.pi / 4 + Real.pi / 4 * Real.exp (-K * s) from rfl,
      swarmalatorCSPhaseVel_def, sum_univ_erase_one_fin_two]
    convert (hasDerivAt_const t (Real.pi / 4)).add
      ((hasDerivAt_exp_neg_mul K t).const_mul (Real.pi / 4)) using 1
    dsimp [twoAgentCSPhase]; ring

/-- Non-stationary two-agent concurrent-emergence theorem (`N = 2`): for `0 < H` and `0 < K`, the
smooth planar trajectory `(twoAgentCSPos H, twoAgentCSVel H, twoAgentCSPhase K)` starts with
orthogonal separation `(0, 1)`, opposite horizontal velocities `(±1, 0)`, and unsynchronized phases
`0` and `π / 2` (`Dynamics.kuramotoOrderParam 2 (twoAgentCSPhase K 0) < 1`), yet solves the
Swarmalator-Cucker-Smale ODE and concurrently achieves `IsCollisionFree`, `IsSpatiallyClustered`,
`IsVelocityFlocking`, `IsPhaseSynchronizing`, and convergence of `Dynamics.kuramotoOrderParam` to
`1`. -/
theorem concurrent_emergence_twoAgentCS {H K : ℝ} (hH : 0 < H) (hK : 0 < K) :
    twoAgentCSPos H 0 1 - twoAgentCSPos H 0 0 = WithLp.toLp 2 ![0, 1] ∧
      twoAgentCSVel H 0 0 = WithLp.toLp 2 ![1, 0] ∧ twoAgentCSVel H 0 1 = WithLp.toLp 2 ![-1, 0] ∧
      twoAgentCSPhase K 0 0 = 0 ∧ twoAgentCSPhase K 0 1 = Real.pi / 2 ∧
      twoAgentCSVel H 0 1 ≠ twoAgentCSVel H 0 0 ∧ twoAgentCSPhase K 0 1 ≠ twoAgentCSPhase K 0 0 ∧
      Dynamics.kuramotoOrderParam 2 (twoAgentCSPhase K 0) < 1 ∧
      IsSwarmalatorCSTrajectory (fun _ _ _ ↦ 0) (fun d _ _ ↦ cuckerSmaleWeight H 0 d)
        (fun _ _ _ ↦ K) (fun _ ↦ 0) (twoAgentCSPos H) (twoAgentCSVel H) (twoAgentCSPhase K) ∧
      IsCollisionFree (twoAgentCSPos H) ∧ IsSpatiallyClustered (twoAgentCSPos H) ∧
      IsVelocityFlocking (twoAgentCSVel H) ∧ IsPhaseSynchronizing (twoAgentCSPhase K) ∧
      Filter.Tendsto (fun t ↦ Dynamics.kuramotoOrderParam 2 (twoAgentCSPhase K t))
        Filter.atTop (nhds 1) := by
  have htraj := isSwarmalatorCSTrajectory_twoAgentCS hH K
  obtain ⟨hvflock, hxclust⟩ := isVelocityFlocking_and_isSpatiallyClustered_of_zero_beta hH htraj
  have hsync := isPhaseSynchronizing_twoAgentCSPhase hK
  exact ⟨by simp, twoAgentCSVel_zero_time_zero H, twoAgentCSVel_zero_time_one H,
    twoAgentCSPhase_zero_time_zero K, twoAgentCSPhase_zero_time_one K,
    twoAgentCSVel_zero_ne H, twoAgentCSPhase_zero_ne K,
    kuramotoOrderParam_twoAgentCSPhase_zero_lt_one K, htraj,
    isCollisionFree_twoAgentCSPos H, hxclust, hvflock, hsync,
    tendsto_kuramotoOrderParam_one_of_isPhaseSynchronizing (by norm_num) hsync⟩

end NonStationaryConcurrentEmergence

end Papers.arxiv_2302_06732
