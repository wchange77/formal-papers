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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Interacting Swarmalator, Swarmalator-Vicsek, and Swarmalator-Cucker-Smale Systems

Formalization of the interacting multi-agent ordinary differential equation systems from
Gerew and Zhong (`arXiv:2302.06732v1`, Sections 1–2):

1. **First-order swarmalator system**: $N$ agents in $\mathbb{R}^d \times \mathbb{R}$ with
   pairwise spatial-phase interaction kernels $(\phi^E, \phi^\xi)$, together with shift
   invariance, pairwise skew-cancellation under phase-even kernels, and center-of-mass
   conservation along trajectories.
2. **Planar unit heading vector and metric interaction neighborhood**: the planar velocity
   heading vector $(\cos \theta, \sin \theta) \in \mathbb{R}^2$ on the unit circle, the closed
   ball neighborhood $\Lambda_i(r) = \{j \in [N] \mid \|\mathbf{x}_j - \mathbf{x}_i\| \le r\}$,
   reflexivity/nonemptiness for $r \ge 0$, symmetry, monotonicity, Euclidean isometry invariance,
   singleton isolation at small radii, and eventual stabilization to the full population as
   $r \to \infty$.
3. **Swarmalator-Vicsek system**: both the heterogeneous natural-velocity/frequency system and
   the homogeneous system with self-propulsion velocity $\mathbf{v}_0$ and natural frequency
   $\omega_0$, together with self-interaction erasure, ballistic decoupling on singleton
   neighborhoods, and eventual agreement with the global ($r = \infty$) all-to-all vector field.
4. **Swarmalator-Cucker-Smale system**: second-order position-velocity-phase dynamics in
   $\mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R}$, shift and Galilean boost invariance,
   pairwise cancellation, and compact-support reduction to local interaction neighborhoods.

## Main declarations

- `Papers.arxiv_2302_06732.swarmalatorPosVel`, `Papers.arxiv_2302_06732.swarmalatorPhaseVel`,
  `Papers.arxiv_2302_06732.IsSwarmalatorTrajectory`,
  `Papers.arxiv_2302_06732.sum_swarmalatorPosVel_eq_zero`,
  `Papers.arxiv_2302_06732.sum_swarmalatorPhaseVel_eq_zero`,
  `Papers.arxiv_2302_06732.hasDerivAt_sum_pos_of_isSwarmalatorTrajectory`,
  `Papers.arxiv_2302_06732.sum_pos_eq_of_isSwarmalatorTrajectory`:
  first-order swarmalator vector fields, trajectory predicate, pairwise cancellation, and
  total-position conservation.
- `Papers.arxiv_2302_06732.headingVec`, `Papers.arxiv_2302_06732.norm_headingVec`,
  `Papers.arxiv_2302_06732.headingVec_mem_unitSphere`,
  `Papers.arxiv_2302_06732.hasDerivAt_headingVec`,
  `Papers.arxiv_2302_06732.interactionNeighborhood`,
  `Papers.arxiv_2302_06732.card_interactionNeighborhood_ne_zero`,
  `Papers.arxiv_2302_06732.interactionNeighborhood_eq_singleton_of_lt_dist`,
  `Papers.arxiv_2302_06732.eventually_interactionNeighborhood_eq_univ`:
  planar unit heading vector and closed-ball interaction neighborhood $\Lambda_i(r)$.
- `Papers.arxiv_2302_06732.swarmalatorVicsekHetPosVel`,
  `Papers.arxiv_2302_06732.swarmalatorVicsekHeadingVel`,
  `Papers.arxiv_2302_06732.swarmalatorVicsekHetPhaseVel`,
  `Papers.arxiv_2302_06732.swarmalatorVicsekPosVel`,
  `Papers.arxiv_2302_06732.swarmalatorVicsekPhaseVel`,
  `Papers.arxiv_2302_06732.IsSwarmalatorVicsekHetTrajectory`,
  `Papers.arxiv_2302_06732.IsSwarmalatorVicsekTrajectory`,
  `Papers.arxiv_2302_06732.globalSwarmalatorVicsekPosVel`,
  `Papers.arxiv_2302_06732.globalSwarmalatorVicsekHeadingVel`,
  `Papers.arxiv_2302_06732.globalSwarmalatorVicsekPhaseVel`,
  `Papers.arxiv_2302_06732.eventually_swarmalatorVicsekPosVel_eq_global`,
  `Papers.arxiv_2302_06732.eventually_swarmalatorVicsekHeadingVel_eq_global`,
  `Papers.arxiv_2302_06732.eventually_swarmalatorVicsekPhaseVel_eq_global`:
  local and global Swarmalator-Vicsek vector fields, trajectory predicates, singleton-neighborhood
  ballistic decoupling, and large-radius convergence to the global system.
- `Papers.arxiv_2302_06732.swarmalatorCSVelAccel`,
  `Papers.arxiv_2302_06732.swarmalatorCSPhaseVel`,
  `Papers.arxiv_2302_06732.IsSwarmalatorCSTrajectory`,
  `Papers.arxiv_2302_06732.isSwarmalatorCSTrajectory_galileanBoost`,
  `Papers.arxiv_2302_06732.swarmalatorCSVelAccel_eq_sum_interactionNeighborhood_erase`,
  `Papers.arxiv_2302_06732.swarmalatorCSPhaseVel_eq_sum_interactionNeighborhood_erase`:
  Swarmalator-Cucker-Smale acceleration and phase velocity, trajectory predicate, Galilean boost
  invariance, and compact-support reduction to $\Lambda_i(r_0) \setminus \{i\}$.

## Source correspondence

- `final.tex`:
  - Unnumbered first-order swarmalator ODE (Section 1, lines 57–63):
    `swarmalatorPosVel`, `swarmalatorPhaseVel`, `IsSwarmalatorTrajectory`.
  - Unnumbered heterogeneous Swarmalator-Vicsek ODE (Section 1, lines 66–73):
    `swarmalatorVicsekHetPosVel`, `swarmalatorVicsekHeadingVel`, `swarmalatorVicsekHetPhaseVel`,
    `IsSwarmalatorVicsekHetTrajectory`.
  - Homogeneous Swarmalator-Vicsek ODE (Eq. (1), Section 2.1, lines 83–91): `headingVec`,
    `swarmalatorVicsekPosVel`, `swarmalatorVicsekHeadingVel`, `swarmalatorVicsekPhaseVel`,
    `IsSwarmalatorVicsekTrajectory`.
  - Definition 2.1, Eq. (2), and Remark 2.1 (Section 2.1, lines 92–100) and small/infinite-radius
    regimes (Section 3, lines 134, 176, 284): `interactionNeighborhood`,
    `interactionNeighborhood_eq_singleton_of_lt_dist`,
    `eventually_interactionNeighborhood_eq_univ`, `globalSwarmalatorVicsekPosVel`,
    `globalSwarmalatorVicsekHeadingVel`, `globalSwarmalatorVicsekPhaseVel`,
    `eventually_swarmalatorVicsekPosVel_eq_global`,
    `eventually_swarmalatorVicsekHeadingVel_eq_global`,
    `eventually_swarmalatorVicsekPhaseVel_eq_global`.
  - Swarmalator-Cucker-Smale ODE (Eq. (3), Section 2.2, lines 106–115): `swarmalatorCSVelAccel`,
    `swarmalatorCSPhaseVel`, `IsSwarmalatorCSTrajectory`,
    `isSwarmalatorCSTrajectory_galileanBoost`,
    `swarmalatorCSVelAccel_eq_sum_interactionNeighborhood_erase`,
    `swarmalatorCSPhaseVel_eq_sum_interactionNeighborhood_erase`.
-/

@[expose] public section

namespace Papers.arxiv_2302_06732

/-! ### Private antisymmetric double-sum helpers -/

section Helpers

private lemma double_sum_eq_zero_of_skew {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Fin N → Fin N → E) (hf : ∀ i j, f j i = -f i j) :
    (∑ i : Fin N, ∑ j : Fin N, f i j) = 0 := by
  have hswap : (∑ i : Fin N, ∑ j : Fin N, f i j) = -(∑ i : Fin N, ∑ j : Fin N, f i j) := by
    calc
      (∑ i : Fin N, ∑ j : Fin N, f i j)
        = ∑ j : Fin N, ∑ i : Fin N, f i j := Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, -f i j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            exact hf i j
      _ = -(∑ i : Fin N, ∑ j : Fin N, f i j) := by simp [Finset.sum_neg_distrib]
  have htwo : (2 : ℝ) • (∑ i : Fin N, ∑ j : Fin N, f i j) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hswap
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

private lemma sum_erase_eq_sum_of_diag_zero {α : Type*} [DecidableEq α] {E : Type*}
    [AddCommMonoid E] (s : Finset α) (i : α) (f : α → E) (h0 : f i = 0) :
    (∑ j ∈ s.erase i, f j) = ∑ j ∈ s, f j := by
  by_cases hi : i ∈ s
  · have h := Finset.add_sum_erase s f hi
    rw [h0, zero_add] at h
    exact h
  · rw [Finset.erase_eq_of_notMem hi]

end Helpers

/-! ### First-order swarmalator ODE system -/

section FirstOrderSwarmalator

/-- Spatial velocity vector field of agent `i` in the first-order swarmalator system for `N`
agents in `ℝ^d`, given spatial-phase interaction kernel `φE`, agent positions `x`, and scalar
phases `ξ`. -/
noncomputable def swarmalatorPosVel {N d : ℕ} (φE : ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.univ.erase i, φE ‖x j - x i‖ (ξ j - ξ i) • (x j - x i)

/-- Phase velocity of agent `i` in the first-order swarmalator system for `N` agents in `ℝ^d`,
given phase interaction kernel `φξ`, agent positions `x`, and scalar phases `ξ`. -/
noncomputable def swarmalatorPhaseVel {N d : ℕ} (φξ : ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, φξ ‖x j - x i‖ (ξ j - ξ i) * (ξ j - ξ i)

/-- Time-indexed curves `(x, ξ)` form a trajectory of the first-order swarmalator system with
interaction kernels `(φE, φξ)` if every agent's position and phase satisfy the coupled ODE at
every time `t : ℝ`. -/
def IsSwarmalatorTrajectory {N d : ℕ} (φE φξ : ℝ → ℝ → ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (ξ : ℝ → Fin N → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : Fin N,
    HasDerivAt (fun s ↦ x s i) (swarmalatorPosVel φE (x t) (ξ t) i) t ∧
      HasDerivAt (fun s ↦ ξ s i) (swarmalatorPhaseVel φξ (x t) (ξ t) i) t

/-- Explicit sum formula for `swarmalatorPosVel`. -/
theorem swarmalatorPosVel_def {N d : ℕ} (φE : ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorPosVel φE x ξ i =
      ∑ j ∈ Finset.univ.erase i, φE ‖x j - x i‖ (ξ j - ξ i) • (x j - x i) :=
  rfl

/-- Explicit sum formula for `swarmalatorPhaseVel`. -/
theorem swarmalatorPhaseVel_def {N d : ℕ} (φξ : ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorPhaseVel φξ x ξ i =
      ∑ j ∈ Finset.univ.erase i, φξ ‖x j - x i‖ (ξ j - ξ i) * (ξ j - ξ i) :=
  rfl

@[simp, grind =]
theorem isSwarmalatorTrajectory_iff {N d : ℕ} {φE φξ : ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ} :
    IsSwarmalatorTrajectory φE φξ x ξ ↔
      ∀ t : ℝ, ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i) (swarmalatorPosVel φE (x t) (ξ t) i) t ∧
          HasDerivAt (fun s ↦ ξ s i) (swarmalatorPhaseVel φξ (x t) (ξ t) i) t :=
  Iff.rfl

/-- The erased self-interaction sum in `swarmalatorPosVel` equals the sum over all `Fin N`,
because `x i - x i = 0`. -/
theorem swarmalatorPosVel_eq_sum_univ {N d : ℕ} (φE : ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorPosVel φE x ξ i =
      ∑ j : Fin N, φE ‖x j - x i‖ (ξ j - ξ i) • (x j - x i) :=
  sum_erase_eq_sum_of_diag_zero Finset.univ i _ (by simp)

/-- The erased self-interaction sum in `swarmalatorPhaseVel` equals the sum over all `Fin N`,
because `ξ i - ξ i = 0`. -/
theorem swarmalatorPhaseVel_eq_sum_univ {N d : ℕ} (φξ : ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorPhaseVel φξ x ξ i =
      ∑ j : Fin N, φξ ‖x j - x i‖ (ξ j - ξ i) * (ξ j - ξ i) :=
  sum_erase_eq_sum_of_diag_zero Finset.univ i _ (by simp)

/-- Uniform spatial translation invariance of `swarmalatorPosVel`. -/
@[simp]
theorem swarmalatorPosVel_add_const {N d : ℕ} (φE : ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorPosVel φE (fun j ↦ x j + c) ξ i = swarmalatorPosVel φE x ξ i := by
  simp [swarmalatorPosVel, add_sub_add_right_eq_sub]

/-- Uniform phase-shift invariance of `swarmalatorPosVel`. -/
@[simp]
theorem swarmalatorPosVel_add_const_phase {N d : ℕ} (φE : ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    swarmalatorPosVel φE x (fun j ↦ ξ j + c) i = swarmalatorPosVel φE x ξ i := by
  simp [swarmalatorPosVel, add_sub_add_right_eq_sub]

/-- Uniform phase-shift invariance of `swarmalatorPhaseVel`. -/
@[simp]
theorem swarmalatorPhaseVel_add_const {N d : ℕ} (φξ : ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    swarmalatorPhaseVel φξ x (fun j ↦ ξ j + c) i = swarmalatorPhaseVel φξ x ξ i := by
  simp [swarmalatorPhaseVel, add_sub_add_right_eq_sub]

/-- Uniform spatial translation invariance of `swarmalatorPhaseVel`. -/
@[simp]
theorem swarmalatorPhaseVel_add_const_pos {N d : ℕ} (φξ : ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorPhaseVel φξ (fun j ↦ x j + c) ξ i = swarmalatorPhaseVel φξ x ξ i := by
  simp [swarmalatorPhaseVel, add_sub_add_right_eq_sub]

/-- When `φE` is even in the phase difference, the sum of spatial velocities over all agents
vanishes by pairwise antisymmetry. -/
theorem sum_swarmalatorPosVel_eq_zero {N d : ℕ} {φE : ℝ → ℝ → ℝ}
    (hφE : ∀ r s, φE r (-s) = φE r s)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) :
    (∑ i : Fin N, swarmalatorPosVel φE x ξ i) = 0 := by
  simp_rw [swarmalatorPosVel_eq_sum_univ]
  refine double_sum_eq_zero_of_skew
    (fun i j ↦ φE ‖x j - x i‖ (ξ j - ξ i) • (x j - x i)) fun i j ↦ ?_
  rw [norm_sub_rev (x i) (x j), ← neg_sub (ξ j) (ξ i), hφE, ← neg_sub (x j) (x i), smul_neg]

/-- When `φξ` is even in the phase difference, the sum of phase velocities over all agents
vanishes by pairwise antisymmetry. -/
theorem sum_swarmalatorPhaseVel_eq_zero {N d : ℕ} {φξ : ℝ → ℝ → ℝ}
    (hφξ : ∀ r s, φξ r (-s) = φξ r s)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) :
    (∑ i : Fin N, swarmalatorPhaseVel φξ x ξ i) = 0 := by
  simp_rw [swarmalatorPhaseVel_eq_sum_univ]
  refine double_sum_eq_zero_of_skew
    (fun i j ↦ φξ ‖x j - x i‖ (ξ j - ξ i) * (ξ j - ξ i)) fun i j ↦ ?_
  rw [norm_sub_rev (x i) (x j), ← neg_sub (ξ j) (ξ i), hφξ, mul_neg]

/-- Along any trajectory of the first-order swarmalator system with phase-even spatial kernel `φE`,
the sum of all agent positions has zero time derivative at every `t : ℝ`. -/
theorem hasDerivAt_sum_pos_of_isSwarmalatorTrajectory {N d : ℕ} {φE φξ : ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorTrajectory φE φξ x ξ)
    (hφE : ∀ r s, φE r (-s) = φE r s) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ i : Fin N, x s i) 0 t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin N, x s i)
      (∑ i : Fin N, swarmalatorPosVel φE (x t) (ξ t) i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (h t i).1
  rwa [sum_swarmalatorPosVel_eq_zero hφE] at hsum

/-- Along any trajectory of the first-order swarmalator system with phase-even spatial kernel `φE`,
the sum of all agent positions is conserved for all `t : ℝ`. -/
theorem sum_pos_eq_of_isSwarmalatorTrajectory {N d : ℕ} {φE φξ : ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorTrajectory φE φξ x ξ)
    (hφE : ∀ r s, φE r (-s) = φE r s) (t : ℝ) :
    (∑ i : Fin N, x t i) = ∑ i : Fin N, x 0 i := by
  have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ ∑ i : Fin N, x τ i) 0 s :=
    hasDerivAt_sum_pos_of_isSwarmalatorTrajectory h hφE
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Along any trajectory of the first-order swarmalator system with phase-even phase kernel `φξ`,
the sum of all agent phases has zero time derivative at every `t : ℝ`. -/
theorem hasDerivAt_sum_phase_of_isSwarmalatorTrajectory {N d : ℕ} {φE φξ : ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorTrajectory φE φξ x ξ)
    (hφξ : ∀ r s, φξ r (-s) = φξ r s) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ i : Fin N, ξ s i) 0 t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin N, ξ s i)
      (∑ i : Fin N, swarmalatorPhaseVel φξ (x t) (ξ t) i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (h t i).2
  rwa [sum_swarmalatorPhaseVel_eq_zero hφξ] at hsum

/-- Along any trajectory of the first-order swarmalator system with phase-even phase kernel `φξ`,
the sum of all agent phases is conserved for all `t : ℝ`. -/
theorem sum_phase_eq_of_isSwarmalatorTrajectory {N d : ℕ} {φE φξ : ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorTrajectory φE φξ x ξ)
    (hφξ : ∀ r s, φξ r (-s) = φξ r s) (t : ℝ) :
    (∑ i : Fin N, ξ t i) = ∑ i : Fin N, ξ 0 i := by
  have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ ∑ i : Fin N, ξ τ i) 0 s :=
    hasDerivAt_sum_phase_of_isSwarmalatorTrajectory h hφξ
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

end FirstOrderSwarmalator

/-! ### Planar heading vector and metric interaction neighborhood -/

section HeadingAndNeighborhood

/-- Planar unit heading vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)` associated to the
polar heading angle `θ : ℝ`. -/
noncomputable def headingVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Explicit coordinate formula for `headingVec`. -/
theorem headingVec_def (θ : ℝ) :
    headingVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] :=
  rfl

@[simp, grind =]
theorem headingVec_apply_zero (θ : ℝ) : headingVec θ 0 = Real.cos θ :=
  rfl

@[simp, grind =]
theorem headingVec_apply_one (θ : ℝ) : headingVec θ 1 = Real.sin θ :=
  rfl

/-- The Euclidean norm of `headingVec θ` equals `1` for every angle `θ : ℝ`. -/
@[simp, grind =]
theorem norm_headingVec (θ : ℝ) : ‖headingVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- For every angle `θ : ℝ`, `headingVec θ` lies on the unit sphere in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem headingVec_mem_unitSphere (θ : ℝ) :
    headingVec θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  simp

/-- `headingVec` is `2π`-periodic. -/
@[simp, grind =]
theorem headingVec_add_two_pi (θ : ℝ) : headingVec (θ + 2 * Real.pi) = headingVec θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Derivative of `headingVec` with respect to the heading angle `θ`. -/
theorem hasDerivAt_headingVec (θ : ℝ) :
    HasDerivAt headingVec (WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]) θ := by
  have hdecomp : headingVec = fun s ↦
      Real.cos s • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        Real.sin s • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext s i
    fin_cases i <;> simp [headingVec]
  rw [hdecomp]
  convert ((Real.hasDerivAt_cos θ).smul_const
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))).add
    ((Real.hasDerivAt_sin θ).smul_const
      (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) using 1
  ext i
  fin_cases i <;> simp

/-- Derivative of `headingVec` expressed as a quarter-turn rotation `headingVec (θ + π / 2)`. -/
theorem hasDerivAt_headingVec_add_pi_div_two (θ : ℝ) :
    HasDerivAt headingVec (headingVec (θ + Real.pi / 2)) θ := by
  convert hasDerivAt_headingVec θ using 1
  ext i
  fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Closed-ball interaction neighborhood `{j : Fin N | ‖x j - x i‖ ≤ r}` of agent `i` at
interaction radius parameter `r : ℝ`. -/
noncomputable def interactionNeighborhood {N d : ℕ} (r : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j ↦ ‖x j - x i‖ ≤ r)

/-- Explicit filter definition of `interactionNeighborhood`. -/
theorem interactionNeighborhood_def {N d : ℕ} (r : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    interactionNeighborhood r x i = Finset.univ.filter (fun j ↦ ‖x j - x i‖ ≤ r) :=
  rfl

@[simp, grind =]
theorem mem_interactionNeighborhood_iff {N d : ℕ} {r : ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {i j : Fin N} :
    j ∈ interactionNeighborhood r x i ↔ ‖x j - x i‖ ≤ r := by
  simp [interactionNeighborhood]

/-- For any nonnegative radius `r ≥ 0`, every agent `i` belongs to its own interaction
neighborhood. -/
theorem self_mem_interactionNeighborhood {N d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    i ∈ interactionNeighborhood r x i := by
  simp [hr]

/-- For any nonnegative radius `r ≥ 0`, the interaction neighborhood of agent `i` is nonempty. -/
theorem interactionNeighborhood_nonempty {N d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (interactionNeighborhood r x i).Nonempty :=
  ⟨i, self_mem_interactionNeighborhood hr x i⟩

/-- For any nonnegative radius `r ≥ 0`, the interaction neighborhood of agent `i` has cardinality
at least `1`. -/
theorem one_le_card_interactionNeighborhood {N d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    1 ≤ (interactionNeighborhood r x i).card :=
  Finset.one_le_card.mpr (interactionNeighborhood_nonempty hr x i)

/-- For any nonnegative radius `r ≥ 0`, the interaction neighborhood of agent `i` has positive
cardinality. -/
theorem card_interactionNeighborhood_pos {N d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    0 < (interactionNeighborhood r x i).card :=
  (interactionNeighborhood_nonempty hr x i).card_pos

/-- For any nonnegative radius `r ≥ 0`, the real-cast cardinality of `interactionNeighborhood r x i`
is nonzero, ensuring well-defined neighborhood averaging. -/
theorem card_interactionNeighborhood_ne_zero {N d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    ((interactionNeighborhood r x i).card : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (card_interactionNeighborhood_pos hr x i).ne'

/-- Symmetry of membership in `interactionNeighborhood`: agent `j` lies within `r` of `i` if and
only if `i` lies within `r` of `j`. -/
theorem mem_interactionNeighborhood_comm {N d : ℕ} {r : ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {i j : Fin N} :
    j ∈ interactionNeighborhood r x i ↔ i ∈ interactionNeighborhood r x j := by
  simp only [mem_interactionNeighborhood_iff, norm_sub_rev (x j) (x i)]

/-- Monotonicity of `interactionNeighborhood` with respect to the interaction radius `r`. -/
theorem interactionNeighborhood_mono {N d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    interactionNeighborhood r₁ x i ⊆ interactionNeighborhood r₂ x i := by
  intro j hj
  exact mem_interactionNeighborhood_iff.mpr ((mem_interactionNeighborhood_iff.mp hj).trans hr)

/-- Uniform translation invariance of `interactionNeighborhood`. -/
@[simp]
theorem interactionNeighborhood_add_const {N d : ℕ} (r : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    interactionNeighborhood r (fun j ↦ x j + c) i = interactionNeighborhood r x i := by
  ext j
  simp [add_sub_add_right_eq_sub]

/-- Invariance of `interactionNeighborhood` under any linear isometric equivalence of Euclidean
space. -/
@[simp]
theorem interactionNeighborhood_linearIsometryEquiv {N d d' : ℕ} (r : ℝ)
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d'))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    interactionNeighborhood r (fun j ↦ e (x j)) i = interactionNeighborhood r x i := by
  ext j
  simp [← map_sub]

/-- When `r ≥ 0` is strictly smaller than the distance from `i` to every other agent `j ≠ i`,
the interaction neighborhood of `i` reduces to the singleton `{i}`. -/
theorem interactionNeighborhood_eq_singleton_of_lt_dist {N d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N}
    (h : ∀ j, j ≠ i → r < ‖x j - x i‖) :
    interactionNeighborhood r x i = {i} := by
  ext j
  simp only [mem_interactionNeighborhood_iff, Finset.mem_singleton]
  constructor
  · intro hj
    by_contra hji
    exact (h j hji).not_ge hj
  · rintro rfl
    simpa using hr

/-- When every agent lies within distance `r` of `i`, the interaction neighborhood of `i` is the
entire population `Finset.univ`. -/
theorem interactionNeighborhood_eq_univ_of_le {N d : ℕ} {r : ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N}
    (h : ∀ j, ‖x j - x i‖ ≤ r) :
    interactionNeighborhood r x i = Finset.univ := by
  ext j
  simp [h j]

/-- For any fixed configuration `x`, as `r → ∞` along `Filter.atTop`, the interaction neighborhood
of every agent eventually equals the entire population `Finset.univ`. -/
theorem eventually_interactionNeighborhood_eq_univ {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ r in Filter.atTop, ∀ i : Fin N, interactionNeighborhood r x i = Finset.univ := by
  refine Filter.eventually_all.mpr fun i ↦ ?_
  refine (Filter.eventually_all.mpr fun j ↦ Filter.eventually_ge_atTop ‖x j - x i‖).mono ?_
  exact fun r hr ↦ interactionNeighborhood_eq_univ_of_le hr

end HeadingAndNeighborhood

/-! ### Swarmalator-Vicsek ODE system -/

section SwarmalatorVicsek

/-- Spatial velocity vector field of agent `i` in the heterogeneous planar Swarmalator-Vicsek
system at interaction radius `r`, with agent-specific drift velocities `v` and spatial interaction
kernel `φE`. For `r ≥ 0`, `i ∈ interactionNeighborhood r x i` guarantees nonzero neighborhood
cardinality. -/
noncomputable def swarmalatorVicsekHetPosVel {N : ℕ} (r : ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (φE : ℝ → ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  v i + headingVec (θ i) +
    ((interactionNeighborhood r x i).card : ℝ)⁻¹ •
      ∑ j ∈ interactionNeighborhood r x i, φE ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) • (x j - x i)

/-- Heading angular velocity of agent `i` in the planar Swarmalator-Vicsek system at interaction
radius `r`, with heading alignment kernel `φθ`. For `r ≥ 0`, `i ∈ interactionNeighborhood r x i`
guarantees nonzero neighborhood cardinality. -/
noncomputable def swarmalatorVicsekHeadingVel {N : ℕ} (r : ℝ)
    (φθ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  ((interactionNeighborhood r x i).card : ℝ)⁻¹ *
    ∑ j ∈ interactionNeighborhood r x i, φθ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (θ j - θ i)

/-- Phase velocity of agent `i` in the heterogeneous planar Swarmalator-Vicsek system at
interaction radius `r`, with agent-specific natural frequencies `ω` and phase interaction kernel
`φξ`. For `r ≥ 0`, `i ∈ interactionNeighborhood r x i` guarantees nonzero neighborhood
cardinality. -/
noncomputable def swarmalatorVicsekHetPhaseVel {N : ℕ} (r : ℝ)
    (ω : Fin N → ℝ) (φξ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ ξ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω i +
    ((interactionNeighborhood r x i).card : ℝ)⁻¹ *
      ∑ j ∈ interactionNeighborhood r x i, φξ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (ξ j - ξ i)

/-- Spatial velocity vector field of agent `i` in the homogeneous planar Swarmalator-Vicsek
system at interaction radius `r`, with common self-propulsion velocity `v₀` and spatial
interaction kernel `φE`. -/
noncomputable def swarmalatorVicsekPosVel {N : ℕ} (r : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (φE : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  swarmalatorVicsekHetPosVel r (fun _ ↦ v₀) φE x θ ξ i

/-- Phase velocity of agent `i` in the homogeneous planar Swarmalator-Vicsek system at interaction
radius `r`, with common natural frequency `ω₀` and phase interaction kernel `φξ`. -/
noncomputable def swarmalatorVicsekPhaseVel {N : ℕ} (r ω₀ : ℝ)
    (φξ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  swarmalatorVicsekHetPhaseVel r (fun _ ↦ ω₀) φξ x θ ξ i

/-- Time-indexed planar curves `(x, θ, ξ)` form a trajectory of the heterogeneous
Swarmalator-Vicsek system at interaction radius `r` if position, heading angle, and phase satisfy
the coupled ODE for every agent `i` at every time `t : ℝ`. -/
def IsSwarmalatorVicsekHetTrajectory {N : ℕ} (r : ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (ω : Fin N → ℝ)
    (φE φθ φξ : ℝ → ℝ → ℝ → ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : ℝ → Fin N → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : Fin N,
    HasDerivAt (fun s ↦ x s i) (swarmalatorVicsekHetPosVel r v φE (x t) (θ t) (ξ t) i) t ∧
      HasDerivAt (fun s ↦ θ s i) (swarmalatorVicsekHeadingVel r φθ (x t) (θ t) (ξ t) i) t ∧
      HasDerivAt (fun s ↦ ξ s i) (swarmalatorVicsekHetPhaseVel r ω φξ (x t) (θ t) (ξ t) i) t

/-- Time-indexed planar curves `(x, θ, ξ)` form a trajectory of the homogeneous
Swarmalator-Vicsek system at interaction radius `r` with common drift `v₀` and natural frequency
`ω₀` if position, heading angle, and phase satisfy the coupled ODE for every agent `i` at every
time `t : ℝ`. -/
def IsSwarmalatorVicsekTrajectory {N : ℕ} (r : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (ω₀ : ℝ)
    (φE φθ φξ : ℝ → ℝ → ℝ → ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : ℝ → Fin N → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : Fin N,
    HasDerivAt (fun s ↦ x s i) (swarmalatorVicsekPosVel r v₀ φE (x t) (θ t) (ξ t) i) t ∧
      HasDerivAt (fun s ↦ θ s i) (swarmalatorVicsekHeadingVel r φθ (x t) (θ t) (ξ t) i) t ∧
      HasDerivAt (fun s ↦ ξ s i) (swarmalatorVicsekPhaseVel r ω₀ φξ (x t) (θ t) (ξ t) i) t

/-- Global ($r = \infty$) all-to-all spatial velocity vector field of agent `i` in the homogeneous
planar Swarmalator-Vicsek system with normalization `N⁻¹`. -/
noncomputable def globalSwarmalatorVicsekPosVel {N : ℕ} (v₀ : EuclideanSpace ℝ (Fin 2))
    (φE : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  v₀ + headingVec (θ i) +
    (N : ℝ)⁻¹ •
      ∑ j ∈ Finset.univ.erase i, φE ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) • (x j - x i)

/-- Global ($r = \infty$) all-to-all heading angular velocity of agent `i` in the planar
Swarmalator-Vicsek system with normalization `N⁻¹`. -/
noncomputable def globalSwarmalatorVicsekHeadingVel {N : ℕ}
    (φθ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ *
    ∑ j ∈ Finset.univ.erase i, φθ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (θ j - θ i)

/-- Global ($r = \infty$) all-to-all phase velocity of agent `i` in the homogeneous planar
Swarmalator-Vicsek system with normalization `N⁻¹`. -/
noncomputable def globalSwarmalatorVicsekPhaseVel {N : ℕ} (ω₀ : ℝ)
    (φξ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  ω₀ +
    (N : ℝ)⁻¹ *
      ∑ j ∈ Finset.univ.erase i, φξ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (ξ j - ξ i)

/-- Explicit formula for `swarmalatorVicsekHetPosVel`. -/
theorem swarmalatorVicsekHetPosVel_def {N : ℕ} (r : ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (φE : ℝ → ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorVicsekHetPosVel r v φE x θ ξ i =
      v i + headingVec (θ i) +
        ((interactionNeighborhood r x i).card : ℝ)⁻¹ •
          ∑ j ∈ interactionNeighborhood r x i,
            φE ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) • (x j - x i) :=
  rfl

/-- Explicit formula for `swarmalatorVicsekHeadingVel`. -/
theorem swarmalatorVicsekHeadingVel_def {N : ℕ} (r : ℝ)
    (φθ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) :
    swarmalatorVicsekHeadingVel r φθ x θ ξ i =
      ((interactionNeighborhood r x i).card : ℝ)⁻¹ *
        ∑ j ∈ interactionNeighborhood r x i,
          φθ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (θ j - θ i) :=
  rfl

/-- Explicit formula for `swarmalatorVicsekHetPhaseVel`. -/
theorem swarmalatorVicsekHetPhaseVel_def {N : ℕ} (r : ℝ)
    (ω : Fin N → ℝ) (φξ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorVicsekHetPhaseVel r ω φξ x θ ξ i =
      ω i +
        ((interactionNeighborhood r x i).card : ℝ)⁻¹ *
          ∑ j ∈ interactionNeighborhood r x i,
            φξ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (ξ j - ξ i) :=
  rfl

/-- Explicit formula for `swarmalatorVicsekPosVel` as specialization of
`swarmalatorVicsekHetPosVel`, expanded over `interactionNeighborhood r x i`. -/
theorem swarmalatorVicsekPosVel_def {N : ℕ} (r : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (φE : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) :
    swarmalatorVicsekPosVel r v₀ φE x θ ξ i =
      v₀ + headingVec (θ i) +
        ((interactionNeighborhood r x i).card : ℝ)⁻¹ •
          ∑ j ∈ interactionNeighborhood r x i,
            φE ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) • (x j - x i) :=
  rfl

/-- Explicit formula for `swarmalatorVicsekPhaseVel` as specialization of
`swarmalatorVicsekHetPhaseVel`, expanded over `interactionNeighborhood r x i`. -/
theorem swarmalatorVicsekPhaseVel_def {N : ℕ} (r ω₀ : ℝ)
    (φξ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) :
    swarmalatorVicsekPhaseVel r ω₀ φξ x θ ξ i =
      ω₀ +
        ((interactionNeighborhood r x i).card : ℝ)⁻¹ *
          ∑ j ∈ interactionNeighborhood r x i,
            φξ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (ξ j - ξ i) :=
  rfl

@[simp, grind =]
theorem isSwarmalatorVicsekHetTrajectory_iff {N : ℕ} {r : ℝ}
    {v : Fin N → EuclideanSpace ℝ (Fin 2)} {ω : Fin N → ℝ}
    {φE φθ φξ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin N → ℝ} :
    IsSwarmalatorVicsekHetTrajectory r v ω φE φθ φξ x θ ξ ↔
      ∀ t : ℝ, ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i) (swarmalatorVicsekHetPosVel r v φE (x t) (θ t) (ξ t) i) t ∧
          HasDerivAt (fun s ↦ θ s i) (swarmalatorVicsekHeadingVel r φθ (x t) (θ t) (ξ t) i) t ∧
          HasDerivAt (fun s ↦ ξ s i)
            (swarmalatorVicsekHetPhaseVel r ω φξ (x t) (θ t) (ξ t) i) t :=
  Iff.rfl

@[simp, grind =]
theorem isSwarmalatorVicsekTrajectory_iff {N : ℕ} {r : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 2)} {ω₀ : ℝ}
    {φE φθ φξ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin N → ℝ} :
    IsSwarmalatorVicsekTrajectory r v₀ ω₀ φE φθ φξ x θ ξ ↔
      ∀ t : ℝ, ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i) (swarmalatorVicsekPosVel r v₀ φE (x t) (θ t) (ξ t) i) t ∧
          HasDerivAt (fun s ↦ θ s i) (swarmalatorVicsekHeadingVel r φθ (x t) (θ t) (ξ t) i) t ∧
          HasDerivAt (fun s ↦ ξ s i)
            (swarmalatorVicsekPhaseVel r ω₀ φξ (x t) (θ t) (ξ t) i) t :=
  Iff.rfl

/-- Equivalence between `IsSwarmalatorVicsekTrajectory` and `IsSwarmalatorVicsekHetTrajectory`
with constant drift `fun _ ↦ v₀` and constant natural frequency `fun _ ↦ ω₀`. -/
theorem isSwarmalatorVicsekTrajectory_iff_het {N : ℕ} {r : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 2)} {ω₀ : ℝ}
    {φE φθ φξ : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {θ ξ : ℝ → Fin N → ℝ} :
    IsSwarmalatorVicsekTrajectory r v₀ ω₀ φE φθ φξ x θ ξ ↔
      IsSwarmalatorVicsekHetTrajectory r (fun _ ↦ v₀) (fun _ ↦ ω₀) φE φθ φξ x θ ξ :=
  Iff.rfl

/-- Explicit formula for `globalSwarmalatorVicsekPosVel`. -/
theorem globalSwarmalatorVicsekPosVel_def {N : ℕ} (v₀ : EuclideanSpace ℝ (Fin 2))
    (φE : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) :
    globalSwarmalatorVicsekPosVel v₀ φE x θ ξ i =
      v₀ + headingVec (θ i) +
        (N : ℝ)⁻¹ •
          ∑ j ∈ Finset.univ.erase i,
            φE ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) • (x j - x i) :=
  rfl

/-- Explicit formula for `globalSwarmalatorVicsekHeadingVel`. -/
theorem globalSwarmalatorVicsekHeadingVel_def {N : ℕ}
    (φθ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) :
    globalSwarmalatorVicsekHeadingVel φθ x θ ξ i =
      (N : ℝ)⁻¹ *
        ∑ j ∈ Finset.univ.erase i,
          φθ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (θ j - θ i) :=
  rfl

/-- Explicit formula for `globalSwarmalatorVicsekPhaseVel`. -/
theorem globalSwarmalatorVicsekPhaseVel_def {N : ℕ} (ω₀ : ℝ)
    (φξ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) :
    globalSwarmalatorVicsekPhaseVel ω₀ φξ x θ ξ i =
      ω₀ +
        (N : ℝ)⁻¹ *
          ∑ j ∈ Finset.univ.erase i,
            φξ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (ξ j - ξ i) :=
  rfl

/-- The erased self-interaction sum in `globalSwarmalatorVicsekPosVel` equals the sum over all
`Fin N`, because `x i - x i = 0`. -/
theorem globalSwarmalatorVicsekPosVel_eq_sum_univ {N : ℕ} (v₀ : EuclideanSpace ℝ (Fin 2))
    (φE : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) :
    globalSwarmalatorVicsekPosVel v₀ φE x θ ξ i =
      v₀ + headingVec (θ i) +
        (N : ℝ)⁻¹ •
          ∑ j : Fin N, φE ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) • (x j - x i) := by
  rw [globalSwarmalatorVicsekPosVel_def, sum_erase_eq_sum_of_diag_zero Finset.univ i _ (by simp)]

/-- The erased self-interaction sum in `globalSwarmalatorVicsekHeadingVel` equals the sum over all
`Fin N`, because `θ i - θ i = 0`. -/
theorem globalSwarmalatorVicsekHeadingVel_eq_sum_univ {N : ℕ}
    (φθ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) :
    globalSwarmalatorVicsekHeadingVel φθ x θ ξ i =
      (N : ℝ)⁻¹ *
        ∑ j : Fin N, φθ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (θ j - θ i) := by
  rw [globalSwarmalatorVicsekHeadingVel_def,
    sum_erase_eq_sum_of_diag_zero Finset.univ i _ (by simp)]

/-- The erased self-interaction sum in `globalSwarmalatorVicsekPhaseVel` equals the sum over all
`Fin N`, because `ξ i - ξ i = 0`. -/
theorem globalSwarmalatorVicsekPhaseVel_eq_sum_univ {N : ℕ} (ω₀ : ℝ)
    (φξ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) :
    globalSwarmalatorVicsekPhaseVel ω₀ φξ x θ ξ i =
      ω₀ +
        (N : ℝ)⁻¹ *
          ∑ j : Fin N, φξ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (ξ j - ξ i) := by
  rw [globalSwarmalatorVicsekPhaseVel_def,
    sum_erase_eq_sum_of_diag_zero Finset.univ i _ (by simp)]

/-- Uniform spatial translation invariance of `swarmalatorVicsekHetPosVel`. -/
@[simp]
theorem swarmalatorVicsekHetPosVel_add_const {N : ℕ} (r : ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (φE : ℝ → ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2))
    (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorVicsekHetPosVel r v φE (fun j ↦ x j + c) θ ξ i =
      swarmalatorVicsekHetPosVel r v φE x θ ξ i := by
  simp [swarmalatorVicsekHetPosVel, add_sub_add_right_eq_sub]

/-- Uniform spatial translation invariance of `swarmalatorVicsekPosVel`. -/
@[simp]
theorem swarmalatorVicsekPosVel_add_const {N : ℕ} (r : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (φE : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorVicsekPosVel r v₀ φE (fun j ↦ x j + c) θ ξ i =
      swarmalatorVicsekPosVel r v₀ φE x θ ξ i :=
  swarmalatorVicsekHetPosVel_add_const r (fun _ ↦ v₀) φE x c θ ξ i

/-- Uniform spatial translation invariance of `swarmalatorVicsekHeadingVel`. -/
@[simp]
theorem swarmalatorVicsekHeadingVel_add_const {N : ℕ} (r : ℝ)
    (φθ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorVicsekHeadingVel r φθ (fun j ↦ x j + c) θ ξ i =
      swarmalatorVicsekHeadingVel r φθ x θ ξ i := by
  simp [swarmalatorVicsekHeadingVel, add_sub_add_right_eq_sub]

/-- Uniform spatial translation invariance of `swarmalatorVicsekHetPhaseVel`. -/
@[simp]
theorem swarmalatorVicsekHetPhaseVel_add_const {N : ℕ} (r : ℝ)
    (ω : Fin N → ℝ) (φξ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorVicsekHetPhaseVel r ω φξ (fun j ↦ x j + c) θ ξ i =
      swarmalatorVicsekHetPhaseVel r ω φξ x θ ξ i := by
  simp [swarmalatorVicsekHetPhaseVel, add_sub_add_right_eq_sub]

/-- Uniform spatial translation invariance of `swarmalatorVicsekPhaseVel`. -/
@[simp]
theorem swarmalatorVicsekPhaseVel_add_const {N : ℕ} (r ω₀ : ℝ)
    (φξ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorVicsekPhaseVel r ω₀ φξ (fun j ↦ x j + c) θ ξ i =
      swarmalatorVicsekPhaseVel r ω₀ φξ x θ ξ i :=
  swarmalatorVicsekHetPhaseVel_add_const r (fun _ ↦ ω₀) φξ x c θ ξ i

/-- Erasing the zero self-interaction term `j = i` from `interactionNeighborhood r x i` leaves
`swarmalatorVicsekHetPosVel` unchanged for every `r : ℝ`. -/
theorem swarmalatorVicsekHetPosVel_eq_sum_erase {N : ℕ} (r : ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (φE : ℝ → ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorVicsekHetPosVel r v φE x θ ξ i =
      v i + headingVec (θ i) +
        ((interactionNeighborhood r x i).card : ℝ)⁻¹ •
          ∑ j ∈ (interactionNeighborhood r x i).erase i,
            φE ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) • (x j - x i) := by
  rw [swarmalatorVicsekHetPosVel_def,
    sum_erase_eq_sum_of_diag_zero (interactionNeighborhood r x i) i _ (by simp)]

/-- Erasing the zero self-interaction term `j = i` from `interactionNeighborhood r x i` leaves
`swarmalatorVicsekPosVel` unchanged for every `r : ℝ`. -/
theorem swarmalatorVicsekPosVel_eq_sum_erase {N : ℕ} (r : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (φE : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) :
    swarmalatorVicsekPosVel r v₀ φE x θ ξ i =
      v₀ + headingVec (θ i) +
        ((interactionNeighborhood r x i).card : ℝ)⁻¹ •
          ∑ j ∈ (interactionNeighborhood r x i).erase i,
            φE ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) • (x j - x i) :=
  swarmalatorVicsekHetPosVel_eq_sum_erase r (fun _ ↦ v₀) φE x θ ξ i

/-- Erasing the zero self-interaction term `j = i` from `interactionNeighborhood r x i` leaves
`swarmalatorVicsekHeadingVel` unchanged for every `r : ℝ`. -/
theorem swarmalatorVicsekHeadingVel_eq_sum_erase {N : ℕ} (r : ℝ)
    (φθ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) :
    swarmalatorVicsekHeadingVel r φθ x θ ξ i =
      ((interactionNeighborhood r x i).card : ℝ)⁻¹ *
        ∑ j ∈ (interactionNeighborhood r x i).erase i,
          φθ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (θ j - θ i) := by
  rw [swarmalatorVicsekHeadingVel_def,
    sum_erase_eq_sum_of_diag_zero (interactionNeighborhood r x i) i _ (by simp)]

/-- Erasing the zero self-interaction term `j = i` from `interactionNeighborhood r x i` leaves
`swarmalatorVicsekHetPhaseVel` unchanged for every `r : ℝ`. -/
theorem swarmalatorVicsekHetPhaseVel_eq_sum_erase {N : ℕ} (r : ℝ)
    (ω : Fin N → ℝ) (φξ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorVicsekHetPhaseVel r ω φξ x θ ξ i =
      ω i +
        ((interactionNeighborhood r x i).card : ℝ)⁻¹ *
          ∑ j ∈ (interactionNeighborhood r x i).erase i,
            φξ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (ξ j - ξ i) := by
  rw [swarmalatorVicsekHetPhaseVel_def,
    sum_erase_eq_sum_of_diag_zero (interactionNeighborhood r x i) i _ (by simp)]

/-- Erasing the zero self-interaction term `j = i` from `interactionNeighborhood r x i` leaves
`swarmalatorVicsekPhaseVel` unchanged for every `r : ℝ`. -/
theorem swarmalatorVicsekPhaseVel_eq_sum_erase {N : ℕ} (r ω₀ : ℝ)
    (φξ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ)
    (i : Fin N) :
    swarmalatorVicsekPhaseVel r ω₀ φξ x θ ξ i =
      ω₀ +
        ((interactionNeighborhood r x i).card : ℝ)⁻¹ *
          ∑ j ∈ (interactionNeighborhood r x i).erase i,
            φξ ‖x j - x i‖ (θ j - θ i) (ξ j - ξ i) * (ξ j - ξ i) :=
  swarmalatorVicsekHetPhaseVel_eq_sum_erase r (fun _ ↦ ω₀) φξ x θ ξ i

/-- When the interaction neighborhood of agent `i` is the singleton `{i}`, its heterogeneous
spatial velocity decouples to pure self-propulsion `v i + headingVec (θ i)`. -/
theorem swarmalatorVicsekHetPosVel_of_eq_singleton {N : ℕ} {r : ℝ}
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (φE : ℝ → ℝ → ℝ → ℝ)
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} (θ ξ : Fin N → ℝ) {i : Fin N}
    (h : interactionNeighborhood r x i = {i}) :
    swarmalatorVicsekHetPosVel r v φE x θ ξ i = v i + headingVec (θ i) := by
  rw [swarmalatorVicsekHetPosVel_eq_sum_erase, h]
  simp

/-- When the interaction neighborhood of agent `i` is the singleton `{i}`, its homogeneous
spatial velocity decouples to pure self-propulsion `v₀ + headingVec (θ i)`. -/
theorem swarmalatorVicsekPosVel_of_eq_singleton {N : ℕ} {r : ℝ}
    (v₀ : EuclideanSpace ℝ (Fin 2)) (φE : ℝ → ℝ → ℝ → ℝ)
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} (θ ξ : Fin N → ℝ) {i : Fin N}
    (h : interactionNeighborhood r x i = {i}) :
    swarmalatorVicsekPosVel r v₀ φE x θ ξ i = v₀ + headingVec (θ i) :=
  swarmalatorVicsekHetPosVel_of_eq_singleton (fun _ ↦ v₀) φE θ ξ h

/-- When the interaction neighborhood of agent `i` is the singleton `{i}`, its heading angular
velocity vanishes. -/
theorem swarmalatorVicsekHeadingVel_of_eq_singleton {N : ℕ} {r : ℝ}
    (φθ : ℝ → ℝ → ℝ → ℝ) {x : Fin N → EuclideanSpace ℝ (Fin 2)} (θ ξ : Fin N → ℝ) {i : Fin N}
    (h : interactionNeighborhood r x i = {i}) :
    swarmalatorVicsekHeadingVel r φθ x θ ξ i = 0 := by
  rw [swarmalatorVicsekHeadingVel_eq_sum_erase, h]
  simp

/-- When the interaction neighborhood of agent `i` is the singleton `{i}`, its heterogeneous phase
velocity decouples to its natural frequency `ω i`. -/
theorem swarmalatorVicsekHetPhaseVel_of_eq_singleton {N : ℕ} {r : ℝ}
    (ω : Fin N → ℝ) (φξ : ℝ → ℝ → ℝ → ℝ)
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} (θ ξ : Fin N → ℝ) {i : Fin N}
    (h : interactionNeighborhood r x i = {i}) :
    swarmalatorVicsekHetPhaseVel r ω φξ x θ ξ i = ω i := by
  rw [swarmalatorVicsekHetPhaseVel_eq_sum_erase, h]
  simp

/-- When the interaction neighborhood of agent `i` is the singleton `{i}`, its homogeneous phase
velocity decouples to the natural frequency `ω₀`. -/
theorem swarmalatorVicsekPhaseVel_of_eq_singleton {N : ℕ} {r : ℝ} (ω₀ : ℝ)
    (φξ : ℝ → ℝ → ℝ → ℝ) {x : Fin N → EuclideanSpace ℝ (Fin 2)} (θ ξ : Fin N → ℝ) {i : Fin N}
    (h : interactionNeighborhood r x i = {i}) :
    swarmalatorVicsekPhaseVel r ω₀ φξ x θ ξ i = ω₀ :=
  swarmalatorVicsekHetPhaseVel_of_eq_singleton (fun _ ↦ ω₀) φξ θ ξ h

/-- Whenever `interactionNeighborhood r x i = Finset.univ`, the local spatial velocity
`swarmalatorVicsekPosVel` agrees with `globalSwarmalatorVicsekPosVel`. -/
theorem swarmalatorVicsekPosVel_eq_global_of_eq_univ {N : ℕ} {r : ℝ}
    (v₀ : EuclideanSpace ℝ (Fin 2)) (φE : ℝ → ℝ → ℝ → ℝ)
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} (θ ξ : Fin N → ℝ) {i : Fin N}
    (h : interactionNeighborhood r x i = Finset.univ) :
    swarmalatorVicsekPosVel r v₀ φE x θ ξ i =
      globalSwarmalatorVicsekPosVel v₀ φE x θ ξ i := by
  rw [swarmalatorVicsekPosVel_eq_sum_erase, h, Finset.card_univ, Fintype.card_fin,
    globalSwarmalatorVicsekPosVel_def]

/-- Whenever `interactionNeighborhood r x i = Finset.univ`, the local heading velocity
`swarmalatorVicsekHeadingVel` agrees with `globalSwarmalatorVicsekHeadingVel`. -/
theorem swarmalatorVicsekHeadingVel_eq_global_of_eq_univ {N : ℕ} {r : ℝ}
    (φθ : ℝ → ℝ → ℝ → ℝ) {x : Fin N → EuclideanSpace ℝ (Fin 2)} (θ ξ : Fin N → ℝ) {i : Fin N}
    (h : interactionNeighborhood r x i = Finset.univ) :
    swarmalatorVicsekHeadingVel r φθ x θ ξ i =
      globalSwarmalatorVicsekHeadingVel φθ x θ ξ i := by
  rw [swarmalatorVicsekHeadingVel_eq_sum_erase, h, Finset.card_univ, Fintype.card_fin,
    globalSwarmalatorVicsekHeadingVel_def]

/-- Whenever `interactionNeighborhood r x i = Finset.univ`, the local phase velocity
`swarmalatorVicsekPhaseVel` agrees with `globalSwarmalatorVicsekPhaseVel`. -/
theorem swarmalatorVicsekPhaseVel_eq_global_of_eq_univ {N : ℕ} {r : ℝ} (ω₀ : ℝ)
    (φξ : ℝ → ℝ → ℝ → ℝ) {x : Fin N → EuclideanSpace ℝ (Fin 2)} (θ ξ : Fin N → ℝ) {i : Fin N}
    (h : interactionNeighborhood r x i = Finset.univ) :
    swarmalatorVicsekPhaseVel r ω₀ φξ x θ ξ i =
      globalSwarmalatorVicsekPhaseVel ω₀ φξ x θ ξ i := by
  rw [swarmalatorVicsekPhaseVel_eq_sum_erase, h, Finset.card_univ, Fintype.card_fin,
    globalSwarmalatorVicsekPhaseVel_def]

/-- For any fixed state `(x, θ, ξ)`, as `r → ∞` along `Filter.atTop`, the local spatial velocity
`swarmalatorVicsekPosVel` eventually coincides with `globalSwarmalatorVicsekPosVel` for all
agents. -/
theorem eventually_swarmalatorVicsekPosVel_eq_global {N : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin 2)) (φE : ℝ → ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) :
    ∀ᶠ r in Filter.atTop, ∀ i : Fin N,
      swarmalatorVicsekPosVel r v₀ φE x θ ξ i =
        globalSwarmalatorVicsekPosVel v₀ φE x θ ξ i :=
  (eventually_interactionNeighborhood_eq_univ x).mono fun _ hr i ↦
    swarmalatorVicsekPosVel_eq_global_of_eq_univ v₀ φE θ ξ (hr i)

/-- For any fixed state `(x, θ, ξ)`, as `r → ∞` along `Filter.atTop`, the local heading velocity
`swarmalatorVicsekHeadingVel` eventually coincides with `globalSwarmalatorVicsekHeadingVel` for all
agents. -/
theorem eventually_swarmalatorVicsekHeadingVel_eq_global {N : ℕ}
    (φθ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) :
    ∀ᶠ r in Filter.atTop, ∀ i : Fin N,
      swarmalatorVicsekHeadingVel r φθ x θ ξ i =
        globalSwarmalatorVicsekHeadingVel φθ x θ ξ i :=
  (eventually_interactionNeighborhood_eq_univ x).mono fun _ hr i ↦
    swarmalatorVicsekHeadingVel_eq_global_of_eq_univ φθ θ ξ (hr i)

/-- For any fixed state `(x, θ, ξ)`, as `r → ∞` along `Filter.atTop`, the local phase velocity
`swarmalatorVicsekPhaseVel` eventually coincides with `globalSwarmalatorVicsekPhaseVel` for all
agents. -/
theorem eventually_swarmalatorVicsekPhaseVel_eq_global {N : ℕ} (ω₀ : ℝ)
    (φξ : ℝ → ℝ → ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) :
    ∀ᶠ r in Filter.atTop, ∀ i : Fin N,
      swarmalatorVicsekPhaseVel r ω₀ φξ x θ ξ i =
        globalSwarmalatorVicsekPhaseVel ω₀ φξ x θ ξ i :=
  (eventually_interactionNeighborhood_eq_univ x).mono fun _ hr i ↦
    swarmalatorVicsekPhaseVel_eq_global_of_eq_univ ω₀ φξ θ ξ (hr i)

end SwarmalatorVicsek

/-! ### Swarmalator-Cucker-Smale ODE system -/

section SwarmalatorCuckerSmale

/-- Velocity acceleration vector field of agent `i` in the Swarmalator-Cucker-Smale system for
`N` agents in `ℝ^d`, combining spatial interaction kernel `φE` and velocity-alignment kernel `φv`
with normalization `N⁻¹`. -/
noncomputable def swarmalatorCSVelAccel {N d : ℕ} (φE φv : ℝ → ℝ → ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ •
    ∑ j ∈ Finset.univ.erase i,
      (φE ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) • (x j - x i) +
        φv ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) • (v j - v i))

/-- Phase velocity of agent `i` in the Swarmalator-Cucker-Smale system for `N` agents in `ℝ^d`,
with natural frequencies `ω` and phase interaction kernel `φξ` normalized by `N⁻¹`. -/
noncomputable def swarmalatorCSPhaseVel {N d : ℕ} (φξ : ℝ → ℝ → ℝ → ℝ)
    (ω : Fin N → ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  ω i +
    (N : ℝ)⁻¹ *
      ∑ j ∈ Finset.univ.erase i,
        φξ ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) * (ξ j - ξ i)

/-- Time-indexed curves `(x, v, ξ)` form a trajectory of the Swarmalator-Cucker-Smale system in
`ℝ^d` with kernels `(φE, φv, φξ)` and natural frequencies `ω` if position, velocity, and phase
satisfy the second-order coupled ODE for every agent `i` at every time `t : ℝ`. -/
def IsSwarmalatorCSTrajectory {N d : ℕ} (φE φv φξ : ℝ → ℝ → ℝ → ℝ)
    (ω : Fin N → ℝ) (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (ξ : ℝ → Fin N → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : Fin N,
    HasDerivAt (fun s ↦ x s i) (v t i) t ∧
      HasDerivAt (fun s ↦ v s i) (swarmalatorCSVelAccel φE φv (x t) (v t) (ξ t) i) t ∧
      HasDerivAt (fun s ↦ ξ s i) (swarmalatorCSPhaseVel φξ ω (x t) (v t) (ξ t) i) t

/-- Explicit formula for `swarmalatorCSVelAccel`. -/
theorem swarmalatorCSVelAccel_def {N d : ℕ} (φE φv : ℝ → ℝ → ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorCSVelAccel φE φv x v ξ i =
      (N : ℝ)⁻¹ •
        ∑ j ∈ Finset.univ.erase i,
          (φE ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) • (x j - x i) +
            φv ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) • (v j - v i)) :=
  rfl

/-- Explicit formula for `swarmalatorCSPhaseVel`. -/
theorem swarmalatorCSPhaseVel_def {N d : ℕ} (φξ : ℝ → ℝ → ℝ → ℝ)
    (ω : Fin N → ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ)
    (i : Fin N) :
    swarmalatorCSPhaseVel φξ ω x v ξ i =
      ω i +
        (N : ℝ)⁻¹ *
          ∑ j ∈ Finset.univ.erase i,
            φξ ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) * (ξ j - ξ i) :=
  rfl

@[simp, grind =]
theorem isSwarmalatorCSTrajectory_iff {N d : ℕ} {φE φv φξ : ℝ → ℝ → ℝ → ℝ}
    {ω : Fin N → ℝ} {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {ξ : ℝ → Fin N → ℝ} :
    IsSwarmalatorCSTrajectory φE φv φξ ω x v ξ ↔
      ∀ t : ℝ, ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i) (v t i) t ∧
          HasDerivAt (fun s ↦ v s i) (swarmalatorCSVelAccel φE φv (x t) (v t) (ξ t) i) t ∧
          HasDerivAt (fun s ↦ ξ s i) (swarmalatorCSPhaseVel φξ ω (x t) (v t) (ξ t) i) t :=
  Iff.rfl

/-- The erased self-interaction sum in `swarmalatorCSVelAccel` equals the sum over all `Fin N`,
because `x i - x i = 0` and `v i - v i = 0`. -/
theorem swarmalatorCSVelAccel_eq_sum_univ {N d : ℕ} (φE φv : ℝ → ℝ → ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorCSVelAccel φE φv x v ξ i =
      (N : ℝ)⁻¹ •
        ∑ j : Fin N,
          (φE ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) • (x j - x i) +
            φv ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) • (v j - v i)) := by
  rw [swarmalatorCSVelAccel_def, sum_erase_eq_sum_of_diag_zero Finset.univ i _ (by simp)]

/-- The erased self-interaction sum in `swarmalatorCSPhaseVel` equals the sum over all `Fin N`,
because `ξ i - ξ i = 0`. -/
theorem swarmalatorCSPhaseVel_eq_sum_univ {N d : ℕ} (φξ : ℝ → ℝ → ℝ → ℝ)
    (ω : Fin N → ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ)
    (i : Fin N) :
    swarmalatorCSPhaseVel φξ ω x v ξ i =
      ω i +
        (N : ℝ)⁻¹ *
          ∑ j : Fin N,
            φξ ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) * (ξ j - ξ i) := by
  rw [swarmalatorCSPhaseVel_def, sum_erase_eq_sum_of_diag_zero Finset.univ i _ (by simp)]

/-- Uniform spatial translation invariance of `swarmalatorCSVelAccel`. -/
@[simp]
theorem swarmalatorCSVelAccel_add_const_pos {N d : ℕ} (φE φv : ℝ → ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorCSVelAccel φE φv (fun j ↦ x j + c) v ξ i =
      swarmalatorCSVelAccel φE φv x v ξ i := by
  simp [swarmalatorCSVelAccel, add_sub_add_right_eq_sub]

/-- Uniform velocity boost invariance of `swarmalatorCSVelAccel`. -/
@[simp]
theorem swarmalatorCSVelAccel_add_const_vel {N d : ℕ} (φE φv : ℝ → ℝ → ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorCSVelAccel φE φv x (fun j ↦ v j + c) ξ i =
      swarmalatorCSVelAccel φE φv x v ξ i := by
  simp [swarmalatorCSVelAccel, add_sub_add_right_eq_sub]

/-- Uniform phase-shift invariance of `swarmalatorCSVelAccel`. -/
@[simp]
theorem swarmalatorCSVelAccel_add_const_phase {N d : ℕ} (φE φv : ℝ → ℝ → ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    swarmalatorCSVelAccel φE φv x v (fun j ↦ ξ j + c) i =
      swarmalatorCSVelAccel φE φv x v ξ i := by
  simp [swarmalatorCSVelAccel, add_sub_add_right_eq_sub]

/-- Uniform spatial translation invariance of `swarmalatorCSPhaseVel`. -/
@[simp]
theorem swarmalatorCSPhaseVel_add_const_pos {N d : ℕ} (φξ : ℝ → ℝ → ℝ → ℝ)
    (ω : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorCSPhaseVel φξ ω (fun j ↦ x j + c) v ξ i =
      swarmalatorCSPhaseVel φξ ω x v ξ i := by
  simp [swarmalatorCSPhaseVel, add_sub_add_right_eq_sub]

/-- Uniform velocity boost invariance of `swarmalatorCSPhaseVel`. -/
@[simp]
theorem swarmalatorCSPhaseVel_add_const_vel {N d : ℕ} (φξ : ℝ → ℝ → ℝ → ℝ)
    (ω : Fin N → ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorCSPhaseVel φξ ω x (fun j ↦ v j + c) ξ i =
      swarmalatorCSPhaseVel φξ ω x v ξ i := by
  simp [swarmalatorCSPhaseVel, add_sub_add_right_eq_sub]

/-- Uniform phase-shift invariance of `swarmalatorCSPhaseVel`. -/
@[simp]
theorem swarmalatorCSPhaseVel_add_const_phase {N d : ℕ} (φξ : ℝ → ℝ → ℝ → ℝ)
    (ω : Fin N → ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (c : ℝ)
    (i : Fin N) :
    swarmalatorCSPhaseVel φξ ω x v (fun j ↦ ξ j + c) i =
      swarmalatorCSPhaseVel φξ ω x v ξ i := by
  simp [swarmalatorCSPhaseVel, add_sub_add_right_eq_sub]

/-- When both `φE` and `φv` are even in the phase difference, the sum of Cucker-Smale velocity
accelerations over all agents vanishes by pairwise antisymmetry. -/
theorem sum_swarmalatorCSVelAccel_eq_zero {N d : ℕ} {φE φv : ℝ → ℝ → ℝ → ℝ}
    (hφE : ∀ r w s, φE r w (-s) = φE r w s)
    (hφv : ∀ r w s, φv r w (-s) = φv r w s)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) :
    (∑ i : Fin N, swarmalatorCSVelAccel φE φv x v ξ i) = 0 := by
  simp_rw [swarmalatorCSVelAccel_eq_sum_univ, ← Finset.smul_sum]
  suffices h0 :
      (∑ i : Fin N, ∑ j : Fin N,
        (φE ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) • (x j - x i) +
          φv ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) • (v j - v i))) = 0 by
    rw [h0, smul_zero]
  refine double_sum_eq_zero_of_skew _ fun i j ↦ ?_
  rw [norm_sub_rev (x i) (x j), norm_sub_rev (v i) (v j), ← neg_sub (ξ j) (ξ i), hφE, hφv,
    ← neg_sub (x j) (x i), ← neg_sub (v j) (v i), smul_neg, smul_neg, neg_add_rev, add_comm]

/-- When `φξ` is even in the phase difference, the sum of Cucker-Smale phase velocities over all
agents equals the sum of the natural frequencies `ω`. -/
theorem sum_swarmalatorCSPhaseVel_eq_sum_natFreq {N d : ℕ} {φξ : ℝ → ℝ → ℝ → ℝ}
    (hφξ : ∀ r w s, φξ r w (-s) = φξ r w s)
    (ω : Fin N → ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) :
    (∑ i : Fin N, swarmalatorCSPhaseVel φξ ω x v ξ i) = ∑ i : Fin N, ω i := by
  simp_rw [swarmalatorCSPhaseVel_eq_sum_univ]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  suffices h0 :
      (∑ i : Fin N, ∑ j : Fin N,
        φξ ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) * (ξ j - ξ i)) = 0 by
    rw [h0, mul_zero, add_zero]
  refine double_sum_eq_zero_of_skew _ fun i j ↦ ?_
  rw [norm_sub_rev (x i) (x j), norm_sub_rev (v i) (v j), ← neg_sub (ξ j) (ξ i), hφξ, mul_neg]

/-- Along any trajectory of the Swarmalator-Cucker-Smale system with phase-even kernels `(φE, φv)`,
the sum of all agent velocities has zero time derivative at every `t : ℝ`. -/
theorem hasDerivAt_sum_vel_of_isSwarmalatorCSTrajectory {N d : ℕ} {φE φv φξ : ℝ → ℝ → ℝ → ℝ}
    {ω : Fin N → ℝ} {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {ξ : ℝ → Fin N → ℝ} (h : IsSwarmalatorCSTrajectory φE φv φξ ω x v ξ)
    (hφE : ∀ r w s, φE r w (-s) = φE r w s)
    (hφv : ∀ r w s, φv r w (-s) = φv r w s) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ i : Fin N, v s i) 0 t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin N, v s i)
      (∑ i : Fin N, swarmalatorCSVelAccel φE φv (x t) (v t) (ξ t) i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (h t i).2.1
  rwa [sum_swarmalatorCSVelAccel_eq_zero hφE hφv] at hsum

/-- Along any trajectory of the Swarmalator-Cucker-Smale system with phase-even kernels `(φE, φv)`,
the sum of all agent velocities is conserved for all `t : ℝ`. -/
theorem sum_vel_eq_of_isSwarmalatorCSTrajectory {N d : ℕ} {φE φv φξ : ℝ → ℝ → ℝ → ℝ}
    {ω : Fin N → ℝ} {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {ξ : ℝ → Fin N → ℝ} (h : IsSwarmalatorCSTrajectory φE φv φξ ω x v ξ)
    (hφE : ∀ r w s, φE r w (-s) = φE r w s)
    (hφv : ∀ r w s, φv r w (-s) = φv r w s) (t : ℝ) :
    (∑ i : Fin N, v t i) = ∑ i : Fin N, v 0 i := by
  have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ ∑ i : Fin N, v τ i) 0 s :=
    hasDerivAt_sum_vel_of_isSwarmalatorCSTrajectory h hφE hφv
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Galilean boost invariance of the Swarmalator-Cucker-Smale system: translating positions by
`x₀ + t • u` and boosting velocities by a constant `u` maps any trajectory to another trajectory
with the same phases `ξ`. -/
theorem isSwarmalatorCSTrajectory_galileanBoost {N d : ℕ} {φE φv φξ : ℝ → ℝ → ℝ → ℝ}
    {ω : Fin N → ℝ} {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {ξ : ℝ → Fin N → ℝ} (h : IsSwarmalatorCSTrajectory φE φv φξ ω x v ξ)
    (x₀ u : EuclideanSpace ℝ (Fin d)) :
    IsSwarmalatorCSTrajectory φE φv φξ ω
      (fun t i ↦ x t i + x₀ + t • u) (fun t i ↦ v t i + u) ξ := by
  intro t i
  obtain ⟨hx, hv, hξ⟩ := h t i
  have hshift : (fun j ↦ x t j + x₀ + t • u) = fun j ↦ x t j + (x₀ + t • u) := by
    ext j k
    exact add_assoc _ _ _
  refine ⟨?_, ?_, ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
      simpa [one_smul] using (hasDerivAt_id t).smul_const u
    exact (hx.add_const x₀).add hlin
  · dsimp only
    rw [hshift, swarmalatorCSVelAccel_add_const_pos, swarmalatorCSVelAccel_add_const_vel]
    exact hv.add_const u
  · dsimp only
    rw [hshift, swarmalatorCSPhaseVel_add_const_pos, swarmalatorCSPhaseVel_add_const_vel]
    exact hξ

/-- Compact-support local-neighborhood reduction for `swarmalatorCSVelAccel`: if `φE` and `φv`
both vanish at spatial distances strictly greater than `r₀`, the all-to-all sum over
`Finset.univ.erase i` reduces to `(interactionNeighborhood r₀ x i).erase i`. -/
theorem swarmalatorCSVelAccel_eq_sum_interactionNeighborhood_erase {N d : ℕ} {r₀ : ℝ}
    {φE φv : ℝ → ℝ → ℝ → ℝ}
    (hφE : ∀ r w s, r₀ < r → φE r w s = 0)
    (hφv : ∀ r w s, r₀ < r → φv r w s = 0)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorCSVelAccel φE φv x v ξ i =
      (N : ℝ)⁻¹ •
        ∑ j ∈ (interactionNeighborhood r₀ x i).erase i,
          (φE ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) • (x j - x i) +
            φv ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) • (v j - v i)) := by
  rw [swarmalatorCSVelAccel_def]
  congr 1
  symm
  refine Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ _)) fun j hj hnot ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hjnot : j ∉ interactionNeighborhood r₀ x i := fun hmem ↦
    hnot (Finset.mem_erase.mpr ⟨hji, hmem⟩)
  have hlt : r₀ < ‖x j - x i‖ := lt_of_not_ge (mt mem_interactionNeighborhood_iff.mpr hjnot)
  rw [hφE _ _ _ hlt, hφv _ _ _ hlt, zero_smul, zero_smul, add_zero]

/-- Compact-support local-neighborhood reduction for `swarmalatorCSPhaseVel`: if `φξ` vanishes at
spatial distances strictly greater than `r₀`, the all-to-all sum over `Finset.univ.erase i`
reduces to `(interactionNeighborhood r₀ x i).erase i`. -/
theorem swarmalatorCSPhaseVel_eq_sum_interactionNeighborhood_erase {N d : ℕ} {r₀ : ℝ}
    {φξ : ℝ → ℝ → ℝ → ℝ}
    (hφξ : ∀ r w s, r₀ < r → φξ r w s = 0)
    (ω : Fin N → ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ)
    (i : Fin N) :
    swarmalatorCSPhaseVel φξ ω x v ξ i =
      ω i +
        (N : ℝ)⁻¹ *
          ∑ j ∈ (interactionNeighborhood r₀ x i).erase i,
            φξ ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) * (ξ j - ξ i) := by
  rw [swarmalatorCSPhaseVel_def]
  congr 2
  symm
  refine Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ _)) fun j hj hnot ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hjnot : j ∉ interactionNeighborhood r₀ x i := fun hmem ↦
    hnot (Finset.mem_erase.mpr ⟨hji, hmem⟩)
  have hlt : r₀ < ‖x j - x i‖ := lt_of_not_ge (mt mem_interactionNeighborhood_iff.mpr hjnot)
  rw [hφξ _ _ _ hlt, zero_mul]

end SwarmalatorCuckerSmale

end Papers.arxiv_2302_06732
