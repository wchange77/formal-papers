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

public import Papers.arxiv_2302_06732.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Cucker-Smale Velocity Flocking and Ensemble Laws for Swarmalator Systems

Formalization of ensemble conservation laws, pairwise kinetic power identities, Cucker-Smale
velocity-alignment flocking, and global planar correspondence for the Swarmalator-Cucker-Smale
ordinary differential equation system of Gerew and Zhong (`arXiv:2302.06732v1`, Sections 2.2
and 3.2):

1. **Ensemble means, velocity variance, and ballistic center-of-mass / mean-phase evolution**:
   population-averaged spatial vector `meanVec`, population-averaged scalar phase `meanPhase`,
   velocity dispersion functional `velVariance`, pairwise sum-of-squares identity
   $2 N \sum_i \|\mathbf{v}_i - \bar{\mathbf{v}}\|^2 =
   \sum_{i,j} \|\mathbf{v}_j - \mathbf{v}_i\|^2$,
   pairwise velocity-difference bounds, conservation of mean velocity, linear ballistic motion of
   total and mean position, and linear natural-frequency drift of total and mean phase along
   trajectories with phase-even interaction kernels.
2. **Pairwise kinetic power identity and variance dissipation**: exact antisymmetric symmetrization
   of $\sum_i \langle \mathbf{v}_i, \dot{\mathbf{v}}_i \rangle$ into spatial-power and
   velocity-alignment dissipation sums over distinct pairs, together with the time derivative of
   `velVariance` along Swarmalator-Cucker-Smale trajectories.
3. **Canonical Cucker-Smale communication weight and exponential velocity flocking**: the algebraic
   alignment kernel $\phi^{\mathbf{v}}(r) = H / (1 + r^2)^\beta$, positivity and monotonicity
   properties, exponential decay of `velVariance` under uniform positive alignment lower bounds,
   conditional exponential flocking on bounded-diameter trajectories, and unconditional exponential
   velocity alignment and bounded relative spatial displacements in the global all-to-all regime
   $\beta = 0$.
4. **Global planar Swarmalator-Vicsek correspondence**: exact agreement of the
   Swarmalator-Cucker-Smale acceleration and phase velocity with the $r = \infty$ global
   Swarmalator-Vicsek phase dynamics and spatial interaction under constant self-propulsion plus
   unit planar heading velocities.

## Main declarations

- `Papers.arxiv_2302_06732.meanVec`, `Papers.arxiv_2302_06732.meanPhase`,
  `Papers.arxiv_2302_06732.velVariance`,
  `Papers.arxiv_2302_06732.two_mul_card_mul_velVariance`,
  `Papers.arxiv_2302_06732.velVariance_eq_zero_iff`,
  `Papers.arxiv_2302_06732.norm_sub_sq_le_card_mul_velVariance`,
  `Papers.arxiv_2302_06732.norm_sub_sq_le_two_mul_velVariance`:
  ensemble spatial mean, ensemble phase mean, velocity variance, exact pairwise dispersion identity,
  characterization of velocity consensus, and pairwise velocity-difference bounds.
- `Papers.arxiv_2302_06732.meanVec_vel_eq_of_isSwarmalatorCSTrajectory`,
  `Papers.arxiv_2302_06732.hasDerivAt_sum_pos_of_isSwarmalatorCSTrajectory`,
  `Papers.arxiv_2302_06732.sum_pos_eq_of_isSwarmalatorCSTrajectory`,
  `Papers.arxiv_2302_06732.meanVec_pos_eq_of_isSwarmalatorCSTrajectory`,
  `Papers.arxiv_2302_06732.hasDerivAt_sum_phase_of_isSwarmalatorCSTrajectory`,
  `Papers.arxiv_2302_06732.sum_phase_eq_of_isSwarmalatorCSTrajectory`,
  `Papers.arxiv_2302_06732.meanPhase_eq_of_isSwarmalatorCSTrajectory`:
  conservation of mean velocity, ballistic evolution of total and mean position, and linear drift of
  total and mean phase along Swarmalator-Cucker-Smale trajectories.
- `Papers.arxiv_2302_06732.sum_inner_vel_swarmalatorCSVelAccel`,
  `Papers.arxiv_2302_06732.hasDerivAt_velVariance_of_isSwarmalatorCSTrajectory`:
  pairwise symmetrized kinetic power identity and exact time derivative of `velVariance`.
- `Papers.arxiv_2302_06732.cuckerSmaleWeight`,
  `Papers.arxiv_2302_06732.velVariance_le_exp_of_lowerBound`,
  `Papers.arxiv_2302_06732.velVariance_le_exp_cuckerSmaleWeight_of_diam_le`,
  `Papers.arxiv_2302_06732.tendsto_vel_sub_zero_cuckerSmaleWeight_of_diam_le`,
  `Papers.arxiv_2302_06732.velVariance_le_exp_cuckerSmaleWeight_zero_beta`,
  `Papers.arxiv_2302_06732.tendsto_vel_sub_zero_cuckerSmaleWeight_zero_beta`,
  `Papers.arxiv_2302_06732.norm_pos_sub_le_of_zero_beta`:
  canonical Cucker-Smale communication kernel $H / (1 + r^2)^\beta$, exponential decay of velocity
  variance under lower-bounded alignment, bounded-diameter Cucker-Smale flocking, and unconditional
  $\beta = 0$ exponential velocity alignment with uniform relative-position bound.
- `Papers.arxiv_2302_06732.swarmalatorCS_eq_globalVicsek_of_const_drift`,
  `Papers.arxiv_2302_06732.swarmalatorCSVelAccel_eq_globalVicsekPosVel_sub_of_const_drift`:
  correspondence between the planar Swarmalator-Cucker-Smale equations and the global ($r = \infty$)
  Swarmalator-Vicsek interaction fields for
  $\mathbf{v}_i = \mathbf{v}_0 + (\cos \theta_i, \sin \theta_i)$.

## Source correspondence

- `final.tex`:
  - Swarmalator-Cucker-Smale ODE system (Eq. (3), Section 2.2, lines 105–115): `meanVec`,
    `meanPhase`, `velVariance`, `meanVec_vel_eq_of_isSwarmalatorCSTrajectory`,
    `sum_pos_eq_of_isSwarmalatorCSTrajectory`, `meanVec_pos_eq_of_isSwarmalatorCSTrajectory`,
    `sum_phase_eq_of_isSwarmalatorCSTrajectory`, `meanPhase_eq_of_isSwarmalatorCSTrajectory`,
    `sum_inner_vel_swarmalatorCSVelAccel`,
    `hasDerivAt_velVariance_of_isSwarmalatorCSTrajectory`, `cuckerSmaleWeight`,
    `velVariance_le_exp_of_lowerBound`,
    `velVariance_le_exp_cuckerSmaleWeight_of_diam_le`,
    `tendsto_vel_sub_zero_cuckerSmaleWeight_of_diam_le`,
    `velVariance_le_exp_cuckerSmaleWeight_zero_beta`,
    `tendsto_vel_sub_zero_cuckerSmaleWeight_zero_beta`,
    `norm_pos_sub_le_of_zero_beta`.
  - Global limit relation between the Swarmalator-Cucker-Smale model and the $r \to \infty$
    Swarmalator-Vicsek model (Section 3.2, lines 282–285):
    `swarmalatorCS_eq_globalVicsek_of_const_drift`,
    `swarmalatorCSVelAccel_eq_globalVicsekPosVel_sub_of_const_drift`.
-/

@[expose] public section

namespace Papers.arxiv_2302_06732

/-! ### Ensemble means, velocity variance, and center-of-mass / mean-phase evolution -/

section EnsembleAndConservation

/-- Arithmetic mean vector `(N : ℝ)⁻¹ • ∑ i, u i` of an `N`-agent configuration `u` in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def meanVec {N d : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, u i

/-- Arithmetic mean phase `(N : ℝ)⁻¹ * ∑ i, ξ i` of an `N`-agent scalar phase configuration `ξ`. -/
noncomputable def meanPhase {N : ℕ} (ξ : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ξ i

/-- Total squared velocity deviation `∑ i, ‖v i - meanVec v‖ ^ 2` of an `N`-agent velocity
configuration `v` in `EuclideanSpace ℝ (Fin d)` around its ensemble mean velocity `meanVec v`. -/
noncomputable def velVariance {N d : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, ‖v i - meanVec v‖ ^ 2

/-- Explicit sum formula for `meanVec`. -/
theorem meanVec_def {N d : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    meanVec u = (N : ℝ)⁻¹ • ∑ i : Fin N, u i :=
  rfl

/-- Explicit sum formula for `meanPhase`. -/
theorem meanPhase_def {N : ℕ} (ξ : Fin N → ℝ) :
    meanPhase ξ = (N : ℝ)⁻¹ * ∑ i : Fin N, ξ i :=
  rfl

/-- Explicit sum formula for `velVariance`. -/
theorem velVariance_def {N d : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    velVariance v = ∑ i : Fin N, ‖v i - meanVec v‖ ^ 2 :=
  rfl

/-- Coordinatewise evaluation of `meanVec`. -/
@[simp, grind =]
theorem meanVec_apply {N d : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    meanVec u k = (N : ℝ)⁻¹ * ∑ i : Fin N, u i k := by
  simp [meanVec]

/-- On an empty ensemble (`N = 0`), `meanVec` is zero. -/
@[simp, grind =]
theorem meanVec_zero {d : ℕ} (u : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    meanVec u = 0 := by
  simp [meanVec]

/-- On an empty ensemble (`N = 0`), `meanPhase` is zero. -/
@[simp, grind =]
theorem meanPhase_zero (ξ : Fin 0 → ℝ) :
    meanPhase ξ = 0 := by
  simp [meanPhase]

/-- On an empty ensemble (`N = 0`), `velVariance` is zero. -/
@[simp, grind =]
theorem velVariance_zero {d : ℕ} (v : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    velVariance v = 0 := by
  simp [velVariance]

/-- For a nonempty ensemble (`0 < N`), the mean vector of a constant configuration equals that
constant vector. -/
@[simp]
theorem meanVec_const {N d : ℕ} (hN : 0 < N) (c : EuclideanSpace ℝ (Fin d)) :
    meanVec (fun _ : Fin N ↦ c) = c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [meanVec_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hN0]

/-- For a nonempty ensemble (`0 < N`), the mean phase of a constant phase configuration equals that
constant phase. -/
@[simp]
theorem meanPhase_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    meanPhase (fun _ : Fin N ↦ c) = c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [meanPhase_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN0]

/-- Shifting every agent's vector by a constant vector `c` shifts `meanVec` by `c` when `0 < N`. -/
@[simp]
theorem meanVec_add_const {N d : ℕ} (hN : 0 < N) (u : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    meanVec (fun i ↦ u i + c) = meanVec u + c := by
  rw [meanVec_def, Finset.sum_add_distrib, smul_add, ← meanVec_def, ← meanVec_def,
    meanVec_const hN]

/-- Shifting every agent's phase by a constant `c` shifts `meanPhase` by `c` when `0 < N`. -/
@[simp]
theorem meanPhase_add_const {N : ℕ} (hN : 0 < N) (ξ : Fin N → ℝ) (c : ℝ) :
    meanPhase (fun i ↦ ξ i + c) = meanPhase ξ + c := by
  rw [meanPhase_def, Finset.sum_add_distrib, mul_add, ← meanPhase_def, ← meanPhase_def,
    meanPhase_const hN]

/-- `velVariance` is nonnegative for every velocity configuration `v`. -/
theorem velVariance_nonneg {N d : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ velVariance v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Uniform velocity boost invariance of `velVariance` for `0 < N`. -/
@[simp]
theorem velVariance_add_const {N d : ℕ} (hN : 0 < N) (v : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    velVariance (fun i ↦ v i + c) = velVariance v := by
  rw [velVariance_def, meanVec_add_const hN]
  simp only [add_sub_add_right_eq_sub, velVariance_def]

/-- The velocity variance of a constant velocity configuration vanishes. -/
@[simp]
theorem velVariance_const {N d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    velVariance (fun _ : Fin N ↦ c) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact velVariance_zero _
  · simp [velVariance_def, meanVec_const hN]

private lemma sum_sub_meanVec_eq_zero {N d : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin N, (v i - meanVec v)) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, meanVec_def, smul_inv_smul₀ hN0, sub_self]

/-- For a nonempty ensemble (`0 < N`), `velVariance v = 0` if and only if all agents share the
exact same velocity vector. -/
theorem velVariance_eq_zero_iff {N d : ℕ} (hN : 0 < N)
    {v : Fin N → EuclideanSpace ℝ (Fin d)} :
    velVariance v = 0 ↔ ∀ i j : Fin N, v i = v j := by
  rw [velVariance_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h i j
    have hi : v i = meanVec v :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (by simp))))
    have hj : v j = meanVec v :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h j (by simp))))
    exact hi.trans hj.symm
  · intro h i _
    have hconst : v = fun _ ↦ v ⟨0, hN⟩ := funext fun j ↦ h j ⟨0, hN⟩
    rw [hconst, meanVec_const hN, sub_self, norm_zero, sq, zero_mul]

/-- Exact pairwise dispersion identity: twice the population size times `velVariance v` equals the
double sum of squared pairwise velocity differences over all pairs `(i, j)`. -/
theorem two_mul_card_mul_velVariance {N d : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    2 * (N : ℝ) * velVariance v = ∑ i : Fin N, ∑ j : Fin N, ‖v j - v i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsum0 : (∑ i : Fin N, (v i - meanVec v)) = 0 := sum_sub_meanVec_eq_zero v
    have hinner0 : ∑ i : Fin N, ∑ j : Fin N,
        @inner ℝ _ _ (v j - meanVec v) (v i - meanVec v) = 0 := by
      have h1 : ∀ i : Fin N,
          (∑ j : Fin N, @inner ℝ _ _ (v j - meanVec v) (v i - meanVec v)) =
            @inner ℝ _ _ (∑ j : Fin N, (v j - meanVec v)) (v i - meanVec v) :=
        fun i ↦ (sum_inner Finset.univ (fun j ↦ v j - meanVec v) (v i - meanVec v)).symm
      simp_rw [h1, hsum0, inner_zero_left, Finset.sum_const_zero]
    have hrewrite : ∀ i j : Fin N,
        ‖v j - v i‖ ^ 2 =
          ‖v j - meanVec v‖ ^ 2 - 2 * @inner ℝ _ _ (v j - meanVec v) (v i - meanVec v) +
            ‖v i - meanVec v‖ ^ 2 := by
      intro i j
      have hsub : v j - v i = (v j - meanVec v) - (v i - meanVec v) := by abel
      rw [hsub, norm_sub_sq_real]
    simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hinner0, mul_zero, sub_zero]
    have hleft : (∑ i : Fin N, ∑ j : Fin N, ‖v j - meanVec v‖ ^ 2) =
        (N : ℝ) * velVariance v := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, velVariance_def]
    have hright : (∑ i : Fin N, ∑ _j : Fin N, ‖v i - meanVec v‖ ^ 2) =
        (N : ℝ) * velVariance v := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← velVariance_def]
    rw [hleft, hright]
    ring

/-- Every squared pairwise velocity difference is bounded by `N * velVariance v`. -/
theorem norm_sub_sq_le_card_mul_velVariance {N d : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    ‖v j - v i‖ ^ 2 ≤ (N : ℝ) * velVariance v := by
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (Nat.cast_nonneg N) (velVariance_nonneg v)
  · have hpair : 2 * ‖v j - v i‖ ^ 2 ≤ ∑ a : Fin N, ∑ b : Fin N, ‖v b - v a‖ ^ 2 := by
      have hsub : ({i, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have houter : ∑ a ∈ ({i, j} : Finset (Fin N)), ∑ b : Fin N, ‖v b - v a‖ ^ 2 ≤
          ∑ a : Fin N, ∑ b : Fin N, ‖v b - v a‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [Finset.sum_pair hij] at houter
      have hi : ‖v j - v i‖ ^ 2 ≤ ∑ b : Fin N, ‖v b - v i‖ ^ 2 :=
        Finset.single_le_sum (f := fun b ↦ ‖v b - v i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hj : ‖v j - v i‖ ^ 2 ≤ ∑ b : Fin N, ‖v b - v j‖ ^ 2 := by
        rw [norm_sub_rev (v j) (v i)]
        exact Finset.single_le_sum (f := fun b ↦ ‖v b - v j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      linarith
    rw [← two_mul_card_mul_velVariance v] at hpair
    linarith

/-- Every squared pairwise velocity difference is also bounded uniformly in `N` by
`2 * velVariance v` via Cauchy-Schwarz around `meanVec v`. -/
theorem norm_sub_sq_le_two_mul_velVariance {N d : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    ‖v j - v i‖ ^ 2 ≤ 2 * velVariance v := by
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    linarith [velVariance_nonneg v]
  · have htri : ‖v j - v i‖ ^ 2 ≤ 2 * (‖v j - meanVec v‖ ^ 2 + ‖v i - meanVec v‖ ^ 2) := by
      have h1 : ‖v j - v i‖ ≤ ‖v j - meanVec v‖ + ‖v i - meanVec v‖ := by
        simpa [sub_sub_sub_cancel_right, norm_sub_rev (v i) (meanVec v)] using
          norm_sub_le (v j - meanVec v) (v i - meanVec v)
      have h2 : ‖v j - v i‖ ^ 2 ≤ (‖v j - meanVec v‖ + ‖v i - meanVec v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : 0 ≤ (‖v j - meanVec v‖ - ‖v i - meanVec v‖) ^ 2 := sq_nonneg _
      linarith
    have hsum : ‖v i - meanVec v‖ ^ 2 + ‖v j - meanVec v‖ ^ 2 ≤ velVariance v := by
      rw [velVariance_def]
      have hpair : ∑ k ∈ ({i, j} : Finset (Fin N)), ‖v k - meanVec v‖ ^ 2 ≤
          ∑ k : Fin N, ‖v k - meanVec v‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      rwa [Finset.sum_pair hij] at hpair
    linarith

/-- Along any Swarmalator-Cucker-Smale trajectory with phase-even spatial and velocity-alignment
kernels `(φE, φv)`, the ensemble mean velocity `meanVec (v t)` is conserved for all `t : ℝ`. -/
theorem meanVec_vel_eq_of_isSwarmalatorCSTrajectory {N d : ℕ} {φE φv φξ : ℝ → ℝ → ℝ → ℝ}
    {ω : Fin N → ℝ} {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {ξ : ℝ → Fin N → ℝ} (h : IsSwarmalatorCSTrajectory φE φv φξ ω x v ξ)
    (hφE : ∀ r w s, φE r w (-s) = φE r w s)
    (hφv : ∀ r w s, φv r w (-s) = φv r w s) (t : ℝ) :
    meanVec (v t) = meanVec (v 0) := by
  rw [meanVec_def, meanVec_def, sum_vel_eq_of_isSwarmalatorCSTrajectory h hφE hφv t]

/-- Along any Swarmalator-Cucker-Smale trajectory with phase-even spatial and velocity-alignment
kernels `(φE, φv)`, the sum of agent positions has constant time derivative equal to the initial
total velocity `∑ i, v 0 i`. -/
theorem hasDerivAt_sum_pos_of_isSwarmalatorCSTrajectory {N d : ℕ} {φE φv φξ : ℝ → ℝ → ℝ → ℝ}
    {ω : Fin N → ℝ} {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {ξ : ℝ → Fin N → ℝ} (h : IsSwarmalatorCSTrajectory φE φv φξ ω x v ξ)
    (hφE : ∀ r w s, φE r w (-s) = φE r w s)
    (hφv : ∀ r w s, φv r w (-s) = φv r w s) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ i : Fin N, x s i) (∑ i : Fin N, v 0 i) t := by
  rw [← sum_vel_eq_of_isSwarmalatorCSTrajectory h hφE hφv t]
  exact HasDerivAt.fun_sum fun i _ ↦ (isSwarmalatorCSTrajectory_iff.mp h t i).1

/-- Along any Swarmalator-Cucker-Smale trajectory with phase-even spatial and velocity-alignment
kernels `(φE, φv)`, the sum of agent positions evolves ballistically as
`(∑ i, x 0 i) + t • ∑ i, v 0 i`. -/
theorem sum_pos_eq_of_isSwarmalatorCSTrajectory {N d : ℕ} {φE φv φξ : ℝ → ℝ → ℝ → ℝ}
    {ω : Fin N → ℝ} {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {ξ : ℝ → Fin N → ℝ} (h : IsSwarmalatorCSTrajectory φE φv φξ ω x v ξ)
    (hφE : ∀ r w s, φE r w (-s) = φE r w s)
    (hφv : ∀ r w s, φv r w (-s) = φv r w s) (t : ℝ) :
    (∑ i : Fin N, x t i) = (∑ i : Fin N, x 0 i) + t • ∑ i : Fin N, v 0 i := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ (∑ i : Fin N, x s i) - s • ∑ i : Fin N, v 0 i
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ • ∑ i : Fin N, v 0 i) (∑ i : Fin N, v 0 i) s := by
      simpa [one_smul] using (hasDerivAt_id s).smul_const (∑ i : Fin N, v 0 i)
    have hsub := (hasDerivAt_sum_pos_of_isSwarmalatorCSTrajectory h hφE hφv s).sub hlin
    rw [sub_self] at hsub
    exact hsub
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have h0 : g 0 = ∑ i : Fin N, x 0 i := by simp [g]
  exact sub_eq_iff_eq_add.mp (hconst.trans h0)

/-- Along any Swarmalator-Cucker-Smale trajectory with phase-even spatial and velocity-alignment
kernels `(φE, φv)`, the center of mass `meanVec (x t)` evolves ballistically as
`meanVec (x 0) + t • meanVec (v 0)`. -/
theorem meanVec_pos_eq_of_isSwarmalatorCSTrajectory {N d : ℕ} {φE φv φξ : ℝ → ℝ → ℝ → ℝ}
    {ω : Fin N → ℝ} {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {ξ : ℝ → Fin N → ℝ} (h : IsSwarmalatorCSTrajectory φE φv φξ ω x v ξ)
    (hφE : ∀ r w s, φE r w (-s) = φE r w s)
    (hφv : ∀ r w s, φv r w (-s) = φv r w s) (t : ℝ) :
    meanVec (x t) = meanVec (x 0) + t • meanVec (v 0) := by
  rw [meanVec_def, sum_pos_eq_of_isSwarmalatorCSTrajectory h hφE hφv t, smul_add, smul_comm,
    ← meanVec_def, ← meanVec_def]

/-- Along any Swarmalator-Cucker-Smale trajectory with phase-even phase kernel `φξ`, the sum of
agent phases has constant time derivative equal to the sum of natural frequencies `∑ i, ω i`. -/
theorem hasDerivAt_sum_phase_of_isSwarmalatorCSTrajectory {N d : ℕ} {φE φv φξ : ℝ → ℝ → ℝ → ℝ}
    {ω : Fin N → ℝ} {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {ξ : ℝ → Fin N → ℝ} (h : IsSwarmalatorCSTrajectory φE φv φξ ω x v ξ)
    (hφξ : ∀ r w s, φξ r w (-s) = φξ r w s) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ i : Fin N, ξ s i) (∑ i : Fin N, ω i) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin N, ξ s i)
      (∑ i : Fin N, swarmalatorCSPhaseVel φξ ω (x t) (v t) (ξ t) i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (isSwarmalatorCSTrajectory_iff.mp h t i).2.2
  rwa [sum_swarmalatorCSPhaseVel_eq_sum_natFreq hφξ] at hsum

/-- Along any Swarmalator-Cucker-Smale trajectory with phase-even phase kernel `φξ`, the sum of
agent phases evolves linearly as `(∑ i, ξ 0 i) + t * ∑ i, ω i`. -/
theorem sum_phase_eq_of_isSwarmalatorCSTrajectory {N d : ℕ} {φE φv φξ : ℝ → ℝ → ℝ → ℝ}
    {ω : Fin N → ℝ} {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {ξ : ℝ → Fin N → ℝ} (h : IsSwarmalatorCSTrajectory φE φv φξ ω x v ξ)
    (hφξ : ∀ r w s, φξ r w (-s) = φξ r w s) (t : ℝ) :
    (∑ i : Fin N, ξ t i) = (∑ i : Fin N, ξ 0 i) + t * ∑ i : Fin N, ω i := by
  let g : ℝ → ℝ := fun s ↦ (∑ i : Fin N, ξ s i) - s * ∑ i : Fin N, ω i
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * ∑ i : Fin N, ω i) (∑ i : Fin N, ω i) s := by
      simpa [one_mul] using (hasDerivAt_id s).mul_const (∑ i : Fin N, ω i)
    have hsub := (hasDerivAt_sum_phase_of_isSwarmalatorCSTrajectory h hφξ s).sub hlin
    rw [sub_self] at hsub
    exact hsub
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have h0 : g 0 = ∑ i : Fin N, ξ 0 i := by simp [g]
  linarith

/-- Along any Swarmalator-Cucker-Smale trajectory with phase-even phase kernel `φξ`, the ensemble
mean phase `meanPhase (ξ t)` evolves linearly as `meanPhase (ξ 0) + t * meanPhase ω`. -/
theorem meanPhase_eq_of_isSwarmalatorCSTrajectory {N d : ℕ} {φE φv φξ : ℝ → ℝ → ℝ → ℝ}
    {ω : Fin N → ℝ} {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {ξ : ℝ → Fin N → ℝ} (h : IsSwarmalatorCSTrajectory φE φv φξ ω x v ξ)
    (hφξ : ∀ r w s, φξ r w (-s) = φξ r w s) (t : ℝ) :
    meanPhase (ξ t) = meanPhase (ξ 0) + t * meanPhase ω := by
  rw [meanPhase_def, sum_phase_eq_of_isSwarmalatorCSTrajectory h hφξ t, mul_add, ← mul_assoc,
    mul_comm (N : ℝ)⁻¹ t, mul_assoc, ← meanPhase_def, ← meanPhase_def]

end EnsembleAndConservation

/-! ### Pairwise kinetic power identity and velocity-variance derivative -/

section KineticPowerIdentity

private lemma sum_erase_eq_sum_univ_of_zero {N : ℕ} (i : Fin N) (f : Fin N → ℝ) (h0 : f i = 0) :
    (∑ j ∈ Finset.univ.erase i, f j) = ∑ j : Fin N, f j := by
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  rw [h0, zero_add] at h
  exact h

/-- Pairwise symmetrized kinetic power identity for the Swarmalator-Cucker-Smale acceleration:
when `φE` and `φv` are even in the phase difference, the total inner product of agent velocities
with accelerations decomposes into pairwise spatial power and pairwise squared velocity-difference
dissipation. -/
theorem sum_inner_vel_swarmalatorCSVelAccel {N d : ℕ} {φE φv : ℝ → ℝ → ℝ → ℝ}
    (hφE : ∀ r w s, φE r w (-s) = φE r w s)
    (hφv : ∀ r w s, φv r w (-s) = φv r w s)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℝ) :
    (∑ i : Fin N, @inner ℝ _ _ (v i) (swarmalatorCSVelAccel φE φv x v ξ i)) =
      -((2 * (N : ℝ))⁻¹ *
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            φE ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) * @inner ℝ _ _ (x j - x i) (v j - v i)) -
        (2 * (N : ℝ))⁻¹ *
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            φv ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) * ‖v j - v i‖ ^ 2 := by
  let F : Fin N → Fin N → EuclideanSpace ℝ (Fin d) := fun i j ↦
    φE ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) • (x j - x i) +
      φv ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) • (v j - v i)
  have hskew : ∀ i j : Fin N, F j i = -F i j := fun i j ↦ by
    dsimp only [F]
    rw [norm_sub_rev (x i) (x j), norm_sub_rev (v i) (v j), ← neg_sub (ξ j) (ξ i), hφE, hφv,
      ← neg_sub (x j) (x i), ← neg_sub (v j) (v i), smul_neg, smul_neg, neg_add_rev, add_comm]
  have hexpand :
      (∑ i : Fin N, @inner ℝ _ _ (v i) (swarmalatorCSVelAccel φE φv x v ξ i)) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, @inner ℝ _ _ (v i) (F i j) := by
    simp_rw [swarmalatorCSVelAccel_eq_sum_univ, inner_smul_right, inner_sum, ← Finset.mul_sum]
    rfl
  have hswap :
      (∑ i : Fin N, ∑ j : Fin N, @inner ℝ _ _ (v i) (F i j)) =
        -(2 : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, @inner ℝ _ _ (v j - v i) (F i j) := by
    have hcomm :
        (∑ i : Fin N, ∑ j : Fin N, @inner ℝ _ _ (v i) (F i j)) =
          -(∑ i : Fin N, ∑ j : Fin N, @inner ℝ _ _ (v j) (F i j)) := by
      calc
        (∑ i : Fin N, ∑ j : Fin N, @inner ℝ _ _ (v i) (F i j))
          = ∑ j : Fin N, ∑ i : Fin N, @inner ℝ _ _ (v i) (F i j) := Finset.sum_comm
        _ = ∑ i : Fin N, ∑ j : Fin N, @inner ℝ _ _ (v j) (F j i) := rfl
        _ = ∑ i : Fin N, ∑ j : Fin N, -@inner ℝ _ _ (v j) (F i j) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hskew i j, inner_neg_right]
        _ = -(∑ i : Fin N, ∑ j : Fin N, @inner ℝ _ _ (v j) (F i j)) := by
              simp [Finset.sum_neg_distrib]
    have hdiff :
        (∑ i : Fin N, ∑ j : Fin N, @inner ℝ _ _ (v j - v i) (F i j)) =
          (∑ i : Fin N, ∑ j : Fin N, @inner ℝ _ _ (v j) (F i j)) -
            ∑ i : Fin N, ∑ j : Fin N, @inner ℝ _ _ (v i) (F i j) := by
      simp_rw [inner_sub_left, Finset.sum_sub_distrib]
    linarith
  have hterm : ∀ i j : Fin N,
      @inner ℝ _ _ (v j - v i) (F i j) =
        φE ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) * @inner ℝ _ _ (x j - x i) (v j - v i) +
          φv ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) * ‖v j - v i‖ ^ 2 := fun i j ↦ by
    dsimp only [F]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm (x j - x i),
      real_inner_self_eq_norm_sq]
  have heraseE : ∀ i : Fin N,
      (∑ j ∈ Finset.univ.erase i,
          φE ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) * @inner ℝ _ _ (x j - x i) (v j - v i)) =
        ∑ j : Fin N,
          φE ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) * @inner ℝ _ _ (x j - x i) (v j - v i) :=
    fun i ↦ sum_erase_eq_sum_univ_of_zero i _ (by simp)
  have heraseV : ∀ i : Fin N,
      (∑ j ∈ Finset.univ.erase i,
          φv ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) * ‖v j - v i‖ ^ 2) =
        ∑ j : Fin N,
          φv ‖x j - x i‖ ‖v j - v i‖ (ξ j - ξ i) * ‖v j - v i‖ ^ 2 :=
    fun i ↦ sum_erase_eq_sum_univ_of_zero i _ (by simp)
  rw [hexpand, hswap]
  simp_rw [hterm, Finset.sum_add_distrib, heraseE, heraseV]
  have hinv : (2 * (N : ℝ))⁻¹ = (N : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by
    rw [mul_inv_rev]
  rw [hinv]
  ring

/-- Along any Swarmalator-Cucker-Smale trajectory with phase-even spatial and velocity-alignment
kernels `(φE, φv)`, the time derivative of `velVariance (v s)` at `t` equals
`2 * ∑ i, ⟪v t i, swarmalatorCSVelAccel φE φv (x t) (v t) (ξ t) i⟫`. -/
theorem hasDerivAt_velVariance_of_isSwarmalatorCSTrajectory {N d : ℕ}
    {φE φv φξ : ℝ → ℝ → ℝ → ℝ} {ω : Fin N → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    (h : IsSwarmalatorCSTrajectory φE φv φξ ω x v ξ)
    (hφE : ∀ r w s, φE r w (-s) = φE r w s)
    (hφv : ∀ r w s, φv r w (-s) = φv r w s) (t : ℝ) :
    HasDerivAt (fun s ↦ velVariance (v s))
      (2 * ∑ i : Fin N,
        @inner ℝ _ _ (v t i) (swarmalatorCSVelAccel φE φv (x t) (v t) (ξ t) i)) t := by
  have hfun : (fun s ↦ velVariance (v s)) =
      fun s ↦ ∑ i : Fin N, ‖v s i - meanVec (v 0)‖ ^ 2 := by
    ext s
    rw [velVariance_def, meanVec_vel_eq_of_isSwarmalatorCSTrajectory h hφE hφv s]
  rw [hfun]
  have hd : HasDerivAt (fun s ↦ ∑ i : Fin N, ‖v s i - meanVec (v 0)‖ ^ 2)
      (∑ i : Fin N, 2 * @inner ℝ _ _ (v t i - meanVec (v 0))
        (swarmalatorCSVelAccel φE φv (x t) (v t) (ξ t) i)) t :=
    HasDerivAt.fun_sum fun i _ ↦
      ((isSwarmalatorCSTrajectory_iff.mp h t i).2.1.sub_const (meanVec (v 0))).norm_sq
  convert hd using 1
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [inner_sub_left, Finset.sum_sub_distrib, ← inner_sum,
    sum_swarmalatorCSVelAccel_eq_zero hφE hφv, inner_zero_right, sub_zero]

end KineticPowerIdentity

/-! ### Canonical Cucker-Smale communication kernel and exponential velocity flocking -/

section CuckerSmaleFlocking

/-- Canonical Cucker-Smale algebraic velocity-alignment weight `H / (1 + r ^ 2) ^ β` at coupling
strength `H : ℝ`, spatial decay exponent `β : ℝ`, and pairwise distance `r : ℝ`. -/
noncomputable def cuckerSmaleWeight (H β r : ℝ) : ℝ :=
  H / (1 + r ^ 2) ^ β

/-- Explicit formula for `cuckerSmaleWeight`. -/
theorem cuckerSmaleWeight_def (H β r : ℝ) :
    cuckerSmaleWeight H β r = H / (1 + r ^ 2) ^ β :=
  rfl

/-- At zero decay exponent (`β = 0`), `cuckerSmaleWeight` reduces to the constant coupling `H`. -/
@[simp, grind =]
theorem cuckerSmaleWeight_zero_beta (H r : ℝ) :
    cuckerSmaleWeight H 0 r = H := by
  simp [cuckerSmaleWeight]

/-- At zero coupling (`H = 0`), `cuckerSmaleWeight` vanishes identically. -/
@[simp, grind =]
theorem cuckerSmaleWeight_zero_left (β r : ℝ) :
    cuckerSmaleWeight 0 β r = 0 := by
  simp [cuckerSmaleWeight]

/-- At zero distance (`r = 0`), `cuckerSmaleWeight H β 0` equals `H`. -/
@[simp, grind =]
theorem cuckerSmaleWeight_zero_dist (H β : ℝ) :
    cuckerSmaleWeight H β 0 = H := by
  simp [cuckerSmaleWeight]

/-- Evenness of `cuckerSmaleWeight` in the distance argument `r`. -/
@[simp, grind =]
theorem cuckerSmaleWeight_neg_dist (H β r : ℝ) :
    cuckerSmaleWeight H β (-r) = cuckerSmaleWeight H β r := by
  simp [cuckerSmaleWeight]

/-- For positive coupling strength `0 < H`, `cuckerSmaleWeight H β r` is strictly positive for all
`β r : ℝ`. -/
theorem cuckerSmaleWeight_pos {H β : ℝ} (hH : 0 < H) (r : ℝ) :
    0 < cuckerSmaleWeight H β r := by
  rw [cuckerSmaleWeight_def]
  exact div_pos hH (Real.rpow_pos_of_pos (by positivity) β)

/-- For nonnegative coupling strength `0 ≤ H`, `cuckerSmaleWeight H β r` is nonnegative for all
`β r : ℝ`. -/
theorem cuckerSmaleWeight_nonneg {H β : ℝ} (hH : 0 ≤ H) (r : ℝ) :
    0 ≤ cuckerSmaleWeight H β r := by
  rw [cuckerSmaleWeight_def]
  exact div_nonneg hH (Real.rpow_nonneg (by positivity) β)

/-- For `0 ≤ H` and `0 ≤ β`, `cuckerSmaleWeight H β r` never exceeds `H`. -/
theorem cuckerSmaleWeight_le_self {H β : ℝ} (hH : 0 ≤ H) (hβ : 0 ≤ β) (r : ℝ) :
    cuckerSmaleWeight H β r ≤ H := by
  rw [cuckerSmaleWeight_def]
  have h1 : (1 : ℝ) ≤ (1 + r ^ 2) ^ β := by
    calc
      (1 : ℝ) = (1 : ℝ) ^ β := (Real.one_rpow β).symm
      _ ≤ (1 + r ^ 2) ^ β := Real.rpow_le_rpow zero_le_one (by linarith [sq_nonneg r]) hβ
  exact div_le_self hH h1

/-- Monotonicity of `cuckerSmaleWeight` on bounded distances: when `0 ≤ H`, `0 ≤ β`, and
`|r| ≤ D`, the weight at distance `r` is at least `cuckerSmaleWeight H β D`. -/
theorem cuckerSmaleWeight_ge_of_abs_le {H β D r : ℝ} (hH : 0 ≤ H) (hβ : 0 ≤ β) (hr : |r| ≤ D) :
    cuckerSmaleWeight H β D ≤ cuckerSmaleWeight H β r := by
  rw [cuckerSmaleWeight_def, cuckerSmaleWeight_def]
  have hsq : r ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs r]
    exact pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hpow : (1 + r ^ 2) ^ β ≤ (1 + D ^ 2) ^ β :=
    Real.rpow_le_rpow (by positivity) (by linarith) hβ
  exact div_le_div_of_nonneg_left hH (Real.rpow_pos_of_pos (by positivity) β) hpow

/-- Exponential decay of velocity variance along any pure velocity-alignment
Swarmalator-Cucker-Smale trajectory (`φE = 0`) with phase-even kernel `φv`: if `φv` is bounded
below by `κ` across all distinct agent pairs at every nonnegative time, then
`velVariance (v t) ≤ exp (-2 * κ * t) * velVariance (v 0)` for all `t ≥ 0`. -/
theorem velVariance_le_exp_of_lowerBound {N d : ℕ} {φv φξ : ℝ → ℝ → ℝ → ℝ}
    {ω : Fin N → ℝ} {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    {κ : ℝ}
    (h : IsSwarmalatorCSTrajectory (fun _ _ _ ↦ 0) φv φξ ω x v ξ)
    (hφv : ∀ r w s, φv r w (-s) = φv r w s)
    (hκ : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin N, i ≠ j →
      κ ≤ φv ‖x t j - x t i‖ ‖v t j - v t i‖ (ξ t j - ξ t i))
    {t : ℝ} (ht : 0 ≤ t) :
    velVariance (v t) ≤ Real.exp (-2 * κ * t) * velVariance (v 0) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let V : ℝ → ℝ := fun s ↦ velVariance (v s)
    let V' : ℝ → ℝ := fun s ↦
      2 * ∑ i : Fin N, @inner ℝ _ _ (v s i)
        (swarmalatorCSVelAccel (fun _ _ _ ↦ 0) φv (x s) (v s) (ξ s) i)
    have hVderiv : ∀ s : ℝ, HasDerivAt V (V' s) s :=
      hasDerivAt_velVariance_of_isSwarmalatorCSTrajectory h (fun _ _ _ ↦ rfl) hφv
    have hV'le : ∀ s : ℝ, 0 ≤ s → V' s ≤ -2 * κ * V s := fun s hs ↦ by
      have hpwr := sum_inner_vel_swarmalatorCSVelAccel (φE := fun _ _ _ ↦ 0) (φv := φv)
        (fun _ _ _ ↦ rfl) hφv (x s) (v s) (ξ s)
      have hV'eq : V' s = -(N : ℝ)⁻¹ *
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            φv ‖x s j - x s i‖ ‖v s j - v s i‖ (ξ s j - ξ s i) * ‖v s j - v s i‖ ^ 2 := by
        dsimp only [V']
        rw [hpwr]
        simp only [zero_mul, Finset.sum_const_zero, mul_zero, neg_zero, zero_sub]
        rw [mul_inv_rev]
        ring
      have hpair :
          ∑ i : Fin N, ∑ j : Fin N, κ * ‖v s j - v s i‖ ^ 2 ≤
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              φv ‖x s j - x s i‖ ‖v s j - v s i‖ (ξ s j - ξ s i) * ‖v s j - v s i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sum_erase_eq_sum_univ_of_zero i (fun j ↦ κ * ‖v s j - v s i‖ ^ 2) (by simp)]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        exact mul_le_mul_of_nonneg_right (hκ s hs i j hji.symm) (sq_nonneg _)
      have hκsum : (∑ i : Fin N, ∑ j : Fin N, κ * ‖v s j - v s i‖ ^ 2) =
          2 * (N : ℝ) * κ * V s := by
        simp_rw [← Finset.mul_sum, ← two_mul_card_mul_velVariance (v s)]
        dsimp only [V]
        ring
      rw [hκsum] at hpair
      have hinv_nonneg : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
      have hmul := mul_le_mul_of_nonneg_left hpair hinv_nonneg
      have hsimp : (N : ℝ)⁻¹ * (2 * (N : ℝ) * κ * V s) = 2 * κ * V s := by
        field_simp [hNpos.ne']
      rw [hV'eq]
      linarith
    let g : ℝ → ℝ := fun s ↦ Real.exp (2 * κ * s) * V s
    let g' : ℝ → ℝ := fun s ↦ Real.exp (2 * κ * s) * (2 * κ * V s + V' s)
    have hgderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
      have hexp : HasDerivAt (fun τ ↦ Real.exp (2 * κ * τ))
          (Real.exp (2 * κ * s) * (2 * κ)) s := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * κ * τ) (2 * κ) s := by
          simpa [mul_one] using (hasDerivAt_id s).const_mul (2 * κ)
        exact (Real.hasDerivAt_exp (2 * κ * s)).comp s hlin
      convert hexp.mul (hVderiv s) using 1
      dsimp only [g']
      ring
    have hanti : AntitoneOn g (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ ↦ (hgderiv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hgderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      rw [(hgderiv s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hV'le s hs0])
    have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have htmem : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht
    have hle : g t ≤ g 0 := hanti h0mem htmem ht
    have hg0 : g 0 = velVariance (v 0) := by simp [g, V]
    rw [hg0] at hle
    calc
      velVariance (v t)
        = Real.exp (-2 * κ * t) * g t := by
            dsimp only [g, V]
            rw [← mul_assoc, ← Real.exp_add]
            have hadd : -2 * κ * t + 2 * κ * t = 0 := by ring
            rw [hadd, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-2 * κ * t) * velVariance (v 0) :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

private lemma tendsto_vel_sub_zero_of_exp_bound {N d : ℕ}
    {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {κ : ℝ} (hκ : 0 < κ)
    (hV : ∀ t : ℝ, 0 ≤ t → velVariance (v t) ≤ Real.exp (-2 * κ * t) * velVariance (v 0))
    (i j : Fin N) :
    Filter.Tendsto (fun t ↦ v t j - v t i) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C : ℝ := Real.sqrt (2 * velVariance (v 0))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hexp : Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-κ * t)) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun t : ℝ ↦ κ * t) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hκ Filter.tendsto_id
    have he0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(κ * t))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    have hcongr : (fun t : ℝ ↦ C * Real.exp (-κ * t)) =
        fun t : ℝ ↦ C * Real.exp (-(κ * t)) := by
      ext t; ring_nf
    rw [hcongr]
    simpa [mul_zero] using he0.const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp
  refine (Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_
  have hsq : ‖v t j - v t i‖ ^ 2 ≤ (C * Real.exp (-κ * t)) ^ 2 := by
    calc
      ‖v t j - v t i‖ ^ 2
        ≤ 2 * (Real.exp (-2 * κ * t) * velVariance (v 0)) :=
          (norm_sub_sq_le_two_mul_velVariance (v t) i j).trans
            (mul_le_mul_of_nonneg_left (hV t ht) zero_le_two)
      _ = (2 * velVariance (v 0)) * (Real.exp (-κ * t)) ^ 2 := by
          rw [sq, ← Real.exp_add]
          ring_nf
      _ = (C * Real.exp (-κ * t)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (velVariance_nonneg _))]
  have hrhs : 0 ≤ C * Real.exp (-κ * t) := mul_nonneg hC (Real.exp_pos _).le
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs] at hsqrt

/-- Bounded-diameter exponential Cucker-Smale velocity flocking: if a pure-alignment trajectory
with kernel `cuckerSmaleWeight H β` (`0 ≤ H`, `0 ≤ β`) has spatial diameter bounded by `D` for all
`t ≥ 0`, then `velVariance (v t)` decays at exponential rate `2 * cuckerSmaleWeight H β D`. -/
theorem velVariance_le_exp_cuckerSmaleWeight_of_diam_le {N d : ℕ}
    {φξ : ℝ → ℝ → ℝ → ℝ} {ω : Fin N → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    {H β D : ℝ} (hH : 0 ≤ H) (hβ : 0 ≤ β)
    (h : IsSwarmalatorCSTrajectory (fun _ _ _ ↦ 0) (fun r _ _ ↦ cuckerSmaleWeight H β r)
      φξ ω x v ξ)
    (hdiam : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin N, ‖x t j - x t i‖ ≤ D)
    {t : ℝ} (ht : 0 ≤ t) :
    velVariance (v t) ≤ Real.exp (-2 * cuckerSmaleWeight H β D * t) * velVariance (v 0) := by
  refine velVariance_le_exp_of_lowerBound h (fun _ _ _ ↦ rfl) (fun s hs i j _ ↦ ?_) ht
  have habs : |‖x s j - x s i‖| ≤ D := by
    simpa [abs_of_nonneg (norm_nonneg _)] using hdiam s hs i j
  exact cuckerSmaleWeight_ge_of_abs_le hH hβ habs

/-- Bounded-diameter asymptotic velocity alignment for Cucker-Smale dynamics: when `0 < H`,
`0 ≤ β`, and pairwise spatial distances remain bounded by `D` on `[0, ∞)`, every pairwise velocity
difference `v t j - v t i` converges to `0` as `t → ∞`. -/
theorem tendsto_vel_sub_zero_cuckerSmaleWeight_of_diam_le {N d : ℕ}
    {φξ : ℝ → ℝ → ℝ → ℝ} {ω : Fin N → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    {H β D : ℝ} (hH : 0 < H) (hβ : 0 ≤ β)
    (h : IsSwarmalatorCSTrajectory (fun _ _ _ ↦ 0) (fun r _ _ ↦ cuckerSmaleWeight H β r)
      φξ ω x v ξ)
    (hdiam : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin N, ‖x t j - x t i‖ ≤ D)
    (i j : Fin N) :
    Filter.Tendsto (fun t ↦ v t j - v t i) Filter.atTop (nhds 0) :=
  tendsto_vel_sub_zero_of_exp_bound (cuckerSmaleWeight_pos hH D)
    (fun _ ht ↦ velVariance_le_exp_cuckerSmaleWeight_of_diam_le hH.le hβ h hdiam ht) i j

/-- Unconditional exponential velocity flocking in the all-to-all Cucker-Smale regime (`β = 0`):
without any spatial diameter assumption, `velVariance (v t) ≤ exp (-2 * H * t) * velVariance (v 0)`
for all `t ≥ 0`. -/
theorem velVariance_le_exp_cuckerSmaleWeight_zero_beta {N d : ℕ}
    {φξ : ℝ → ℝ → ℝ → ℝ} {ω : Fin N → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    {H : ℝ}
    (h : IsSwarmalatorCSTrajectory (fun _ _ _ ↦ 0) (fun r _ _ ↦ cuckerSmaleWeight H 0 r)
      φξ ω x v ξ)
    {t : ℝ} (ht : 0 ≤ t) :
    velVariance (v t) ≤ Real.exp (-2 * H * t) * velVariance (v 0) :=
  velVariance_le_exp_of_lowerBound h (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ by simp [cuckerSmaleWeight_zero_beta]) ht

/-- Unconditional asymptotic velocity alignment in the all-to-all Cucker-Smale regime (`β = 0`) for
`0 < H`: every pairwise velocity difference `v t j - v t i` converges to `0` as `t → ∞` with no
spatial diameter hypothesis. -/
theorem tendsto_vel_sub_zero_cuckerSmaleWeight_zero_beta {N d : ℕ}
    {φξ : ℝ → ℝ → ℝ → ℝ} {ω : Fin N → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    {H : ℝ} (hH : 0 < H)
    (h : IsSwarmalatorCSTrajectory (fun _ _ _ ↦ 0) (fun r _ _ ↦ cuckerSmaleWeight H 0 r)
      φξ ω x v ξ)
    (i j : Fin N) :
    Filter.Tendsto (fun t ↦ v t j - v t i) Filter.atTop (nhds 0) :=
  tendsto_vel_sub_zero_of_exp_bound hH
    (fun _ ht ↦ velVariance_le_exp_cuckerSmaleWeight_zero_beta h ht) i j

/-- Uniform spatial diameter bound in the all-to-all Cucker-Smale regime (`β = 0`, `0 < H`):
integrating the exponential velocity-difference bound along `[0, t]` shows that every pairwise
distance `‖x t j - x t i‖` stays uniformly bounded by
`‖x 0 j - x 0 i‖ + √(2 * velVariance (v 0)) / H` for all `t ≥ 0`. -/
theorem norm_pos_sub_le_of_zero_beta {N d : ℕ}
    {φξ : ℝ → ℝ → ℝ → ℝ} {ω : Fin N → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {ξ : ℝ → Fin N → ℝ}
    {H : ℝ} (hH : 0 < H)
    (h : IsSwarmalatorCSTrajectory (fun _ _ _ ↦ 0) (fun r _ _ ↦ cuckerSmaleWeight H 0 r)
      φξ ω x v ξ)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    ‖x t j - x t i‖ ≤ ‖x 0 j - x 0 i‖ + Real.sqrt (2 * velVariance (v 0)) / H := by
  let C : ℝ := Real.sqrt (2 * velVariance (v 0))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hv_le : ∀ s : ℝ, 0 ≤ s → ‖v s j - v s i‖ ≤ C * Real.exp (-H * s) := fun s hs ↦ by
    have hsq : ‖v s j - v s i‖ ^ 2 ≤ (C * Real.exp (-H * s)) ^ 2 := by
      calc
        ‖v s j - v s i‖ ^ 2
          ≤ 2 * (Real.exp (-2 * H * s) * velVariance (v 0)) :=
            (norm_sub_sq_le_two_mul_velVariance (v s) i j).trans
              (mul_le_mul_of_nonneg_left
                (velVariance_le_exp_cuckerSmaleWeight_zero_beta h hs) zero_le_two)
        _ = (2 * velVariance (v 0)) * (Real.exp (-H * s)) ^ 2 := by
            rw [sq, ← Real.exp_add]
            ring_nf
        _ = (C * Real.exp (-H * s)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (velVariance_nonneg _))]
    have hrhs : 0 ≤ C * Real.exp (-H * s) := mul_nonneg hC (Real.exp_pos _).le
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs] at hsqrt
  let Φ : ℝ → ℝ := fun s ↦ (C / H) * (1 - Real.exp (-H * s))
  have hΦderiv : ∀ s : ℝ, HasDerivAt Φ (C * Real.exp (-H * s)) s := fun s ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -H * τ) (-H) s := by
      simpa [mul_one] using (hasDerivAt_id s).const_mul (-H)
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-H * τ)) (Real.exp (-H * s) * (-H)) s :=
      (Real.hasDerivAt_exp (-H * s)).comp s hlin
    have hsub : HasDerivAt (fun τ ↦ 1 - Real.exp (-H * τ)) (0 - Real.exp (-H * s) * (-H)) s :=
      (hasDerivAt_const s (1 : ℝ)).sub hexp
    convert hsub.const_mul (C / H) using 1
    field_simp [hH.ne']
    ring
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ (x τ j - x τ i) - (x 0 j - x 0 i)
  have hxdiff : ∀ s : ℝ, HasDerivAt f (v s j - v s i) s := fun s ↦
    ((isSwarmalatorCSTrajectory_iff.mp h s j).1.sub
      (isSwarmalatorCSTrajectory_iff.mp h s i).1).sub_const (x 0 j - x 0 i)
  have hdisp : ‖(x t j - x t i) - (x 0 j - x 0 i)‖ ≤ Φ t :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := f) (f' := fun τ ↦ v τ j - v τ i) (B := Φ) (B' := fun τ ↦ C * Real.exp (-H * τ))
      (a := 0) (b := t)
      (fun s _ ↦ (hxdiff s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hxdiff s).hasDerivWithinAt)
      (by simp [f, Φ])
      hΦderiv
      (fun s hs ↦ hv_le s hs.1)
      (Set.right_mem_Icc.mpr ht)
  have hΦbound : Φ t ≤ C / H := by
    dsimp only [Φ]
    have h1 : 1 - Real.exp (-H * t) ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
    calc
      (C / H) * (1 - Real.exp (-H * t))
        ≤ (C / H) * 1 := mul_le_mul_of_nonneg_left h1 (div_nonneg hC hH.le)
      _ = C / H := mul_one _
  have htri : ‖x t j - x t i‖ ≤ ‖x 0 j - x 0 i‖ + ‖(x t j - x t i) - (x 0 j - x 0 i)‖ := by
    simpa [add_comm] using norm_le_insert' (x t j - x t i) (x 0 j - x 0 i)
  exact htri.trans (add_le_add_right (hdisp.trans hΦbound) _)

end CuckerSmaleFlocking

/-! ### Global planar Swarmalator-Vicsek correspondence -/

section GlobalVicsekCorrespondence

/-- Global limit correspondence for phase dynamics: in two dimensions (`d = 2`), for any velocity
configuration `v`, constant natural frequency `ω₀`, and velocity-independent phase kernel `φξ₀`,
`swarmalatorCSPhaseVel` agrees identically with the $r = \infty$ global Swarmalator-Vicsek phase
velocity `globalSwarmalatorVicsekPhaseVel` (in particular when `v i = v₀ + headingVec (θ i)`). -/
theorem swarmalatorCS_eq_globalVicsek_of_const_drift {N : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin 2)) (ω₀ : ℝ) (φξ₀ : ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorCSPhaseVel (fun r _ s ↦ φξ₀ r s) (fun _ ↦ ω₀)
        x (fun j ↦ v₀ + headingVec (θ j)) ξ i =
      globalSwarmalatorVicsekPhaseVel ω₀ (fun r _ s ↦ φξ₀ r s) x θ ξ i := by
  rw [swarmalatorCSPhaseVel_def, globalSwarmalatorVicsekPhaseVel_def]

/-- Global limit correspondence for spatial interactions: in two dimensions (`d = 2`), when
`φv = 0` and `φE` depends only on distance and phase difference (`φE₀ r s`), the
Swarmalator-Cucker-Smale acceleration equals the interaction component
`globalSwarmalatorVicsekPosVel v₀ (fun r _ s ↦ φE₀ r s) x θ ξ i - (v₀ + headingVec (θ i))`
of the $r = \infty$ global Swarmalator-Vicsek spatial vector field. -/
theorem swarmalatorCSVelAccel_eq_globalVicsekPosVel_sub_of_const_drift {N : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin 2)) (φE₀ : ℝ → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ ξ : Fin N → ℝ) (i : Fin N) :
    swarmalatorCSVelAccel (fun r _ s ↦ φE₀ r s) (fun _ _ _ ↦ 0)
        x (fun j ↦ v₀ + headingVec (θ j)) ξ i =
      globalSwarmalatorVicsekPosVel v₀ (fun r _ s ↦ φE₀ r s) x θ ξ i -
        (v₀ + headingVec (θ i)) := by
  rw [swarmalatorCSVelAccel_def, globalSwarmalatorVicsekPosVel_def]
  simp [add_sub_cancel_left]

end GlobalVicsekCorrespondence

end Papers.arxiv_2302_06732
