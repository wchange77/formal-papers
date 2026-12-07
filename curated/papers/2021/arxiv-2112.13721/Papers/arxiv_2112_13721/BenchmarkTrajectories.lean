module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clauson Carvalho da Silva, Christian
   Lessig, "Variational symplectic diagonally implicit Runge-Kutta methods for isospectral
   systems", arXiv:2112.13721v1, https://arxiv.org/abs/2112.13721v1, DOI:
   https://doi.org/10.1007/s10543-022-00932-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13721.AlgorithmAndExperiments
public import Papers.arxiv_2112_13721.SDIRKTableaux

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multi-Step Isospectral SDIRK Benchmark Trajectories (`arXiv:2112.13721`, Sections 5.2--5.4)

Formalization of continuous-linear generators, multi-step `IsAlgorithm1Trajectory` conservation
laws, local nonlinear trajectory existence, and concrete non-stationary multi-step SDIRK benchmark
trajectories under **standard Lean axioms** for all three physical benchmarks in Section 5:

1. **Ideal rigid body** (`RigidBody`): `rigidBodyBCLM`, unconditional isospectral, Casimir,
   `so(3, ℝ)`, and squared angular-momentum conservation
   `rigidBody_algorithm1Trajectory_conserves`, small-step trajectory existence
   `exists_rigidBody_algorithm1Trajectory`, and concrete trajectories from
   `rigidBodyDiagInertiaInv`, `rigidBodyWitnessW0` for `implicitMidpointTableau.weights`,
   `twoStageWeights α`, `yoshidaWeights`, and `sevenStageWeights`.
2. **Periodic Toda lattice** (`TodaLattice`): `todaBOpCLM` and `todaExtendedBCLM`, symmetric-stage
   conservation `toda_algorithm1Trajectory_conserves` and `exists_toda_algorithm1Trajectory`
   preserving symmetry, Casimirs, `todaH`, and `todaHtildeRepaired`, extended `gl(n, ℝ)`
   conservation `todaExtended_algorithm1Trajectory_conserves` and
   `exists_todaExtended_algorithm1Trajectory`, and concrete trajectories at `todaW0`.
3. **Barotropic vorticity matrix model on $S^2$** (`BarotropicVorticity`): `barotropicBCLM`,
   unconditional conservation `barotropic_algorithm1Trajectory_conserves` of similarity, spectra,
   Casimirs, discrete enstrophy, `su(N)`, and `sl(N, ℂ)`, small-step trajectory existence
   `exists_barotropic_algorithm1Trajectory` (with `su(N)` and `sl(N, ℂ)` at all full and
   intermediate steps and `u(N)` at stage points), and concrete `3 × 3` trajectories at
   `barotropicWitnessW0`.

## Main declarations

* **Rigid body**: `rigidBodyBCLM`, `rigidBodyBCLM_def`, `rigidBodyBCLM_apply`,
  `rigidBody_algorithm1Trajectory_conserves`, `exists_rigidBody_algorithm1Trajectory`,
  `exists_rigidBody_implicitMidpoint_trajectory`, `exists_rigidBody_twoStage_trajectory`,
  `exists_rigidBody_yoshida_trajectory`, `exists_rigidBody_sevenStage_trajectory`.
* **Periodic Toda lattice**: `todaBOpCLM`, `todaBOpCLM_def`, `todaBOpCLM_apply`,
  `todaExtendedBCLM`, `todaExtendedBCLM_def`, `todaExtendedBCLM_apply`,
  `toda_algorithm1Trajectory_conserves`, `exists_toda_algorithm1Trajectory`,
  `todaExtended_algorithm1Trajectory_conserves`, `exists_todaExtended_algorithm1Trajectory`,
  `exists_toda_implicitMidpoint_trajectory`, `exists_toda_twoStage_trajectory`,
  `exists_toda_yoshida_trajectory`, `exists_toda_sevenStage_trajectory`,
  `exists_todaExtended_implicitMidpoint_trajectory`, `exists_todaExtended_twoStage_trajectory`,
  `exists_todaExtended_yoshida_trajectory`, `exists_todaExtended_sevenStage_trajectory`.
* **Barotropic vorticity**: `barotropicBCLM`, `barotropicBCLM_def`, `barotropicBCLM_apply`,
  `barotropic_algorithm1Trajectory_conserves`, `exists_barotropic_algorithm1Trajectory`,
  `exists_barotropic_implicitMidpoint_trajectory`, `exists_barotropic_twoStage_trajectory`,
  `exists_barotropic_yoshida_trajectory`, `exists_barotropic_sevenStage_trajectory`.

## Source correspondence

* `numerics.tex`: line 29 (implicit midpoint, 2-stage 2nd-order
  SDIRK, and 7-stage 4th-order SDIRK), lines 39--51 (rigid body), lines 53--100 (periodic Toda
  lattice and `gl(n)` extension), lines 102--144 (barotropic vorticity matrix model on $S^2$).

## Formalization notes

* `ErrataVariational.lean` (Erratum 6): `todaHtildeRepaired` repairs the factor-of-2 discrepancy
  in `numerics.tex:94`, and `BarotropicVorticity.lean` uses $\hat{\Delta}^{-1} W$ at
  `numerics.tex:124`.
* `ErrataAlgebraic.lean` (Erratum 3): discrete existence theorems establish small-step bounds
  $|h| < \delta$.
-/

public section

namespace Papers.arxiv_2112_13721

open ButcherTableau Filter Matrix Topology
open scoped Matrix Matrix.Norms.Frobenius

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Shared Trajectory Helpers -/

private lemma isAlgorithm1Trajectory_congr_B {N_steps s : ℕ} {n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {b : Fin s → ℝ} {B₁ B₂ : Matrix n n 𝕜 → Matrix n n 𝕜}
    (hB : ∀ W, B₁ W = B₂ W) {h : ℝ} {μ₀ : Matrix n n 𝕜}
    {μ_r : Fin N_steps → Fin (s + 1) → Matrix n n 𝕜}
    {μ_c : Fin N_steps → Fin s → Matrix n n 𝕜}
    {μ_full : Fin (N_steps + 1) → Matrix n n 𝕜} :
    IsAlgorithm1Trajectory b B₁ h μ₀ μ_r μ_c μ_full ↔
      IsAlgorithm1Trajectory b B₂ h μ₀ μ_r μ_c μ_full := by
  have hfn : B₁ = B₂ := funext hB
  subst hfn
  rfl

private lemma mul_mul_conjTranspose_neg_of_skew {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A X : Matrix n n 𝕜} (hA : Aᴴ = -A) (hX : Xᴴ = -X) :
    (A * X * A)ᴴ = -(A * X * A) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hX]
  simp [Matrix.mul_assoc]

/-! ### 1. Ideal Rigid Body Multi-Step SDIRK Trajectories (`numerics.tex:39–51`) -/

section RigidBodyTrajectories

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

/-- Continuous `ℝ`-linear rigid-body Lie--Poisson generator `W ↦ rigidBodyB I_inv W` on `M₃(ℝ)`. -/
noncomputable def rigidBodyBCLM (I_inv : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  -rigidBodyInvCLM I_inv

/-- Definitional unfolding of `rigidBodyBCLM`. -/
theorem rigidBodyBCLM_def (I_inv : Matrix (Fin 3) (Fin 3) ℝ) :
    rigidBodyBCLM I_inv = -rigidBodyInvCLM I_inv := by rfl

/-- Evaluation formula `rigidBodyBCLM I_inv W = rigidBodyB I_inv W`. -/
@[simp, grind =]
theorem rigidBodyBCLM_apply (I_inv W : Matrix (Fin 3) (Fin 3) ℝ) :
    rigidBodyBCLM I_inv W = rigidBodyB I_inv W :=
  (rigidBodyB_eq_neg I_inv W).symm

/-- Unconditional conservation of matrix similarity, characteristic polynomial, determinant, trace,
Casimir trace powers, spectra, eigenvalues, `so(3, ℝ)` membership, and squared Frobenius norm
(angular momentum squared) along any rigid-body `IsAlgorithm1Trajectory`. -/
theorem rigidBody_algorithm1Trajectory_conserves {N_steps s : ℕ} {b : Fin s → ℝ}
    {I_inv : Matrix (Fin 3) (Fin 3) ℝ} {h : ℝ} {μ₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {μ_r : Fin N_steps → Fin (s + 1) → Matrix (Fin 3) (Fin 3) ℝ}
    {μ_c : Fin N_steps → Fin s → Matrix (Fin 3) (Fin 3) ℝ}
    {μ_full : Fin (N_steps + 1) → Matrix (Fin 3) (Fin 3) ℝ}
    (htraj : IsAlgorithm1Trajectory b (rigidBodyB I_inv) h μ₀ μ_r μ_c μ_full)
    (k : Fin (N_steps + 1)) :
    IsSimilarTo (μ_full k) μ₀ ∧
      (μ_full k).charpoly = μ₀.charpoly ∧
      (μ_full k).det = μ₀.det ∧
      (μ_full k).trace = μ₀.trace ∧
      (∀ p : ℕ, ((μ_full k) ^ p).trace = (μ₀ ^ p).trace) ∧
      spectrum ℝ (μ_full k) = spectrum ℝ μ₀ ∧
      spectrum ℝ (μ_full k).toLin' = spectrum ℝ μ₀.toLin' ∧
      (∀ ν : ℝ, Module.End.HasEigenvalue (μ_full k).toLin' ν ↔
        Module.End.HasEigenvalue μ₀.toLin' ν) ∧
      (μ₀ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ →
        μ_full k ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ ∧ ‖μ_full k‖ ^ 2 = ‖μ₀‖ ^ 2) := by
  have hB_so : ∀ (m : Fin N_steps) (i : Fin s),
      rigidBodyB I_inv (μ_c m i) ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
    fun m i ↦ rigidBodyB_mem_so I_inv (μ_c m i)
  have hB_skew : ∀ (m : Fin N_steps) (i : Fin s),
      (rigidBodyB I_inv (μ_c m i))ᴴ = -rigidBodyB I_inv (μ_c m i) := fun m i ↦ by
    rw [conjTransposeRealEqTranspose]
    exact (LieAlgebra.Orthogonal.mem_so _ _ _).mp (hB_so m i)
  have hsub : ∀ (m : Fin N_steps) (i : Fin s),
      IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • rigidBodyB I_inv (μ_c m i))) := fun m i ↦ by
    rw [smul_smul]
    exact isUnit_one_sub_real_smul_of_mem_so (hB_so m i) (1 / 2 * (h * b i))
  have hadd : ∀ (m : Fin N_steps) (i : Fin s),
      IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • rigidBodyB I_inv (μ_c m i))) := fun m i ↦ by
    rw [smul_smul]
    exact isUnit_one_add_real_smul_of_mem_so (hB_so m i) (1 / 2 * (h * b i))
  have hsim := htraj.isSimilarTo hsub hadd k
  obtain ⟨hcp, hdet, htr, htrp, hsp, hsp_lin⟩ := htraj.isospectral_invariants hsub hadd k
  refine ⟨hsim, hcp, hdet, htr, htrp, hsp, hsp_lin,
    fun ν ↦ htraj.hasEigenvalue_toLin'_iff hsub hadd k ν, fun hμ₀ ↦ ?_⟩
  have hskew_k : (μ_full k)ᴴ = -μ_full k :=
    (htraj.isSimilarTo_of_skewHermitian hB_skew k).2 (by
      rw [conjTransposeRealEqTranspose]
      exact (LieAlgebra.Orthogonal.mem_so _ _ _).mp hμ₀)
  have hso_k : μ_full k ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so, ← conjTransposeRealEqTranspose]
    exact hskew_k
  have hnorm : ‖μ_full k‖ ^ 2 = ‖μ₀‖ ^ 2 := by
    rw [← neg_trace_sq_eq_norm_sq_of_mem_so hso_k, ← neg_trace_sq_eq_norm_sq_of_mem_so hμ₀,
      htrp 2]
  exact ⟨hso_k, hnorm⟩

/-- Local multi-step existence, `so(3, ℝ)` invariance across all full, stage, and intermediate
points, exact conservation of similarity/eigenvalues/angular-momentum norm, and 1-step
non-stationarity for the rigid-body SDIRK algorithm. -/
theorem exists_rigidBody_algorithm1Trajectory {N_steps s : ℕ} (b : Fin s → ℝ)
    (I_inv : Matrix (Fin 3) (Fin 3) ℝ) {μ₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hμ₀ : μ₀ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin (s + 1) → Matrix (Fin 3) (Fin 3) ℝ)
        (μ_c : Fin N_steps → Fin s → Matrix (Fin 3) (Fin 3) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 3) (Fin 3) ℝ),
        IsAlgorithm1Trajectory b (rigidBodyB I_inv) h μ₀ μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1), μ_full k ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ (m : Fin N_steps) (i : Fin s), μ_c m i ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ (m : Fin N_steps) (r : Fin (s + 1)), μ_r m r ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) μ₀ ∧
          (μ_full k).charpoly = μ₀.charpoly ∧
          (μ_full k).det = μ₀.det ∧
          (μ_full k).trace = μ₀.trace ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (μ₀ ^ p).trace) ∧
          spectrum ℝ (μ_full k) = spectrum ℝ μ₀ ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ μ₀.toLin' ∧
          (∀ ν : ℝ, Module.End.HasEigenvalue (μ_full k).toLin' ν ↔
            Module.End.HasEigenvalue μ₀.toLin' ν) ∧
          ‖μ_full k‖ ^ 2 = ‖μ₀‖ ^ 2) ∧
        (∀ (hN : 0 < N_steps), (∑ i : Fin s, b i) ≠ 0 →
          ⁅rigidBodyB I_inv μ₀, μ₀⁆ ≠ 0 → h ≠ 0 →
          μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ μ₀) := by
  obtain ⟨δ, hδ, hstep⟩ :=
    exists_isAlgorithm1Trajectory_of_small_step (N_steps := N_steps) b (rigidBodyBCLM I_inv) μ₀
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  obtain ⟨μ_r, μ_c, μ_full, htraj_clm, _, hclosed, hne⟩ := hstep h hh
  have htraj : IsAlgorithm1Trajectory b (rigidBodyB I_inv) h μ₀ μ_r μ_c μ_full :=
    (isAlgorithm1Trajectory_congr_B (rigidBodyBCLM_apply I_inv)).mp htraj_clm
  let C : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    (LieAlgebra.Orthogonal.so (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))
  have hC_closed : IsClosed C :=
    Submodule.isClosed_of_finiteDimensional (LieAlgebra.Orthogonal.so (Fin 3) ℝ).toSubmodule
  have hΦ_C : ∀ τ μ_prev X, μ_prev ∈ C → X ∈ C →
      implicitStepFixedPointMap (rigidBodyBCLM I_inv) τ μ_prev X ∈ C := fun τ μ_prev X hprev hX ↦ by
    have hB : rigidBodyBCLM I_inv X ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
      rw [rigidBodyBCLM_apply]
      exact rigidBodyB_mem_so I_inv X
    have hlie : rigidBodyBCLM I_inv X * X - X * rigidBodyBCLM I_inv X ∈
        LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
      (LieAlgebra.Orthogonal.so (Fin 3) ℝ).lie_mem hB hX
    have hjord : rigidBodyBCLM I_inv X * X * rigidBodyBCLM I_inv X ∈
        LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
      rw [LieAlgebra.Orthogonal.mem_so, ← conjTransposeRealEqTranspose]
      refine mul_mul_conjTranspose_neg_of_skew ?_ ?_
      · rw [conjTransposeRealEqTranspose]
        exact (LieAlgebra.Orthogonal.mem_so _ _ _).mp hB
      · rw [conjTransposeRealEqTranspose]
        exact (LieAlgebra.Orthogonal.mem_so _ _ _).mp hX
    rw [implicitStepFixedPointMap_def]
    exact (LieAlgebra.Orthogonal.so (Fin 3) ℝ).add_mem
      ((LieAlgebra.Orthogonal.so (Fin 3) ℝ).add_mem hprev
        ((LieAlgebra.Orthogonal.so (Fin 3) ℝ).smul_mem _ hlie))
      ((LieAlgebra.Orthogonal.so (Fin 3) ℝ).smul_mem _ hjord)
  have hupd_C : ∀ (τ : ℝ) X, X ∈ C →
      dScaledCayleyInv (-τ • rigidBodyBCLM I_inv X) X ∈ C := fun τ X hX ↦ by
    change dScaledCayleyInv (-τ • rigidBodyBCLM I_inv X) X ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ
    rw [← mem_quadraticLieSubalgebra_one_iff_so]
    have hB : rigidBodyBCLM I_inv X ∈ quadraticLieSubalgebra (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [mem_quadraticLieSubalgebra_one_iff_so, rigidBodyBCLM_apply]
      exact rigidBodyB_mem_so I_inv X
    exact dScaledCayleyInv_mem_quadraticLieSubalgebra
      ((quadraticLieSubalgebra _).smul_mem (-τ) hB)
      (mem_quadraticLieSubalgebra_one_iff_so.mpr hX)
  obtain ⟨hfull_so, hc_so, hr_so⟩ := hclosed C hC_closed hμ₀ hΦ_C hupd_C
  refine ⟨μ_r, μ_c, μ_full, htraj, hfull_so, hc_so, hr_so, fun k ↦ ?_, fun hN hbsum hbr hh0 ↦ ?_⟩
  · obtain ⟨hsim, hcp, hdet, htr, htrp, hsp, hsplin, heig, hso_norm⟩ :=
      rigidBody_algorithm1Trajectory_conserves htraj k
    exact ⟨hsim, hcp, hdet, htr, htrp, hsp, hsplin, heig, (hso_norm hμ₀).2⟩
  · exact hne hN hbsum (by simpa only [rigidBodyBCLM_apply] using hbr) hh0

private lemma exists_rigidBody_witness_trajectory {N_steps s : ℕ} (hN : 0 < N_steps)
    {b : Fin s → ℝ} (hb : (∑ i : Fin s, b i) = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin (s + 1) → Matrix (Fin 3) (Fin 3) ℝ)
        (μ_c : Fin N_steps → Fin s → Matrix (Fin 3) (Fin 3) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 3) (Fin 3) ℝ),
        IsAlgorithm1Trajectory b (rigidBodyB rigidBodyDiagInertiaInv) h
          rigidBodyWitnessW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1), μ_full k ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ (m : Fin N_steps) (i : Fin s), μ_c m i ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ (m : Fin N_steps) (r : Fin (s + 1)),
          μ_r m r ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) rigidBodyWitnessW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (rigidBodyWitnessW0 ^ p).trace) ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ rigidBodyWitnessW0.toLin' ∧
          ‖μ_full k‖ ^ 2 = ‖rigidBodyWitnessW0‖ ^ 2) ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ rigidBodyWitnessW0) := by
  obtain ⟨δ, hδ, hspec⟩ := exists_rigidBody_algorithm1Trajectory (N_steps := N_steps) b
    rigidBodyDiagInertiaInv rigidBodyWitness_nontrivial.1
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  obtain ⟨μ_r, μ_c, μ_full, htraj, hfull_so, hc_so, hr_so, hcons, hne⟩ := hspec h hh
  refine ⟨μ_r, μ_c, μ_full, htraj, hfull_so, hc_so, hr_so, fun k ↦ ?_, fun hh0 ↦
    hne hN (hb ▸ one_ne_zero) rigidBodyWitness_nontrivial.2.2.2 hh0⟩
  obtain ⟨hsim, _, _, _, htrp, _, hsplin, _, hnorm⟩ := hcons k
  exact ⟨hsim, htrp, hsplin, hnorm⟩

/-- Concrete non-stationary multi-step rigid-body trajectory using the implicit midpoint rule on
`rigidBodyDiagInertiaInv` and `rigidBodyWitnessW0`. -/
theorem exists_rigidBody_implicitMidpoint_trajectory {N_steps : ℕ} (hN : 0 < N_steps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
        (μ_c : Fin N_steps → Fin 1 → Matrix (Fin 3) (Fin 3) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 3) (Fin 3) ℝ),
        IsAlgorithm1Trajectory implicitMidpointTableau.weights (rigidBodyB rigidBodyDiagInertiaInv)
          h rigidBodyWitnessW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1), μ_full k ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ (m : Fin N_steps) (i : Fin 1), μ_c m i ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ (m : Fin N_steps) (r : Fin 2), μ_r m r ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) rigidBodyWitnessW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (rigidBodyWitnessW0 ^ p).trace) ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ rigidBodyWitnessW0.toLin' ∧
          ‖μ_full k‖ ^ 2 = ‖rigidBodyWitnessW0‖ ^ 2) ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ rigidBodyWitnessW0) :=
  exists_rigidBody_witness_trajectory hN implicitMidpoint_sdirk_summary.2.2.2.2.2.2

/-- Concrete non-stationary multi-step rigid-body trajectory using the 2-stage 2nd-order SDIRK
weights `twoStageWeights α` (including `α = 1 / 2`) on `rigidBodyDiagInertiaInv` and
`rigidBodyWitnessW0`. -/
theorem exists_rigidBody_twoStage_trajectory {N_steps : ℕ} (hN : 0 < N_steps) (α : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
        (μ_c : Fin N_steps → Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 3) (Fin 3) ℝ),
        IsAlgorithm1Trajectory (twoStageWeights α) (rigidBodyB rigidBodyDiagInertiaInv) h
          rigidBodyWitnessW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1), μ_full k ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ (m : Fin N_steps) (i : Fin 2), μ_c m i ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ (m : Fin N_steps) (r : Fin 3), μ_r m r ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) rigidBodyWitnessW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (rigidBodyWitnessW0 ^ p).trace) ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ rigidBodyWitnessW0.toLin' ∧
          ‖μ_full k‖ ^ 2 = ‖rigidBodyWitnessW0‖ ^ 2) ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ rigidBodyWitnessW0) :=
  exists_rigidBody_witness_trajectory hN (sum_twoStageWeights α)

/-- Concrete non-stationary multi-step rigid-body trajectory using Yoshida's 3-stage 4th-order
SDIRK weights `yoshidaWeights` on `rigidBodyDiagInertiaInv` and `rigidBodyWitnessW0`. -/
theorem exists_rigidBody_yoshida_trajectory {N_steps : ℕ} (hN : 0 < N_steps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ)
        (μ_c : Fin N_steps → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 3) (Fin 3) ℝ),
        IsAlgorithm1Trajectory yoshidaWeights (rigidBodyB rigidBodyDiagInertiaInv) h
          rigidBodyWitnessW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1), μ_full k ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ (m : Fin N_steps) (i : Fin 3), μ_c m i ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ (m : Fin N_steps) (r : Fin 4), μ_r m r ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) rigidBodyWitnessW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (rigidBodyWitnessW0 ^ p).trace) ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ rigidBodyWitnessW0.toLin' ∧
          ‖μ_full k‖ ^ 2 = ‖rigidBodyWitnessW0‖ ^ 2) ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ rigidBodyWitnessW0) :=
  exists_rigidBody_witness_trajectory hN yoshidaSymplecticDIRK_summary.2.2.2.2.2.2.2.2.2

/-- Concrete non-stationary multi-step rigid-body trajectory using the symmetric 7-stage 4th-order
SDIRK weights `sevenStageWeights` on `rigidBodyDiagInertiaInv` and `rigidBodyWitnessW0`. -/
theorem exists_rigidBody_sevenStage_trajectory {N_steps : ℕ} (hN : 0 < N_steps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 8 → Matrix (Fin 3) (Fin 3) ℝ)
        (μ_c : Fin N_steps → Fin 7 → Matrix (Fin 3) (Fin 3) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 3) (Fin 3) ℝ),
        IsAlgorithm1Trajectory sevenStageWeights (rigidBodyB rigidBodyDiagInertiaInv) h
          rigidBodyWitnessW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1), μ_full k ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ (m : Fin N_steps) (i : Fin 7), μ_c m i ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ (m : Fin N_steps) (r : Fin 8), μ_r m r ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) rigidBodyWitnessW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (rigidBodyWitnessW0 ^ p).trace) ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ rigidBodyWitnessW0.toLin' ∧
          ‖μ_full k‖ ^ 2 = ‖rigidBodyWitnessW0‖ ^ 2) ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ rigidBodyWitnessW0) :=
  exists_rigidBody_witness_trajectory hN sum_sevenStageWeights

end RigidBodyTrajectories

/-! ### 2. Periodic Toda Lattice Multi-Step SDIRK Trajectories (`numerics.tex:53–100`) -/

section TodaTrajectories

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

/-- Continuous `ℝ`-linear periodic Toda Lax operator `W ↦ todaBOp W` on `Mₙ(ℝ)`. -/
noncomputable def todaBOpCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := todaBOp
      map_add' := fun A B ↦ by
        ext i j
        simp only [Matrix.add_apply, todaBOp_apply]
        split_ifs <;> ring
      map_smul' := fun r A ↦ by
        ext i j
        simp only [Matrix.smul_apply, todaBOp_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- Definitional unfolding of `todaBOpCLM`. -/
theorem todaBOpCLM_def (n : ℕ) :
    todaBOpCLM n =
      LinearMap.toContinuousLinearMap
        ({ toFun := todaBOp
           map_add' := fun A B ↦ by
             ext i j
             simp only [Matrix.add_apply, todaBOp_apply]
             split_ifs <;> ring
           map_smul' := fun r A ↦ by
             ext i j
             simp only [Matrix.smul_apply, todaBOp_apply, smul_eq_mul, RingHom.id_apply]
             split_ifs <;> ring } :
          Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Evaluation formula `todaBOpCLM n W = todaBOp W`. -/
@[simp, grind =]
theorem todaBOpCLM_apply (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) :
    todaBOpCLM n W = todaBOp W := by rfl

/-- Continuous `ℝ`-linear extended periodic Toda generator `W ↦ 4 • W + todaBOp W` on `gl(n, ℝ)`.
-/
noncomputable def todaExtendedBCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (4 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) + todaBOpCLM n

/-- Definitional unfolding of `todaExtendedBCLM`. -/
theorem todaExtendedBCLM_def (n : ℕ) :
    todaExtendedBCLM n =
      (4 : ℝ) • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) + todaBOpCLM n := by rfl

/-- Evaluation formula `todaExtendedBCLM n W = todaExtendedB W`. -/
@[simp, grind =]
theorem todaExtendedBCLM_apply (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) :
    todaExtendedBCLM n W = todaExtendedB W := by
  rw [todaExtendedBCLM_def, add_apply, smul_apply, ContinuousLinearMap.id_apply, todaBOpCLM_apply,
    todaExtendedB_def]

private def symmMatrixSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {W : Matrix (Fin n) (Fin n) ℝ | Wᵀ = W}
  zero_mem' := Matrix.transpose_zero
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ = A + B
    rw [Matrix.transpose_add, show Aᵀ = A from hA, show Bᵀ = B from hB]
  smul_mem' r {A} hA := by
    change (r • A)ᵀ = r • A
    rw [Matrix.transpose_smul, show Aᵀ = A from hA]

private lemma dScaledCayleyInv_neg_smul_transpose_of_skew_symm {n : ℕ}
    {B X : Matrix (Fin n) (Fin n) ℝ} (hB : Bᵀ = -B) (hX : Xᵀ = X) (τ : ℝ) :
    (dScaledCayleyInv (-τ • B) X)ᵀ = dScaledCayleyInv (-τ • B) X := by
  rw [dScaledCayleyInv_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_add,
    Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_smul,
    hB, hX, Matrix.mul_assoc]
  simp [sub_eq_add_neg]

private lemma mul_mul_transpose_of_skew_symm {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = -A) (hX : Xᵀ = X) : (A * X * A)ᵀ = A * X * A := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hA, hX]
  simp [Matrix.mul_assoc]

/-- Unconditional conservation of matrix similarity, characteristic polynomial, determinant, trace,
Casimir trace powers, kinetic energy `todaH`, spectra, eigenvalues, and (for symmetric initial
`L₀`) matrix symmetry and `todaHtildeRepaired` along any `todaBOp` trajectory whose stage points
are symmetric (`n ≥ 3`). -/
theorem toda_algorithm1Trajectory_conserves {N_steps s n : ℕ} {b : Fin s → ℝ} (hn : 3 ≤ n)
    {h : ℝ} {L₀ : Matrix (Fin n) (Fin n) ℝ}
    {μ_r : Fin N_steps → Fin (s + 1) → Matrix (Fin n) (Fin n) ℝ}
    {μ_c : Fin N_steps → Fin s → Matrix (Fin n) (Fin n) ℝ}
    {μ_full : Fin (N_steps + 1) → Matrix (Fin n) (Fin n) ℝ}
    (htraj : IsAlgorithm1Trajectory b
      (todaBOp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) h L₀ μ_r μ_c μ_full)
    (hsym_c : ∀ (m : Fin N_steps) (i : Fin s), (μ_c m i)ᵀ = μ_c m i)
    (k : Fin (N_steps + 1)) :
    IsSimilarTo (μ_full k) L₀ ∧
      (μ_full k).charpoly = L₀.charpoly ∧
      (μ_full k).det = L₀.det ∧
      (μ_full k).trace = L₀.trace ∧
      (∀ p : ℕ, ((μ_full k) ^ p).trace = (L₀ ^ p).trace) ∧
      todaH (μ_full k) = todaH L₀ ∧
      spectrum ℝ (μ_full k) = spectrum ℝ L₀ ∧
      spectrum ℝ (μ_full k).toLin' = spectrum ℝ L₀.toLin' ∧
      (∀ ν : ℝ, Module.End.HasEigenvalue (μ_full k).toLin' ν ↔
        Module.End.HasEigenvalue L₀.toLin' ν) ∧
      (L₀ᵀ = L₀ → (μ_full k)ᵀ = μ_full k ∧ todaHtildeRepaired (μ_full k) = todaHtildeRepaired L₀) :=
by
  have hB_so : ∀ (m : Fin N_steps) (i : Fin s),
      todaBOp (μ_c m i) ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ :=
    fun m i ↦ todaBOp_mem_so_of_symm hn (hsym_c m i)
  have hsub : ∀ (m : Fin N_steps) (i : Fin s),
      IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • todaBOp (μ_c m i))) := fun m i ↦ by
    rw [smul_smul]
    exact isUnit_one_sub_real_smul_of_mem_so (hB_so m i) (1 / 2 * (h * b i))
  have hadd : ∀ (m : Fin N_steps) (i : Fin s),
      IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • todaBOp (μ_c m i))) := fun m i ↦ by
    rw [smul_smul]
    exact isUnit_one_add_real_smul_of_mem_so (hB_so m i) (1 / 2 * (h * b i))
  have hsim := htraj.isSimilarTo hsub hadd k
  obtain ⟨hcp, hdet, htr, htrp, hsp, hsplin⟩ := htraj.isospectral_invariants hsub hadd k
  have htodaH : todaH (μ_full k) = todaH L₀ := by
    rw [todaH_def, todaH_def, ← pow_two, ← pow_two, htrp 2]
  refine ⟨hsim, hcp, hdet, htr, htrp, htodaH, hsp, hsplin,
    fun ν ↦ htraj.hasEigenvalue_toLin'_iff hsub hadd k ν, fun hL₀ ↦ ?_⟩
  obtain ⟨ht0, htsteps⟩ := isAlgorithm1Trajectory_iff.mp htraj
  have hfull_sym : ∀ j : Fin (N_steps + 1), (μ_full j)ᵀ = μ_full j := fun j ↦ by
    induction j using Fin.induction with
    | zero => rw [ht0]; exact hL₀
    | succ m ih =>
        obtain ⟨hstep, hlast⟩ := htsteps m
        rw [hlast]
        cases s with
        | zero =>
            have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
            rw [h0, (isMatrixLeapfrogStep_iff.mp hstep).1]; exact ih
        | succ s' =>
            have hstag := (isMatrixLeapfrogStep_iff_isStaggeredCayleyStep _ _ _ _ _ _).mp hstep
            have hsucc := ((isStaggeredCayleyStep_iff _ _ _ _ _ _).mp hstag).2 (Fin.last s')
            rw [← Fin.succ_last s', hsucc.2]
            exact dScaledCayleyInv_neg_smul_transpose_of_skew_symm
              (transpose_todaBOp_of_symm hn (hsym_c m (Fin.last s'))) (hsym_c m (Fin.last s'))
              (h * b (Fin.last s'))
  have hsym_k := hfull_sym k
  have hrep_k := (erratum6_toda_repaired_flow hn hsym_k).1
  have hrep_0 := (erratum6_toda_repaired_flow hn hL₀).1
  exact ⟨hsym_k, by rw [hrep_k, hrep_0, htodaH]⟩

/-- Local multi-step existence for the periodic Toda lattice (`n ≥ 3`) from symmetric `L₀`,
preserving matrix symmetry across all full, stage, and intermediate points, `todaBOp ∈ so(n)`,
Casimir invariants, `todaH`, `todaHtildeRepaired`, spectra, and 1-step non-stationarity. -/
theorem exists_toda_algorithm1Trajectory {N_steps s n : ℕ} (b : Fin s → ℝ) (hn : 3 ≤ n)
    {L₀ : Matrix (Fin n) (Fin n) ℝ} (hL₀ : L₀ᵀ = L₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin (s + 1) → Matrix (Fin n) (Fin n) ℝ)
        (μ_c : Fin N_steps → Fin s → Matrix (Fin n) (Fin n) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin n) (Fin n) ℝ),
        IsAlgorithm1Trajectory b
          (todaBOp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) h L₀ μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1), (μ_full k)ᵀ = μ_full k) ∧
        (∀ (m : Fin N_steps) (i : Fin s),
          (μ_c m i)ᵀ = μ_c m i ∧ todaBOp (μ_c m i) ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ) ∧
        (∀ (m : Fin N_steps) (r : Fin (s + 1)), (μ_r m r)ᵀ = μ_r m r) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) L₀ ∧
          (μ_full k).charpoly = L₀.charpoly ∧
          (μ_full k).det = L₀.det ∧
          (μ_full k).trace = L₀.trace ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (L₀ ^ p).trace) ∧
          todaH (μ_full k) = todaH L₀ ∧
          todaHtildeRepaired (μ_full k) = todaHtildeRepaired L₀ ∧
          spectrum ℝ (μ_full k) = spectrum ℝ L₀ ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ L₀.toLin' ∧
          (∀ ν : ℝ, Module.End.HasEigenvalue (μ_full k).toLin' ν ↔
            Module.End.HasEigenvalue L₀.toLin' ν)) ∧
        (∀ (hN : 0 < N_steps), (∑ i : Fin s, b i) ≠ 0 →
          ⁅todaBOp L₀, L₀⁆ ≠ 0 → h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ L₀) := by
  obtain ⟨δ, hδ, hstep⟩ :=
    exists_isAlgorithm1Trajectory_of_small_step (N_steps := N_steps) b (todaBOpCLM n) L₀
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  obtain ⟨μ_r, μ_c, μ_full, htraj_clm, _, hclosed, hne⟩ := hstep h hh
  have htraj : IsAlgorithm1Trajectory b
      (todaBOp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) h L₀ μ_r μ_c μ_full :=
    (isAlgorithm1Trajectory_congr_B (todaBOpCLM_apply n)).mp htraj_clm
  let C : Set (Matrix (Fin n) (Fin n) ℝ) := (symmMatrixSubmodule n : Set (Matrix (Fin n) (Fin n) ℝ))
  have hC_closed : IsClosed C := Submodule.isClosed_of_finiteDimensional (symmMatrixSubmodule n)
  have hΦ_C : ∀ τ μ_prev X, μ_prev ∈ C → X ∈ C →
      implicitStepFixedPointMap (todaBOpCLM n) τ μ_prev X ∈ C := fun τ μ_prev X hprev hX ↦ by
    change (implicitStepFixedPointMap (todaBOpCLM n) τ μ_prev X)ᵀ =
      implicitStepFixedPointMap (todaBOpCLM n) τ μ_prev X
    have hprev' : μ_prevᵀ = μ_prev := hprev
    have hX' : Xᵀ = X := hX
    have hB : (todaBOp X)ᵀ = -todaBOp X := transpose_todaBOp_of_symm hn hX'
    have hlie : (todaBOp X * X - X * todaBOp X)ᵀ = todaBOp X * X - X * todaBOp X :=
      transpose_bracket_todaBOp_of_symm hn hX'
    have hjord : (todaBOp X * X * todaBOp X)ᵀ = todaBOp X * X * todaBOp X :=
      mul_mul_transpose_of_skew_symm hB hX'
    rw [implicitStepFixedPointMap_def, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, todaBOpCLM_apply, hprev', hlie, hjord]
  have hupd_C : ∀ (τ : ℝ) X, X ∈ C → dScaledCayleyInv (-τ • todaBOpCLM n X) X ∈ C :=
    fun τ X hX ↦ by
      change (dScaledCayleyInv (-τ • todaBOpCLM n X) X)ᵀ = dScaledCayleyInv (-τ • todaBOpCLM n X) X
      rw [todaBOpCLM_apply]
      exact dScaledCayleyInv_neg_smul_transpose_of_skew_symm (transpose_todaBOp_of_symm hn hX) hX τ
  obtain ⟨hfull_sym, hc_sym, hr_sym⟩ := hclosed C hC_closed hL₀ hΦ_C hupd_C
  refine ⟨μ_r, μ_c, μ_full, htraj, hfull_sym,
    fun m i ↦ ⟨hc_sym m i, todaBOp_mem_so_of_symm hn (hc_sym m i)⟩, hr_sym, fun k ↦ ?_,
    fun hN hbsum hbr hh0 ↦ hne hN hbsum (by simpa only [todaBOpCLM_apply] using hbr) hh0⟩
  obtain ⟨hsim, hcp, hdet, htr, htrp, htH, hsp, hsplin, heig, hrep⟩ :=
    toda_algorithm1Trajectory_conserves hn htraj hc_sym k
  exact ⟨hsim, hcp, hdet, htr, htrp, htH, (hrep hL₀).2, hsp, hsplin, heig⟩

/-- Isospectral, Casimir, and `todaH` conservation along any extended periodic Toda trajectory on
`gl(n, ℝ)` with invertible stage Cayley factors. -/
theorem todaExtended_algorithm1Trajectory_conserves {N_steps s n : ℕ} {b : Fin s → ℝ} {h : ℝ}
    {W₀ : Matrix (Fin n) (Fin n) ℝ}
    {μ_r : Fin N_steps → Fin (s + 1) → Matrix (Fin n) (Fin n) ℝ}
    {μ_c : Fin N_steps → Fin s → Matrix (Fin n) (Fin n) ℝ}
    {μ_full : Fin (N_steps + 1) → Matrix (Fin n) (Fin n) ℝ}
    (htraj : IsAlgorithm1Trajectory b
      (todaExtendedB : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) h W₀ μ_r μ_c μ_full)
    (hsub : ∀ (m : Fin N_steps) (i : Fin s),
      IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • todaExtendedB (μ_c m i))))
    (hadd : ∀ (m : Fin N_steps) (i : Fin s),
      IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • todaExtendedB (μ_c m i))))
    (k : Fin (N_steps + 1)) :
    IsSimilarTo (μ_full k) W₀ ∧
      (μ_full k).charpoly = W₀.charpoly ∧
      (μ_full k).det = W₀.det ∧
      (μ_full k).trace = W₀.trace ∧
      (∀ p : ℕ, ((μ_full k) ^ p).trace = (W₀ ^ p).trace) ∧
      todaH (μ_full k) = todaH W₀ ∧
      spectrum ℝ (μ_full k) = spectrum ℝ W₀ ∧
      spectrum ℝ (μ_full k).toLin' = spectrum ℝ W₀.toLin' ∧
      (∀ ν : ℝ, Module.End.HasEigenvalue (μ_full k).toLin' ν ↔
        Module.End.HasEigenvalue W₀.toLin' ν) := by
  have hsim := htraj.isSimilarTo hsub hadd k
  obtain ⟨hcp, hdet, htr, htrp, hsp, hsplin⟩ := htraj.isospectral_invariants hsub hadd k
  have htodaH : todaH (μ_full k) = todaH W₀ := by
    rw [todaH_def, todaH_def, ← pow_two, ← pow_two, htrp 2]
  exact ⟨hsim, hcp, hdet, htr, htrp, htodaH, hsp, hsplin,
    fun ν ↦ htraj.hasEigenvalue_toLin'_iff hsub hadd k ν⟩

/-- Local multi-step existence, invertible stage Cayley factors, exact similarity/Casimir/`todaH`/
spectral conservation, and 1-step non-stationarity for the extended Toda flow `todaExtendedB` on
`gl(n, ℝ)`. -/
theorem exists_todaExtended_algorithm1Trajectory {N_steps s n : ℕ} (b : Fin s → ℝ)
    (W₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin (s + 1) → Matrix (Fin n) (Fin n) ℝ)
        (μ_c : Fin N_steps → Fin s → Matrix (Fin n) (Fin n) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin n) (Fin n) ℝ),
        IsAlgorithm1Trajectory b
          (todaExtendedB : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
          h W₀ μ_r μ_c μ_full ∧
        (∀ (m : Fin N_steps) (i : Fin s),
          IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • todaExtendedB (μ_c m i))) ∧
          IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • todaExtendedB (μ_c m i)))) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) W₀ ∧
          (μ_full k).charpoly = W₀.charpoly ∧
          (μ_full k).det = W₀.det ∧
          (μ_full k).trace = W₀.trace ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (W₀ ^ p).trace) ∧
          todaH (μ_full k) = todaH W₀ ∧
          spectrum ℝ (μ_full k) = spectrum ℝ W₀ ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ W₀.toLin' ∧
          (∀ ν : ℝ, Module.End.HasEigenvalue (μ_full k).toLin' ν ↔
            Module.End.HasEigenvalue W₀.toLin' ν)) ∧
        (∀ (hN : 0 < N_steps), (∑ i : Fin s, b i) ≠ 0 →
          ⁅todaBOp W₀, W₀⁆ ≠ 0 → h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ W₀) := by
  obtain ⟨δ, hδ, hstep⟩ :=
    exists_isAlgorithm1Trajectory_of_small_step (N_steps := N_steps) b (todaExtendedBCLM n) W₀
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  obtain ⟨μ_r, μ_c, μ_full, htraj_clm, hunits, _, hne⟩ := hstep h hh
  have htraj : IsAlgorithm1Trajectory b
      (todaExtendedB : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      h W₀ μ_r μ_c μ_full :=
    (isAlgorithm1Trajectory_congr_B (todaExtendedBCLM_apply n)).mp htraj_clm
  have hunits' : ∀ (m : Fin N_steps) (i : Fin s),
      IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • todaExtendedB (μ_c m i))) ∧
      IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • todaExtendedB (μ_c m i))) := fun m i ↦ by
    simpa only [todaExtendedBCLM_apply] using hunits m i
  refine ⟨μ_r, μ_c, μ_full, htraj, hunits',
    fun k ↦ todaExtended_algorithm1Trajectory_conserves htraj
      (fun m i ↦ (hunits' m i).1) (fun m i ↦ (hunits' m i).2) k,
    fun hN hbsum hbr hh0 ↦ ?_⟩
  exact hne hN hbsum (by simpa only [todaExtendedBCLM_apply, bracket_todaExtendedB_eq] using hbr)
    hh0

private lemma exists_toda_witness_trajectory {N_steps s : ℕ} (hN : 0 < N_steps) {b : Fin s → ℝ}
    (hb : (∑ i : Fin s, b i) = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin (s + 1) → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_c : Fin N_steps → Fin s → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 4) (Fin 4) ℝ),
        IsAlgorithm1Trajectory b
          (todaBOp : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
          h todaW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1), (μ_full k)ᵀ = μ_full k) ∧
        (∀ (m : Fin N_steps) (i : Fin s), (μ_c m i)ᵀ = μ_c m i) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) todaW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (todaW0 ^ p).trace) ∧
          todaH (μ_full k) = todaH todaW0 ∧
          todaHtildeRepaired (μ_full k) = todaHtildeRepaired todaW0 ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ todaW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ todaW0) := by
  obtain ⟨δ, hδ, hspec⟩ := exists_toda_algorithm1Trajectory (N_steps := N_steps) b
    (by decide : 3 ≤ 4) todaW0_transpose
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  obtain ⟨μ_r, μ_c, μ_full, htraj, hfull_sym, hc_sym, _, hcons, hne⟩ := hspec h hh
  refine ⟨μ_r, μ_c, μ_full, htraj, hfull_sym, fun m i ↦ (hc_sym m i).1, fun k ↦ ?_,
    fun hh0 ↦ hne hN (hb ▸ one_ne_zero) bracket_todaBOp_todaW0_ne_zero hh0⟩
  obtain ⟨hsim, _, _, _, htrp, htH, hrep, _, hsplin, _⟩ := hcons k
  exact ⟨hsim, htrp, htH, hrep, hsplin⟩

private lemma exists_todaExtended_witness_trajectory {N_steps s : ℕ} (hN : 0 < N_steps)
    {b : Fin s → ℝ} (hb : (∑ i : Fin s, b i) = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin (s + 1) → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_c : Fin N_steps → Fin s → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 4) (Fin 4) ℝ),
        IsAlgorithm1Trajectory b
          (todaExtendedB : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
          h todaW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) todaW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (todaW0 ^ p).trace) ∧
          todaH (μ_full k) = todaH todaW0 ∧
          todaH (μ_full k) = todaHtildeRepaired todaW0 ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ todaW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ todaW0) := by
  obtain ⟨δ, hδ, hspec⟩ := exists_todaExtended_algorithm1Trajectory (N_steps := N_steps) b todaW0
  have hrep0 : todaHtildeRepaired todaW0 = todaH todaW0 :=
    (erratum6_toda_repaired_flow (by decide : 3 ≤ 4) todaW0_transpose).1
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  obtain ⟨μ_r, μ_c, μ_full, htraj, _, hcons, hne⟩ := hspec h hh
  refine ⟨μ_r, μ_c, μ_full, htraj, fun k ↦ ?_,
    fun hh0 ↦ hne hN (hb ▸ one_ne_zero) bracket_todaBOp_todaW0_ne_zero hh0⟩
  obtain ⟨hsim, _, _, _, htrp, htH, _, hsplin, _⟩ := hcons k
  exact ⟨hsim, htrp, htH, htH.trans hrep0.symm, hsplin⟩

/-- Concrete non-stationary multi-step periodic Toda trajectory using the implicit midpoint rule at
`todaW0`. -/
theorem exists_toda_implicitMidpoint_trajectory {N_steps : ℕ} (hN : 0 < N_steps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_c : Fin N_steps → Fin 1 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 4) (Fin 4) ℝ),
        IsAlgorithm1Trajectory implicitMidpointTableau.weights
          (todaBOp : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
          h todaW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1), (μ_full k)ᵀ = μ_full k) ∧
        (∀ (m : Fin N_steps) (i : Fin 1), (μ_c m i)ᵀ = μ_c m i) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) todaW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (todaW0 ^ p).trace) ∧
          todaH (μ_full k) = todaH todaW0 ∧
          todaHtildeRepaired (μ_full k) = todaHtildeRepaired todaW0 ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ todaW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ todaW0) :=
  exists_toda_witness_trajectory hN implicitMidpoint_sdirk_summary.2.2.2.2.2.2

/-- Concrete non-stationary multi-step periodic Toda trajectory using `twoStageWeights α` (including
`α = 1 / 2`) at `todaW0`. -/
theorem exists_toda_twoStage_trajectory {N_steps : ℕ} (hN : 0 < N_steps) (α : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_c : Fin N_steps → Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 4) (Fin 4) ℝ),
        IsAlgorithm1Trajectory (twoStageWeights α)
          (todaBOp : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
          h todaW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1), (μ_full k)ᵀ = μ_full k) ∧
        (∀ (m : Fin N_steps) (i : Fin 2), (μ_c m i)ᵀ = μ_c m i) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) todaW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (todaW0 ^ p).trace) ∧
          todaH (μ_full k) = todaH todaW0 ∧
          todaHtildeRepaired (μ_full k) = todaHtildeRepaired todaW0 ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ todaW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ todaW0) :=
  exists_toda_witness_trajectory hN (sum_twoStageWeights α)

/-- Concrete non-stationary multi-step periodic Toda trajectory using Yoshida's 3-stage 4th-order
weights `yoshidaWeights` at `todaW0`. -/
theorem exists_toda_yoshida_trajectory {N_steps : ℕ} (hN : 0 < N_steps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_c : Fin N_steps → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 4) (Fin 4) ℝ),
        IsAlgorithm1Trajectory yoshidaWeights
          (todaBOp : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
          h todaW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1), (μ_full k)ᵀ = μ_full k) ∧
        (∀ (m : Fin N_steps) (i : Fin 3), (μ_c m i)ᵀ = μ_c m i) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) todaW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (todaW0 ^ p).trace) ∧
          todaH (μ_full k) = todaH todaW0 ∧
          todaHtildeRepaired (μ_full k) = todaHtildeRepaired todaW0 ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ todaW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ todaW0) :=
  exists_toda_witness_trajectory hN yoshidaSymplecticDIRK_summary.2.2.2.2.2.2.2.2.2

/-- Concrete non-stationary multi-step periodic Toda trajectory using the symmetric 7-stage
4th-order weights `sevenStageWeights` at `todaW0`. -/
theorem exists_toda_sevenStage_trajectory {N_steps : ℕ} (hN : 0 < N_steps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 8 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_c : Fin N_steps → Fin 7 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 4) (Fin 4) ℝ),
        IsAlgorithm1Trajectory sevenStageWeights
          (todaBOp : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
          h todaW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1), (μ_full k)ᵀ = μ_full k) ∧
        (∀ (m : Fin N_steps) (i : Fin 7), (μ_c m i)ᵀ = μ_c m i) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) todaW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (todaW0 ^ p).trace) ∧
          todaH (μ_full k) = todaH todaW0 ∧
          todaHtildeRepaired (μ_full k) = todaHtildeRepaired todaW0 ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ todaW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ todaW0) :=
  exists_toda_witness_trajectory hN sum_sevenStageWeights

/-- Concrete non-stationary multi-step extended Toda trajectory using the implicit midpoint rule at
`todaW0`. -/
theorem exists_todaExtended_implicitMidpoint_trajectory {N_steps : ℕ} (hN : 0 < N_steps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_c : Fin N_steps → Fin 1 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 4) (Fin 4) ℝ),
        IsAlgorithm1Trajectory implicitMidpointTableau.weights
          (todaExtendedB : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
          h todaW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) todaW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (todaW0 ^ p).trace) ∧
          todaH (μ_full k) = todaH todaW0 ∧
          todaH (μ_full k) = todaHtildeRepaired todaW0 ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ todaW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ todaW0) :=
  exists_todaExtended_witness_trajectory hN implicitMidpoint_sdirk_summary.2.2.2.2.2.2

/-- Concrete non-stationary multi-step extended Toda trajectory using `twoStageWeights α` (including
`α = 1 / 2`) at `todaW0`. -/
theorem exists_todaExtended_twoStage_trajectory {N_steps : ℕ} (hN : 0 < N_steps) (α : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_c : Fin N_steps → Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 4) (Fin 4) ℝ),
        IsAlgorithm1Trajectory (twoStageWeights α)
          (todaExtendedB : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
          h todaW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) todaW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (todaW0 ^ p).trace) ∧
          todaH (μ_full k) = todaH todaW0 ∧
          todaH (μ_full k) = todaHtildeRepaired todaW0 ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ todaW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ todaW0) :=
  exists_todaExtended_witness_trajectory hN (sum_twoStageWeights α)

/-- Concrete non-stationary multi-step extended Toda trajectory using `yoshidaWeights` at `todaW0`.
-/
theorem exists_todaExtended_yoshida_trajectory {N_steps : ℕ} (hN : 0 < N_steps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_c : Fin N_steps → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 4) (Fin 4) ℝ),
        IsAlgorithm1Trajectory yoshidaWeights
          (todaExtendedB : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
          h todaW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) todaW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (todaW0 ^ p).trace) ∧
          todaH (μ_full k) = todaH todaW0 ∧
          todaH (μ_full k) = todaHtildeRepaired todaW0 ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ todaW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ todaW0) :=
  exists_todaExtended_witness_trajectory hN yoshidaSymplecticDIRK_summary.2.2.2.2.2.2.2.2.2

/-- Concrete non-stationary multi-step extended Toda trajectory using `sevenStageWeights` at
`todaW0`. -/
theorem exists_todaExtended_sevenStage_trajectory {N_steps : ℕ} (hN : 0 < N_steps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 8 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_c : Fin N_steps → Fin 7 → Matrix (Fin 4) (Fin 4) ℝ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 4) (Fin 4) ℝ),
        IsAlgorithm1Trajectory sevenStageWeights
          (todaExtendedB : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ)
          h todaW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) todaW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (todaW0 ^ p).trace) ∧
          todaH (μ_full k) = todaH todaW0 ∧
          todaH (μ_full k) = todaHtildeRepaired todaW0 ∧
          spectrum ℝ (μ_full k).toLin' = spectrum ℝ todaW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ todaW0) :=
  exists_todaExtended_witness_trajectory hN sum_sevenStageWeights

end TodaTrajectories

/-! ### 3. Barotropic Vorticity Matrix Model Multi-Step Trajectories (`numerics.tex:102–144`) -/

section BarotropicTrajectories

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

/-- Continuous `ℝ`-linear barotropic vorticity stream-function generator `W ↦ barotropicB N W` on
`M_N(ℂ)`. -/
noncomputable def barotropicBCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  ((N : ℝ) ^ (3 / 2 : ℝ)) • hoppeLaplacianInvCLM N

/-- Definitional unfolding of `barotropicBCLM`. -/
theorem barotropicBCLM_def (N : ℕ) :
    barotropicBCLM N = ((N : ℝ) ^ (3 / 2 : ℝ)) • hoppeLaplacianInvCLM N := by rfl

/-- Evaluation formula `barotropicBCLM N W = barotropicB N W`. -/
@[simp, grind =]
theorem barotropicBCLM_apply (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    barotropicBCLM N W = barotropicB N W := by
  rw [barotropicBCLM_def, smul_apply, barotropicB_def]

/-- Unconditional conservation of matrix similarity, characteristic polynomial, determinant, trace,
Casimir trace powers, discrete enstrophy `tr(W^2)`, complex spectra, eigenvalues, `su(N)`, and
`sl(N, ℂ)` along any barotropic vorticity `IsAlgorithm1Trajectory`. -/
theorem barotropic_algorithm1Trajectory_conserves {N_steps s N : ℕ} {b : Fin s → ℝ} {h : ℝ}
    {W₀ : Matrix (Fin N) (Fin N) ℂ}
    {μ_r : Fin N_steps → Fin (s + 1) → Matrix (Fin N) (Fin N) ℂ}
    {μ_c : Fin N_steps → Fin s → Matrix (Fin N) (Fin N) ℂ}
    {μ_full : Fin (N_steps + 1) → Matrix (Fin N) (Fin N) ℂ}
    (htraj : IsAlgorithm1Trajectory b (barotropicB N) h W₀ μ_r μ_c μ_full)
    (k : Fin (N_steps + 1)) :
    IsSimilarTo (μ_full k) W₀ ∧
      (μ_full k).charpoly = W₀.charpoly ∧
      (μ_full k).det = W₀.det ∧
      (μ_full k).trace = W₀.trace ∧
      (∀ p : ℕ, ((μ_full k) ^ p).trace = (W₀ ^ p).trace) ∧
      (μ_full k * μ_full k).trace = (W₀ * W₀).trace ∧
      spectrum ℂ (μ_full k) = spectrum ℂ W₀ ∧
      spectrum ℂ (μ_full k).toLin' = spectrum ℂ W₀.toLin' ∧
      (∀ ν : ℂ, Module.End.HasEigenvalue (μ_full k).toLin' ν ↔
        Module.End.HasEigenvalue W₀.toLin' ν) ∧
      (W₀ ∈ LieAlgebra.Unitary.su (Fin N) → μ_full k ∈ LieAlgebra.Unitary.su (Fin N)) ∧
      (W₀ ∈ LieAlgebra.SpecialLinear.sl (Fin N) ℂ →
        μ_full k ∈ LieAlgebra.SpecialLinear.sl (Fin N) ℂ) := by
  have hB_skew : ∀ (m : Fin N_steps) (i : Fin s),
      (barotropicB N (μ_c m i))ᴴ = -barotropicB N (μ_c m i) :=
    fun m i ↦ LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su (barotropicB_mem_su N (μ_c m i))
  have hsub : ∀ (m : Fin N_steps) (i : Fin s),
      IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • barotropicB N (μ_c m i))) := fun m i ↦ by
    rw [smul_smul]
    exact isUnit_one_sub_real_smul_of_skewHermitian (hB_skew m i) (1 / 2 * (h * b i))
  have hadd : ∀ (m : Fin N_steps) (i : Fin s),
      IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • barotropicB N (μ_c m i))) := fun m i ↦ by
    rw [smul_smul]
    exact isUnit_one_add_real_smul_of_skewHermitian (hB_skew m i) (1 / 2 * (h * b i))
  have hsim := htraj.isSimilarTo hsub hadd k
  obtain ⟨hcp, hdet, htr, htrp, hsp, hsplin⟩ := htraj.isospectral_invariants hsub hadd k
  have henst : (μ_full k * μ_full k).trace = (W₀ * W₀).trace := by
    rw [← pow_two, ← pow_two, htrp 2]
  refine ⟨hsim, hcp, hdet, htr, htrp, henst, hsp, hsplin,
    fun ν ↦ htraj.hasEigenvalue_toLin'_iff hsub hadd k ν, fun hW₀ ↦ ?_, fun hW₀ ↦ ?_⟩
  · have hskew_k : (μ_full k)ᴴ = -μ_full k :=
      (htraj.isSimilarTo_of_skewHermitian hB_skew k).2
        (LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hW₀)
    have htr0 : (μ_full k).trace = 0 :=
      htr.trans (LieAlgebra.Unitary.trace_eq_zero_of_mem_su hW₀)
    exact LieAlgebra.Unitary.mem_su.mpr ⟨hskew_k, htr0⟩
  · change (μ_full k).trace = 0
    have htr0 : W₀.trace = 0 := hW₀
    exact htr.trans htr0

/-- Local multi-step existence for the barotropic vorticity matrix model from `W₀ ∈ su(N)`,
preserving `su(N)` and `sl(N, ℂ)` at all full and intermediate points, `u(N)` at all stage points,
all isospectral, Casimir, and discrete enstrophy invariants, and 1-step non-stationarity. -/
theorem exists_barotropic_algorithm1Trajectory {N_steps s N : ℕ} (b : Fin s → ℝ)
    {W₀ : Matrix (Fin N) (Fin N) ℂ} (hW₀ : W₀ ∈ LieAlgebra.Unitary.su (Fin N)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin (s + 1) → Matrix (Fin N) (Fin N) ℂ)
        (μ_c : Fin N_steps → Fin s → Matrix (Fin N) (Fin N) ℂ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin N) (Fin N) ℂ),
        IsAlgorithm1Trajectory b (barotropicB N) h W₀ μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1),
          μ_full k ∈ LieAlgebra.Unitary.su (Fin N) ∧
          μ_full k ∈ LieAlgebra.SpecialLinear.sl (Fin N) ℂ) ∧
        (∀ (m : Fin N_steps) (r : Fin (s + 1)),
          μ_r m r ∈ LieAlgebra.Unitary.su (Fin N) ∧
          μ_r m r ∈ LieAlgebra.SpecialLinear.sl (Fin N) ℂ) ∧
        (∀ (m : Fin N_steps) (i : Fin s), μ_c m i ∈ LieAlgebra.Unitary.u (Fin N)) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) W₀ ∧
          (μ_full k).charpoly = W₀.charpoly ∧
          (μ_full k).det = W₀.det ∧
          (μ_full k).trace = W₀.trace ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (W₀ ^ p).trace) ∧
          (μ_full k * μ_full k).trace = (W₀ * W₀).trace ∧
          spectrum ℂ (μ_full k) = spectrum ℂ W₀ ∧
          spectrum ℂ (μ_full k).toLin' = spectrum ℂ W₀.toLin' ∧
          (∀ ν : ℂ, Module.End.HasEigenvalue (μ_full k).toLin' ν ↔
            Module.End.HasEigenvalue W₀.toLin' ν)) ∧
        (∀ (hN : 0 < N_steps), (∑ i : Fin s, b i) ≠ 0 →
          ⁅barotropicB N W₀, W₀⁆ ≠ 0 → h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ W₀) := by
  obtain ⟨δ, hδ, hstep⟩ :=
    exists_isAlgorithm1Trajectory_of_small_step (N_steps := N_steps) b (barotropicBCLM N) W₀
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  obtain ⟨μ_r, μ_c, μ_full, htraj_clm, _, hclosed, hne⟩ := hstep h hh
  have htraj : IsAlgorithm1Trajectory b (barotropicB N) h W₀ μ_r μ_c μ_full :=
    (isAlgorithm1Trajectory_congr_B (barotropicBCLM_apply N)).mp htraj_clm
  let C : Set (Matrix (Fin N) (Fin N) ℂ) :=
    (LieAlgebra.Unitary.u (Fin N) : Set (Matrix (Fin N) (Fin N) ℂ))
  have hC_closed : IsClosed C :=
    Submodule.isClosed_of_finiteDimensional (LieAlgebra.Unitary.u (Fin N)).toSubmodule
  have hW₀_u : W₀ ∈ C := LieAlgebra.Unitary.su_le_u (Fin N) hW₀
  have hΦ_C : ∀ τ μ_prev X, μ_prev ∈ C → X ∈ C →
      implicitStepFixedPointMap (barotropicBCLM N) τ μ_prev X ∈ C := fun τ μ_prev X hprev hX ↦ by
    have hB : barotropicBCLM N X ∈ LieAlgebra.Unitary.u (Fin N) := by
      rw [barotropicBCLM_apply]
      exact LieAlgebra.Unitary.su_le_u (Fin N) (barotropicB_mem_su N X)
    have hlie : barotropicBCLM N X * X - X * barotropicBCLM N X ∈ LieAlgebra.Unitary.u (Fin N) :=
      (LieAlgebra.Unitary.u (Fin N)).lie_mem hB hX
    have hjord : barotropicBCLM N X * X * barotropicBCLM N X ∈ LieAlgebra.Unitary.u (Fin N) := by
      rw [LieAlgebra.Unitary.mem_u]
      exact mul_mul_conjTranspose_neg_of_skew
        (LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hB)
        (LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hX)
    rw [implicitStepFixedPointMap_def]
    exact (LieAlgebra.Unitary.u (Fin N)).add_mem
      ((LieAlgebra.Unitary.u (Fin N)).add_mem hprev
        ((LieAlgebra.Unitary.u (Fin N)).smul_mem _ hlie))
      ((LieAlgebra.Unitary.u (Fin N)).smul_mem _ hjord)
  have hupd_C : ∀ (τ : ℝ) X, X ∈ C →
      dScaledCayleyInv (-τ • barotropicBCLM N X) X ∈ C := fun τ X hX ↦ by
    change dScaledCayleyInv (-τ • barotropicBCLM N X) X ∈ LieAlgebra.Unitary.u (Fin N)
    rw [← mem_quadraticLieSubalgebra_one_iff_u]
    have hB : barotropicBCLM N X ∈ quadraticLieSubalgebra (1 : Matrix (Fin N) (Fin N) ℂ) := by
      rw [mem_quadraticLieSubalgebra_one_iff_u, barotropicBCLM_apply]
      exact LieAlgebra.Unitary.su_le_u (Fin N) (barotropicB_mem_su N X)
    exact dScaledCayleyInv_mem_quadraticLieSubalgebra
      ((quadraticLieSubalgebra _).smul_mem (-τ) hB)
      (mem_quadraticLieSubalgebra_one_iff_u.mpr hX)
  obtain ⟨_, hc_u, hr_u⟩ := hclosed C hC_closed hW₀_u hΦ_C hupd_C
  have hW₀_sl : W₀ ∈ LieAlgebra.SpecialLinear.sl (Fin N) ℂ :=
    LieAlgebra.Unitary.trace_eq_zero_of_mem_su hW₀
  have hB_skew : ∀ (m : Fin N_steps) (i : Fin s),
      (barotropicB N (μ_c m i))ᴴ = -barotropicB N (μ_c m i) :=
    fun m i ↦ LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su (barotropicB_mem_su N (μ_c m i))
  have hsub : ∀ (m : Fin N_steps) (i : Fin s),
      IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • barotropicB N (μ_c m i))) := fun m i ↦ by
    rw [smul_smul]
    exact isUnit_one_sub_real_smul_of_skewHermitian (hB_skew m i) (1 / 2 * (h * b i))
  have hadd : ∀ (m : Fin N_steps) (i : Fin s),
      IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • barotropicB N (μ_c m i))) := fun m i ↦ by
    rw [smul_smul]
    exact isUnit_one_add_real_smul_of_skewHermitian (hB_skew m i) (1 / 2 * (h * b i))
  have hr_su : ∀ (m : Fin N_steps) (r : Fin (s + 1)),
      μ_r m r ∈ LieAlgebra.Unitary.su (Fin N) ∧
      μ_r m r ∈ LieAlgebra.SpecialLinear.sl (Fin N) ℂ := fun m r ↦ by
    have hstag := (isMatrixLeapfrogStep_iff_isStaggeredCayleyStep _ _ _ _ _ _).mp
      ((isAlgorithm1Trajectory_iff.mp htraj).2 m).1
    have hsim_r : IsSimilarTo (μ_r m r) W₀ :=
      isSimilarTo_trans (hstag.isSimilarTo_interm (hsub m) (hadd m) r)
        (barotropic_algorithm1Trajectory_conserves htraj m.castSucc).1
    have htr_r : (μ_r m r).trace = 0 :=
      hsim_r.trace_eq.trans (LieAlgebra.Unitary.trace_eq_zero_of_mem_su hW₀)
    exact ⟨LieAlgebra.Unitary.mem_su_iff_mem_u_and_trace_eq_zero.mpr ⟨hr_u m r, htr_r⟩, htr_r⟩
  refine ⟨μ_r, μ_c, μ_full, htraj,
    fun k ↦ ⟨(barotropic_algorithm1Trajectory_conserves htraj k).2.2.2.2.2.2.2.2.2.1 hW₀,
      (barotropic_algorithm1Trajectory_conserves htraj k).2.2.2.2.2.2.2.2.2.2 hW₀_sl⟩,
    hr_su, hc_u, fun k ↦ ?_,
    fun hN hbsum hbr hh0 ↦ hne hN hbsum (by simpa only [barotropicBCLM_apply] using hbr) hh0⟩
  obtain ⟨hsim, hcp, hdet, htr, htrp, henst, hsp, hsplin, heig, _⟩ :=
    barotropic_algorithm1Trajectory_conserves htraj k
  exact ⟨hsim, hcp, hdet, htr, htrp, henst, hsp, hsplin, heig⟩

private lemma exists_barotropic_witness_trajectory {N_steps s : ℕ} (hN : 0 < N_steps)
    {b : Fin s → ℝ} (hb : (∑ i : Fin s, b i) = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin (s + 1) → Matrix (Fin 3) (Fin 3) ℂ)
        (μ_c : Fin N_steps → Fin s → Matrix (Fin 3) (Fin 3) ℂ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 3) (Fin 3) ℂ),
        IsAlgorithm1Trajectory b (barotropicB 3) h barotropicWitnessW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1),
          μ_full k ∈ LieAlgebra.Unitary.su (Fin 3) ∧
          μ_full k ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℂ) ∧
        (∀ (m : Fin N_steps) (r : Fin (s + 1)),
          μ_r m r ∈ LieAlgebra.Unitary.su (Fin 3) ∧
          μ_r m r ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℂ) ∧
        (∀ (m : Fin N_steps) (i : Fin s), μ_c m i ∈ LieAlgebra.Unitary.u (Fin 3)) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) barotropicWitnessW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (barotropicWitnessW0 ^ p).trace) ∧
          (μ_full k * μ_full k).trace = (barotropicWitnessW0 * barotropicWitnessW0).trace ∧
          spectrum ℂ (μ_full k).toLin' = spectrum ℂ barotropicWitnessW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ barotropicWitnessW0) := by
  obtain ⟨δ, hδ, hspec⟩ := exists_barotropic_algorithm1Trajectory (N_steps := N_steps) b
    barotropicWitness_nontrivial.1
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  obtain ⟨μ_r, μ_c, μ_full, htraj, hfull_su, hr_su, hc_u, hcons, hne⟩ := hspec h hh
  refine ⟨μ_r, μ_c, μ_full, htraj, hfull_su, hr_su, hc_u, fun k ↦ ?_,
    fun hh0 ↦ hne hN (hb ▸ one_ne_zero) barotropicWitness_nontrivial.2.2.1 hh0⟩
  obtain ⟨hsim, _, _, _, htrp, henst, _, hsplin, _⟩ := hcons k
  exact ⟨hsim, htrp, henst, hsplin⟩

/-- Concrete non-stationary multi-step barotropic vorticity trajectory using the implicit midpoint
rule at `N = 3` and `barotropicWitnessW0`. -/
theorem exists_barotropic_implicitMidpoint_trajectory {N_steps : ℕ} (hN : 0 < N_steps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 2 → Matrix (Fin 3) (Fin 3) ℂ)
        (μ_c : Fin N_steps → Fin 1 → Matrix (Fin 3) (Fin 3) ℂ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 3) (Fin 3) ℂ),
        IsAlgorithm1Trajectory implicitMidpointTableau.weights (barotropicB 3) h
          barotropicWitnessW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1),
          μ_full k ∈ LieAlgebra.Unitary.su (Fin 3) ∧
          μ_full k ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℂ) ∧
        (∀ (m : Fin N_steps) (r : Fin 2),
          μ_r m r ∈ LieAlgebra.Unitary.su (Fin 3) ∧
          μ_r m r ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℂ) ∧
        (∀ (m : Fin N_steps) (i : Fin 1), μ_c m i ∈ LieAlgebra.Unitary.u (Fin 3)) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) barotropicWitnessW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (barotropicWitnessW0 ^ p).trace) ∧
          (μ_full k * μ_full k).trace = (barotropicWitnessW0 * barotropicWitnessW0).trace ∧
          spectrum ℂ (μ_full k).toLin' = spectrum ℂ barotropicWitnessW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ barotropicWitnessW0) :=
  exists_barotropic_witness_trajectory hN implicitMidpoint_sdirk_summary.2.2.2.2.2.2

/-- Concrete non-stationary multi-step barotropic vorticity trajectory using `twoStageWeights α`
(including `α = 1 / 2`) at `N = 3` and `barotropicWitnessW0`. -/
theorem exists_barotropic_twoStage_trajectory {N_steps : ℕ} (hN : 0 < N_steps) (α : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
        (μ_c : Fin N_steps → Fin 2 → Matrix (Fin 3) (Fin 3) ℂ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 3) (Fin 3) ℂ),
        IsAlgorithm1Trajectory (twoStageWeights α) (barotropicB 3) h
          barotropicWitnessW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1),
          μ_full k ∈ LieAlgebra.Unitary.su (Fin 3) ∧
          μ_full k ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℂ) ∧
        (∀ (m : Fin N_steps) (r : Fin 3),
          μ_r m r ∈ LieAlgebra.Unitary.su (Fin 3) ∧
          μ_r m r ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℂ) ∧
        (∀ (m : Fin N_steps) (i : Fin 2), μ_c m i ∈ LieAlgebra.Unitary.u (Fin 3)) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) barotropicWitnessW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (barotropicWitnessW0 ^ p).trace) ∧
          (μ_full k * μ_full k).trace = (barotropicWitnessW0 * barotropicWitnessW0).trace ∧
          spectrum ℂ (μ_full k).toLin' = spectrum ℂ barotropicWitnessW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ barotropicWitnessW0) :=
  exists_barotropic_witness_trajectory hN (sum_twoStageWeights α)

/-- Concrete non-stationary multi-step barotropic vorticity trajectory using `yoshidaWeights` at
`N = 3` and `barotropicWitnessW0`. -/
theorem exists_barotropic_yoshida_trajectory {N_steps : ℕ} (hN : 0 < N_steps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ)
        (μ_c : Fin N_steps → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 3) (Fin 3) ℂ),
        IsAlgorithm1Trajectory yoshidaWeights (barotropicB 3) h
          barotropicWitnessW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1),
          μ_full k ∈ LieAlgebra.Unitary.su (Fin 3) ∧
          μ_full k ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℂ) ∧
        (∀ (m : Fin N_steps) (r : Fin 4),
          μ_r m r ∈ LieAlgebra.Unitary.su (Fin 3) ∧
          μ_r m r ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℂ) ∧
        (∀ (m : Fin N_steps) (i : Fin 3), μ_c m i ∈ LieAlgebra.Unitary.u (Fin 3)) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) barotropicWitnessW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (barotropicWitnessW0 ^ p).trace) ∧
          (μ_full k * μ_full k).trace = (barotropicWitnessW0 * barotropicWitnessW0).trace ∧
          spectrum ℂ (μ_full k).toLin' = spectrum ℂ barotropicWitnessW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ barotropicWitnessW0) :=
  exists_barotropic_witness_trajectory hN yoshidaSymplecticDIRK_summary.2.2.2.2.2.2.2.2.2

/-- Concrete non-stationary multi-step barotropic vorticity trajectory using `sevenStageWeights` at
`N = 3` and `barotropicWitnessW0`. -/
theorem exists_barotropic_sevenStage_trajectory {N_steps : ℕ} (hN : 0 < N_steps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin 8 → Matrix (Fin 3) (Fin 3) ℂ)
        (μ_c : Fin N_steps → Fin 7 → Matrix (Fin 3) (Fin 3) ℂ)
        (μ_full : Fin (N_steps + 1) → Matrix (Fin 3) (Fin 3) ℂ),
        IsAlgorithm1Trajectory sevenStageWeights (barotropicB 3) h
          barotropicWitnessW0 μ_r μ_c μ_full ∧
        (∀ k : Fin (N_steps + 1),
          μ_full k ∈ LieAlgebra.Unitary.su (Fin 3) ∧
          μ_full k ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℂ) ∧
        (∀ (m : Fin N_steps) (r : Fin 8),
          μ_r m r ∈ LieAlgebra.Unitary.su (Fin 3) ∧
          μ_r m r ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℂ) ∧
        (∀ (m : Fin N_steps) (i : Fin 7), μ_c m i ∈ LieAlgebra.Unitary.u (Fin 3)) ∧
        (∀ k : Fin (N_steps + 1),
          IsSimilarTo (μ_full k) barotropicWitnessW0 ∧
          (∀ p : ℕ, ((μ_full k) ^ p).trace = (barotropicWitnessW0 ^ p).trace) ∧
          (μ_full k * μ_full k).trace = (barotropicWitnessW0 * barotropicWitnessW0).trace ∧
          spectrum ℂ (μ_full k).toLin' = spectrum ℂ barotropicWitnessW0.toLin') ∧
        (h ≠ 0 → μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ barotropicWitnessW0) :=
  exists_barotropic_witness_trajectory hN sum_sevenStageWeights

end BarotropicTrajectories

end Papers.arxiv_2112_13721

end
