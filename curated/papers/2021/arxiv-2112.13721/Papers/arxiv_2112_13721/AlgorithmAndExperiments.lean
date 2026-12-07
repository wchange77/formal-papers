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

public import PaperLib.NumericalAnalysis.TimeIntegration.SymplecticDIRK
public import Papers.arxiv_2112_13721.BarotropicVorticity
public import Papers.arxiv_2112_13721.CayleySDIRK
public import Papers.arxiv_2112_13721.ErrataAlgebraic
public import Papers.arxiv_2112_13721.RigidBody
public import Papers.arxiv_2112_13721.TodaLattice
public import Papers.arxiv_2112_13721.VariationalComparison

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Isospectral SDIRK Algorithm & Local Nonlinear Stage Solvability (`arXiv:2112.13721`, §5.1)

Formalization of Section 5.1, Algorithm 1 (`\label{alg:isospectral_sdirk}`), and local
implicit-step contraction solvability (`numerics.tex`,
`rk_cayley.tex:133`) under **standard Lean axioms**:

1. **Explicit matrix leapfrog equations & Algorithm 1**: `IsMatrixLeapfrogStep` and
   `IsAlgorithm1Trajectory`, three-way equivalence with `IsStaggeredCayleyStep` and Section 4's
   discrete Euler--Poincar\'e equations, exact matrix similarity (`IsSimilarTo`), spectral and
   Casimir conservation, `quadraticLieSubalgebra` invariance, and unconditional skew-Hermitian
   conservation.
2. **Local nonlinear stage solvability**: polynomial fixed-point reformulation
   `implicitStepFixedPointMap` of the implicit Cayley stage equation without matrix inverses,
   Banach contraction existence and uniqueness on Frobenius closed balls (`rk_cayley.tex:133`),
   closed-subspace invariance (`quadraticLieSubalgebra` and arbitrary invariant closed sets),
   uniform multi-step `IsAlgorithm1Trajectory` existence with 1-step non-stationarity, and exact
   discrete Lax stage increments.

Concrete SDIRK Butcher tableaux and §§5.2--5.4 benchmark trajectories are formalized in sibling
modules `SDIRKTableaux.lean` and `BenchmarkTrajectories.lean`.

## Main declarations

* **Matrix leapfrog & Algorithm 1**: `IsMatrixLeapfrogStep`, `isMatrixLeapfrogStep_def`,
  `isMatrixLeapfrogStep_iff`, `isMatrixLeapfrogStep_iff_isStaggeredCayleyStep`,
  `isMatrixLeapfrogTrajectory_iff_discreteEP`, `IsMatrixLeapfrogStep.interm_succ_sub_castSucc`,
  `IsMatrixLeapfrogStep.last_sub_first_eq_sum_lie`, `IsAlgorithm1Trajectory`,
  `isAlgorithm1Trajectory_def`, `isAlgorithm1Trajectory_iff`,
  `IsAlgorithm1Trajectory.isMacroContinuous`, `IsAlgorithm1Trajectory.isSimilarTo`,
  `IsAlgorithm1Trajectory.isospectral_invariants`,
  `IsAlgorithm1Trajectory.hasEigenvalue_toLin'_iff`,
  `IsAlgorithm1Trajectory.mem_quadraticLieSubalgebra`,
  `IsAlgorithm1Trajectory.isSimilarTo_of_skewHermitian`.
* **Local nonlinear solve & multi-step existence**: `implicitStepFixedPointMap`,
  `implicitStepFixedPointMap_def`, `dScaledCayleyInv_eq_iff_implicitStepFixedPointMap`,
  `implicitStepBound`, `implicitStepBound_def`, `implicitStepBound_pos`,
  `existsUnique_implicitStep_of_abs_le`, `exists_isMatrixLeapfrogStep_of_small_step`,
  `exists_isAlgorithm1Trajectory_of_small_step`.

## Source correspondence

* `numerics.tex`: lines 9--24 (`eq:algorithm_matrix`),
  lines 146--162 (`alg:isospectral_sdirk`).
* `rk_cayley.tex`: line 133 (Viviani Lemma 3 local solvability for
  sufficiently small step size $h$).

## Formalization notes

* `numerics.tex:156` (Erratum 3): Algorithm 1 line 6 states the nonlinear implicit solve without
  a step-size restriction; on general non-compact groups large steps can fail to have solutions
  (`ErrataAlgebraic.erratum3_implicit_step_no_solution`), whereas
  `existsUnique_implicitStep_of_abs_le` and `exists_isAlgorithm1Trajectory_of_small_step`
  establish local existence and uniqueness for sufficiently small $|h|$ (`rk_cayley.tex:133`).
-/

public section

namespace Papers.arxiv_2112_13721

open ButcherTableau Filter Matrix Topology
open scoped Matrix Matrix.Norms.Frobenius

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Explicit Matrix Leapfrog Form and Algorithm 1 -/

section MatrixLeapfrogAndAlgorithm1

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Explicit matrix leapfrog equations coupling intermediate momenta `μ_r` and stage momenta `μ_c`
across an `s`-stage SDIRK step with weights `b`, generator `B`, and step size `h`. -/
def IsMatrixLeapfrogStep {s : ℕ} (b : Fin s → ℝ) (B : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ)
    (μ₀ : Matrix n n 𝕜) (μ_r : Fin (s + 1) → Matrix n n 𝕜) (μ_c : Fin s → Matrix n n 𝕜) :
    Prop :=
  μ_r 0 = μ₀ ∧ ∀ i : Fin s,
    μ_r i.castSucc =
      (1 - ((h * b i) / 2 : ℝ) • B (μ_c i)) * μ_c i * (1 + ((h * b i) / 2 : ℝ) • B (μ_c i)) ∧
    μ_r i.succ =
      (1 + ((h * b i) / 2 : ℝ) • B (μ_c i)) * μ_c i * (1 - ((h * b i) / 2 : ℝ) • B (μ_c i))

/-- Definitional unfolding of `IsMatrixLeapfrogStep`. -/
theorem isMatrixLeapfrogStep_def {s : ℕ} (b : Fin s → ℝ) (B : Matrix n n 𝕜 → Matrix n n 𝕜)
    (h : ℝ) (μ₀ : Matrix n n 𝕜) (μ_r : Fin (s + 1) → Matrix n n 𝕜)
    (μ_c : Fin s → Matrix n n 𝕜) :
    IsMatrixLeapfrogStep b B h μ₀ μ_r μ_c =
      (μ_r 0 = μ₀ ∧ ∀ i : Fin s,
        μ_r i.castSucc =
          (1 - ((h * b i) / 2 : ℝ) • B (μ_c i)) * μ_c i *
            (1 + ((h * b i) / 2 : ℝ) • B (μ_c i)) ∧
        μ_r i.succ =
          (1 + ((h * b i) / 2 : ℝ) • B (μ_c i)) * μ_c i *
            (1 - ((h * b i) / 2 : ℝ) • B (μ_c i))) := by rfl

/-- Characterization of `IsMatrixLeapfrogStep`. -/
@[simp, grind =]
theorem isMatrixLeapfrogStep_iff {s : ℕ} {b : Fin s → ℝ} {B : Matrix n n 𝕜 → Matrix n n 𝕜}
    {h : ℝ} {μ₀ : Matrix n n 𝕜} {μ_r : Fin (s + 1) → Matrix n n 𝕜}
    {μ_c : Fin s → Matrix n n 𝕜} :
    IsMatrixLeapfrogStep b B h μ₀ μ_r μ_c ↔
      μ_r 0 = μ₀ ∧ ∀ i : Fin s,
        μ_r i.castSucc =
          (1 - ((h * b i) / 2 : ℝ) • B (μ_c i)) * μ_c i *
            (1 + ((h * b i) / 2 : ℝ) • B (μ_c i)) ∧
        μ_r i.succ =
          (1 + ((h * b i) / 2 : ℝ) • B (μ_c i)) * μ_c i *
            (1 - ((h * b i) / 2 : ℝ) • B (μ_c i)) := by rfl

private lemma dScaledCayleyInv_pos_smul_eq (τ : ℝ) (A X : Matrix n n 𝕜) :
    dScaledCayleyInv (τ • A) X =
      (1 - (τ / 2 : ℝ) • A) * X * (1 + (τ / 2 : ℝ) • A) := by
  have h1 : (1 / 2 : ℝ) • (τ • A) = (τ / 2 : ℝ) • A := by rw [smul_smul]; congr 1; ring
  rw [Matrix.dScaledCayleyInv_def, h1]

private lemma dScaledCayleyInv_neg_smul_eq (τ : ℝ) (A X : Matrix n n 𝕜) :
    dScaledCayleyInv (-τ • A) X =
      (1 + (τ / 2 : ℝ) • A) * X * (1 - (τ / 2 : ℝ) • A) := by
  have h1 : (1 / 2 : ℝ) • (-τ • A) = -((τ / 2 : ℝ) • A) := by
    rw [smul_smul, ← neg_smul]; congr 2; ring
  rw [Matrix.dScaledCayleyInv_def, h1, sub_neg_eq_add, ← sub_eq_add_neg]

/-- Exact equivalence between the explicit matrix leapfrog form `IsMatrixLeapfrogStep` and the
differential-Cayley staggered integrator `IsStaggeredCayleyStep`. -/
theorem isMatrixLeapfrogStep_iff_isStaggeredCayleyStep {s : ℕ} (b : Fin s → ℝ)
    (B : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ) (μ₀ : Matrix n n 𝕜)
    (μ_r : Fin (s + 1) → Matrix n n 𝕜) (μ_c : Fin s → Matrix n n 𝕜) :
    IsMatrixLeapfrogStep b B h μ₀ μ_r μ_c ↔ IsStaggeredCayleyStep b B h μ₀ μ_r μ_c := by
  rw [isMatrixLeapfrogStep_iff, isStaggeredCayleyStep_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [dScaledCayleyInv_pos_smul_eq, dScaledCayleyInv_neg_smul_eq]

/-- Three-way trajectory equivalence linking `IsMatrixLeapfrogStep`, `staggeredIntermMomenta`, and
the unprojected Cayley discrete Euler--Poincar\'e equations across `N` macro-steps (`0 < s`). -/
theorem isMatrixLeapfrogTrajectory_iff_discreteEP {N s : ℕ} [NeZero N] (hs : 0 < s)
    (b : Fin s → ℝ) (B : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ) (μ₀ : Matrix n n 𝕜)
    (μ_r : Fin N → Fin (s + 1) → Matrix n n 𝕜) (μ_c : Fin N → Fin s → Matrix n n 𝕜) :
    ((∀ m : Fin N, IsMatrixLeapfrogStep b B h (μ_r m 0) (μ_r m) (μ_c m)) ∧
      IsMacroContinuous μ_r ∧ μ_r 0 0 = μ₀) ↔
    (μ_r = staggeredIntermMomenta h b hs B μ_c ∧ μ_r 0 0 = μ₀ ∧
      (∀ (m : Fin N) (i : Fin s) (hi : i.1 + 1 < s),
        dScaledCayleyInv ((h * b ⟨i.1 + 1, hi⟩) • B (μ_c m ⟨i.1 + 1, hi⟩))
            (μ_c m ⟨i.1 + 1, hi⟩) =
          dScaledCayleyInv (-(h * b i) • B (μ_c m i)) (μ_c m i)) ∧
      (∀ (m : Fin N) (hm : m.1 + 1 < N),
        dScaledCayleyInv ((h * b ⟨0, hs⟩) • B (μ_c ⟨m.1 + 1, hm⟩ ⟨0, hs⟩))
            (μ_c ⟨m.1 + 1, hm⟩ ⟨0, hs⟩) =
          dScaledCayleyInv (-(h * b ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩) •
            B (μ_c m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩))
            (μ_c m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩))) := by
  simp_rw [isMatrixLeapfrogStep_iff_isStaggeredCayleyStep]
  refine ⟨fun ⟨hsteps, hcont, h0⟩ ↦ ?_, fun ⟨hr_eq, h0, hwithin, hcross⟩ ↦ ?_⟩
  · have hr_eq : μ_r = staggeredIntermMomenta h b hs B μ_c := by
      ext m r; refine Fin.cases ?_ (fun i ↦ ?_) r
      · have hi0 := ((isStaggeredCayleyStep_iff _ _ _ _ _ _).mp (hsteps m)).2 ⟨0, hs⟩
        rw [show (⟨0, hs⟩ : Fin s).castSucc = 0 from rfl] at hi0
        rw [staggeredIntermMomenta_zero, hi0.1]
      · rw [staggeredIntermMomenta_succ,
          (((isStaggeredCayleyStep_iff _ _ _ _ _ _).mp (hsteps m)).2 i).2]
    refine ⟨hr_eq, h0, ?_⟩
    exact (unprojectedCayleyDiscreteEP_iff_isStaggeredCayleyStep hs h b B μ_c).mpr
      ⟨hr_eq ▸ hsteps, hr_eq ▸ hcont⟩
  · obtain ⟨hsteps, hcont⟩ :=
      (unprojectedCayleyDiscreteEP_iff_isStaggeredCayleyStep hs h b B μ_c).mp ⟨hwithin, hcross⟩
    exact ⟨hr_eq.symm ▸ hsteps, hr_eq.symm ▸ hcont, h0⟩

/-- Exact single-stage discrete Lax increment: the difference `μ_r i.succ - μ_r i.castSucc` across
stage `i` equals `(h * b i) • ⁅B (μ_c i), μ_c i⁆`, with quadratic Cayley terms canceling. -/
theorem IsMatrixLeapfrogStep.interm_succ_sub_castSucc {s : ℕ} {b : Fin s → ℝ}
    {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {μ₀ : Matrix n n 𝕜}
    {μ_r : Fin (s + 1) → Matrix n n 𝕜} {μ_c : Fin s → Matrix n n 𝕜}
    (hstep : IsMatrixLeapfrogStep b B h μ₀ μ_r μ_c) (i : Fin s) :
    μ_r i.succ - μ_r i.castSucc = (h * b i) • ⁅B (μ_c i), μ_c i⁆ := by
  obtain ⟨hcast, hsucc⟩ := (isMatrixLeapfrogStep_iff.mp hstep).2 i
  rw [hsucc, hcast]
  change (1 + ((h * b i) / 2 : ℝ) • B (μ_c i)) * μ_c i * (1 - ((h * b i) / 2 : ℝ) • B (μ_c i)) -
    (1 - ((h * b i) / 2 : ℝ) • B (μ_c i)) * μ_c i * (1 + ((h * b i) / 2 : ℝ) • B (μ_c i)) =
    (h * b i) • (B (μ_c i) * μ_c i - μ_c i * B (μ_c i))
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
  module

private lemma fin_last_sub_zero_eq_sum {α : Type*} [AddCommGroup α] {s : ℕ}
    (f : Fin (s + 1) → α) :
    f (Fin.last s) - f 0 = ∑ i : Fin s, (f i.succ - f i.castSucc) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Fin.sum_univ_castSucc]
      have hih := ih (fun j ↦ f j.castSucc)
      simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hih
      change f (Fin.last (s + 1)) - f 0 =
        (∑ x : Fin s, (f x.castSucc.succ - f x.castSucc.castSucc)) +
          (f (Fin.last s).succ - f (Fin.last s).castSucc)
      rw [← hih, Fin.succ_last]
      abel

/-- Exact full-step discrete Lax increment:
`μ_r (Fin.last s) - μ₀ = h • ∑ i, b i • ⁅B (μ_c i), μ_c i⁆`. -/
theorem IsMatrixLeapfrogStep.last_sub_first_eq_sum_lie {s : ℕ} {b : Fin s → ℝ}
    {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {μ₀ : Matrix n n 𝕜}
    {μ_r : Fin (s + 1) → Matrix n n 𝕜} {μ_c : Fin s → Matrix n n 𝕜}
    (hstep : IsMatrixLeapfrogStep b B h μ₀ μ_r μ_c) :
    μ_r (Fin.last s) - μ₀ = h • ∑ i : Fin s, b i • ⁅B (μ_c i), μ_c i⁆ := by
  rw [← (isMatrixLeapfrogStep_iff.mp hstep).1, fin_last_sub_zero_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hstep.interm_succ_sub_castSucc i, smul_smul]

/-- Multi-step trajectory predicate modeling the outer time-stepping loop and inner `s`-stage
leapfrog loop of the isospectral SDIRK algorithm over `N_steps` macro-steps. -/
def IsAlgorithm1Trajectory {N_steps s : ℕ} (b : Fin s → ℝ) (B : Matrix n n 𝕜 → Matrix n n 𝕜)
    (h : ℝ) (μ₀ : Matrix n n 𝕜) (μ_r : Fin N_steps → Fin (s + 1) → Matrix n n 𝕜)
    (μ_c : Fin N_steps → Fin s → Matrix n n 𝕜) (μ_full : Fin (N_steps + 1) → Matrix n n 𝕜) :
    Prop :=
  μ_full 0 = μ₀ ∧ ∀ m : Fin N_steps,
    IsMatrixLeapfrogStep b B h (μ_full m.castSucc) (μ_r m) (μ_c m) ∧
    μ_full m.succ = μ_r m (Fin.last s)

/-- Definitional unfolding of `IsAlgorithm1Trajectory`. -/
theorem isAlgorithm1Trajectory_def {N_steps s : ℕ} (b : Fin s → ℝ)
    (B : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ) (μ₀ : Matrix n n 𝕜)
    (μ_r : Fin N_steps → Fin (s + 1) → Matrix n n 𝕜) (μ_c : Fin N_steps → Fin s → Matrix n n 𝕜)
    (μ_full : Fin (N_steps + 1) → Matrix n n 𝕜) :
    IsAlgorithm1Trajectory b B h μ₀ μ_r μ_c μ_full =
      (μ_full 0 = μ₀ ∧ ∀ m : Fin N_steps,
        IsMatrixLeapfrogStep b B h (μ_full m.castSucc) (μ_r m) (μ_c m) ∧
        μ_full m.succ = μ_r m (Fin.last s)) := by rfl

/-- Characterization of `IsAlgorithm1Trajectory`. -/
@[grind =]
theorem isAlgorithm1Trajectory_iff {N_steps s : ℕ} {b : Fin s → ℝ}
    {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {μ₀ : Matrix n n 𝕜}
    {μ_r : Fin N_steps → Fin (s + 1) → Matrix n n 𝕜} {μ_c : Fin N_steps → Fin s → Matrix n n 𝕜}
    {μ_full : Fin (N_steps + 1) → Matrix n n 𝕜} :
    IsAlgorithm1Trajectory b B h μ₀ μ_r μ_c μ_full ↔
      μ_full 0 = μ₀ ∧ ∀ m : Fin N_steps,
        IsMatrixLeapfrogStep b B h (μ_full m.castSucc) (μ_r m) (μ_c m) ∧
        μ_full m.succ = μ_r m (Fin.last s) := by rfl

/-- Every `IsAlgorithm1Trajectory` satisfies macro-step continuity `IsMacroContinuous μ_r`. -/
theorem IsAlgorithm1Trajectory.isMacroContinuous {N_steps s : ℕ} {b : Fin s → ℝ}
    {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {μ₀ : Matrix n n 𝕜}
    {μ_r : Fin N_steps → Fin (s + 1) → Matrix n n 𝕜} {μ_c : Fin N_steps → Fin s → Matrix n n 𝕜}
    {μ_full : Fin (N_steps + 1) → Matrix n n 𝕜}
    (htraj : IsAlgorithm1Trajectory b B h μ₀ μ_r μ_c μ_full) :
    IsMacroContinuous μ_r := by
  rw [isMacroContinuous_iff]
  intro m hm
  have hnext := (htraj.2 ⟨m.1 + 1, hm⟩).1.1
  have hcurr := (htraj.2 m).2
  have hidx : (⟨m.1 + 1, hm⟩ : Fin N_steps).castSucc = m.succ := Fin.ext rfl
  rw [hnext, hidx, hcurr]

section TrajectoryConservation

variable {N_steps s : ℕ} {b : Fin s → ℝ} {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ}
  {μ₀ : Matrix n n 𝕜} {μ_r : Fin N_steps → Fin (s + 1) → Matrix n n 𝕜}
  {μ_c : Fin N_steps → Fin s → Matrix n n 𝕜} {μ_full : Fin (N_steps + 1) → Matrix n n 𝕜}
  (htraj : IsAlgorithm1Trajectory b B h μ₀ μ_r μ_c μ_full)
  (hsub : ∀ (m : Fin N_steps) (i : Fin s), IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c m i))))
  (hadd : ∀ (m : Fin N_steps) (i : Fin s), IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c m i))))
include htraj hsub hadd

/-- Exact matrix similarity `IsSimilarTo (μ_full k) μ₀` across all `k` steps of
`IsAlgorithm1Trajectory` when stage Cayley factors are invertible. -/
theorem IsAlgorithm1Trajectory.isSimilarTo (k : Fin (N_steps + 1)) :
    IsSimilarTo (μ_full k) μ₀ := by
  induction k using Fin.induction with
  | zero => rw [htraj.1]
  | succ m ih =>
      have hm := htraj.2 m
      have hstag := (isMatrixLeapfrogStep_iff_isStaggeredCayleyStep _ _ _ _ _ _).mp hm.1
      rw [hm.2]
      exact isSimilarTo_trans (hstag.isSimilarTo_last (hsub m) (hadd m)) ih

/-- Exact conservation of characteristic polynomial, determinant, trace, Casimir trace powers, and
spectra along `IsAlgorithm1Trajectory`. -/
theorem IsAlgorithm1Trajectory.isospectral_invariants (k : Fin (N_steps + 1)) :
    (μ_full k).charpoly = μ₀.charpoly ∧ (μ_full k).det = μ₀.det ∧
      (μ_full k).trace = μ₀.trace ∧ (∀ p : ℕ, ((μ_full k) ^ p).trace = (μ₀ ^ p).trace) ∧
      spectrum 𝕜 (μ_full k) = spectrum 𝕜 μ₀ ∧
      spectrum 𝕜 (μ_full k).toLin' = spectrum 𝕜 μ₀.toLin' := by
  have hsim := htraj.isSimilarTo hsub hadd k
  exact ⟨hsim.charpoly_eq, hsim.det_eq, hsim.trace_eq, hsim.trace_pow_eq, hsim.spectrum_eq,
    hsim.spectrum_toLin'_eq⟩

/-- Exact preservation of `Matrix.toLin'` eigenvalues along `IsAlgorithm1Trajectory`. -/
theorem IsAlgorithm1Trajectory.hasEigenvalue_toLin'_iff (k : Fin (N_steps + 1)) (ν : 𝕜) :
    Module.End.HasEigenvalue (μ_full k).toLin' ν ↔ Module.End.HasEigenvalue μ₀.toLin' ν :=
  (htraj.isSimilarTo hsub hadd k).hasEigenvalue_toLin'_iff ν

/-- Exact preservation of `quadraticLieSubalgebra J` for full-step, stage, and intermediate
momenta along `IsAlgorithm1Trajectory`. -/
theorem IsAlgorithm1Trajectory.mem_quadraticLieSubalgebra {J : Matrix n n 𝕜}
    (hμ₀ : μ₀ ∈ quadraticLieSubalgebra J)
    (hB : ∀ (m : Fin N_steps) (i : Fin s), B (μ_c m i) ∈ quadraticLieSubalgebra J) :
    (∀ k : Fin (N_steps + 1), μ_full k ∈ quadraticLieSubalgebra J) ∧
      (∀ (m : Fin N_steps) (i : Fin s), μ_c m i ∈ quadraticLieSubalgebra J) ∧
      (∀ (m : Fin N_steps) (r : Fin (s + 1)), μ_r m r ∈ quadraticLieSubalgebra J) := by
  have hfull : ∀ k : Fin (N_steps + 1), μ_full k ∈ quadraticLieSubalgebra J := fun k ↦ by
    induction k using Fin.induction with
    | zero => rw [htraj.1]; exact hμ₀
    | succ m ih =>
        have hm := htraj.2 m
        have hstag := (isMatrixLeapfrogStep_iff_isStaggeredCayleyStep _ _ _ _ _ _).mp hm.1
        rw [hm.2]
        exact (hstag.mem_quadraticLieSubalgebra (hsub m) (hadd m) ih (hB m)).2 (Fin.last s)
  refine ⟨hfull, fun m i ↦ ?_, fun m r ↦ ?_⟩
  · have hstag := (isMatrixLeapfrogStep_iff_isStaggeredCayleyStep _ _ _ _ _ _).mp (htraj.2 m).1
    exact (hstag.mem_quadraticLieSubalgebra (hsub m) (hadd m) (hfull m.castSucc) (hB m)).1 i
  · have hstag := (isMatrixLeapfrogStep_iff_isStaggeredCayleyStep _ _ _ _ _ _).mp (htraj.2 m).1
    exact (hstag.mem_quadraticLieSubalgebra (hsub m) (hadd m) (hfull m.castSucc) (hB m)).2 r

end TrajectoryConservation

/-- Unconditional isospectrality and skew-Hermitian Lie subalgebra conservation along
`IsAlgorithm1Trajectory` for skew-Hermitian generators `(B (μ_c m i))ᴴ = -B (μ_c m i)` at any
step size `h : ℝ` and any weights `b : Fin s → ℝ`. -/
theorem IsAlgorithm1Trajectory.isSimilarTo_of_skewHermitian {N_steps s : ℕ} {b : Fin s → ℝ}
    {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {μ₀ : Matrix n n 𝕜}
    {μ_r : Fin N_steps → Fin (s + 1) → Matrix n n 𝕜} {μ_c : Fin N_steps → Fin s → Matrix n n 𝕜}
    {μ_full : Fin (N_steps + 1) → Matrix n n 𝕜}
    (htraj : IsAlgorithm1Trajectory b B h μ₀ μ_r μ_c μ_full)
    (hB : ∀ (m : Fin N_steps) (i : Fin s), (B (μ_c m i))ᴴ = -B (μ_c m i))
    (k : Fin (N_steps + 1)) :
    IsSimilarTo (μ_full k) μ₀ ∧
      (μ₀ᴴ = -μ₀ → (μ_full k)ᴴ = -μ_full k) := by
  have hsub : ∀ m i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c m i))) := fun m i ↦ by
    rw [smul_smul]
    exact isUnit_one_sub_real_smul_of_skewHermitian (hB m i) (1 / 2 * (h * b i))
  have hadd : ∀ m i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c m i))) := fun m i ↦ by
    rw [smul_smul]
    exact isUnit_one_add_real_smul_of_skewHermitian (hB m i) (1 / 2 * (h * b i))
  refine ⟨htraj.isSimilarTo hsub hadd k, fun hμ₀ ↦ ?_⟩
  have hmem_iff : ∀ X : Matrix n n 𝕜,
      X ∈ quadraticLieSubalgebra (1 : Matrix n n 𝕜) ↔ Xᴴ = -X := by
    intro X; rw [Matrix.mem_quadraticLieSubalgebra, Matrix.one_mul, Matrix.mul_one, add_comm]
    exact ⟨eq_neg_of_add_eq_zero_left, fun hX ↦ by rw [hX, neg_add_cancel]⟩
  exact (hmem_iff _).mp <|
    (htraj.mem_quadraticLieSubalgebra hsub hadd ((hmem_iff _).mpr hμ₀)
      (fun m i ↦ (hmem_iff _).mpr (hB m i))).1 k

end MatrixLeapfrogAndAlgorithm1

/-! ### 2. Local Nonlinear Solve Existence & Uniqueness (Banach Contraction) -/

section NonlinearStageSolve

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- Polynomial fixed-point operator `Φ(X) = μ_prev + (τ/2)[B X, X] + (τ²/4)(B X * X * B X)`
reformulating the implicit Cayley stage equation without matrix inverses. -/
noncomputable def implicitStepFixedPointMap (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (τ : ℝ)
    (μ_prev X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  μ_prev + (τ / 2 : ℝ) • (B X * X - X * B X) + (τ ^ 2 / 4 : ℝ) • (B X * X * B X)

/-- Definitional unfolding of `implicitStepFixedPointMap`. -/
theorem implicitStepFixedPointMap_def (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (τ : ℝ)
    (μ_prev X : Matrix n n 𝕜) :
    implicitStepFixedPointMap B τ μ_prev X =
      μ_prev + (τ / 2 : ℝ) • (B X * X - X * B X) + (τ ^ 2 / 4 : ℝ) • (B X * X * B X) := by rfl

/-- Quantitative local step-size threshold `1 / (8 * (‖B‖ + 1) * (‖μ_prev‖ + 1) ^ 2)` ensuring
strict contraction of `implicitStepFixedPointMap B τ μ_prev` on `Metric.closedBall μ_prev 1`. -/
noncomputable def implicitStepBound (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)
    (μ_prev : Matrix n n 𝕜) : ℝ :=
  1 / (8 * (‖B‖ + 1) * (‖μ_prev‖ + 1) ^ 2)

/-- Definitional unfolding of `implicitStepBound`. -/
theorem implicitStepBound_def (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (μ_prev : Matrix n n 𝕜) :
    implicitStepBound B μ_prev = 1 / (8 * (‖B‖ + 1) * (‖μ_prev‖ + 1) ^ 2) := by rfl

/-- Strict positivity of `implicitStepBound B μ_prev`. -/
theorem implicitStepBound_pos (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (μ_prev : Matrix n n 𝕜) :
    0 < implicitStepBound B μ_prev := by
  rw [implicitStepBound_def]
  have hB : 0 < ‖B‖ + 1 := by linarith [norm_nonneg B]
  have hμ : 0 < ‖μ_prev‖ + 1 := by linarith [norm_nonneg μ_prev]
  positivity

variable [DecidableEq n]

/-- Exact algebraic equivalence between the implicit stage equation
`dScaledCayleyInv (τ • B X) X = μ_prev` and the inverse-free polynomial fixed-point equation
`implicitStepFixedPointMap B τ μ_prev X = X`. -/
theorem dScaledCayleyInv_eq_iff_implicitStepFixedPointMap (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)
    (τ : ℝ) (μ_prev X : Matrix n n 𝕜) :
    dScaledCayleyInv (τ • B X) X = μ_prev ↔ implicitStepFixedPointMap B τ μ_prev X = X := by
  have hexpand : dScaledCayleyInv (τ • B X) X + (τ / 2 : ℝ) • (B X * X - X * B X) +
      (τ ^ 2 / 4 : ℝ) • (B X * X * B X) = X := by
    rw [dScaledCayleyInv_pos_smul_eq]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub, smul_smul]
    module
  rw [implicitStepFixedPointMap_def]
  refine ⟨fun h ↦ by rw [← h]; abel_nf at hexpand ⊢; exact hexpand, fun h ↦ ?_⟩
  have hsub := congrArg (fun M ↦ M - ((τ / 2 : ℝ) • (B X * X - X * B X) +
    (τ ^ 2 / 4 : ℝ) • (B X * X * B X))) h
  have hlhs : μ_prev + (τ / 2 : ℝ) • (B X * X - X * B X) + (τ ^ 2 / 4 : ℝ) • (B X * X * B X) -
      ((τ / 2 : ℝ) • (B X * X - X * B X) + (τ ^ 2 / 4 : ℝ) • (B X * X * B X)) = μ_prev := by abel
  have hrhs : X - ((τ / 2 : ℝ) • (B X * X - X * B X) +
      (τ ^ 2 / 4 : ℝ) • (B X * X * B X)) = dScaledCayleyInv (τ • B X) X := by
    symm
    refine eq_sub_iff_add_eq.mpr ?_
    simpa [add_assoc] using hexpand
  rw [hlhs, hrhs] at hsub; exact hsub.symm

private lemma norm_le_of_mem_closedBall_one {μ_prev X : Matrix n n 𝕜}
    (hX : X ∈ Metric.closedBall μ_prev 1) : ‖X‖ ≤ ‖μ_prev‖ + 1 := by
  have hd : ‖X - μ_prev‖ ≤ 1 := by simpa [dist_eq_norm] using hX
  have htri : ‖X‖ ≤ ‖X - μ_prev‖ + ‖μ_prev‖ := by
    simpa using norm_add_le (X - μ_prev) μ_prev
  linarith

private lemma norm_implicitStepFixedPointMap_sub_center {B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜}
    {τ : ℝ} {μ_prev X : Matrix n n 𝕜} (hX : X ∈ Metric.closedBall μ_prev 1) :
    let M := ‖B‖ + 1
    let R := ‖μ_prev‖ + 1
    ‖implicitStepFixedPointMap B τ μ_prev X - μ_prev‖ ≤
      |τ| * M * R ^ 2 + (|τ| ^ 2 / 4) * M ^ 2 * R ^ 3 := by
  intro M R
  have hR0 : 0 ≤ R := by dsimp [R]; linarith [norm_nonneg μ_prev]
  have hM0 : 0 ≤ M := by dsimp [M]; linarith [norm_nonneg B]
  have hXn : ‖X‖ ≤ R := norm_le_of_mem_closedBall_one hX
  have hBX : ‖B X‖ ≤ M * R := calc
    ‖B X‖ ≤ ‖B‖ * ‖X‖ := B.le_opNorm X
    _ ≤ M * R := mul_le_mul (by dsimp [M]; linarith) hXn (norm_nonneg X) hM0
  have hq : ‖B X * X - X * B X‖ ≤ 2 * M * R ^ 2 := calc
    ‖B X * X - X * B X‖ ≤ ‖B X * X‖ + ‖X * B X‖ := norm_sub_le _ _
    _ ≤ ‖B X‖ * ‖X‖ + ‖X‖ * ‖B X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (M * R) * R + R * (M * R) := by nlinarith [norm_nonneg X, norm_nonneg (B X)]
    _ = 2 * M * R ^ 2 := by ring
  have hc : ‖B X * X * B X‖ ≤ M ^ 2 * R ^ 3 := calc
    ‖B X * X * B X‖ ≤ ‖B X * X‖ * ‖B X‖ := norm_mul_le _ _
    _ ≤ (‖B X‖ * ‖X‖) * ‖B X‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ((M * R) * R) * (M * R) :=
      mul_le_mul (mul_le_mul hBX hXn (norm_nonneg _) (mul_nonneg hM0 hR0)) hBX
        (norm_nonneg _) (mul_nonneg (mul_nonneg hM0 hR0) hR0)
    _ = M ^ 2 * R ^ 3 := by ring
  have hsub : implicitStepFixedPointMap B τ μ_prev X - μ_prev =
      (τ / 2 : ℝ) • (B X * X - X * B X) + (τ ^ 2 / 4 : ℝ) • (B X * X * B X) := by
    rw [implicitStepFixedPointMap_def]; abel
  rw [hsub]
  calc ‖(τ / 2 : ℝ) • (B X * X - X * B X) + (τ ^ 2 / 4 : ℝ) • (B X * X * B X)‖
      ≤ ‖(τ / 2 : ℝ) • (B X * X - X * B X)‖ + ‖(τ ^ 2 / 4 : ℝ) • (B X * X * B X)‖ :=
        norm_add_le _ _
    _ = (|τ| / 2) * ‖B X * X - X * B X‖ + (|τ| ^ 2 / 4) * ‖B X * X * B X‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos (by positivity : (0 : ℝ) < 4),
          abs_pow]
    _ ≤ (|τ| / 2) * (2 * M * R ^ 2) + (|τ| ^ 2 / 4) * (M ^ 2 * R ^ 3) := by
        nlinarith [abs_nonneg τ, sq_nonneg |τ|]
    _ = |τ| * M * R ^ 2 + (|τ| ^ 2 / 4) * M ^ 2 * R ^ 3 := by ring

private lemma norm_implicitStepFixedPointMap_sub_le {B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜}
    {τ : ℝ} {μ_prev X Y : Matrix n n 𝕜} (hX : X ∈ Metric.closedBall μ_prev 1)
    (hY : Y ∈ Metric.closedBall μ_prev 1) :
    let M := ‖B‖ + 1
    let R := ‖μ_prev‖ + 1
    ‖implicitStepFixedPointMap B τ μ_prev X - implicitStepFixedPointMap B τ μ_prev Y‖ ≤
      (2 * |τ| * M * R + (3 / 4) * (|τ| * M * R) ^ 2) * ‖X - Y‖ := by
  intro M R
  have hR0 : 0 ≤ R := by dsimp [R]; linarith [norm_nonneg μ_prev]
  have hM0 : 0 ≤ M := by dsimp [M]; linarith [norm_nonneg B]
  have hMR0 : 0 ≤ M * R := mul_nonneg hM0 hR0
  have hXn : ‖X‖ ≤ R := norm_le_of_mem_closedBall_one hX
  have hYn : ‖Y‖ ≤ R := norm_le_of_mem_closedBall_one hY
  have hBX : ‖B X‖ ≤ M * R :=
    (B.le_opNorm X).trans (mul_le_mul (by dsimp [M]; linarith) hXn (norm_nonneg _) hM0)
  have hBY : ‖B Y‖ ≤ M * R :=
    (B.le_opNorm Y).trans (mul_le_mul (by dsimp [M]; linarith) hYn (norm_nonneg _) hM0)
  have hBdiff : ‖B X - B Y‖ ≤ M * ‖X - Y‖ := by
    rw [← map_sub]; exact (B.le_opNorm (X - Y)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _))
  have hq_id : (B X * X - X * B X) - (B Y * Y - Y * B Y) =
      ((B X - B Y) * X + B Y * (X - Y)) - ((X - Y) * B X + Y * (B X - B Y)) := by noncomm_ring
  have hq : ‖(B X * X - X * B X) - (B Y * Y - Y * B Y)‖ ≤ 4 * M * R * ‖X - Y‖ := by
    rw [hq_id]
    have t1 : ‖(B X - B Y) * X‖ ≤ M * R * ‖X - Y‖ :=
      (norm_mul_le _ _).trans (by
        calc ‖B X - B Y‖ * ‖X‖ ≤ (M * ‖X - Y‖) * R :=
              mul_le_mul hBdiff hXn (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))
          _ = M * R * ‖X - Y‖ := by ring)
    have t2 : ‖B Y * (X - Y)‖ ≤ M * R * ‖X - Y‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hBY (norm_nonneg _))
    have t3 : ‖(X - Y) * B X‖ ≤ M * R * ‖X - Y‖ :=
      (norm_mul_le _ _).trans (by
        calc ‖X - Y‖ * ‖B X‖ ≤ ‖X - Y‖ * (M * R) :=
              mul_le_mul_of_nonneg_left hBX (norm_nonneg _)
          _ = M * R * ‖X - Y‖ := by ring)
    have t4 : ‖Y * (B X - B Y)‖ ≤ M * R * ‖X - Y‖ :=
      (norm_mul_le _ _).trans (by
        calc ‖Y‖ * ‖B X - B Y‖ ≤ R * (M * ‖X - Y‖) :=
              mul_le_mul hYn hBdiff (norm_nonneg _) hR0
          _ = M * R * ‖X - Y‖ := by ring)
    have hsum : ‖((B X - B Y) * X + B Y * (X - Y)) -
        ((X - Y) * B X + Y * (B X - B Y))‖ ≤
        ‖(B X - B Y) * X‖ + ‖B Y * (X - Y)‖ +
          (‖(X - Y) * B X‖ + ‖Y * (B X - B Y)‖) :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    linarith
  have hc_id : B X * X * B X - B Y * Y * B Y =
      (B X - B Y) * X * B X + B Y * (X - Y) * B X + B Y * Y * (B X - B Y) := by noncomm_ring
  have hc : ‖B X * X * B X - B Y * Y * B Y‖ ≤ 3 * M ^ 2 * R ^ 2 * ‖X - Y‖ := by
    rw [hc_id]
    have c1 : ‖(B X - B Y) * X * B X‖ ≤ M ^ 2 * R ^ 2 * ‖X - Y‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _)).trans (by
        calc ‖B X - B Y‖ * ‖X‖ * ‖B X‖ ≤ (M * ‖X - Y‖ * R) * (M * R) :=
              mul_le_mul (mul_le_mul hBdiff hXn (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _)))
                hBX (norm_nonneg _) (mul_nonneg (mul_nonneg hM0 (norm_nonneg _)) hR0)
          _ = M ^ 2 * R ^ 2 * ‖X - Y‖ := by ring))
    have c2 : ‖B Y * (X - Y) * B X‖ ≤ M ^ 2 * R ^ 2 * ‖X - Y‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _)).trans (by
        calc ‖B Y‖ * ‖X - Y‖ * ‖B X‖ ≤ (M * R * ‖X - Y‖) * (M * R) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hBY (norm_nonneg _)) hBX (norm_nonneg _)
                (mul_nonneg hMR0 (norm_nonneg _))
          _ = M ^ 2 * R ^ 2 * ‖X - Y‖ := by ring))
    have c3 : ‖B Y * Y * (B X - B Y)‖ ≤ M ^ 2 * R ^ 2 * ‖X - Y‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _)).trans (by
        calc ‖B Y‖ * ‖Y‖ * ‖B X - B Y‖ ≤ (M * R * R) * (M * ‖X - Y‖) :=
              mul_le_mul (mul_le_mul hBY hYn (norm_nonneg _) hMR0) hBdiff (norm_nonneg _)
                (mul_nonneg hMR0 hR0)
          _ = M ^ 2 * R ^ 2 * ‖X - Y‖ := by ring))
    have hsum : ‖((B X - B Y) * X * B X + B Y * (X - Y) * B X) + B Y * Y * (B X - B Y)‖ ≤
        ‖(B X - B Y) * X * B X‖ + ‖B Y * (X - Y) * B X‖ +
          ‖B Y * Y * (B X - B Y)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hdiff : implicitStepFixedPointMap B τ μ_prev X - implicitStepFixedPointMap B τ μ_prev Y =
      (τ / 2 : ℝ) • ((B X * X - X * B X) - (B Y * Y - Y * B Y)) +
        (τ ^ 2 / 4 : ℝ) • (B X * X * B X - B Y * Y * B Y) := by
    rw [implicitStepFixedPointMap_def, implicitStepFixedPointMap_def, smul_sub, smul_sub]
    module
  rw [hdiff]
  calc ‖(τ / 2 : ℝ) • ((B X * X - X * B X) - (B Y * Y - Y * B Y)) +
          (τ ^ 2 / 4 : ℝ) • (B X * X * B X - B Y * Y * B Y)‖
      ≤ (|τ| / 2) * ‖(B X * X - X * B X) - (B Y * Y - Y * B Y)‖ +
          (|τ| ^ 2 / 4) * ‖B X * X * B X - B Y * Y * B Y‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos (by positivity : (0 : ℝ) < 4),
          abs_pow]
    _ ≤ (|τ| / 2) * (4 * M * R * ‖X - Y‖) +
          (|τ| ^ 2 / 4) * (3 * M ^ 2 * R ^ 2 * ‖X - Y‖) := by
        nlinarith [abs_nonneg τ, sq_nonneg |τ|]
    _ = (2 * |τ| * M * R + (3 / 4) * (|τ| * M * R) ^ 2) * ‖X - Y‖ := by ring

private lemma jordan_triple_mem_quadraticLieSubalgebra {J A X : Matrix n n 𝕜}
    (hA : A ∈ quadraticLieSubalgebra J) (hX : X ∈ quadraticLieSubalgebra J) :
    A * X * A ∈ quadraticLieSubalgebra J := by
  have hAm : J * A + Aᴴ * J = 0 := mem_quadraticLieSubalgebra.mp hA
  have hXm : J * X + Xᴴ * J = 0 := mem_quadraticLieSubalgebra.mp hX
  have hJA : J * A = -Aᴴ * J := by
    simpa [Matrix.neg_mul] using eq_neg_of_add_eq_zero_left hAm
  have hAhJ : Aᴴ * J = -J * A := by
    simpa [Matrix.neg_mul] using eq_neg_of_add_eq_zero_right hAm
  have hXhJ : Xᴴ * J = -J * X := by
    simpa [Matrix.neg_mul] using eq_neg_of_add_eq_zero_right hXm
  rw [mem_quadraticLieSubalgebra, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc J * (A * X * A) + Aᴴ * (Xᴴ * Aᴴ) * J
      = (J * A) * X * A + Aᴴ * Xᴴ * (Aᴴ * J) := by simp only [Matrix.mul_assoc]
    _ = (-Aᴴ * J) * X * A + Aᴴ * Xᴴ * (-J * A) := by rw [hJA, hAhJ]
    _ = -(Aᴴ * (J * X) * A) - Aᴴ * (Xᴴ * J) * A := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel
    _ = -(Aᴴ * (J * X) * A) - Aᴴ * (-J * X) * A := by rw [hXhJ]
    _ = 0 := by simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel

/-- **Local Nonlinear Implicit-Step Existence & Uniqueness**: for any continuous linear generator
`B`, previous momentum `μ_prev`, and step `|τ| ≤ implicitStepBound B μ_prev`, the implicit stage
equation `dScaledCayleyInv (τ • B μ_c) μ_c = μ_prev` admits a unique solution
`μ_c ∈ Metric.closedBall μ_prev 1`; moreover, `1 ± (1/2) • (τ • B μ_c)` are units, `μ_c` satisfies
a linear-in-`|τ|` drift bound, and `μ_c` preserves any closed subset invariant under
`implicitStepFixedPointMap B τ μ_prev` (in particular `quadraticLieSubalgebra J`). -/
theorem existsUnique_implicitStep_of_abs_le (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)
    (μ_prev : Matrix n n 𝕜) {τ : ℝ} (hτ : |τ| ≤ implicitStepBound B μ_prev) :
    ∃! μ_c : Matrix n n 𝕜, μ_c ∈ Metric.closedBall μ_prev 1 ∧
      dScaledCayleyInv (τ • B μ_c) μ_c = μ_prev ∧
      IsUnit (1 - (1 / 2 : ℝ) • (τ • B μ_c)) ∧
      IsUnit (1 + (1 / 2 : ℝ) • (τ • B μ_c)) ∧
      ‖μ_c - μ_prev‖ ≤ 2 * |τ| * (‖B‖ + 1) * (‖μ_prev‖ + 1) ^ 2 ∧
      (∀ (C : Set (Matrix n n 𝕜)), IsClosed C → μ_prev ∈ C →
        (∀ X ∈ C, implicitStepFixedPointMap B τ μ_prev X ∈ C) → μ_c ∈ C) ∧
      (∀ J : Matrix n n 𝕜, μ_prev ∈ quadraticLieSubalgebra J →
        (∀ X ∈ quadraticLieSubalgebra J, B X ∈ quadraticLieSubalgebra J) →
        μ_c ∈ quadraticLieSubalgebra J) := by
  let M : ℝ := ‖B‖ + 1
  let R : ℝ := ‖μ_prev‖ + 1
  let Φ : Matrix n n 𝕜 → Matrix n n 𝕜 := implicitStepFixedPointMap B τ μ_prev
  let S : Set (Matrix n n 𝕜) := Metric.closedBall μ_prev 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg B]
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg μ_prev]
  have hpos : 0 < 8 * M * R ^ 2 := by positivity
  have hτMR2 : |τ| * M * R ^ 2 ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_right hτ hpos.le
    rw [implicitStepBound_def] at h1
    change |τ| * (8 * M * R ^ 2) ≤ (1 / (8 * M * R ^ 2)) * (8 * M * R ^ 2) at h1
    rw [one_div_mul_cancel hpos.ne'] at h1; linarith
  have hτMR : |τ| * M * R ≤ 1 / 8 := by
    have hRR2 : R ≤ R ^ 2 := by nlinarith
    have hle : |τ| * M * R ≤ |τ| * M * R ^ 2 :=
      mul_le_mul_of_nonneg_left hRR2 (mul_nonneg (abs_nonneg τ) (by linarith))
    linarith
  have hmaps : Set.MapsTo Φ S S := fun X hX ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hb := norm_implicitStepFixedPointMap_sub_center (B := B) (τ := τ) hX
    dsimp only [Φ]
    dsimp only at hb
    have hprod : (|τ| ^ 2 / 4) * M ^ 2 * R ^ 3 =
        (1 / 4) * (|τ| * M * R ^ 2) * (|τ| * M * R) := by ring
    have h1 : 0 ≤ |τ| * M * R := by positivity
    have h2 : (|τ| ^ 2 / 4) * M ^ 2 * R ^ 3 ≤ (1 / 4) * (1 / 8) * (1 / 8) := by
      rw [hprod]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hτMR2 (by positivity)) hτMR h1 (by positivity)
    linarith
  have hK_lt : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict Φ S S) := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    rintro ⟨X, hX⟩ ⟨Y, hY⟩
    change dist (Φ X) (Φ Y) ≤ ((1 / 2 : NNReal) : ℝ) * dist X Y
    rw [hK_lt, dist_eq_norm, dist_eq_norm]
    have hb := norm_implicitStepFixedPointMap_sub_le (B := B) (τ := τ) hX hY
    dsimp only at hb
    have h0 : 0 ≤ |τ| * M * R := by positivity
    have hfac : 2 * |τ| * M * R + (3 / 4) * (|τ| * M * R) ^ 2 ≤ 1 / 2 := by nlinarith
    exact hb.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))
  have hsc : IsComplete S := Metric.isClosed_closedBall.isComplete
  have hc0 : μ_prev ∈ S := Metric.mem_closedBall_self zero_le_one
  have hed : edist μ_prev (Φ μ_prev) ≠ ⊤ := edist_ne_top _ _
  let μ_c : Matrix n n 𝕜 := ContractingWith.efixedPoint' Φ hsc hmaps hcontr μ_prev hc0 hed
  have hmem : μ_c ∈ S := ContractingWith.efixedPoint_mem' hsc hmaps hcontr hc0 hed
  have hfix : Φ μ_c = μ_c := ContractingWith.efixedPoint_isFixedPt' hsc hmaps hcontr hc0 hed
  have htend : Tendsto (fun k ↦ (Φ^[k]) μ_prev) atTop (𝓝 μ_c) :=
    ContractingWith.tendsto_iterate_efixedPoint' hsc hmaps hcontr hc0 hed
  have haux : ∀ Y ∈ S, Φ Y = Y →
      IsUnit (1 - (1 / 2 : ℝ) • (τ • B Y)) ∧
      IsUnit (1 + (1 / 2 : ℝ) • (τ • B Y)) ∧
      ‖Y - μ_prev‖ ≤ 2 * |τ| * M * R ^ 2 := fun Y hY hYfix ↦ by
    have hYn : ‖Y‖ ≤ R := norm_le_of_mem_closedBall_one hY
    have hBY : ‖B Y‖ ≤ M * R :=
      (B.le_opNorm Y).trans
        (mul_le_mul (by dsimp [M]; linarith) hYn (norm_nonneg _) (by linarith))
    have hnorm_half : ‖(1 / 2 : ℝ) • (τ • B Y)‖ < 1 := by
      rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      nlinarith [abs_nonneg τ]
    have hsub_u : IsUnit (1 - (1 / 2 : ℝ) • (τ • B Y)) := isUnit_one_sub_of_norm_lt_one hnorm_half
    have hadd_u : IsUnit (1 + (1 / 2 : ℝ) • (τ • B Y)) := by
      rw [show (1 : Matrix n n 𝕜) + (1 / 2 : ℝ) • (τ • B Y) =
        1 - -((1 / 2 : ℝ) • (τ • B Y)) by abel]
      exact isUnit_one_sub_of_norm_lt_one (by rwa [norm_neg])
    have hdrift : ‖Y - μ_prev‖ ≤ 2 * |τ| * M * R ^ 2 := by
      rw [← hYfix]
      have hb := norm_implicitStepFixedPointMap_sub_center (B := B) (τ := τ) hY
      dsimp only at hb
      have hprod : (|τ| ^ 2 / 4) * M ^ 2 * R ^ 3 =
          (1 / 4) * (|τ| * M * R ^ 2) * (|τ| * M * R) := by ring
      have h0 : 0 ≤ |τ| * M * R ^ 2 := by positivity
      have h1 : 0 ≤ |τ| * M * R := by positivity
      have h2 : (|τ| ^ 2 / 4) * M ^ 2 * R ^ 3 ≤ |τ| * M * R ^ 2 := by
        rw [hprod]
        nlinarith
      linarith
    exact ⟨hsub_u, hadd_u, hdrift⟩
  have hclosed_inv : ∀ (C : Set (Matrix n n 𝕜)), IsClosed C → μ_prev ∈ C →
      (∀ X ∈ C, Φ X ∈ C) → μ_c ∈ C := fun C hC h0C hΦC ↦ by
    have hiter : ∀ k : ℕ, (Φ^[k]) μ_prev ∈ C := fun k ↦ by
      induction k with
      | zero => exact h0C
      | succ k ih => rw [Function.iterate_succ_apply']; exact hΦC _ ih
    exact hC.mem_of_tendsto htend (Filter.Eventually.of_forall hiter)
  have hquad_inv : ∀ J : Matrix n n 𝕜, μ_prev ∈ quadraticLieSubalgebra J →
      (∀ X ∈ quadraticLieSubalgebra J, B X ∈ quadraticLieSubalgebra J) →
      μ_c ∈ quadraticLieSubalgebra J := fun J hJ0 hJB ↦ by
    have hC : IsClosed ((quadraticLieSubalgebra J : Set (Matrix n n 𝕜))) :=
      Submodule.isClosed_of_finiteDimensional (quadraticLieSubalgebra J).toSubmodule
    refine hclosed_inv _ hC hJ0 fun X hX ↦ ?_
    have hBX : B X ∈ quadraticLieSubalgebra J := hJB X hX
    have hlie : B X * X - X * B X ∈ quadraticLieSubalgebra J :=
      (quadraticLieSubalgebra J).lie_mem hBX hX
    have hjord : B X * X * B X ∈ quadraticLieSubalgebra J :=
      jordan_triple_mem_quadraticLieSubalgebra hBX hX
    rw [show Φ X = μ_prev + (τ / 2 : ℝ) • (B X * X - X * B X) +
        (τ ^ 2 / 4 : ℝ) • (B X * X * B X) from rfl]
    exact (quadraticLieSubalgebra J).add_mem
      ((quadraticLieSubalgebra J).add_mem hJ0 ((quadraticLieSubalgebra J).smul_mem _ hlie))
      ((quadraticLieSubalgebra J).smul_mem _ hjord)
  obtain ⟨hsub_c, hadd_c, hdrift_c⟩ := haux μ_c hmem hfix
  refine ⟨μ_c, ⟨hmem, (dScaledCayleyInv_eq_iff_implicitStepFixedPointMap B τ μ_prev μ_c).mpr hfix,
    hsub_c, hadd_c, hdrift_c, hclosed_inv, hquad_inv⟩, ?_⟩
  rintro Y ⟨hYS, hYeq, -⟩
  have hYfix : Φ Y = Y := (dScaledCayleyInv_eq_iff_implicitStepFixedPointMap B τ μ_prev Y).mp hYeq
  have hdist : dist Y μ_c ≤ (1 / 2 : ℝ) * dist Y μ_c := by
    have hl := hcontr.2.dist_le_mul ⟨Y, hYS⟩ ⟨μ_c, hmem⟩
    change dist (Φ Y) (Φ μ_c) ≤ ((1 / 2 : NNReal) : ℝ) * dist Y μ_c at hl
    rwa [hYfix, hfix, hK_lt] at hl
  exact dist_eq_zero.mp (le_antisymm (by linarith [dist_nonneg (x := Y) (y := μ_c)]) dist_nonneg)

private noncomputable def stageSolveChoice (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (τ : ℝ)
    (μ_prev : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  if hτ : |τ| ≤ implicitStepBound B μ_prev then
    (existsUnique_implicitStep_of_abs_le B μ_prev hτ).choose
  else μ_prev

private lemma stageSolveChoice_spec {B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜} {τ : ℝ}
    {μ_prev : Matrix n n 𝕜} (hτ : |τ| ≤ implicitStepBound B μ_prev) :
    let μ_c := stageSolveChoice B τ μ_prev
    μ_c ∈ Metric.closedBall μ_prev 1 ∧
      dScaledCayleyInv (τ • B μ_c) μ_c = μ_prev ∧
      IsUnit (1 - (1 / 2 : ℝ) • (τ • B μ_c)) ∧
      IsUnit (1 + (1 / 2 : ℝ) • (τ • B μ_c)) ∧
      ‖μ_c - μ_prev‖ ≤ 2 * |τ| * (‖B‖ + 1) * (‖μ_prev‖ + 1) ^ 2 ∧
      (∀ (C : Set (Matrix n n 𝕜)), IsClosed C → μ_prev ∈ C →
        (∀ X ∈ C, implicitStepFixedPointMap B τ μ_prev X ∈ C) → μ_c ∈ C) ∧
      (∀ J : Matrix n n 𝕜, μ_prev ∈ quadraticLieSubalgebra J →
        (∀ X ∈ quadraticLieSubalgebra J, B X ∈ quadraticLieSubalgebra J) →
        μ_c ∈ quadraticLieSubalgebra J) := by
  dsimp only [stageSolveChoice]; rw [dite_eq_left hτ]
  exact (existsUnique_implicitStep_of_abs_le B μ_prev hτ).choose_spec.1

private noncomputable def macroStepR {s : ℕ} (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (h : ℝ)
    (b : Fin s → ℝ) (μ_start : Matrix n n 𝕜) : Fin (s + 1) → Matrix n n 𝕜 :=
  Fin.induction μ_start fun i μ_prev ↦
    dScaledCayleyInv (-(h * b i) • B (stageSolveChoice B (h * b i) μ_prev))
      (stageSolveChoice B (h * b i) μ_prev)

private noncomputable def macroStepC {s : ℕ} (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (h : ℝ)
    (b : Fin s → ℝ) (μ_start : Matrix n n 𝕜) (i : Fin s) : Matrix n n 𝕜 :=
  stageSolveChoice B (h * b i) (macroStepR B h b μ_start i.castSucc)

private lemma macroStep_valid_of_bound {s : ℕ} (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)
    (b : Fin s → ℝ) {R_base : ℝ} (hR_base : 0 ≤ R_base) {μ_start : Matrix n n 𝕜}
    (hstart : ‖μ_start‖ ≤ R_base) {h : ℝ}
    (hh : ∀ i : Fin s, |h * b i| ≤
      1 / (8 * (‖B‖ + 1) * (R_base + (s : ℝ) + 1) ^ 2)) :
    let μ_r := macroStepR B h b μ_start
    let μ_c := macroStepC B h b μ_start
    IsMatrixLeapfrogStep b B h μ_start μ_r μ_c ∧
      (∀ i : Fin s, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))) ∧
        IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))) ∧
        ‖μ_c i - μ_r i.castSucc‖ ≤
          2 * |h * b i| * (‖B‖ + 1) * (R_base + (s : ℝ) + 1) ^ 2) ∧
      (∀ r : Fin (s + 1), ‖μ_r r‖ ≤ R_base + (r.1 : ℝ) ∧
        ‖μ_r r - μ_start‖ ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < r.1),
            2 * |h * b j| * (‖B‖ + 1) * (R_base + (s : ℝ) + 1) ^ 2) := by
  intro μ_r μ_c
  let M : ℝ := ‖B‖ + 1
  let R_top : ℝ := R_base + (s : ℝ) + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg B]
  have hRtop1 : 1 ≤ R_top := by
    dsimp [R_top]
    linarith [Nat.cast_nonneg (α := ℝ) s]
  have hind : ∀ r : Fin (s + 1), ‖μ_r r‖ ≤ R_base + (r.1 : ℝ) ∧
      ‖μ_r r - μ_start‖ ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < r.1),
          2 * |h * b j| * M * R_top ^ 2 := fun r ↦ by
    induction r using Fin.induction with
    | zero =>
        change ‖μ_start‖ ≤ R_base + ((0 : Fin (s + 1)).1 : ℝ) ∧
          ‖μ_start - μ_start‖ ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < (0 : Fin (s + 1)).1),
              2 * |h * b j| * M * R_top ^ 2
        simp [hstart]
    | succ i ih =>
        simp only [Fin.val_castSucc] at ih
        have hi_le : (i.1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast i.isLt.le
        have hprev_top : ‖μ_r i.castSucc‖ + 1 ≤ R_top := by
          dsimp [R_top]; linarith [ih.1]
        have hbound_le : 1 / (8 * M * R_top ^ 2) ≤ implicitStepBound B (μ_r i.castSucc) := by
          rw [implicitStepBound_def]
          refine one_div_le_one_div_of_le ?_ ?_
          · have : 0 < ‖μ_r i.castSucc‖ + 1 := by linarith [norm_nonneg (μ_r i.castSucc)]
            positivity
          · have hsq : (‖μ_r i.castSucc‖ + 1) ^ 2 ≤ R_top ^ 2 :=
              pow_le_pow_left₀ (by positivity) hprev_top 2
            nlinarith
        have hτi : |h * b i| ≤ implicitStepBound B (μ_r i.castSucc) := (hh i).trans hbound_le
        obtain ⟨hmc_ball, hmc_eq, _, _, _, -, -⟩ := stageSolveChoice_spec hτi
        have hmc_norm : ‖μ_c i‖ ≤ R_top :=
          (norm_le_of_mem_closedBall_one hmc_ball).trans hprev_top
        have hBmc : ‖B (μ_c i)‖ ≤ M * R_top :=
          (B.le_opNorm _).trans
            (mul_le_mul (by dsimp [M]; linarith) hmc_norm (norm_nonneg _) (by linarith))
        have hsucc_eq : μ_r i.succ = dScaledCayleyInv (-(h * b i) • B (μ_c i)) (μ_c i) := rfl
        have hdiff_lie : μ_r i.succ - μ_r i.castSucc = (h * b i) • ⁅B (μ_c i), μ_c i⁆ := by
          rw [hsucc_eq, ← hmc_eq, dScaledCayleyInv_neg_smul_eq, dScaledCayleyInv_pos_smul_eq]
          change (1 + ((h * b i) / 2 : ℝ) • B (μ_c i)) * μ_c i *
              (1 - ((h * b i) / 2 : ℝ) • B (μ_c i)) -
            (1 - ((h * b i) / 2 : ℝ) • B (μ_c i)) * μ_c i *
              (1 + ((h * b i) / 2 : ℝ) • B (μ_c i)) =
            (h * b i) • (B (μ_c i) * μ_c i - μ_c i * B (μ_c i))
          simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
            smul_smul]
          module
        have hstep_norm : ‖μ_r i.succ - μ_r i.castSucc‖ ≤ 2 * |h * b i| * M * R_top ^ 2 := by
          rw [hdiff_lie, norm_smul, Real.norm_eq_abs]
          have hbr : ‖⁅B (μ_c i), μ_c i⁆‖ ≤ 2 * M * R_top ^ 2 := by
            change ‖B (μ_c i) * μ_c i - μ_c i * B (μ_c i)‖ ≤ _
            calc ‖B (μ_c i) * μ_c i - μ_c i * B (μ_c i)‖
                ≤ ‖B (μ_c i)‖ * ‖μ_c i‖ + ‖μ_c i‖ * ‖B (μ_c i)‖ :=
                  (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
              _ ≤ (M * R_top) * R_top + R_top * (M * R_top) := by
                  nlinarith [norm_nonneg (μ_c i), norm_nonneg (B (μ_c i))]
              _ = 2 * M * R_top ^ 2 := by ring
          calc |h * b i| * ‖⁅B (μ_c i), μ_c i⁆‖
              ≤ |h * b i| * (2 * M * R_top ^ 2) :=
                mul_le_mul_of_nonneg_left hbr (abs_nonneg _)
            _ = 2 * |h * b i| * M * R_top ^ 2 := by ring
        have hstep_le_one : ‖μ_r i.succ - μ_r i.castSucc‖ ≤ 1 := by
          have hpos : 0 < 8 * M * R_top ^ 2 := by positivity
          have h1 := mul_le_mul_of_nonneg_right (hh i) hpos.le
          change |h * b i| * (8 * M * R_top ^ 2) ≤
            (1 / (8 * M * R_top ^ 2)) * (8 * M * R_top ^ 2) at h1
          rw [one_div_mul_cancel hpos.ne'] at h1
          linarith
        have hfilt : Finset.univ.filter (fun j : Fin s ↦ j.1 < i.succ.1) =
            insert i (Finset.univ.filter (fun j : Fin s ↦ j.1 < i.1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
            Finset.mem_insert]
          exact ⟨fun hj ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
              · exact Or.inr hlt
              · exact Or.inl (Fin.ext heq),
            fun hj ↦ by
              rcases hj with rfl | hlt
              · exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt hlt⟩
        refine ⟨?_, ?_⟩
        · have htri : ‖μ_r i.succ‖ ≤ ‖μ_r i.succ - μ_r i.castSucc‖ + ‖μ_r i.castSucc‖ := by
            simpa using norm_add_le (μ_r i.succ - μ_r i.castSucc) (μ_r i.castSucc)
          simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; linarith [ih.1]
        · rw [hfilt, Finset.sum_insert (by simp)]
          have htri : ‖μ_r i.succ - μ_start‖ ≤
              ‖μ_r i.succ - μ_r i.castSucc‖ + ‖μ_r i.castSucc - μ_start‖ := by
            simpa using norm_add_le (μ_r i.succ - μ_r i.castSucc) (μ_r i.castSucc - μ_start)
          linarith [ih.2]
  have hstage : ∀ i : Fin s,
      dScaledCayleyInv ((h * b i) • B (μ_c i)) (μ_c i) = μ_r i.castSucc ∧
      IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))) ∧
      IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))) ∧
      ‖μ_c i - μ_r i.castSucc‖ ≤ 2 * |h * b i| * M * R_top ^ 2 := fun i ↦ by
    have hi_le : (i.1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast i.isLt.le
    have hcast := (hind i.castSucc).1
    simp only [Fin.val_castSucc] at hcast
    have hprev_top : ‖μ_r i.castSucc‖ + 1 ≤ R_top := by
      dsimp [R_top]; linarith
    have hsq : (‖μ_r i.castSucc‖ + 1) ^ 2 ≤ R_top ^ 2 :=
      pow_le_pow_left₀ (by positivity) hprev_top 2
    have hbound_le : 1 / (8 * M * R_top ^ 2) ≤ implicitStepBound B (μ_r i.castSucc) := by
      rw [implicitStepBound_def]
      exact one_div_le_one_div_of_le (by
        have : 0 < ‖μ_r i.castSucc‖ + 1 := by linarith [norm_nonneg (μ_r i.castSucc)]
        positivity) (by nlinarith)
    obtain ⟨_, heq, hu1, hu2, hdr, -, -⟩ := stageSolveChoice_spec ((hh i).trans hbound_le)
    refine ⟨heq, hu1, hu2, hdr.trans ?_⟩
    have h0 : 0 ≤ 2 * |h * b i| * M := by positivity
    nlinarith
  refine ⟨?_, fun i ↦ ⟨(hstage i).2.1, (hstage i).2.2.1, (hstage i).2.2.2⟩, hind⟩
  rw [isMatrixLeapfrogStep_iff_isStaggeredCayleyStep, isStaggeredCayleyStep_iff]
  exact ⟨rfl, fun i ↦ ⟨(hstage i).1.symm, rfl⟩⟩

private lemma macroStepR_valid_and_ne_of_small_step {s : ℕ} (b : Fin s → ℝ)
    (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (μ₀ : Matrix n n 𝕜) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      IsMatrixLeapfrogStep b B h μ₀ (macroStepR B h b μ₀) (macroStepC B h b μ₀) ∧
      (∀ i : Fin s,
        IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (macroStepC B h b μ₀ i))) ∧
        IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (macroStepC B h b μ₀ i)))) ∧
      ((∑ i : Fin s, b i) ≠ 0 → ⁅B μ₀, μ₀⁆ ≠ 0 → h ≠ 0 →
        macroStepR B h b μ₀ (Fin.last s) ≠ μ₀) := by
  let M : ℝ := ‖B‖ + 1
  let R_top : ℝ := ‖μ₀‖ + (s : ℝ) + 1
  let b_sum : ℝ := (∑ i : Fin s, |b i|) + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg B]
  have hR : 1 ≤ R_top := by
    dsimp [R_top]
    linarith [norm_nonneg μ₀, Nat.cast_nonneg (α := ℝ) s]
  have hb : 1 ≤ b_sum := by
    dsimp [b_sum]
    have : 0 ≤ ∑ i : Fin s, |b i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let δ₁ : ℝ := 1 / (8 * M * R_top ^ 2 * b_sum)
  let K_lip : ℝ := 8 * M ^ 2 * R_top ^ 3 * b_sum ^ 2
  let δ₂ : ℝ := if hbr0 : (∑ i : Fin s, b i) ≠ 0 ∧ ⁅B μ₀, μ₀⁆ ≠ 0 then
      (|∑ i : Fin s, b i| * ‖⁅B μ₀, μ₀⁆‖) / (2 * K_lip)
    else 1
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hK_pos : 0 < K_lip := by dsimp [K_lip]; positivity
  have hδ₂ : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with hbr0
    · exact div_pos (mul_pos (abs_pos.mpr hbr0.1) (norm_pos_iff.mpr hbr0.2)) (by positivity)
    · norm_num
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh ↦ ?_⟩
  have hh₁ : |h| < δ₁ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh₂ : |h| < δ₂ := lt_of_lt_of_le hh (min_le_right _ _)
  have hh_stage : ∀ i : Fin s, |h * b i| ≤ 1 / (8 * M * R_top ^ 2) := fun i ↦ by
    have hbi : |b i| ≤ b_sum := by
      dsimp [b_sum]
      have hle : |b i| ≤ ∑ j : Fin s, |b j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (b j)) (Finset.mem_univ i)
      linarith
    rw [abs_mul]
    calc |h| * |b i| ≤ δ₁ * b_sum :=
          mul_le_mul hh₁.le hbi (abs_nonneg _) hδ₁.le
      _ = 1 / (8 * M * R_top ^ 2) := by
          dsimp [δ₁]; field_simp
  obtain ⟨hstep, hunits, hind⟩ := macroStep_valid_of_bound B b (norm_nonneg μ₀) le_rfl hh_stage
  refine ⟨hstep, fun i ↦ ⟨(hunits i).1, (hunits i).2.1⟩, fun hbsum hbr_ne hh_ne heq ↦ ?_⟩
  let μ_r := macroStepR B h b μ₀
  let μ_c := macroStepC B h b μ₀
  have hinc := hstep.last_sub_first_eq_sum_lie
  change μ_r (Fin.last s) - μ₀ = h • ∑ i : Fin s, b i • ⁅B (μ_c i), μ_c i⁆ at hinc
  have heq' : μ_r (Fin.last s) = μ₀ := heq
  rw [heq', sub_self] at hinc
  have hsum_zero : (∑ i : Fin s, b i • ⁅B (μ_c i), μ_c i⁆) = 0 :=
    (smul_eq_zero.mp hinc.symm).resolve_left hh_ne
  have hdrift_c : ∀ i : Fin s, ‖μ_c i - μ₀‖ ≤ 2 * |h| * M * R_top ^ 2 * b_sum := fun i ↦ by
    have htri : ‖μ_c i - μ₀‖ ≤ ‖μ_c i - μ_r i.castSucc‖ + ‖μ_r i.castSucc - μ₀‖ := by
      simpa using norm_add_le (μ_c i - μ_r i.castSucc) (μ_r i.castSucc - μ₀)
    have hsub_sum :
        (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < (i.castSucc).1),
          2 * |h * b j| * M * R_top ^ 2) + 2 * |h * b i| * M * R_top ^ 2 ≤
        ∑ j : Fin s, 2 * |h * b j| * M * R_top ^ 2 := by
      have hmem_not : i ∉ Finset.univ.filter (fun j : Fin s ↦ j.1 < (i.castSucc).1) := by simp
      have hsum_ins := Finset.sum_insert
        (f := fun j : Fin s ↦ 2 * |h * b j| * M * R_top ^ 2) hmem_not
      rw [add_comm, ← hsum_ins]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ by positivity
    have htot : (∑ j : Fin s, 2 * |h * b j| * M * R_top ^ 2) ≤
        2 * |h| * M * R_top ^ 2 * b_sum := by
      have heq_s : (∑ j : Fin s, 2 * |h * b j| * M * R_top ^ 2) =
          (2 * |h| * M * R_top ^ 2) * ∑ j : Fin s, |b j| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul]; ring
      rw [heq_s]
      exact mul_le_mul_of_nonneg_left (by dsimp [b_sum]; linarith) (by positivity)
    linarith [(hunits i).2.2, (hind i.castSucc).2]
  have hmc_norm : ∀ i : Fin s, ‖μ_c i‖ ≤ R_top := fun i ↦ by
    have h1 : ‖μ_c i - μ₀‖ ≤ 2 * δ₁ * M * R_top ^ 2 * b_sum :=
      (hdrift_c i).trans (by
        have : 0 ≤ 2 * M * R_top ^ 2 * b_sum := by positivity
        nlinarith [hh₁.le])
    have h2 : 2 * δ₁ * M * R_top ^ 2 * b_sum = 1 / 4 := by dsimp [δ₁]; field_simp; norm_num
    have htri : ‖μ_c i‖ ≤ ‖μ_c i - μ₀‖ + ‖μ₀‖ := by simpa using norm_add_le (μ_c i - μ₀) μ₀
    dsimp [R_top]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hbr_diff : ∀ i : Fin s,
      ‖⁅B (μ_c i), μ_c i⁆ - ⁅B μ₀, μ₀⁆‖ ≤ 4 * M * R_top * ‖μ_c i - μ₀‖ := fun i ↦ by
    have hid : ⁅B (μ_c i), μ_c i⁆ - ⁅B μ₀, μ₀⁆ =
        ((B (μ_c i) - B μ₀) * μ_c i + B μ₀ * (μ_c i - μ₀)) -
          ((μ_c i - μ₀) * B (μ_c i) + μ₀ * (B (μ_c i) - B μ₀)) := by
      change (B (μ_c i) * μ_c i - μ_c i * B (μ_c i)) - (B μ₀ * μ₀ - μ₀ * B μ₀) = _
      noncomm_ring
    have hμ₀_R : ‖μ₀‖ ≤ R_top := by dsimp [R_top]; linarith [Nat.cast_nonneg (α := ℝ) s]
    have hBd : ‖B (μ_c i) - B μ₀‖ ≤ M * ‖μ_c i - μ₀‖ := by
      rw [← map_sub]; exact (B.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _))
    have hBc : ‖B (μ_c i)‖ ≤ M * R_top :=
      (B.le_opNorm _).trans (mul_le_mul (by dsimp [M]; linarith) (hmc_norm i)
        (norm_nonneg _) (by linarith))
    have hB0 : ‖B μ₀‖ ≤ M * R_top :=
      (B.le_opNorm _).trans (mul_le_mul (by dsimp [M]; linarith) hμ₀_R
        (norm_nonneg _) (by linarith))
    rw [hid]
    have t1 : ‖(B (μ_c i) - B μ₀) * μ_c i‖ ≤ M * R_top * ‖μ_c i - μ₀‖ :=
      (norm_mul_le _ _).trans (by
        calc ‖B (μ_c i) - B μ₀‖ * ‖μ_c i‖ ≤ (M * ‖μ_c i - μ₀‖) * R_top :=
              mul_le_mul hBd (hmc_norm i) (norm_nonneg _) (by positivity)
          _ = M * R_top * ‖μ_c i - μ₀‖ := by ring)
    have t2 : ‖B μ₀ * (μ_c i - μ₀)‖ ≤ M * R_top * ‖μ_c i - μ₀‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hB0 (norm_nonneg _))
    have t3 : ‖(μ_c i - μ₀) * B (μ_c i)‖ ≤ M * R_top * ‖μ_c i - μ₀‖ :=
      (norm_mul_le _ _).trans (by
        calc ‖μ_c i - μ₀‖ * ‖B (μ_c i)‖ ≤ ‖μ_c i - μ₀‖ * (M * R_top) :=
              mul_le_mul_of_nonneg_left hBc (norm_nonneg _)
          _ = M * R_top * ‖μ_c i - μ₀‖ := by ring)
    have t4 : ‖μ₀ * (B (μ_c i) - B μ₀)‖ ≤ M * R_top * ‖μ_c i - μ₀‖ :=
      (norm_mul_le _ _).trans (by
        calc ‖μ₀‖ * ‖B (μ_c i) - B μ₀‖ ≤ R_top * (M * ‖μ_c i - μ₀‖) :=
              mul_le_mul hμ₀_R hBd (norm_nonneg _) (by linarith)
          _ = M * R_top * ‖μ_c i - μ₀‖ := by ring)
    have hsum : ‖((B (μ_c i) - B μ₀) * μ_c i + B μ₀ * (μ_c i - μ₀)) -
        ((μ_c i - μ₀) * B (μ_c i) + μ₀ * (B (μ_c i) - B μ₀))‖ ≤
        ‖(B (μ_c i) - B μ₀) * μ_c i‖ + ‖B μ₀ * (μ_c i - μ₀)‖ +
          (‖(μ_c i - μ₀) * B (μ_c i)‖ + ‖μ₀ * (B (μ_c i) - B μ₀)‖) :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    linarith
  have herr : ‖(∑ i : Fin s, b i • ⁅B (μ_c i), μ_c i⁆) - (∑ i : Fin s, b i) • ⁅B μ₀, μ₀⁆‖ ≤
      |h| * K_lip := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc (∑ i : Fin s, ‖b i • ⁅B (μ_c i), μ_c i⁆ - b i • ⁅B μ₀, μ₀⁆‖)
        ≤ ∑ i : Fin s, |b i| * (8 * |h| * M ^ 2 * R_top ^ 3 * b_sum) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← smul_sub, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ‖⁅B (μ_c i), μ_c i⁆ - ⁅B μ₀, μ₀⁆‖
              ≤ 4 * M * R_top * (2 * |h| * M * R_top ^ 2 * b_sum) :=
                (hbr_diff i).trans (mul_le_mul_of_nonneg_left (hdrift_c i) (by positivity))
            _ = 8 * |h| * M ^ 2 * R_top ^ 3 * b_sum := by ring
      _ = (∑ i : Fin s, |b i|) * (8 * |h| * M ^ 2 * R_top ^ 3 * b_sum) := by
          rw [← Finset.sum_mul]
      _ ≤ b_sum * (8 * |h| * M ^ 2 * R_top ^ 3 * b_sum) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [b_sum]; linarith
      _ = |h| * K_lip := by dsimp [K_lip]; ring
  rw [hsum_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs] at herr
  have hh₂' : |h| * K_lip < (|∑ i : Fin s, b i| * ‖⁅B μ₀, μ₀⁆‖) / 2 := by
    have hd2 : δ₂ = (|∑ i : Fin s, b i| * ‖⁅B μ₀, μ₀⁆‖) / (2 * K_lip) :=
      dite_eq_left ⟨hbsum, hbr_ne⟩
    rw [hd2] at hh₂
    have hmul := mul_lt_mul_of_pos_right hh₂ hK_pos
    calc |h| * K_lip < ((|∑ i : Fin s, b i| * ‖⁅B μ₀, μ₀⁆‖) / (2 * K_lip)) * K_lip := hmul
      _ = (|∑ i : Fin s, b i| * ‖⁅B μ₀, μ₀⁆‖) / 2 := by field_simp
  have hpos_rhs : 0 < |∑ i : Fin s, b i| * ‖⁅B μ₀, μ₀⁆‖ :=
    mul_pos (abs_pos.mpr hbsum) (norm_pos_iff.mpr hbr_ne)
  linarith

private lemma macroStepR_last_ne_of_small_step {s : ℕ} (b : Fin s → ℝ)
    (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (μ₀ : Matrix n n 𝕜) :
    ∃ δ_one : ℝ, 0 < δ_one ∧ ∀ h : ℝ, |h| < δ_one →
      (∑ i : Fin s, b i) ≠ 0 → ⁅B μ₀, μ₀⁆ ≠ 0 → h ≠ 0 →
        macroStepR B h b μ₀ (Fin.last s) ≠ μ₀ := by
  obtain ⟨δ, hδ, hspec⟩ := macroStepR_valid_and_ne_of_small_step b B μ₀
  exact ⟨δ, hδ, fun h hh ↦ (hspec h hh).2.2⟩

/-- **Single-Step SDIRK Existence & Non-Stationarity**: for any `s`-stage weights `b`, continuous
linear generator `B`, and initial state `μ₀`, there exists `δ > 0` such that every `|h| < δ`
admits a genuine `IsMatrixLeapfrogStep` with invertible stage Cayley factors; moreover, if
`∑ i, b i ≠ 0`, `⁅B μ₀, μ₀⁆ ≠ 0`, and `h ≠ 0`, then the step output is strictly non-stationary
(`μ_r (Fin.last s) ≠ μ₀`). -/
theorem exists_isMatrixLeapfrogStep_of_small_step {s : ℕ} (b : Fin s → ℝ)
    (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (μ₀ : Matrix n n 𝕜) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin (s + 1) → Matrix n n 𝕜) (μ_c : Fin s → Matrix n n 𝕜),
        IsMatrixLeapfrogStep b B h μ₀ μ_r μ_c ∧
        (∀ i : Fin s, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))) ∧
          IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i)))) ∧
        ((∑ i : Fin s, b i) ≠ 0 → ⁅B μ₀, μ₀⁆ ≠ 0 → h ≠ 0 → μ_r (Fin.last s) ≠ μ₀) := by
  obtain ⟨δ, hδ, hspec⟩ := macroStepR_valid_and_ne_of_small_step b B μ₀
  exact ⟨δ, hδ, fun h hh ↦ ⟨macroStepR B h b μ₀, macroStepC B h b μ₀, hspec h hh⟩⟩

/-- **Uniform Multi-Step `IsAlgorithm1Trajectory` Existence**: for any `N_steps : ℕ`, `s`-stage
weights `b : Fin s → ℝ`, continuous linear generator `B`, and initial state `μ₀`, there exists
`δ > 0` such that every `|h| < δ` admits a full `N_steps`-step `IsAlgorithm1Trajectory` with
invertible stage Cayley factors, closed-set invariance (when invariant under
`implicitStepFixedPointMap`), and `1`-step non-stationarity when `0 < N_steps`, `∑ i, b i ≠ 0`,
`⁅B μ₀, μ₀⁆ ≠ 0`, and `h ≠ 0`. -/
theorem exists_isAlgorithm1Trajectory_of_small_step {N_steps s : ℕ} (b : Fin s → ℝ)
    (B : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (μ₀ : Matrix n n 𝕜) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∃ (μ_r : Fin N_steps → Fin (s + 1) → Matrix n n 𝕜)
        (μ_c : Fin N_steps → Fin s → Matrix n n 𝕜)
        (μ_full : Fin (N_steps + 1) → Matrix n n 𝕜),
        IsAlgorithm1Trajectory b B h μ₀ μ_r μ_c μ_full ∧
        (∀ (m : Fin N_steps) (i : Fin s),
          IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c m i))) ∧
          IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c m i)))) ∧
        (∀ (C : Set (Matrix n n 𝕜)), IsClosed C → μ₀ ∈ C →
          (∀ τ μ_prev X, μ_prev ∈ C → X ∈ C → implicitStepFixedPointMap B τ μ_prev X ∈ C) →
          (∀ (τ : ℝ) X, X ∈ C → dScaledCayleyInv (-τ • B X) X ∈ C) →
          (∀ k : Fin (N_steps + 1), μ_full k ∈ C) ∧
          (∀ m i, μ_c m i ∈ C) ∧ (∀ m r, μ_r m r ∈ C)) ∧
        (∀ (hN : 0 < N_steps), (∑ i : Fin s, b i) ≠ 0 → ⁅B μ₀, μ₀⁆ ≠ 0 → h ≠ 0 →
          μ_full ⟨1, Nat.succ_lt_succ hN⟩ ≠ μ₀) := by
  let M : ℝ := ‖B‖ + 1
  let R_max : ℝ := ‖μ₀‖ + (N_steps * s : ℝ) + (s : ℝ) + 1
  let b_sum : ℝ := (∑ i : Fin s, |b i|) + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg B]
  have hR : 1 ≤ R_max := by
    dsimp [R_max]
    have hns : 0 ≤ (N_steps * s : ℝ) := by positivity
    linarith [norm_nonneg μ₀, Nat.cast_nonneg (α := ℝ) s]
  have hb : 1 ≤ b_sum := by
    dsimp [b_sum]
    have : 0 ≤ ∑ i : Fin s, |b i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  obtain ⟨δ_one, hδ_one, hone_ne⟩ := macroStepR_last_ne_of_small_step b B μ₀
  let δ_unif : ℝ := 1 / (8 * M * R_max ^ 2 * b_sum)
  have hδ_unif : 0 < δ_unif := by dsimp [δ_unif]; positivity
  refine ⟨min δ_unif δ_one, lt_min hδ_unif hδ_one, fun h hh ↦ ?_⟩
  have hh_u : |h| < δ_unif := lt_of_lt_of_le hh (min_le_left _ _)
  have hh_1 : |h| < δ_one := lt_of_lt_of_le hh (min_le_right _ _)
  let μ_full : Fin (N_steps + 1) → Matrix n n 𝕜 :=
    Fin.induction μ₀ fun _ μ_prev ↦ macroStepR B h b μ_prev (Fin.last s)
  let μ_r : Fin N_steps → Fin (s + 1) → Matrix n n 𝕜 := fun m ↦
    macroStepR B h b (μ_full m.castSucc)
  let μ_c : Fin N_steps → Fin s → Matrix n n 𝕜 := fun m ↦
    macroStepC B h b (μ_full m.castSucc)
  have hh_stage_top : ∀ i : Fin s, |h * b i| ≤ 1 / (8 * M * R_max ^ 2) := fun i ↦ by
    have hbi : |b i| ≤ b_sum := by
      dsimp [b_sum]
      have hle : |b i| ≤ ∑ j : Fin s, |b j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (b j)) (Finset.mem_univ i)
      linarith
    rw [abs_mul]
    calc |h| * |b i| ≤ δ_unif * b_sum := mul_le_mul hh_u.le hbi (abs_nonneg _) hδ_unif.le
      _ = 1 / (8 * M * R_max ^ 2) := by dsimp [δ_unif]; field_simp
  have hfull_norm : ∀ k : Fin (N_steps + 1), ‖μ_full k‖ ≤ ‖μ₀‖ + (k.1 * s : ℝ) := fun k ↦ by
    induction k using Fin.induction with
    | zero =>
        change ‖μ₀‖ ≤ ‖μ₀‖ + ((0 : Fin (N_steps + 1)).1 : ℝ) * (s : ℝ)
        simp
    | succ m ih =>
        simp only [Fin.val_castSucc] at ih
        have hm_le : (m.1 : ℝ) * (s : ℝ) ≤ (N_steps : ℝ) * (s : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast m.isLt.le) (Nat.cast_nonneg s)
        have htop_le : ‖μ₀‖ + (m.1 * s : ℝ) + (s : ℝ) + 1 ≤ R_max := by
          dsimp [R_max]; linarith
        have hsq : (‖μ₀‖ + (m.1 * s : ℝ) + (s : ℝ) + 1) ^ 2 ≤ R_max ^ 2 :=
          pow_le_pow_left₀ (by positivity) htop_le 2
        have hh_m : ∀ i : Fin s, |h * b i| ≤
            1 / (8 * M * (‖μ₀‖ + (m.1 * s : ℝ) + (s : ℝ) + 1) ^ 2) := fun i ↦
          (hh_stage_top i).trans <| one_div_le_one_div_of_le (by positivity) (by nlinarith)
        obtain ⟨_, _, hind⟩ := macroStep_valid_of_bound B b (by positivity) ih hh_m
        have hlast := (hind (Fin.last s)).1
        simp only [Fin.val_last] at hlast
        change ‖macroStepR B h b (μ_full m.castSucc) (Fin.last s)‖ ≤ _
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; linarith
  have hm_valid : ∀ m : Fin N_steps,
      IsMatrixLeapfrogStep b B h (μ_full m.castSucc) (μ_r m) (μ_c m) ∧
      (∀ i : Fin s, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c m i))) ∧
        IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c m i)))) := fun m ↦ by
    have hm_le : (m.1 : ℝ) * (s : ℝ) ≤ (N_steps : ℝ) * (s : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast m.isLt.le) (Nat.cast_nonneg s)
    have htop_le : ‖μ₀‖ + (m.1 * s : ℝ) + (s : ℝ) + 1 ≤ R_max := by dsimp [R_max]; linarith
    have hsq : (‖μ₀‖ + (m.1 * s : ℝ) + (s : ℝ) + 1) ^ 2 ≤ R_max ^ 2 :=
      pow_le_pow_left₀ (by positivity) htop_le 2
    have hh_m : ∀ i : Fin s, |h * b i| ≤
        1 / (8 * M * (‖μ₀‖ + (m.1 * s : ℝ) + (s : ℝ) + 1) ^ 2) := fun i ↦
      (hh_stage_top i).trans <| one_div_le_one_div_of_le (by positivity) (by nlinarith)
    obtain ⟨hstep, hun, _⟩ :=
      macroStep_valid_of_bound B b (by positivity) (hfull_norm m.castSucc) hh_m
    exact ⟨hstep, fun i ↦ ⟨(hun i).1, (hun i).2.1⟩⟩
  have htraj : IsAlgorithm1Trajectory b B h μ₀ μ_r μ_c μ_full :=
    ⟨rfl, fun m ↦ ⟨(hm_valid m).1, rfl⟩⟩
  refine ⟨μ_r, μ_c, μ_full, htraj, fun m i ↦ (hm_valid m).2 i, ?_, ?_⟩
  · intro C hC h0C hΦC hupdC
    have hstepC : ∀ m : Fin N_steps, μ_full m.castSucc ∈ C →
        (∀ r : Fin (s + 1), μ_r m r ∈ C) ∧ (∀ i : Fin s, μ_c m i ∈ C) := fun m hmC ↦ by
      have hm_le : (m.1 : ℝ) * (s : ℝ) ≤ (N_steps : ℝ) * (s : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast m.isLt.le) (Nat.cast_nonneg s)
      have htop_le : ‖μ₀‖ + (m.1 * s : ℝ) + (s : ℝ) + 1 ≤ R_max := by dsimp [R_max]; linarith
      have hsq : (‖μ₀‖ + (m.1 * s : ℝ) + (s : ℝ) + 1) ^ 2 ≤ R_max ^ 2 :=
        pow_le_pow_left₀ (by positivity) htop_le 2
      have hh_m : ∀ i : Fin s, |h * b i| ≤
          1 / (8 * M * (‖μ₀‖ + (m.1 * s : ℝ) + (s : ℝ) + 1) ^ 2) := fun i ↦
        (hh_stage_top i).trans <| one_div_le_one_div_of_le (by positivity) (by nlinarith)
      obtain ⟨_, _, hind⟩ :=
        macroStep_valid_of_bound B b (by positivity) (hfull_norm m.castSucc) hh_m
      have hrC : ∀ r : Fin (s + 1), μ_r m r ∈ C := fun r ↦ by
        induction r using Fin.induction with
        | zero => exact hmC
        | succ i ih =>
            have hi_le : (i.1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast i.isLt.le
            have hcast := (hind i.castSucc).1
            simp only [Fin.val_castSucc] at hcast
            have hprev_R : ‖μ_r m i.castSucc‖ + 1 ≤ R_max := by
              linarith
            have hsq_i : (‖μ_r m i.castSucc‖ + 1) ^ 2 ≤ R_max ^ 2 :=
              pow_le_pow_left₀ (by positivity) hprev_R 2
            have hτi : |h * b i| ≤ implicitStepBound B (μ_r m i.castSucc) :=
              (hh_stage_top i).trans <| by
                rw [implicitStepBound_def]
                exact one_div_le_one_div_of_le (by
                  have hpos_i : 0 < ‖μ_r m i.castSucc‖ + 1 := by
                    linarith [norm_nonneg (μ_r m i.castSucc)]
                  positivity) (by nlinarith)
            have hmcC : μ_c m i ∈ C :=
              (stageSolveChoice_spec hτi).2.2.2.2.2.1 C hC ih (fun X hX ↦ hΦC _ _ _ ih hX)
            change dScaledCayleyInv (-(h * b i) • B (μ_c m i)) (μ_c m i) ∈ C
            exact hupdC (h * b i) (μ_c m i) hmcC
      refine ⟨hrC, fun i ↦ ?_⟩
      have hi_le : (i.1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast i.isLt.le
      have hcast := (hind i.castSucc).1
      simp only [Fin.val_castSucc] at hcast
      have hprev_R : ‖μ_r m i.castSucc‖ + 1 ≤ R_max := by
        linarith
      have hsq_i : (‖μ_r m i.castSucc‖ + 1) ^ 2 ≤ R_max ^ 2 :=
        pow_le_pow_left₀ (by positivity) hprev_R 2
      have hτi : |h * b i| ≤ implicitStepBound B (μ_r m i.castSucc) :=
        (hh_stage_top i).trans <| by
          rw [implicitStepBound_def]
          exact one_div_le_one_div_of_le (by
            have hpos_i : 0 < ‖μ_r m i.castSucc‖ + 1 := by
              linarith [norm_nonneg (μ_r m i.castSucc)]
            positivity) (by nlinarith)
      exact (stageSolveChoice_spec hτi).2.2.2.2.2.1 C hC (hrC i.castSucc)
        (fun X hX ↦ hΦC _ _ _ (hrC i.castSucc) hX)
    have hfullC : ∀ k : Fin (N_steps + 1), μ_full k ∈ C := fun k ↦ by
      induction k using Fin.induction with
      | zero => rw [htraj.1]; exact h0C
      | succ m ih => rw [(htraj.2 m).2]; exact (hstepC m ih).1 (Fin.last s)
    exact ⟨hfullC, fun m i ↦ (hstepC m (hfullC m.castSucc)).2 i,
      fun m r ↦ (hstepC m (hfullC m.castSucc)).1 r⟩
  · intro hN hbsum hbr_ne hh_ne
    have hidx : (⟨1, Nat.succ_lt_succ hN⟩ : Fin (N_steps + 1)) =
        (⟨0, hN⟩ : Fin N_steps).succ := rfl
    have hstep1 : μ_full ⟨1, Nat.succ_lt_succ hN⟩ = macroStepR B h b μ₀ (Fin.last s) := by
      rw [hidx]
      rfl
    rw [hstep1]
    exact hone_ne h hh_1 hbsum hbr_ne hh_ne

end NonlinearStageSolve

end Papers.arxiv_2112_13721

end
