module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Navid Noroozi, "Distributed Multi-Step Model Predictive Control for Consensus",
arXiv:2602.14714 (v1), https://arxiv.org/abs/2602.14714. Original paper copyright (c) 2026 Navid
Noroozi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Open-Loop Multi-Step Reachability Balls for Discrete-Time Linear Systems

This module formalizes the $M$-step controllability block matrix, the smallest singular value of
a real matrix with codomain $\mathbb{R}^d$, the quantitative surjective ball-image estimate via the
minimum singular value, and the open-loop $M$-step reachability ball for discrete-time linear
time-invariant (LTI) systems $x(k + 1) = A x(k) + B u(k)$ with Euclidean input constraints,
together with a concrete two-dimensional double-integrator witness.

## Main declarations

- `Matrix.controllabilityBlockMatrix`, `Matrix.controllabilityBlockMatrix_def`,
  `Matrix.controllabilityBlockMatrix_apply`,
  `Matrix.controlTrajectory_eq_pow_add_controllabilityBlockMatrix`: the $M$-step controllability
  block matrix $[B \;\; A B \;\; \dots \;\; A^{M-1} B]$ and the lifted trajectory identity.
- `Matrix.minSingularValue`, `Matrix.minSingularValue_def`, `Matrix.minSingularValue_of_pos`,
  `Matrix.minSingularValue_nonneg`, `Matrix.minSingularValue_pos_of_rank_eq`,
  `Matrix.exists_norm_le_toEuclideanLin_eq_of_rank_eq`: the $d$-th singular value
  $\sigma_{\min}(C)$ and right-inverse norm control on closed Euclidean balls when
  $\mathrm{rank}(C) = d$.
- `Matrix.ltiReachableSet`, `Matrix.ltiReachableSet_def`, `Matrix.mem_ltiReachableSet_iff`,
  `Matrix.exists_ltiSteering_of_mem_closedBall`, `Matrix.closedBall_subset_ltiReachableSet`:
  the $M$-step open-loop reachable set and the reachability ball inclusion around $A^M \xi$ of
  radius $\sigma_{\min}(C_M) r_u$.
- `Matrix.doubleIntegratorA`, `Matrix.doubleIntegratorB`,
  `Matrix.rank_controllabilityBlockMatrix_doubleIntegrator`,
  `Matrix.minSingularValue_controllabilityBlockMatrix_doubleIntegrator_pos`: a non-degenerate
  two-dimensional double-integrator witness with full-rank two-step controllability matrix.

## Source correspondence

Formalizes Section `sec:linear-dynamics`, Lemma `\label{lem:reach_ball}` of
`asymptotic_consensus.tex`:
- `\label{lem:reach_ball}`: `Matrix.controllabilityBlockMatrix`,
  `Matrix.controlTrajectory_eq_pow_add_controllabilityBlockMatrix`, `Matrix.minSingularValue`,
  `Matrix.exists_norm_le_toEuclideanLin_eq_of_rank_eq`, `Matrix.ltiReachableSet`,
  `Matrix.exists_ltiSteering_of_mem_closedBall`, `Matrix.closedBall_subset_ltiReachableSet`.

## Formalization notes

In the proof of `\label{lem:reach_ball}` in `asymptotic_consensus.tex`, the controllability matrix
is ordered as $C_{i,M} = [B_i \;\; A_i B_i \;\; \dots \;\; A_i^{M-1} B_i]$ while the stacked input
vector is written as $(u(0)^\top, \dots, u(M - 1)^\top)^\top$. Matching
$x_i(M) = A_i^M \xi + \sum_{k=0}^{M-1} A_i^{M - 1 - k} B_i u(k)$ against $C_{i,M} U$ requires
stacking the inputs in reverse time order $(u(M - 1)^\top, \dots, u(0)^\top)^\top$, as recorded in
`Matrix.controlTrajectory_eq_pow_add_controllabilityBlockMatrix`. The lemma statement and ball
radius are unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2602_14714

namespace Matrix

open _root_.Matrix

/-! ### $M$-step controllability block matrix -/

section ControllabilityBlockMatrix

variable {d m : ℕ}

/-- The $M$-step controllability block matrix
$C_M(A, B) = [B \;\; A B \;\; \dots \;\; A^{M-1} B] \in \mathbb{R}^{d \times (M m)}$, indexed by
columns `Fin M × Fin m` whose block `j` is $A^j B$. -/
def controllabilityBlockMatrix (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (M : ℕ) : Matrix (Fin d) (Fin M × Fin m) ℝ :=
  fun r c ↦ (A ^ c.1.val * B) r c.2

/-- Defining entry formula for `Matrix.controllabilityBlockMatrix`. -/
theorem controllabilityBlockMatrix_def (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (M : ℕ) :
    controllabilityBlockMatrix A B M = fun r c ↦ (A ^ c.1.val * B) r c.2 := rfl

@[simp]
lemma controllabilityBlockMatrix_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (M : ℕ) (r : Fin d) (c : Fin M × Fin m) :
    controllabilityBlockMatrix A B M r c = (A ^ c.1.val * B) r c.2 := rfl

/-- Lifted $M$-step state relation expressing `Matrix.controlTrajectory` in Euclidean coordinates
as $A^M \xi + C_M(A, B) U$, where $U$ stacks the inputs $u(M - 1), \dots, u(0)$ in reverse time
order. -/
theorem controlTrajectory_eq_pow_add_controllabilityBlockMatrix
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) (M : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (controlTrajectory A B ξ.ofLp (fun k ↦ (u k).ofLp) M) =
      toEuclideanLin (A ^ M) ξ +
        toEuclideanLin (controllabilityBlockMatrix A B M)
          (WithLp.toLp 2 (fun c : Fin M × Fin m ↦ (u (M - 1 - c.1.val)).ofLp c.2)) := by
  ext r
  rw [controlTrajectory_eq_pow_add_sum]
  simp only [PiLp.add_apply, toLpLin_apply, Pi.add_apply, Finset.sum_apply]
  congr 1
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  have hsum :
      ∑ j : Fin M, ∑ l : Fin m,
          controllabilityBlockMatrix A B M r (j, l) * (u (M - 1 - j.val)).ofLp l =
        ∑ j : Fin M, ((A ^ j.val * B) *ᵥ (u (M - 1 - j.val)).ofLp) r := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mulVec, dotProduct]
  rw [hsum, ← Fin.sum_univ_eq_sum_range (fun k ↦ ((A ^ (M - 1 - k) * B) *ᵥ (u k).ofLp) r)]
  refine Eq.trans ?_ (Equiv.sum_comp Fin.revPerm
    (fun j : Fin M ↦ ((A ^ j.val * B) *ᵥ (u (M - 1 - j.val)).ofLp) r))
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : M - 1 - j.val = M - (j.val + 1) := by omega
  have h2 : M - 1 - (M - (j.val + 1)) = j.val := by omega
  simp [Fin.revPerm_apply, Fin.val_rev, h1, h2]

end ControllabilityBlockMatrix

/-! ### Smallest singular value and surjective Euclidean ball image -/

section MinSingularValue

variable {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The smallest ($d$-th) singular value $\sigma_{\min}(C)$ of a matrix
$C \in \mathbb{R}^{d \times \kappa}$, defined as the `(d - 1)`-st singular value of
`Matrix.toEuclideanLin C` when `0 < d` and `0` when `d = 0`. -/
noncomputable def minSingularValue (C : Matrix (Fin d) κ ℝ) : ℝ :=
  if 0 < d then (toEuclideanLin C).singularValues (d - 1) else 0

/-- Defining expression for `Matrix.minSingularValue`. -/
theorem minSingularValue_def (C : Matrix (Fin d) κ ℝ) :
    minSingularValue C = if 0 < d then (toEuclideanLin C).singularValues (d - 1) else 0 := rfl

/-- For positive codomain dimension `0 < d`, `Matrix.minSingularValue C` equals the `(d - 1)`-st
singular value of `Matrix.toEuclideanLin C`. -/
theorem minSingularValue_of_pos (C : Matrix (Fin d) κ ℝ) (hd : 0 < d) :
    minSingularValue C = (toEuclideanLin C).singularValues (d - 1) := by
  simp [minSingularValue_def, hd]

@[simp]
lemma minSingularValue_zero (C : Matrix (Fin 0) κ ℝ) : minSingularValue C = 0 := by
  simp [minSingularValue_def]

/-- `Matrix.minSingularValue C` is always nonnegative. -/
theorem minSingularValue_nonneg (C : Matrix (Fin d) κ ℝ) : 0 ≤ minSingularValue C := by
  rw [minSingularValue_def]
  split_ifs
  · exact (toEuclideanLin C).singularValues_nonneg (d - 1)
  · exact le_rfl

/-- The rank of `Matrix.toEuclideanLin C` agrees with the matrix rank `C.rank`. -/
private lemma finrank_range_toEuclideanLin (C : Matrix (Fin d) κ ℝ) :
    Module.finrank ℝ (LinearMap.range (toEuclideanLin C)) = C.rank := by
  let eDom := WithLp.linearEquiv 2 ℝ (κ → ℝ)
  let eCod := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  have hlin : toEuclideanLin C =
      eCod.symm.toLinearMap ∘ₗ C.mulVecLin ∘ₗ eDom.toLinearMap := by
    ext x r
    rfl
  rw [hlin, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq, Matrix.rank]

/-- A real $d \times \kappa$ matrix of full row rank `d > 0` has strictly positive smallest
singular value. -/
theorem minSingularValue_pos_of_rank_eq {C : Matrix (Fin d) κ ℝ} (hd : 0 < d)
    (hrank : C.rank = d) : 0 < minSingularValue C := by
  rw [minSingularValue_of_pos C hd, LinearMap.singularValues_pos_iff_lt_finrank_range,
    finrank_range_toEuclideanLin, hrank]
  omega

/-- Surjective Euclidean ball-image estimate: if a real $d \times \kappa$ matrix `C` has full row
rank `d > 0` and `‖y‖ ≤ minSingularValue C * r` with `0 ≤ r`, then there exists a preimage `v`
with `toEuclideanLin C v = y` and `‖v‖ ≤ r`. -/
theorem exists_norm_le_toEuclideanLin_eq_of_rank_eq {C : Matrix (Fin d) κ ℝ} (hd : 0 < d)
    (hrank : C.rank = d) {r : ℝ} (hr : 0 ≤ r) {y : EuclideanSpace ℝ (Fin d)}
    (hy : ‖y‖ ≤ minSingularValue C * r) :
    ∃ v : EuclideanSpace ℝ κ, toEuclideanLin C v = y ∧ ‖v‖ ≤ r := by
  let T : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := toEuclideanLin C
  let S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ κ := LinearMap.adjoint T
  let u := S.rightSingularBasis
  have hσ_pos : 0 < minSingularValue C := minSingularValue_pos_of_rank_eq hd hrank
  have hσ_eq : minSingularValue C = T.singularValues (d - 1) := minSingularValue_of_pos C hd
  let n := Module.finrank ℝ (EuclideanSpace ℝ (Fin d))
  have hfin : n = d := finrank_euclideanSpace_fin
  have hσ_ge : ∀ i : Fin n, minSingularValue C ≤ T.singularValues i := by
    intro i
    rw [hσ_eq]
    exact T.singularValues_antitone (by omega)
  have hσ_ne : ∀ i : Fin n, T.singularValues i ≠ 0 :=
    fun i ↦ (hσ_pos.trans_le (hσ_ge i)).ne'
  have hTS : ∀ i : Fin n, T (S (u i)) = (T.singularValues i ^ 2) • u i := by
    intro i
    have hcomp := S.adjoint_comp_self_rightSingularBasis i
    simpa [T, S, u, LinearMap.adjoint_adjoint, LinearMap.singularValues_adjoint] using hcomp
  let w : EuclideanSpace ℝ (Fin d) :=
    ∑ i : Fin n, ((T.singularValues i ^ 2)⁻¹ * inner ℝ (u i) y) • u i
  have hSw_eq : T (S w) = y := by
    have hTw : T (S w) = ∑ i : Fin n, inner ℝ (u i) y • u i := by
      simp only [w, map_sum, map_smul, hTS, smul_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : T.singularValues i ^ 2 ≠ 0 := pow_ne_zero 2 (hσ_ne i)
      rw [mul_right_comm, inv_mul_cancel₀ hsq, one_mul]
    rw [hTw, u.sum_repr' y]
  refine ⟨S w, hSw_eq, ?_⟩
  have hnorm_sq : ‖S w‖ ^ 2 = ∑ i : Fin n, (T.singularValues i ^ 2)⁻¹ * inner ℝ (u i) y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right S w (S w)]
    have hadj : LinearMap.adjoint S = T := LinearMap.adjoint_adjoint T
    rw [hadj, hSw_eq]
    simp only [w, sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum_le :
      ∑ i : Fin n, (T.singularValues i ^ 2)⁻¹ * inner ℝ (u i) y ^ 2 ≤
        ∑ i : Fin n, (minSingularValue C ^ 2)⁻¹ * inner ℝ (u i) y ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq_le : minSingularValue C ^ 2 ≤ T.singularValues i ^ 2 :=
      pow_le_pow_left₀ hσ_pos.le (hσ_ge i) 2
    have hinv : (T.singularValues i ^ 2)⁻¹ ≤ (minSingularValue C ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hσ_pos 2) hsq_le
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  have hparseval : ∑ i : Fin n, inner ℝ (u i) y ^ 2 = ‖y‖ ^ 2 := by
    have hp := u.sum_sq_norm_inner_right y
    simpa [Real.norm_eq_abs, sq_abs] using hp
  have hsq_bound : ‖S w‖ ^ 2 ≤ r ^ 2 := by
    calc ‖S w‖ ^ 2
        = ∑ i : Fin n, (T.singularValues i ^ 2)⁻¹ * inner ℝ (u i) y ^ 2 := hnorm_sq
      _ ≤ ∑ i : Fin n, (minSingularValue C ^ 2)⁻¹ * inner ℝ (u i) y ^ 2 := hsum_le
      _ = (minSingularValue C ^ 2)⁻¹ * ∑ i : Fin n, inner ℝ (u i) y ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (minSingularValue C ^ 2)⁻¹ * ‖y‖ ^ 2 := by rw [hparseval]
      _ ≤ (minSingularValue C ^ 2)⁻¹ * (minSingularValue C * r) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
          exact pow_le_pow_left₀ (norm_nonneg y) hy 2
      _ = r ^ 2 := by
          have hne : minSingularValue C ^ 2 ≠ 0 := pow_ne_zero 2 hσ_pos.ne'
          rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero).mp hsq_bound

end MinSingularValue

/-! ### Open-loop $M$-step reachability ball -/

section LtiReachabilityBall

variable {d m : ℕ}

/-- The open-loop $M$-step reachable set from initial state `ξ` under discrete-time linear
dynamics $x(k + 1) = A x(k) + B u(k)$ with inputs constrained to `U` on steps $0, \dots, M - 1$. -/
def ltiReachableSet (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ u : ℕ → EuclideanSpace ℝ (Fin m),
    (∀ k < M, u k ∈ U) ∧
    WithLp.toLp 2 (controlTrajectory A B ξ.ofLp (fun k ↦ (u k).ofLp) M) = x}

/-- Defining set comprehension for `Matrix.ltiReachableSet`. -/
theorem ltiReachableSet_def (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ltiReachableSet A B U M ξ =
      {x | ∃ u : ℕ → EuclideanSpace ℝ (Fin m),
        (∀ k < M, u k ∈ U) ∧
        WithLp.toLp 2 (controlTrajectory A B ξ.ofLp (fun k ↦ (u k).ofLp) M) = x} := rfl

@[simp]
lemma mem_ltiReachableSet_iff (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M : ℕ) (ξ x : EuclideanSpace ℝ (Fin d)) :
    x ∈ ltiReachableSet A B U M ξ ↔
      ∃ u : ℕ → EuclideanSpace ℝ (Fin m),
        (∀ k < M, u k ∈ U) ∧
        WithLp.toLp 2 (controlTrajectory A B ξ.ofLp (fun k ↦ (u k).ofLp) M) = x := Iff.rfl

/-- Explicit $M$-step steering inside the open-loop reachability ball: when `0 < d`,
`controllabilityBlockMatrix A B M` has full row rank `d`, and `x` lies in the closed ball of
radius `minSingularValue (controllabilityBlockMatrix A B M) * r_u` around `A^M ξ`, there is a
control sequence `u` with `‖u k‖ ≤ r_u` for all `k < M` steering `ξ` to `x` in `M` steps. -/
theorem exists_ltiSteering_of_mem_closedBall {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {M : ℕ} (hd : 0 < d)
    (hrank : (controllabilityBlockMatrix A B M).rank = d) {r_u : ℝ} (hr_u : 0 ≤ r_u)
    (ξ : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall (toEuclideanLin (A ^ M) ξ)
      (minSingularValue (controllabilityBlockMatrix A B M) * r_u)) :
    ∃ u : ℕ → EuclideanSpace ℝ (Fin m),
      (∀ k < M, ‖u k‖ ≤ r_u) ∧
      WithLp.toLp 2 (controlTrajectory A B ξ.ofLp (fun k ↦ (u k).ofLp) M) = x := by
  have hy : ‖x - toEuclideanLin (A ^ M) ξ‖ ≤
      minSingularValue (controllabilityBlockMatrix A B M) * r_u := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  obtain ⟨v, hv_eq, hv_norm⟩ :=
    exists_norm_le_toEuclideanLin_eq_of_rank_eq hd hrank hr_u hy
  let u : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦
    if h : k < M then
      WithLp.toLp 2 fun j : Fin m ↦ v.ofLp (⟨M - 1 - k, by omega⟩, j)
    else 0
  refine ⟨u, ?_, ?_⟩
  · intro k hk
    have hu_sq : ‖u k‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hslice :
          ∑ j : Fin m, ‖(u k).ofLp j‖ ^ 2 =
            ∑ j : Fin m, ‖v.ofLp (⟨M - 1 - k, by omega⟩, j)‖ ^ 2 := by
        simp [u, hk]
      rw [hslice]
      exact Finset.single_le_sum
        (f := fun i : Fin M ↦ ∑ j : Fin m, ‖v.ofLp (i, j)‖ ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ (⟨M - 1 - k, by omega⟩ : Fin M))
    have hu_le_v : ‖u k‖ ≤ ‖v‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hu_sq
    exact hu_le_v.trans hv_norm
  · rw [controlTrajectory_eq_pow_add_controllabilityBlockMatrix]
    have hstack :
        WithLp.toLp 2 (fun c : Fin M × Fin m ↦ (u (M - 1 - c.1.val)).ofLp c.2) = v := by
      ext ⟨i, j⟩
      have hlt : M - 1 - i.val < M := by omega
      have hidx : (⟨M - 1 - (M - 1 - i.val), by omega⟩ : Fin M) = i := by
        ext
        dsimp
        omega
      simp [u, hlt, hidx]
    rw [hstack, hv_eq, add_sub_cancel]

/-- Open-loop $M$-step reachability ball: if `0 < d`, `controllabilityBlockMatrix A B M` has full
row rank `d`, and the input constraint set `U` contains the closed Euclidean ball of radius
`r_u > 0` around the origin, then `minSingularValue (controllabilityBlockMatrix A B M) * r_u > 0`
and for every initial state `ξ`, the closed ball of that radius around `A^M ξ` is contained in
`ltiReachableSet A B U M ξ`. -/
theorem closedBall_subset_ltiReachableSet {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {U : Set (EuclideanSpace ℝ (Fin m))} {M : ℕ}
    (hd : 0 < d) (hrank : (controllabilityBlockMatrix A B M).rank = d)
    {r_u : ℝ} (hr_u : 0 < r_u) (hU : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r_u ⊆ U)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    0 < minSingularValue (controllabilityBlockMatrix A B M) * r_u ∧
      Metric.closedBall (toEuclideanLin (A ^ M) ξ)
        (minSingularValue (controllabilityBlockMatrix A B M) * r_u) ⊆
        ltiReachableSet A B U M ξ := by
  refine ⟨mul_pos (minSingularValue_pos_of_rank_eq hd hrank) hr_u, ?_⟩
  intro x hx
  obtain ⟨u, hu_norm, hu_traj⟩ :=
    exists_ltiSteering_of_mem_closedBall hd hrank hr_u.le ξ hx
  refine (mem_ltiReachableSet_iff A B U M ξ x).mpr ⟨u, ?_, hu_traj⟩
  intro k hk
  exact hU (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_norm k hk)

end LtiReachabilityBall

/-! ### Non-degenerate double-integrator witness -/

section DoubleIntegratorWitness

/-- Two-dimensional discrete-time double-integrator state matrix
$\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
def doubleIntegratorA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0

/-- Defining entry formula for `Matrix.doubleIntegratorA`. -/
theorem doubleIntegratorA_def :
    doubleIntegratorA =
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0 := rfl

@[simp]
lemma doubleIntegratorA_apply (i j : Fin 2) :
    doubleIntegratorA i j = if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Two-dimensional discrete-time double-integrator input matrix
$\begin{pmatrix} 0 \\ 1 \end{pmatrix}$. -/
def doubleIntegratorB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Defining entry formula for `Matrix.doubleIntegratorB`. -/
theorem doubleIntegratorB_def :
    doubleIntegratorB = Matrix.of fun i _ ↦ if i = 1 then 1 else 0 := rfl

@[simp]
lemma doubleIntegratorB_apply (i : Fin 2) (j : Fin 1) :
    doubleIntegratorB i j = if i = 1 then 1 else 0 := rfl

/-- The two-step controllability block matrix of the two-dimensional double integrator has full
row rank `2`. -/
theorem rank_controllabilityBlockMatrix_doubleIntegrator :
    (controllabilityBlockMatrix doubleIntegratorA doubleIntegratorB 2).rank = 2 := by
  let C := controllabilityBlockMatrix doubleIntegratorA doubleIntegratorB 2
  have hrange : LinearMap.range C.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨fun c ↦ if c.1 = 0 then y 1 - y 0 else y 0, ?_⟩
    ext r
    fin_cases r <;>
      simp [C, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply]
  rw [Matrix.rank, hrange, finrank_top, Module.finrank_fin_fun]

/-- The two-step controllability block matrix of the two-dimensional double integrator has
strictly positive smallest singular value. -/
theorem minSingularValue_controllabilityBlockMatrix_doubleIntegrator_pos :
    0 < minSingularValue (controllabilityBlockMatrix doubleIntegratorA doubleIntegratorB 2) :=
  minSingularValue_pos_of_rank_eq (by decide) rank_controllabilityBlockMatrix_doubleIntegrator

end DoubleIntegratorWitness

end Matrix

end Papers.arxiv_2602_14714
