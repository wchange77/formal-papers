module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Yang, Luca Carlone, "Certifiably
   Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and Scalable Global
   Optimization", arXiv:2109.03349 (v1), https://arxiv.org/abs/2109.03349. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03349.PerceptionExamples
public import Papers.arxiv_2109_03349.SparseRelaxation

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Relative Suboptimality Certification via Rayleigh Eigenvalue Bounds

This module formalizes Supplementary Section A4 (`Relative Suboptimality`) from Heng Yang and
Luca Carlone, *Certifiably Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations
and Scalable Global Optimization* (`arXiv:2109.03349v1`), verified under standard Lean axioms:

1. **Bounded primal block traces (`Supp. A4`)**: explicit trace identities for moment and
   localizing blocks of `PolyTLSProblem.ssrLift`, plus concrete blockwise trace bounds across all
   six geometric perception formulations (`Examples 1–6`).
2. **Rayleigh dual lower bound (`Supp. A4`)**: `MultiBlockSDP.rayleighDualLowerBound` and
   `PolyTLSProblem.ssrDualLowerBound` yielding a valid lower bound on
   `T.toSemialgebraicPOP.popInf` from any unconstrained approximate dual multiplier `yHat`,
   certifying optimality whenever the relative suboptimality vanishes and quantifying absolute gap
   bounds when positive.

## Source correspondence

Corresponds to `arXiv:2109.03349v1`:
- `\label{sec:app-compute-subopt}`, `\eqref{eq:app-subopt}`–
  `\eqref{eq:app-lower-bound-tracemineig}`, eqs. (A9)–(A13) (`sections/app-compute-subopt.tex`):
  `trace_sparseMomentSymm_eq`, `trace_ssrLift_some_le`, `PolyTLSProblem.SatisfiesTraceBounds`,
  `singleRotAvg2DTLS_trace_bounds`, `singleRotAvg3DTLS_trace_bounds`,
  `multiRotAvg2DTLS_trace_bounds`, `multiRotAvg3DTLS_trace_bounds`,
  `pointCloudRegTLS_trace_bounds`, `meshRegTLS_trace_bounds`,
  `absPoseEstTLS_trace_bounds`, `categoryPerceptionTLS_trace_bounds`,
  `MultiBlockSDP.rayleighDualLowerBound`, `PolyTLSProblem.ssrDualLowerBound`,
  `PolyTLSProblem.ssrDualLowerBound_le_optVal`,
  `PolyTLSProblem.isGlobalMinimizer_of_relSuboptimality_ssrDualLowerBound_eq_zero`,
  `PolyTLSProblem.binaryObjective_sub_optVal_le_of_relSuboptimality`.
-/

public section

namespace Papers.arxiv_2109_03349

open Optimization.SumOfSquares

/-! ### Bounded Traces for `(SSR)` Moment and Localizing Blocks (`Supp. A4`) -/

section TraceIdentities

/-- Exact trace of the sparse moment block `(sparseMomentSymm x θ).toMatrix` equals
`(1 + ∑ a, x a ^ 2) * (1 + ∑ i, θ i ^ 2)`. -/
theorem trace_sparseMomentSymm_eq {d N : ℕ} (x : Fin d → ℝ) (θ : Fin N → ℝ) :
    (sparseMomentSymm x θ).toMatrix.trace =
      (1 + ∑ a : Fin d, x a ^ 2) * (1 + ∑ i : Fin N, θ i ^ 2) := by
  rw [toMatrix_sparseMomentSymm, sparseMomentMatrix_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type]
  have hterm (u : Option (Fin d)) (v : Option (Fin N)) :
      sparseBasisVec x θ (u, v) * sparseBasisVec x θ (u, v) =
        (Option.elim u 1 x) ^ 2 * (Option.elim v 1 θ) ^ 2 := by
    rw [sparseBasisVec_apply]; ring
  simp_rw [hterm, ← Finset.sum_mul_sum]
  rw [Fintype.sum_option, Fintype.sum_option]; norm_num

/-- For binary `θ ∈ {1, -1}^N`, `(sparseMomentSymm x θ).toMatrix.trace` simplifies to
`(1 + (N : ℝ)) * (1 + ∑ a, x a ^ 2)`. -/
theorem trace_sparseMomentSymm_of_binary {d N : ℕ} (x : Fin d → ℝ) {θ : Fin N → ℝ}
    (hθ : ∀ i : Fin N, θ i = 1 ∨ θ i = -1) :
    (sparseMomentSymm x θ).toMatrix.trace = (1 + (N : ℝ)) * (1 + ∑ a : Fin d, x a ^ 2) := by
  rw [trace_sparseMomentSymm_eq, mul_comm]
  congr 1; congr 1
  have h1 : ∀ i : Fin N, θ i ^ 2 = 1 := fun i ↦ by rcases hθ i with h | h <;> simp [h]
  simp [h1]

/-- Under binary `θ ∈ {1, -1}^N` and `∑ a, x a ^ 2 ≤ M₀Sq`,
`(sparseMomentSymm x θ).toMatrix.trace ≤ (1 + (N : ℝ)) * (1 + M₀Sq)`. -/
theorem trace_sparseMomentSymm_le_of_binary {d N : ℕ} {x : Fin d → ℝ} {θ : Fin N → ℝ}
    (hθ : ∀ i : Fin N, θ i = 1 ∨ θ i = -1) {M₀Sq : ℝ}
    (hx : (∑ a : Fin d, x a ^ 2) ≤ M₀Sq) :
    (sparseMomentSymm x θ).toMatrix.trace ≤ (1 + (N : ℝ)) * (1 + M₀Sq) := by
  rw [trace_sparseMomentSymm_of_binary x hθ]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Sum of squared entries of `orderOneBasisVec x θ` over any `J : Finset (OrderOneIdx d N)` is
bounded by `1 + (∑ a, x a ^ 2) + (∑ i, θ i ^ 2)`. -/
theorem sum_orderOneBasisVec_sq_le {d N : ℕ} (x : Fin d → ℝ) (θ : Fin N → ℝ)
    (J : Finset (OrderOneIdx d N)) :
    (∑ a : {u : OrderOneIdx d N // u ∈ J}, orderOneBasisVec x θ a.1 ^ 2) ≤
      1 + (∑ a : Fin d, x a ^ 2) + (∑ i : Fin N, θ i ^ 2) := by
  have hsub : (∑ a : {u : OrderOneIdx d N // u ∈ J}, orderOneBasisVec x θ a.1 ^ 2) ≤
      ∑ u : OrderOneIdx d N, orderOneBasisVec x θ u ^ 2 := by
    calc (∑ a : {u : OrderOneIdx d N // u ∈ J}, orderOneBasisVec x θ a.1 ^ 2)
        = ∑ u ∈ J, orderOneBasisVec x θ u ^ 2 :=
          Finset.sum_coe_sort J (fun u ↦ orderOneBasisVec x θ u ^ 2)
      _ ≤ ∑ u ∈ Finset.univ, orderOneBasisVec x θ u ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun _ _ _ ↦ sq_nonneg _
  refine hsub.trans_eq ?_
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [orderOneBasisVec_def, Option.elim_none, Option.elim_some, Sum.elim_inl,
    Sum.elim_inr, one_pow]
  ring

/-- Trace formula for localizing block `some j` of `T.ssrLift x θ`. -/
theorem trace_ssrLift_some_eq {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (x : Fin d → ℝ) (θ : Fin N → ℝ) (j : Fin lg) :
    ((T.ssrLift x θ).ofLp (some j)).toMatrix.trace =
      MvPolynomial.eval x (T.ineqConstraint j) *
        ∑ a : T.SsrBlockIdx (some j), orderOneBasisVec x θ a.1 ^ 2 := by
  rw [PolyTLSProblem.ofLp_ssrLift_some, map_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.SymmFrobenius.toMatrix_outerSelf, Matrix.trace]
  simp [Matrix.diag_apply, Matrix.vecMulVec_apply, sq]

/-- Trace bound for localizing block `some j` of `T.ssrLift x θ` when
`0 ≤ eval x (T.ineqConstraint j) ≤ G`, `θ ∈ {1, -1}^N`, and `∑ a, x a ^ 2 ≤ M₀Sq`. -/
theorem trace_ssrLift_some_le {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    {x : Fin d → ℝ} {θ : Fin N → ℝ} (j : Fin lg)
    (hgnn : 0 ≤ MvPolynomial.eval x (T.ineqConstraint j)) {G : ℝ}
    (hgub : MvPolynomial.eval x (T.ineqConstraint j) ≤ G)
    (hθ : ∀ i : Fin N, θ i = 1 ∨ θ i = -1) {M₀Sq : ℝ}
    (hx : (∑ a : Fin d, x a ^ 2) ≤ M₀Sq) :
    ((T.ssrLift x θ).ofLp (some j)).toMatrix.trace ≤ G * (1 + (N : ℝ) + M₀Sq) := by
  rw [trace_ssrLift_some_eq]
  have h1 : (∑ i : Fin N, θ i ^ 2) = (N : ℝ) := by
    have hθ1 : ∀ i : Fin N, θ i ^ 2 = 1 := fun i ↦ by rcases hθ i with h | h <;> simp [h]
    simp [hθ1]
  have hsum : (∑ a : T.SsrBlockIdx (some j), orderOneBasisVec x θ a.1 ^ 2) ≤
      1 + (N : ℝ) + M₀Sq := by
    have hle := sum_orderOneBasisVec_sq_le x θ (ssrLocIdxSet d N (T.ineqConstraint j))
    rw [h1] at hle; linarith
  have hxnn : 0 ≤ ∑ a : Fin d, x a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  exact (mul_le_mul_of_nonneg_left hsum hgnn).trans
    (mul_le_mul_of_nonneg_right hgub (by linarith))

end TraceIdentities

namespace PolyTLSProblem

/-- Canonical blockwise trace bound `M : Option (Fin lg) → ℝ` constructed from a squared model norm
bound `M₀Sq` and per-inequality upper bounds `G : Fin lg → ℝ`. -/
def ssrTraceBoundSq (N : ℕ) {lg : ℕ} (M₀Sq : ℝ) (G : Fin lg → ℝ) : Option (Fin lg) → ℝ
  | none => (1 + (N : ℝ)) * (1 + M₀Sq)
  | some j => G j * (1 + (N : ℝ) + M₀Sq)

/-- Unapplied definitional equality for `PolyTLSProblem.ssrTraceBoundSq`. -/
theorem ssrTraceBoundSq_def (N : ℕ) {lg : ℕ} (M₀Sq : ℝ) (G : Fin lg → ℝ) :
    ssrTraceBoundSq N M₀Sq G = fun
      | none => (1 + (N : ℝ)) * (1 + M₀Sq)
      | some j => G j * (1 + (N : ℝ) + M₀Sq) := by rfl

/-- Evaluation of `PolyTLSProblem.ssrTraceBoundSq` at moment block `none`. -/
@[simp, grind =] theorem ssrTraceBoundSq_none (N : ℕ) {lg : ℕ} (M₀Sq : ℝ) (G : Fin lg → ℝ) :
    ssrTraceBoundSq N M₀Sq G none = (1 + (N : ℝ)) * (1 + M₀Sq) := by rfl

/-- Evaluation of `PolyTLSProblem.ssrTraceBoundSq` at localizing block `some j`. -/
@[simp, grind =] theorem ssrTraceBoundSq_some (N : ℕ) {lg : ℕ} (M₀Sq : ℝ) (G : Fin lg → ℝ)
    (j : Fin lg) : ssrTraceBoundSq N M₀Sq G (some j) = G j * (1 + (N : ℝ) + M₀Sq) := by rfl

/-- Predicate stating that `M : Option (Fin lg) → ℝ` upper-bounds the trace of every block of
`T.ssrLift p.1 p.2` across all `(p.1, p.2) ∈ T.binaryFeasibleSet`. -/
def SatisfiesTraceBounds {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (M : Option (Fin lg) → ℝ) : Prop :=
  ∀ p ∈ T.binaryFeasibleSet, ∀ b : Option (Fin lg),
    ((T.ssrLift p.1 p.2).ofLp b).toMatrix.trace ≤ M b

/-- Definitional equality for `PolyTLSProblem.SatisfiesTraceBounds`. -/
theorem satisfiesTraceBounds_def {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (M : Option (Fin lg) → ℝ) :
    T.SatisfiesTraceBounds M =
      ∀ p ∈ T.binaryFeasibleSet, ∀ b, ((T.ssrLift p.1 p.2).ofLp b).toMatrix.trace ≤ M b := by rfl

/-- Characterization of `PolyTLSProblem.SatisfiesTraceBounds`. -/
@[simp, grind =] theorem satisfiesTraceBounds_iff {d N lh lg : ℕ}
    {T : PolyTLSProblem d N lh lg} {M : Option (Fin lg) → ℝ} :
    T.SatisfiesTraceBounds M ↔
      ∀ p ∈ T.binaryFeasibleSet, ∀ b, ((T.ssrLift p.1 p.2).ofLp b).toMatrix.trace ≤ M b := by rfl

/-- General trace-bounding criterion for `T.ssrLift` from domain bounds `M₀Sq` and `G`. -/
theorem satisfiesTraceBounds_of_bounds {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    {M₀Sq : ℝ} {G : Fin lg → ℝ} (hM₀ : ∀ x ∈ T.domain, (∑ a : Fin d, x a ^ 2) ≤ M₀Sq)
    (hG : ∀ x ∈ T.domain, ∀ j : Fin lg, MvPolynomial.eval x (T.ineqConstraint j) ≤ G j) :
    T.SatisfiesTraceBounds (ssrTraceBoundSq N M₀Sq G) := by
  intro ⟨x, θ⟩ hp b
  obtain ⟨hx, hθ⟩ := T.mem_binaryFeasibleSet_iff.mp hp
  have hxdom := (T.mem_domain_iff.mp hx).2
  rcases b with _ | j
  · rw [ofLp_ssrLift_none, ssrTraceBoundSq_none]
    exact trace_sparseMomentSymm_le_of_binary hθ (hM₀ x hx)
  · rw [ssrTraceBoundSq_some]
    exact trace_ssrLift_some_le T j (hxdom j) (hG x hx j) hθ (hM₀ x hx)

end PolyTLSProblem

section ExampleTraceBounds

private lemma so3_sum_sq_eq_three {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (∑ a : Fin 9, (so3VecEquiv R a) ^ 2) = 3 := by
  have hunit := mem_specialOrthogonalGroup_iff_eval_so3EqPoly.mp hR
  have hcol (c : Fin 3) : ∑ i : Fin 3, (so3VecEquiv R (so3ColIdx c i)) ^ 2 = 1 := by
    have hc := hunit ⟨c.1, by omega⟩
    rw [eval_so3EqPoly_unit, sub_eq_zero] at hc
    exact hc.symm
  let e : Fin 3 × Fin 3 ≃ Fin 9 :=
    { toFun p := so3ColIdx p.1 p.2
      invFun a := (⟨a.1 / 3, by omega⟩, ⟨a.1 % 3, by omega⟩)
      left_inv p := by ext <;> simp [so3ColIdx_def]; omega
      right_inv a := by ext; simp [so3ColIdx_def]; omega }
  have he : ∀ p : Fin 3 × Fin 3, e p = so3ColIdx p.1 p.2 := fun _ ↦ rfl
  rw [← Equiv.sum_comp e fun a ↦ (so3VecEquiv R a) ^ 2, Fintype.sum_prod_type]
  simp_rw [he, hcol]; norm_num

/-- Bounded primal trace for 2D single rotation averaging (`M₀² = 1`). -/
theorem singleRotAvg2DTLS_trace_bounds {N : ℕ} (meas : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (beta : Fin N → ℝ) :
    (singleRotAvg2DTLS meas beta).SatisfiesTraceBounds
      (PolyTLSProblem.ssrTraceBoundSq N 1 Fin.elim0) := by
  refine PolyTLSProblem.satisfiesTraceBounds_of_bounds _ (fun r hr ↦ ?_) (fun _ _ j ↦ Fin.elim0 j)
  have h0 := (PolyTLSProblem.mem_domain_iff.mp hr).1 0
  simp only [singleRotAvg2DTLS_def, eval_so2EqPoly, sub_eq_zero, Fin.sum_univ_two] at h0 ⊢
  linarith

/-- Bounded primal trace for 3D single rotation averaging (`M₀² = 3`). -/
theorem singleRotAvg3DTLS_trace_bounds {N : ℕ} (meas : Fin N → Matrix (Fin 3) (Fin 3) ℝ)
    (beta : Fin N → ℝ) :
    (singleRotAvg3DTLS meas beta).SatisfiesTraceBounds
      (PolyTLSProblem.ssrTraceBoundSq N 3 Fin.elim0) := by
  refine PolyTLSProblem.satisfiesTraceBounds_of_bounds _ (fun r hr ↦ ?_) (fun _ _ j ↦ Fin.elim0 j)
  have hso3 : so3VecEquiv.symm r ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    mem_specialOrthogonalGroup_iff_eval_so3EqPoly.mpr fun k ↦ by
      simpa [singleRotAvg3DTLS_def] using (PolyTLSProblem.mem_domain_iff.mp hr).1 k
  have hsum := so3_sum_sq_eq_three hso3
  simpa only [LinearEquiv.apply_symm_apply] using hsum.le

/-- Bounded primal trace for 2D multiple rotation averaging (`M₀² = n`). -/
theorem multiRotAvg2DTLS_trace_bounds {n N M : ℕ}
    (meas : Fin N → Fin n × Fin n × Matrix (Fin 2) (Fin 2) ℝ) (beta : Fin N → ℝ)
    (odom : Fin M → Fin n × Fin n × Matrix (Fin 2) (Fin 2) ℝ) :
    (multiRotAvg2DTLS meas beta odom).SatisfiesTraceBounds
      (PolyTLSProblem.ssrTraceBoundSq N (n : ℝ) Fin.elim0) := by
  refine PolyTLSProblem.satisfiesTraceBounds_of_bounds _ (fun x hx ↦ ?_) (fun _ _ j ↦ Fin.elim0 j)
  have hv : ∀ v : Fin n, ∑ j : Fin 2, x (mra2DVarIdx v j) ^ 2 = 1 := fun v ↦ by
    have h0 := (PolyTLSProblem.mem_domain_iff.mp hx).1 v
    simp only [multiRotAvg2DTLS_def, MvPolynomial.eval_rename, Function.comp_def,
      eval_so2EqPoly, sub_eq_zero, Fin.sum_univ_two] at h0 ⊢
    exact h0.symm
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun p := mra2DVarIdx p.1 p.2
      invFun a := (⟨a.1 / 2, by omega⟩, ⟨a.1 % 2, by omega⟩)
      left_inv p := by ext <;> simp [mra2DVarIdx_def] <;> omega
      right_inv a := by ext; simp [mra2DVarIdx_def]; omega }
  have he : ∀ p : Fin n × Fin 2, e p = mra2DVarIdx p.1 p.2 := fun _ ↦ rfl
  rw [← Equiv.sum_comp e fun a ↦ x a ^ 2, Fintype.sum_prod_type]
  simp_rw [he, hv]; simp

/-- Bounded primal trace for 3D multiple rotation averaging (`M₀² = 3 * n`). -/
theorem multiRotAvg3DTLS_trace_bounds {n N M : ℕ}
    (meas : Fin N → Fin n × Fin n × Matrix (Fin 3) (Fin 3) ℝ) (beta : Fin N → ℝ)
    (odom : Fin M → Fin n × Fin n × Matrix (Fin 3) (Fin 3) ℝ) :
    (multiRotAvg3DTLS meas beta odom).SatisfiesTraceBounds
      (PolyTLSProblem.ssrTraceBoundSq N (3 * (n : ℝ)) Fin.elim0) := by
  refine PolyTLSProblem.satisfiesTraceBounds_of_bounds _ (fun x hx ↦ ?_) (fun _ _ j ↦ Fin.elim0 j)
  have hv : ∀ v : Fin n, ∑ a : Fin 9, x (mra3DVarIdx v a) ^ 2 = 3 := fun v ↦ by
    have hso3 : mra3DRot x v ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      mem_specialOrthogonalGroup_iff_eval_so3EqPoly.mpr fun k ↦ by
        have hk := (PolyTLSProblem.mem_domain_iff.mp hx).1 ⟨15 * v.1 + k.1, by omega⟩
        simp only [multiRotAvg3DTLS_def, MvPolynomial.eval_rename, Function.comp_def] at hk
        have h1 : (⟨(15 * v.1 + k.1) / 15, by omega⟩ : Fin n) = v := by ext; dsimp; omega
        have h2 : (⟨(15 * v.1 + k.1) % 15, by omega⟩ : Fin 15) = k := by ext; dsimp; omega
        rw [h1, h2] at hk
        simpa [mra3DRot_apply] using hk
    simpa [mra3DRot_apply] using so3_sum_sq_eq_three hso3
  let e : Fin n × Fin 9 ≃ Fin (9 * n) :=
    { toFun p := mra3DVarIdx p.1 p.2
      invFun a := (⟨a.1 / 9, by omega⟩, ⟨a.1 % 9, by omega⟩)
      left_inv p := by ext <;> simp [mra3DVarIdx_def]; omega
      right_inv a := by ext; simp [mra3DVarIdx_def]; omega }
  have he : ∀ p : Fin n × Fin 9, e p = mra3DVarIdx p.1 p.2 := fun _ ↦ rfl
  rw [← Equiv.sum_comp e fun a ↦ x a ^ 2, Fintype.sum_prod_type]
  simp_rw [he, hv]; simp; ring_nf; rfl

private lemma pose_sum_sq_le {T : ℝ} {x : Fin 12 → ℝ}
    (hso3 : poseRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (ht : (∑ i : Fin 3, x (poseTransVarIdx i) ^ 2) ≤ T ^ 2) :
    (∑ a : Fin 12, x a ^ 2) ≤ 3 + T ^ 2 := by
  have hrot : (∑ a : Fin 9, x (poseRotVarIdx a) ^ 2) = 3 := by
    simpa [poseRot_apply] using so3_sum_sq_eq_three hso3
  let e : Fin 9 ⊕ Fin 3 ≃ Fin 12 :=
    (Equiv.sumCongr (Equiv.refl (Fin 9)) (Equiv.refl (Fin 3))).trans finSumFinEquiv
  have he_sum : (∑ a : Fin 12, x a ^ 2) =
      (∑ a : Fin 9, x (poseRotVarIdx a) ^ 2) + ∑ i : Fin 3, x (poseTransVarIdx i) ^ 2 := by
    rw [← Equiv.sum_comp e fun a ↦ x a ^ 2, Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ ?_
    · congr 2; ext; simp [e, poseRotVarIdx_def, finSumFinEquiv]
    · congr 2; ext; simp [e, poseTransVarIdx_def, finSumFinEquiv]
  rw [he_sum, hrot]; linarith

/-- Bounded primal trace for 3D point cloud registration (`M₀² = 3 + T²`, `G₀ = T²`). -/
theorem pointCloudRegTLS_trace_bounds {N : ℕ} (T : ℝ)
    (meas : Fin N → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (beta : Fin N → ℝ) :
    (pointCloudRegTLS T meas beta).SatisfiesTraceBounds
      (PolyTLSProblem.ssrTraceBoundSq N (3 + T ^ 2) (fun _ ↦ T ^ 2)) := by
  refine PolyTLSProblem.satisfiesTraceBounds_of_bounds _ (fun x hx ↦ ?_) (fun x _ j ↦ ?_)
  · obtain ⟨heq, hineq⟩ := PolyTLSProblem.mem_domain_iff.mp hx
    have hso3 : poseRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      mem_specialOrthogonalGroup_iff_eval_so3EqPoly.mpr fun k ↦ by
        have hk := heq k
        rw [pointCloudRegTLS_def, MvPolynomial.eval_rename] at hk
        simpa [poseRot_apply, Function.comp_def] using hk
    have hball := hineq 0
    simp only [pointCloudRegTLS_def, MvPolynomial.eval_rename, Function.comp_def,
      eval_ballPoly, sub_nonneg] at hball
    exact pose_sum_sq_le hso3 hball
  · simp only [pointCloudRegTLS_def, MvPolynomial.eval_rename, Function.comp_def, eval_ballPoly]
    have hnn : 0 ≤ ∑ i : Fin 3, x (poseTransVarIdx i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- Bounded primal trace for 3D mesh registration (`M₀² = 3 + T²`, `G₀ = T²`). -/
theorem meshRegTLS_trace_bounds {N : ℕ} (T : ℝ)
    (meas : Fin N → (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) (beta : Fin N → ℝ) :
    (meshRegTLS T meas beta).SatisfiesTraceBounds
      (PolyTLSProblem.ssrTraceBoundSq N (3 + T ^ 2) (fun _ ↦ T ^ 2)) := by
  refine PolyTLSProblem.satisfiesTraceBounds_of_bounds _ (fun x hx ↦ ?_) (fun x _ j ↦ ?_)
  · obtain ⟨heq, hineq⟩ := PolyTLSProblem.mem_domain_iff.mp hx
    have hso3 : poseRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      mem_specialOrthogonalGroup_iff_eval_so3EqPoly.mpr fun k ↦ by
        have hk := heq k
        rw [meshRegTLS_def, MvPolynomial.eval_rename] at hk
        simpa [poseRot_apply, Function.comp_def] using hk
    have hball := hineq 0
    simp only [meshRegTLS_def, MvPolynomial.eval_rename, Function.comp_def,
      eval_ballPoly, sub_nonneg] at hball
    exact pose_sum_sq_le hso3 hball
  · simp only [meshRegTLS_def, MvPolynomial.eval_rename, Function.comp_def, eval_ballPoly]
    have hnn : 0 ≤ ∑ i : Fin 3, x (poseTransVarIdx i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- Bounded primal trace for absolute camera pose estimation (`M₀² = 3 + T²`,
`G = ![T², tan²(α/2) T², T]`). -/
theorem absPoseEstTLS_trace_bounds {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (α : ℝ)
    (meas : Fin N → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (beta : Fin N → ℝ) :
    (absPoseEstTLS T α meas beta).SatisfiesTraceBounds
      (PolyTLSProblem.ssrTraceBoundSq N (3 + T ^ 2)
        ![T ^ 2, Real.tan (α / 2) ^ 2 * T ^ 2, T]) := by
  have hball_of : ∀ x ∈ (absPoseEstTLS T α meas beta).domain,
      (∑ i : Fin 3, x (poseTransVarIdx i) ^ 2) ≤ T ^ 2 := fun x hx ↦ by
    have h0 := (PolyTLSProblem.mem_domain_iff.mp hx).2 0
    simp only [absPoseEstTLS_def, MvPolynomial.eval_rename, Function.comp_def,
      eval_ballPoly, sub_nonneg] at h0
    exact h0
  refine PolyTLSProblem.satisfiesTraceBounds_of_bounds _ (fun x hx ↦ ?_) (fun x hx j ↦ ?_)
  · have hso3 : poseRot x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      mem_specialOrthogonalGroup_iff_eval_so3EqPoly.mpr fun k ↦ by
        have hk := (PolyTLSProblem.mem_domain_iff.mp hx).1 k
        rw [absPoseEstTLS_def, MvPolynomial.eval_rename] at hk
        simpa [poseRot_apply, Function.comp_def] using hk
    exact pose_sum_sq_le hso3 (hball_of x hx)
  · have hb := hball_of x hx
    rw [Fin.sum_univ_three] at hb
    rcases j with ⟨j, hj⟩
    match j with
    | 0 =>
      simp only [absPoseEstTLS_def, MvPolynomial.eval_rename, Function.comp_def, eval_ballPoly]
      have hnn : 0 ≤ ∑ i : Fin 3, x (poseTransVarIdx i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      change T ^ 2 - ∑ i : Fin 3, x (poseTransVarIdx i) ^ 2 ≤ T ^ 2
      linarith
    | 1 =>
      simp only [absPoseEstTLS_def, MvPolynomial.eval_rename, Function.comp_def,
        eval_fovConePoly_zero]
      have ht2 : x (poseTransVarIdx 2) ^ 2 ≤ T ^ 2 := by
        nlinarith [sq_nonneg (x (poseTransVarIdx 0)), sq_nonneg (x (poseTransVarIdx 1))]
      have hmul := mul_le_mul_of_nonneg_left ht2 (sq_nonneg (Real.tan (α / 2)))
      change Real.tan (α / 2) ^ 2 * x (poseTransVarIdx 2) ^ 2 - x (poseTransVarIdx 0) ^ 2 -
          x (poseTransVarIdx 1) ^ 2 ≤ Real.tan (α / 2) ^ 2 * T ^ 2
      nlinarith [sq_nonneg (x (poseTransVarIdx 0)), sq_nonneg (x (poseTransVarIdx 1))]
    | 2 =>
      simp only [absPoseEstTLS_def, MvPolynomial.eval_rename, Function.comp_def,
        eval_fovConePoly_one]
      have ht2 : x (poseTransVarIdx 2) ^ 2 ≤ T ^ 2 := by
        nlinarith [sq_nonneg (x (poseTransVarIdx 0)), sq_nonneg (x (poseTransVarIdx 1))]
      change x (poseTransVarIdx 2) ≤ T
      exact (abs_le_of_sq_le_sq' ht2 hT).2

/-- Bounded primal trace for category-level object pose and shape estimation (`M₀² = 3 + 2 T²`). -/
theorem categoryPerceptionTLS_trace_bounds {N K : ℕ} {T : ℝ} (hT : 0 ≤ T) (lam : ℝ)
    (meas : Fin N → (Fin 3 → ℝ) × (Fin K → Fin 3 → ℝ)) (beta : Fin N → ℝ) :
    (categoryPerceptionTLS T lam meas beta).SatisfiesTraceBounds
      (PolyTLSProblem.ssrTraceBoundSq N (3 + 2 * T ^ 2)
        fun j : Fin (2 + K) ↦ if j.1 = 0 then T ^ 2 else if j.1 = 1 then T ^ 2 else T) := by
  have hbt : ∀ x ∈ (categoryPerceptionTLS T lam meas beta).domain,
      (∑ i : Fin 3, x (catPoseVarIdx (poseTransVarIdx i)) ^ 2) ≤ T ^ 2 := fun x hx ↦ by
    have h0 := (PolyTLSProblem.mem_domain_iff.mp hx).2 ⟨0, by omega⟩
    simp only [categoryPerceptionTLS_def, MvPolynomial.eval_rename, Function.comp_def,
      eval_ballPoly, sub_nonneg, ↓reduceDIte] at h0
    exact h0
  have hbc : ∀ x ∈ (categoryPerceptionTLS T lam meas beta).domain,
      (∑ k : Fin K, x (catShapeVarIdx k) ^ 2) ≤ T ^ 2 := fun x hx ↦ by
    have h1 := (PolyTLSProblem.mem_domain_iff.mp hx).2 ⟨1, by omega⟩
    simp only [categoryPerceptionTLS_def, MvPolynomial.eval_rename, Function.comp_def,
      eval_ballPoly, sub_nonneg, one_ne_zero, ↓reduceDIte] at h1
    exact h1
  refine PolyTLSProblem.satisfiesTraceBounds_of_bounds _ (fun x hx ↦ ?_) (fun x hx j ↦ ?_)
  · have hso3 : poseRot (fun a ↦ x (catPoseVarIdx a)) ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      mem_specialOrthogonalGroup_iff_eval_so3EqPoly.mpr fun k ↦ by
        have hk := (PolyTLSProblem.mem_domain_iff.mp hx).1 k
        rw [categoryPerceptionTLS_def, MvPolynomial.eval_rename] at hk
        simpa [poseRot_apply, Function.comp_def] using hk
    have hpose : (∑ a : Fin 12, x (catPoseVarIdx a) ^ 2) ≤ 3 + T ^ 2 := by
      refine pose_sum_sq_le (x := fun a ↦ x (catPoseVarIdx a)) hso3 ?_
      simpa using hbt x hx
    let e : Fin 12 ⊕ Fin K ≃ Fin (12 + K) :=
      (Equiv.sumCongr (Equiv.refl (Fin 12)) (Equiv.refl (Fin K))).trans finSumFinEquiv
    have he_sum : (∑ a : Fin (12 + K), x a ^ 2) =
        (∑ a : Fin 12, x (catPoseVarIdx a) ^ 2) + ∑ k : Fin K, x (catShapeVarIdx k) ^ 2 := by
      rw [← Equiv.sum_comp e fun a ↦ x a ^ 2, Fintype.sum_sum_type]
      congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ ?_
      · congr 2; ext; simp [e, catPoseVarIdx_def, finSumFinEquiv]
      · congr 2; ext; simp [e, catShapeVarIdx_def, finSumFinEquiv]
    rw [he_sum]; linarith [hbc x hx]
  · rw [categoryPerceptionTLS_def]; dsimp only
    split_ifs with h0 h1
    · rw [MvPolynomial.eval_rename, Function.comp_def, eval_ballPoly]
      exact sub_le_self (T ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · rw [MvPolynomial.eval_rename, eval_ballPoly]
      exact sub_le_self (T ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · simp only [MvPolynomial.eval_X]
      let k₀ : Fin K := ⟨j.1 - 2, by omega⟩
      have hsq : x (catShapeVarIdx k₀) ^ 2 ≤ T ^ 2 :=
        (Finset.single_le_sum (fun k _ ↦ sq_nonneg (x (catShapeVarIdx k)))
          (Finset.mem_univ k₀)).trans (hbc x hx)
      exact (abs_le_of_sq_le_sq' hsq hT).2

end ExampleTraceBounds

/-! ### Rayleigh-Eigenvalue Dual Lower Bound and Suboptimality Certification (`Supp. A4`) -/

namespace MultiBlockSDP

section RayleighBound
variable {B : Type*} {Idx : B → Type*} [Fintype B] [∀ b, Fintype (Idx b)] {m : ℕ}

/-- Rayleigh-trace dual lower bound `p_lb(yHat)` evaluated from any dual multiplier `yHat` and
blockwise trace upper bounds `M : B → ℝ`:
`⟨b, yHat⟩ + ∑ b, M b * min λ_min((C - 𝒜*(yHat))_b) 0`. -/
noncomputable def rayleighDualLowerBound (P : MultiBlockSDP B Idx m) (M : B → ℝ)
    (yHat : EuclideanSpace ℝ (Fin m)) : ℝ :=
  inner ℝ P.rhs yHat +
    ∑ b : B, M b *
      min ((P.cost - P.primalMap.adjoint yHat).ofLp b).isSymm_toMatrix.minEigenvalue 0

/-- Unapplied definitional equality for `MultiBlockSDP.rayleighDualLowerBound`. -/
theorem rayleighDualLowerBound_def (P : MultiBlockSDP B Idx m) (M : B → ℝ) :
    P.rayleighDualLowerBound M = fun yHat ↦ inner ℝ P.rhs yHat +
      ∑ b : B, M b *
        min ((P.cost - P.primalMap.adjoint yHat).ofLp b).isSymm_toMatrix.minEigenvalue 0 := by
  rfl

/-- Pointwise evaluation formula for `MultiBlockSDP.rayleighDualLowerBound`. -/
@[simp, grind =] theorem rayleighDualLowerBound_apply (P : MultiBlockSDP B Idx m) (M : B → ℝ)
    (yHat : EuclideanSpace ℝ (Fin m)) :
    P.rayleighDualLowerBound M yHat = inner ℝ P.rhs yHat +
      ∑ b : B, M b *
        min ((P.cost - P.primalMap.adjoint yHat).ofLp b).isSymm_toMatrix.minEigenvalue 0 := by
  rfl

/-- For any primal feasible `X ∈ P.spectrahedron` satisfying blockwise trace bounds `M`,
`P.rayleighDualLowerBound M yHat ≤ P.primalObj X`. -/
theorem rayleighDualLowerBound_le_primalObj {P : MultiBlockSDP B Idx m} {M : B → ℝ}
    (yHat : EuclideanSpace ℝ (Fin m)) {X : PiLp 2 fun b : B ↦ Matrix.SymmFrobenius (Idx b)}
    (hX : X ∈ P.spectrahedron) (hM : ∀ b : B, (X.ofLp b).toMatrix.trace ≤ M b) :
    P.rayleighDualLowerBound M yHat ≤ P.primalObj X := by
  obtain ⟨hX_cone, hX_eq⟩ := mem_spectrahedron_iff.mp hX
  have hsplit : P.primalObj X =
      inner ℝ P.rhs yHat + inner ℝ (P.cost - P.primalMap.adjoint yHat) X := by
    rw [primalObj_apply, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hX_eq,
      real_inner_comm P.rhs yHat]; ring
  rw [rayleighDualLowerBound_apply, hsplit]
  gcongr
  exact ProperCone.sum_min_zero_minEigenvalue_mul_le_inner (P.cost - P.primalMap.adjoint yHat)
    hX_cone hM

/-- When every `X ∈ P.spectrahedron` satisfies the blockwise trace bounds `M`,
`P.rayleighDualLowerBound M yHat` lower-bounds `P.primalOptVal`. -/
theorem rayleighDualLowerBound_le_primalOptVal {P : MultiBlockSDP B Idx m} {M : B → ℝ}
    (yHat : EuclideanSpace ℝ (Fin m))
    (hM : ∀ X ∈ P.spectrahedron, ∀ b : B, (X.ofLp b).toMatrix.trace ≤ M b) :
    (P.rayleighDualLowerBound M yHat : EReal) ≤ P.primalOptVal := by
  rw [primalOptVal_def, ProperCone.primalOptVal_def]
  refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun X hX ↦ ?_
  have hX' : X ∈ P.spectrahedron := spectrahedron_def P ▸ hX
  have hle := rayleighDualLowerBound_le_primalObj yHat hX' (hM X hX')
  rw [primalObj_apply] at hle
  exact EReal.coe_le_coe_iff.mpr hle

end RayleighBound

end MultiBlockSDP

namespace PolyTLSProblem

/-- Valid lower bound `p_lb(yHat)` on `T.toSemialgebraicPOP.popInf` computed from any approximate
dual vector `yHat` and trace bounds `M` on `T.ssrSDP`. -/
noncomputable def ssrDualLowerBound {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (M : Option (Fin lg) → ℝ) (yHat : EuclideanSpace ℝ (Fin T.ssrConstraintCount)) : ℝ :=
  T.ssrSDP.rayleighDualLowerBound M yHat

/-- Unapplied definitional equality for `PolyTLSProblem.ssrDualLowerBound`. -/
theorem ssrDualLowerBound_def {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (M : Option (Fin lg) → ℝ) :
    T.ssrDualLowerBound M = T.ssrSDP.rayleighDualLowerBound M := by rfl

/-- Pointwise evaluation formula for `PolyTLSProblem.ssrDualLowerBound`. -/
@[simp, grind =] theorem ssrDualLowerBound_apply {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (M : Option (Fin lg) → ℝ) (yHat : EuclideanSpace ℝ (Fin T.ssrConstraintCount)) :
    T.ssrDualLowerBound M yHat = T.ssrSDP.rayleighDualLowerBound M yHat := by rfl

/-- Under `T.IsQuadraticConstrained` and `T.SatisfiesTraceBounds M`, `T.ssrDualLowerBound M yHat`
lower-bounds `T.binaryObjective x θ` at every `(x, θ) ∈ T.binaryFeasibleSet`. -/
theorem ssrDualLowerBound_le_binaryObjective {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (hQ : T.IsQuadraticConstrained) {M : Option (Fin lg) → ℝ} (hM : T.SatisfiesTraceBounds M)
    (yHat : EuclideanSpace ℝ (Fin T.ssrConstraintCount)) {x : Fin d → ℝ} {θ : Fin N → ℝ}
    (hfeas : (x, θ) ∈ T.binaryFeasibleSet) :
    T.ssrDualLowerBound M yHat ≤ T.binaryObjective x θ := by
  rw [ssrDualLowerBound_apply, ← T.primalObj_ssrLift hQ x θ]
  exact T.ssrSDP.rayleighDualLowerBound_le_primalObj yHat (T.ssrLift_mem_spectrahedron hQ hfeas)
    (hM (x, θ) hfeas)

/-- Under `T.IsQuadraticConstrained` and `T.SatisfiesTraceBounds M`, `T.ssrDualLowerBound M yHat`
is a valid lower bound on `T.toSemialgebraicPOP.popInf`. -/
theorem ssrDualLowerBound_le_optVal {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    (hQ : T.IsQuadraticConstrained) {M : Option (Fin lg) → ℝ} (hM : T.SatisfiesTraceBounds M)
    (yHat : EuclideanSpace ℝ (Fin T.ssrConstraintCount)) :
    (T.ssrDualLowerBound M yHat : EReal) ≤ T.toSemialgebraicPOP.popInf := by
  rw [T.popInf_toSemialgebraicPOP_eq.1]
  refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun ⟨x, θ⟩ hp ↦ ?_
  exact EReal.coe_le_coe_iff.mpr (T.ssrDualLowerBound_le_binaryObjective hQ hM yHat hp)

/-- Zero relative suboptimality `relSuboptimality (T.ssrDualLowerBound M yHat)
(T.binaryObjective xHat θHat) = 0` at a binary-feasible `(xHat, θHat)` certifies global optimality
and exactness of `T.ssrDualLowerBound M yHat`. -/
theorem isGlobalMinimizer_of_relSuboptimality_ssrDualLowerBound_eq_zero {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) (hQ : T.IsQuadraticConstrained) {M : Option (Fin lg) → ℝ}
    (hM : T.SatisfiesTraceBounds M) (yHat : EuclideanSpace ℝ (Fin T.ssrConstraintCount))
    {xHat : Fin d → ℝ} {θHat : Fin N → ℝ} (hfeas : (xHat, θHat) ∈ T.binaryFeasibleSet)
    (hsub : relSuboptimality (T.ssrDualLowerBound M yHat) (T.binaryObjective xHat θHat) = 0) :
    (T.ssrDualLowerBound M yHat : EReal) = T.toSemialgebraicPOP.popInf ∧
      T.toSemialgebraicPOP.IsGlobalMinimizer (Sum.elim xHat θHat) := by
  have heq := relSuboptimality_eq_zero_iff.mp hsub
  have hlb := T.ssrDualLowerBound_le_optVal hQ hM yHat
  have hpop := T.mem_popFeasibleSet_toSemialgebraicPOP_iff.mpr hfeas
  have hub : T.toSemialgebraicPOP.popInf ≤ (T.binaryObjective xHat θHat : EReal) :=
    T.eval_toSemialgebraicPOP_obj xHat θHat ▸ SemialgebraicPOP.popInf_le_of_mem hpop
  have hopt_eq : T.toSemialgebraicPOP.popInf = (T.binaryObjective xHat θHat : EReal) :=
    le_antisymm hub (heq ▸ hlb)
  exact ⟨heq ▸ hopt_eq.symm, SemialgebraicPOP.isGlobalMinimizer_iff_popInf_eq.mpr
    ⟨hpop, hopt_eq.trans (congrArg _ (T.eval_toSemialgebraicPOP_obj xHat θHat).symm)⟩⟩

/-- Absolute suboptimality gap bound induced by `relSuboptimality` with `T.ssrDualLowerBound`. -/
theorem binaryObjective_sub_optVal_le_of_relSuboptimality {d N lh lg : ℕ}
    (T : PolyTLSProblem d N lh lg) (hQ : T.IsQuadraticConstrained) {M : Option (Fin lg) → ℝ}
    (hM : T.SatisfiesTraceBounds M) (yHat : EuclideanSpace ℝ (Fin T.ssrConstraintCount))
    {xHat : Fin d → ℝ} {θHat : Fin N → ℝ} (hfeas : (xHat, θHat) ∈ T.binaryFeasibleSet) :
    T.binaryObjective xHat θHat - T.toSemialgebraicPOP.popInf.toReal ≤
      relSuboptimality (T.ssrDualLowerBound M yHat) (T.binaryObjective xHat θHat) *
        (1 + |T.ssrDualLowerBound M yHat| + |T.binaryObjective xHat θHat|) := by
  have hlb := T.ssrDualLowerBound_le_optVal hQ hM yHat
  have hpop := T.mem_popFeasibleSet_toSemialgebraicPOP_iff.mpr hfeas
  have hub : T.toSemialgebraicPOP.popInf ≤ (T.binaryObjective xHat θHat : EReal) :=
    T.eval_toSemialgebraicPOP_obj xHat θHat ▸ SemialgebraicPOP.popInf_le_of_mem hpop
  have hbot : T.toSemialgebraicPOP.popInf ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlb
  have htop : T.toSemialgebraicPOP.popInf ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hub
  have hlbR : T.ssrDualLowerBound M yHat ≤ T.toSemialgebraicPOP.popInf.toReal := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
  have hle := T.ssrDualLowerBound_le_binaryObjective hQ hM yHat hfeas
  have hpos : 0 < 1 + |T.ssrDualLowerBound M yHat| + |T.binaryObjective xHat θHat| := by
    positivity
  rw [relSuboptimality_def, div_mul_cancel₀ _ hpos.ne', abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

end PolyTLSProblem

end Papers.arxiv_2109_03349
