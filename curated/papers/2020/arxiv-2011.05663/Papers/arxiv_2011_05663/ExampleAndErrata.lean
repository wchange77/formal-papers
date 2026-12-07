/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiang Zhou, Dewei Li, Furong Gao,
   "Optimal Synchronization Control for Heterogeneous Multi-Agent Systems: Online Adaptive
   Learning Solutions", arXiv:2011.05663 (v1), https://arxiv.org/abs/2011.05663. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05663.Defs
public import Papers.arxiv_2011_05663.GraphLaplacian

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.SchurComplement

/-!
# Simulation Example Non-Vacuity and Formalization Notes Counterexamples

This module formalizes:
1. **Six-Agent Heterogeneous Simulation Example (Section 5, `template.tex` lines 611–793)**:
   the directed communication network `exampleDigraph` (Figure 1), its Laplacian matrix
   `laplacianMatrix exampleDigraph`, the leader exosystem `exampleLeaderS = I_2`, the five
   heterogeneous follower plants `exampleAgent1`–`exampleAgent5`, stabilizing feedback gains
   `exampleGainK1`–`exampleGainK5`, exact rational solutions `(Π_i, Γ_i)` to the output regulator
   equations, and joint verification of all five standing assumptions (`Assumptions 1–5`).
2. **Compiling Counterexamples for Formalization Notes**:
   - Sign reversal in Algorithm 1 (Eq. (44), `template.tex` line 557): a scalar system
     where an initially stabilizing gain `K₀ = 1` produces `K₁ = -1` under the printed minus sign,
     destabilizing `A_c - B_c K₁ = 1`, whereas the sign-corrected update keeps `A_c - B_c K₁ = -1`
     Hurwitz stable.
   - Positive semidefiniteness vs. strict positive definiteness of `P_{ic}^\star`
     (`template.tex` lines 497, 518, 575): a scalar system satisfying Assumptions 1–5 whose
     stabilizing cross-term CARE solution is `P_{ic}^\star = 0 ⪰ 0`, which is not strictly
     positive definite (`¬ Pstar.PosDef`).
   - Kronecker factorization failure in the proof of Theorem 1 (`template.tex` lines 340–346):
     concrete two-follower networks showing that
     `I_N ⊗ S + Λ H ⊗ I_q = (I_N ⊗ (S - (λ_M(S) + r) I_q))(U ⊗ I_q)` uniquely forces `U = H` when
     `S = 0` and has no solution `U` at all when `S = [[1, 2], [0, 1]]`.

## Main declarations

- `Papers.arxiv_2011_05663.exampleDigraph`,
  `Papers.arxiv_2011_05663.exampleDigraph_assumption5`,
  `Papers.arxiv_2011_05663.exampleLaplacian_eq`: Section 5 communication digraph and Laplacian.
- `Papers.arxiv_2011_05663.exampleLeaderS`,
  `Papers.arxiv_2011_05663.exampleLeaderS_assumption3`,
  `Papers.arxiv_2011_05663.exampleLeaderS_maxEigenvalueRe`: leader exosystem `S = I_2`.
- `Papers.arxiv_2011_05663.exampleAgent1`..`Papers.arxiv_2011_05663.exampleAgent5`,
  `Papers.arxiv_2011_05663.exampleAgents_assumption1`,
  `Papers.arxiv_2011_05663.exampleAgents_assumption2`,
  `Papers.arxiv_2011_05663.exampleAgents_assumption4`,
  `Papers.arxiv_2011_05663.exampleAgents_isRegulatorSolution`,
  `Papers.arxiv_2011_05663.example_joint_nonvacuity`: verification of Assumptions 1–5 and the
  output regulator equations on the Section 5 six-agent system.
- `Papers.arxiv_2011_05663.errata_counterexample_alg1_sign`,
  `Papers.arxiv_2011_05663.errata_counterexample_posDef_vs_posSemidef`,
  `Papers.arxiv_2011_05663.errata_counterexample_thm1_kronecker_factorization`: compiling
  counterexamples for the three source notes in `README.md` (`## Formalization Notes`).

## Source correspondence

Corresponds to `template.tex` (`arXiv:2011.05663v1`):
- Section 5 numerical example (`template.tex` lines 611–793, Figure 1).
- Proof of Theorem 1 (`template.tex` lines 339–348), cross-term CARE (`template.tex` lines
  497, 518), Algorithm 1 (`template.tex` line 557, Eq. (44)), and Theorem 2
  (`template.tex` line 575).
-/

public section

noncomputable section

open Matrix Polynomial
open scoped Kronecker

namespace Papers.arxiv_2011_05663

/-! ### 1. Section 5 Communication Network and Laplacian Matrix -/

section ExampleDigraph

/-- Six-agent directed communication network `𝒢` of Section 5 (Figure 1, `CommunicationGrapf2.pdf`),
with leader node `0`, follower nodes `1, ..., 5`, and directed edges
`0 → 1`, `1 → 2`, `1 → 3`, `2 → 4`, `3 → 4`, and `4 → 5`. -/
def exampleDigraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
      (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5)

/-- Explicit adjacency characterization of `exampleDigraph`. -/
theorem exampleDigraph_adj_iff (u v : Fin 6) :
    exampleDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
        (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) :=
  Iff.rfl

/-- Decidability of adjacency in `exampleDigraph`. -/
instance instDecidableRelExampleDigraphAdj : DecidableRel exampleDigraph.Adj :=
  fun u v ↦ by
    rw [exampleDigraph_adj_iff]
    infer_instance

private theorem exampleDigraph_lt_of_adj {a b : Fin 6} (hab : exampleDigraph.Adj a b) :
    (a : ℕ) < (b : ℕ) := by
  fin_cases a <;> fin_cases b <;> simp_all [exampleDigraph_adj_iff]

private theorem exampleDigraph_lt_of_transGen {a b : Fin 6}
    (hab : Relation.TransGen exampleDigraph.Adj a b) :
    (a : ℕ) < (b : ℕ) := by
  induction hab with
  | single h => exact exampleDigraph_lt_of_adj h
  | tail _ h ih => exact lt_trans ih (exampleDigraph_lt_of_adj h)

/-- Verification of Assumption 5 for `exampleDigraph`: `exampleDigraph` is acyclic and has a
directed spanning tree rooted at the leader node `0`. -/
theorem exampleDigraph_assumption5 : Assumption5 exampleDigraph := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    exact lt_irrefl _ (exampleDigraph_lt_of_transGen hv)
  · intro v
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.tail
            (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))

/-- Explicit `6 × 6` Laplacian matrix of `exampleDigraph` matching `template.tex` line 713. -/
theorem exampleLaplacian_eq :
    laplacianMatrix exampleDigraph =
      !![0, 0, 0, 0, 0, 0;
        -1, 1, 0, 0, 0, 0;
        0, -1, 1, 0, 0, 0;
        0, -1, 0, 1, 0, 0;
        0, 0, -1, -1, 2, 0;
        0, 0, 0, 0, -1, 1] := by
  have hcard4 : (({x : Fin 6 | x = 2 ∨ x = 3} : Finset (Fin 6)).card : ℝ) = 2 := by
    have hc : ({x : Fin 6 | x = 2 ∨ x = 3} : Finset (Fin 6)).card = 2 := by decide
    exact_mod_cast hc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplacianMatrix_apply, nodeInDegree_def, edgeWeight_def, exampleDigraph_adj_iff, hcard4]

/-- Follower in-degrees `(d_1, d_2, d_3, d_4, d_5) = (1, 1, 1, 2, 1)` in `exampleDigraph`. -/
theorem exampleDigraph_inDegrees :
    nodeInDegree exampleDigraph 1 = 1 ∧
      nodeInDegree exampleDigraph 2 = 1 ∧
      nodeInDegree exampleDigraph 3 = 1 ∧
      nodeInDegree exampleDigraph 4 = 2 ∧
      nodeInDegree exampleDigraph 5 = 1 := by
  have hcard4 : (({x : Fin 6 | x = 2 ∨ x = 3} : Finset (Fin 6)).card : ℝ) = 2 := by
    have hc : ({x : Fin 6 | x = 2 ∨ x = 3} : Finset (Fin 6)).card = 2 := by decide
    exact_mod_cast hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [nodeInDegree_def, edgeWeight_def, exampleDigraph_adj_iff, hcard4]

end ExampleDigraph

/-! ### 2. Section 5 Leader Exosystem (`S = I_2`) -/

section ExampleLeader

/-- Leader exosystem matrix `S = I_2` in Section 5 (`template.tex` line 708). -/
@[expose] def exampleLeaderS : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional expansion of `exampleLeaderS`. -/
theorem exampleLeaderS_def : exampleLeaderS = 1 := rfl

private theorem exampleLeaderS_charpoly :
    exampleLeaderS.charpoly = (X - 1) ^ 2 := by
  rw [exampleLeaderS_def, Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix]
  ring

private theorem exampleLeaderS_aeval_charpoly_iff (μ : ℂ) :
    Polynomial.aeval μ exampleLeaderS.charpoly = 0 ↔ μ = 1 := by
  rw [exampleLeaderS_charpoly, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_one,
    pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero]

/-- Verification of Assumption 3 for `exampleLeaderS`: its sole eigenvalue `μ = 1` has
non-negative real part. -/
theorem exampleLeaderS_assumption3 : Assumption3 exampleLeaderS := by
  intro μ hμ
  rw [exampleLeaderS_aeval_charpoly_iff] at hμ
  subst hμ
  simp

private theorem maxEigenvalueRe_eq_one_of_charpoly {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (hchar : S.charpoly = (X - 1) ^ q) (hq : q ≠ 0) :
    maxEigenvalueRe S = 1 := by
  have hiff : ∀ μ : ℂ, Polynomial.aeval μ S.charpoly = 0 ↔ μ = 1 := by
    intro μ
    rw [hchar, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_one,
      pow_eq_zero_iff hq, sub_eq_zero]
  have hroot1 : Polynomial.aeval (1 : ℂ) S.charpoly = 0 := (hiff 1).mpr rfl
  have hge : (1 : ℝ) ≤ maxEigenvalueRe S := by
    simpa using re_eigenvalue_le_maxEigenvalueRe hroot1
  have hne : S.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    (S.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hle : maxEigenvalueRe S ≤ 1 := by
    rw [maxEigenvalueRe_def]
    split_ifs with hnonempty
    · refine Finset.max'_le _ _ _ fun r hr ↦ ?_
      rcases Finset.mem_image.mp hr with ⟨z, hz, rfl⟩
      have hz_eval : (S.charpoly.map (algebraMap ℝ ℂ)).eval z = 0 :=
        (Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp hz)
      have hz1 : z = 1 :=
        (hiff z).mp (by simpa [Polynomial.aeval_def] using hz_eval)
      subst hz1
      simp
    · norm_num
  linarith

/-- Maximum eigenvalue real part `λ_M(S) = 1` for `exampleLeaderS = I_2`. -/
theorem exampleLeaderS_maxEigenvalueRe : maxEigenvalueRe exampleLeaderS = 1 :=
  maxEigenvalueRe_eq_one_of_charpoly exampleLeaderS exampleLeaderS_charpoly (by decide)

end ExampleLeader

/-! ### 3. Section 5 Heterogeneous Follower Plants, Gains, and Regulator Solutions -/

section ExampleFollowers

/-- Follower agent 1 plant (`template.tex` lines 658–666). -/
def exampleAgent1 : FollowerPlant 3 2 2 2 where
  A := !![-1, 0, 1 / 2; 0, -1, 0; 0, 0, -1]
  B := !![0, 0; 0, 3 / 2; 1, 0]
  C := !![1, 0, 0; 0, 2, 0]
  D := !![1 / 2, 0; 1 / 2, 3 / 2]
  E := !![1, 0; 0, 1 / 2; 1, 0]
  F := !![1 / 2, 0; 0, 1 / 2]

/-- Follower agent 2 plant (`template.tex` lines 667–675). -/
def exampleAgent2 : FollowerPlant 3 2 2 2 where
  A := !![-1, 0, 1; 0, -1, 0; 0, 0, -1]
  B := !![0, 0; 0, 2; 1, 0]
  C := !![3 / 2, 0, 0; 0, 2, 1]
  D := !![1, 0; 1, 2]
  E := !![1, 0; 0, 1; 1, 0]
  F := !![1, 0; 0, 3]

/-- Follower agent 3 plant (`template.tex` lines 676–684). -/
def exampleAgent3 : FollowerPlant 3 2 2 2 where
  A := !![-1, 0, 3 / 2; 0, -1, 0; 0, 0, -1]
  B := !![0, 0; 0, 9 / 2; 1, 0]
  C := !![3 / 2, 0, 0; 0, 5 / 2, 0]
  D := !![3 / 2, 0; 1 / 2, 2]
  E := !![1, 0; 0, 3 / 2; 1, 0]
  F := !![3 / 2, 0; 0, 2]

/-- Follower agent 4 plant (`template.tex` lines 685–693). -/
def exampleAgent4 : FollowerPlant 3 2 2 2 where
  A := !![-1, 0, 2; 0, -1, 0; 0, 0, -1]
  B := !![0, 0; 0, 1; 1, 0]
  C := !![2, 0, 0; 0, 5 / 2, 0]
  D := !![2, 0; 1 / 2, 2]
  E := !![1, 0; 0, 2; 1, 0]
  F := !![2, 0; 0, 1]

/-- Follower agent 5 plant (`template.tex` lines 694–702). -/
def exampleAgent5 : FollowerPlant 3 2 2 2 where
  A := !![-1, 0, 5 / 2; 0, -1, 0; 0, 0, -1]
  B := !![0, 0; 0, 5 / 2; 1, 0]
  C := !![5 / 2, 0, 0; 0, 3, 0]
  D := !![5 / 2, 0; 1 / 2, 5 / 2]
  E := !![1, 0; 0, 5 / 2; 1, 0]
  F := !![5 / 2, 0; 0, 5 / 2]

/-- Stabilizing local feedback gain `K_{1,1}` (`template.tex` line 745). -/
def exampleGainK1 : Matrix (Fin 2) (Fin 3) ℝ := !![4, 0, 3; 0, 0, 0]

/-- Stabilizing local feedback gain `K_{2,1}` (`template.tex` line 747). -/
def exampleGainK2 : Matrix (Fin 2) (Fin 3) ℝ := !![2, 0, 3; 0, 0, 0]

/-- Stabilizing local feedback gain `K_{3,1}` (`template.tex` line 749). -/
def exampleGainK3 : Matrix (Fin 2) (Fin 3) ℝ := !![4 / 3, 0, 3; 0, 0, 0]

/-- Stabilizing local feedback gain `K_{4,1}` (`template.tex` line 751). -/
def exampleGainK4 : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 3; 0, 0, 0]

/-- Stabilizing local feedback gain `K_{5,1}` (`template.tex` line 753). -/
def exampleGainK5 : Matrix (Fin 2) (Fin 3) ℝ := !![4 / 5, 0, 3; 0, 0, 0]

/-- Exact rational state regulator matrix `Π_1` (`template.tex` line 731). -/
def examplePi1 : Matrix (Fin 3) (Fin 2) ℝ := !![3 / 5, 0; 1 / 40, 1 / 4; 2 / 5, 0]

/-- Exact rational input regulator matrix `Γ_1` (`template.tex` line 732). -/
def exampleGamma1 : Matrix (Fin 2) (Fin 2) ℝ := !![-1 / 5, 0; 1 / 30, 0]

/-- Exact rational state regulator matrix `Π_2` (`template.tex` line 733). -/
def examplePi2 : Matrix (Fin 3) (Fin 2) ℝ := !![8 / 11, 0; -1 / 11, 1; 5 / 11, 0]

/-- Exact rational input regulator matrix `Γ_2` (`template.tex` line 734). -/
def exampleGamma2 : Matrix (Fin 2) (Fin 2) ℝ := !![-1 / 11, 0; -1 / 11, 1 / 2]

/-- Exact rational state regulator matrix `Π_3` (`template.tex` line 735). -/
def examplePi3 : Matrix (Fin 3) (Fin 2) ℝ := !![10 / 11, 0; -9 / 671, 48 / 61; 6 / 11, 0]

/-- Exact rational input regulator matrix `Γ_3` (`template.tex` line 736). -/
def exampleGamma3 : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 11, 0; -4 / 671, 1 / 61]

/-- Exact rational state regulator matrix `Π_4` (`template.tex` line 737). -/
def examplePi4 : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 10 / 13; 1 / 2, 0]

/-- Exact rational input regulator matrix `Γ_4` (`template.tex` line 738). -/
def exampleGamma4 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, -6 / 13]

/-- Exact rational state regulator matrix `Π_5` (`template.tex` line 739). -/
def examplePi5 : Matrix (Fin 3) (Fin 2) ℝ := !![14 / 13, 0; 1 / 130, 1; 6 / 13, 0]

/-- Exact rational input regulator matrix `Γ_5` (`template.tex` line 740). -/
def exampleGamma5 : Matrix (Fin 2) (Fin 2) ℝ := !![-1 / 13, 0; 2 / 325, -1 / 5]

private theorem isObservable_of_plant_entries (plant : FollowerPlant 3 2 2 2)
    (h0 : ∀ x : Fin 3 → ℝ,
      (plant.C *ᵥ x) 0 = 0 → (plant.C *ᵥ x) 1 = 0 → ((plant.C * plant.A) *ᵥ x) 0 = 0 → x = 0) :
    plant.A.IsObservable plant.C := by
  rw [Matrix.isObservable_iff_unobservableSubmoduleUpTo_card]
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [Matrix.mem_unobservableSubmoduleUpTo_iff] at hx
  have hk0 : (plant.C * plant.A ^ 0) *ᵥ x = 0 := hx 0 (by decide)
  have hk1 : (plant.C * plant.A ^ 1) *ᵥ x = 0 := hx 1 (by decide)
  rw [pow_zero, Matrix.mul_one] at hk0
  rw [pow_one] at hk1
  exact h0 x (congrFun hk0 0) (congrFun hk0 1) (congrFun hk1 0)

private theorem isUnit_transpose_mul_self_fin_two (D : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : (Dᵀ * D).det ≠ 0) : IsUnit (Dᵀ * D) :=
  (Matrix.isUnit_iff_isUnit_det (Dᵀ * D)).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- Verification of Assumption 1 for all five Section 5 follower plants: `(A_i, C_i)` is
observable and `D_iᵀ D_i` is invertible. -/
theorem exampleAgents_assumption1 :
    Assumption1 exampleAgent1 ∧
      Assumption1 exampleAgent2 ∧
      Assumption1 exampleAgent3 ∧
      Assumption1 exampleAgent4 ∧
      Assumption1 exampleAgent5 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine isObservable_of_plant_entries exampleAgent1 fun x h1 h2 h3 ↦ ?_
    simp [exampleAgent1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2 h3
    ext j; fin_cases j <;> simp <;> linarith
  · refine isUnit_transpose_mul_self_fin_two exampleAgent1.D ?_
    rw [Matrix.det_fin_two]
    simp [exampleAgent1, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · refine isObservable_of_plant_entries exampleAgent2 fun x h1 h2 h3 ↦ ?_
    simp [exampleAgent2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2 h3
    ext j; fin_cases j <;> simp <;> linarith
  · refine isUnit_transpose_mul_self_fin_two exampleAgent2.D ?_
    rw [Matrix.det_fin_two]
    simp [exampleAgent2, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · refine isObservable_of_plant_entries exampleAgent3 fun x h1 h2 h3 ↦ ?_
    simp [exampleAgent3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2 h3
    ext j; fin_cases j <;> simp <;> linarith
  · refine isUnit_transpose_mul_self_fin_two exampleAgent3.D ?_
    rw [Matrix.det_fin_two]
    simp [exampleAgent3, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · refine isObservable_of_plant_entries exampleAgent4 fun x h1 h2 h3 ↦ ?_
    simp [exampleAgent4, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2 h3
    ext j; fin_cases j <;> simp <;> linarith
  · refine isUnit_transpose_mul_self_fin_two exampleAgent4.D ?_
    rw [Matrix.det_fin_two]
    simp [exampleAgent4, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · refine isObservable_of_plant_entries exampleAgent5 fun x h1 h2 h3 ↦ ?_
    simp [exampleAgent5, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2 h3
    ext j; fin_cases j <;> simp <;> linarith
  · refine isUnit_transpose_mul_self_fin_two exampleAgent5.D ?_
    rw [Matrix.det_fin_two]
    simp [exampleAgent5, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

/-- Verification of Assumption 2 for all five Section 5 follower plants using the initial gains
`K_{i,1}` from `template.tex` lines 745–753 (for each of which `A_i - B_i K_{i,1}` has eigenvalues
`{-1, -2, -3}`). -/
theorem exampleAgents_assumption2 :
    Assumption2 exampleAgent1 ∧
      Assumption2 exampleAgent2 ∧
      Assumption2 exampleAgent3 ∧
      Assumption2 exampleAgent4 ∧
      Assumption2 exampleAgent5 := by
  refine ⟨⟨exampleGainK1, ?_⟩, ⟨exampleGainK2, ?_⟩, ⟨exampleGainK3, ?_⟩,
    ⟨exampleGainK4, ?_⟩, ⟨exampleGainK5, ?_⟩⟩ <;>
  · rw [Matrix.isHurwitzStable_fin_three_iff_entries]
    simp only [Matrix.trace_fin_three, Matrix.det_fin_three, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, exampleAgent1, exampleAgent2, exampleAgent3, exampleAgent4, exampleAgent5,
      exampleGainK1, exampleGainK2, exampleGainK3, exampleGainK4, exampleGainK5,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

private theorem assumption4_of_schur_witness (plant : FollowerPlant 3 2 2 2)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hinv : plant.B * H * plant.D = plant.B)
    (hD : plant.D.det ≠ 0)
    (hS : (plant.A - 1 - plant.B * H * plant.C).det ≠ 0) :
    Assumption4 plant exampleLeaderS := by
  intro μ hμ
  rw [exampleLeaderS_aeval_charpoly_iff] at hμ
  subst hμ
  let Mℝ : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks (plant.A - 1) plant.B plant.C plant.D
  have hmap : rosenbrockMatrix plant.A plant.B plant.C plant.D 1 = Mℝ.map (algebraMap ℝ ℂ) := by
    rw [rosenbrockMatrix_def, one_smul]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Mℝ, Matrix.one_apply]
    split_ifs <;> simp
  have hdetℝ : Mℝ.det ≠ 0 := by
    rw [Matrix.det_fromBlocks_of_mul_eq_left₂₂ (plant.A - 1) plant.C hinv]
    exact mul_ne_zero hD hS
  have hdetℂ : (rosenbrockMatrix plant.A plant.B plant.C plant.D 1).det ≠ 0 := by
    rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact map_ne_zero_of_mem_nonZeroDivisors (algebraMap ℝ ℂ) (RingHom.injective _)
      (mem_nonZeroDivisors_of_ne_zero hdetℝ)
  have hunit : IsUnit (rosenbrockMatrix plant.A plant.B plant.C plant.D 1) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetℂ)
  simpa using Matrix.rank_of_isUnit _ hunit

/-- Verification of Assumption 4 for all five Section 5 follower plants at the leader eigenvalue
`μ = 1`. -/
theorem exampleAgents_assumption4 :
    Assumption4 exampleAgent1 exampleLeaderS ∧
      Assumption4 exampleAgent2 exampleLeaderS ∧
      Assumption4 exampleAgent3 exampleLeaderS ∧
      Assumption4 exampleAgent4 exampleLeaderS ∧
      Assumption4 exampleAgent5 exampleLeaderS := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine assumption4_of_schur_witness exampleAgent1 !![2, 0; -2 / 3, 2 / 3] ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [exampleAgent1, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [Matrix.det_fin_two]; simp [exampleAgent1]
    · rw [Matrix.det_fin_three]; simp [exampleAgent1]; norm_num
  · refine assumption4_of_schur_witness exampleAgent2 !![1, 0; -1 / 2, 1 / 2] ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [exampleAgent2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · rw [Matrix.det_fin_two]; simp [exampleAgent2]
    · rw [Matrix.det_fin_three]; simp [exampleAgent2]; norm_num
  · refine assumption4_of_schur_witness exampleAgent3 !![2 / 3, 0; -1 / 6, 1 / 2] ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [exampleAgent3, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · rw [Matrix.det_fin_two]; simp [exampleAgent3]
    · rw [Matrix.det_fin_three]; simp [exampleAgent3]; norm_num
  · refine assumption4_of_schur_witness exampleAgent4 !![1 / 2, 0; -1 / 8, 1 / 2] ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [exampleAgent4, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · rw [Matrix.det_fin_two]; simp [exampleAgent4]
    · rw [Matrix.det_fin_three]; simp [exampleAgent4]; norm_num
  · refine assumption4_of_schur_witness exampleAgent5 !![2 / 5, 0; -2 / 25, 2 / 5] ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [exampleAgent5, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · rw [Matrix.det_fin_two]; simp [exampleAgent5]
    · rw [Matrix.det_fin_three]; simp [exampleAgent5]; norm_num

/-- Verification that the exact rational pairs `(Π_i, Γ_i)` solve the output regulator equations
Eqs. (21)–(22) for all five Section 5 follower plants. -/
theorem exampleAgents_isRegulatorSolution :
    IsRegulatorSolution exampleAgent1 exampleLeaderS examplePi1 exampleGamma1 ∧
      IsRegulatorSolution exampleAgent2 exampleLeaderS examplePi2 exampleGamma2 ∧
      IsRegulatorSolution exampleAgent3 exampleLeaderS examplePi3 exampleGamma3 ∧
      IsRegulatorSolution exampleAgent4 exampleLeaderS examplePi4 exampleGamma4 ∧
      IsRegulatorSolution exampleAgent5 exampleLeaderS examplePi5 exampleGamma5 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleLeaderS_def, Matrix.mul_apply, Fin.sum_univ_two,
        exampleAgent1, exampleAgent2, exampleAgent3, exampleAgent4, exampleAgent5,
        examplePi1, examplePi2, examplePi3, examplePi4, examplePi5,
        exampleGamma1, exampleGamma2, exampleGamma3, exampleGamma4, exampleGamma5] <;>
      norm_num

/-- Joint non-vacuity witness for the Section 5 six-agent heterogeneous multi-agent system:
all five standing assumptions (`Assumptions 1–5`) and the output regulator equations hold
simultaneously. -/
theorem example_joint_nonvacuity :
    Assumption5 exampleDigraph ∧
      Assumption3 exampleLeaderS ∧
      maxEigenvalueRe exampleLeaderS = 1 ∧
      (Assumption1 exampleAgent1 ∧ Assumption2 exampleAgent1 ∧
        Assumption4 exampleAgent1 exampleLeaderS ∧
        IsRegulatorSolution exampleAgent1 exampleLeaderS examplePi1 exampleGamma1) ∧
      (Assumption1 exampleAgent2 ∧ Assumption2 exampleAgent2 ∧
        Assumption4 exampleAgent2 exampleLeaderS ∧
        IsRegulatorSolution exampleAgent2 exampleLeaderS examplePi2 exampleGamma2) ∧
      (Assumption1 exampleAgent3 ∧ Assumption2 exampleAgent3 ∧
        Assumption4 exampleAgent3 exampleLeaderS ∧
        IsRegulatorSolution exampleAgent3 exampleLeaderS examplePi3 exampleGamma3) ∧
      (Assumption1 exampleAgent4 ∧ Assumption2 exampleAgent4 ∧
        Assumption4 exampleAgent4 exampleLeaderS ∧
        IsRegulatorSolution exampleAgent4 exampleLeaderS examplePi4 exampleGamma4) ∧
      (Assumption1 exampleAgent5 ∧ Assumption2 exampleAgent5 ∧
        Assumption4 exampleAgent5 exampleLeaderS ∧
        IsRegulatorSolution exampleAgent5 exampleLeaderS examplePi5 exampleGamma5) := by
  obtain ⟨h1_1, h1_2, h1_3, h1_4, h1_5⟩ := exampleAgents_assumption1
  obtain ⟨h2_1, h2_2, h2_3, h2_4, h2_5⟩ := exampleAgents_assumption2
  obtain ⟨h4_1, h4_2, h4_3, h4_4, h4_5⟩ := exampleAgents_assumption4
  obtain ⟨hr_1, hr_2, hr_3, hr_4, hr_5⟩ := exampleAgents_isRegulatorSolution
  exact ⟨exampleDigraph_assumption5, exampleLeaderS_assumption3,
    exampleLeaderS_maxEigenvalueRe,
    ⟨h1_1, h2_1, h4_1, hr_1⟩, ⟨h1_2, h2_2, h4_2, hr_2⟩, ⟨h1_3, h2_3, h4_3, hr_3⟩,
    ⟨h1_4, h2_4, h4_4, hr_4⟩, ⟨h1_5, h2_5, h4_5, hr_5⟩⟩

end ExampleFollowers

/-! ### 4. Compiling Counterexamples for Formalization Notes -/

section ErrataCounterexamples

/-- **Counterexample 1 (`README.md` `## Formalization Notes` Note 1, Algorithm 1 Eq. (44),
`template.tex` line 557)**:
on the scalar system `A_c = 0, B_c = 1, C_c = 1, D_c = 1` with initially stabilizing gain `K₀ = 1`
(so `A_c - B_c K₀ = -1` is Hurwitz and `P₀ = piEvalLyapunov A_c B_c C_c D_c K₀ = 0`), the literal
minus-sign update `K₁_neg = -(D_cᵀ D_c)⁻¹ (D_cᵀ C_c + B_cᵀ P₀) = -1` yields
`A_c - B_c K₁_neg = 1`, which is not Hurwitz stable, whereas the sign-corrected update
`crossTermCareGain B_c C_c D_c P₀ = 1` yields `A_c - B_c K₁ = -1` (Hurwitz stable). -/
theorem errata_counterexample_alg1_sign :
    let A_c : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B_c : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C_c : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D_c : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P₀ : Matrix (Fin 1) (Fin 1) ℝ := piEvalLyapunov A_c B_c C_c D_c K₀
    let K₁_neg : Matrix (Fin 1) (Fin 1) ℝ := -((D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c + B_cᵀ * P₀))
    let K₁_pos : Matrix (Fin 1) (Fin 1) ℝ := crossTermCareGain B_c C_c D_c P₀
    (A_c - B_c * K₀).IsHurwitzStable ∧
      P₀ = 0 ∧
      K₁_neg = -1 ∧
      ¬ (A_c - B_c * K₁_neg).IsHurwitzStable ∧
      K₁_pos = 1 ∧
      (A_c - B_c * K₁_pos).IsHurwitzStable := by
  intro A_c B_c C_c D_c K₀ P₀ K₁_neg K₁_pos
  have hcl0 : A_c - B_c * K₀ = -1 := by
    simp [A_c, B_c, K₀]
  have hhurw0 : (A_c - B_c * K₀).IsHurwitzStable := by
    rw [hcl0]
    exact Matrix.isHurwitzStable_neg_one
  have hP0 : P₀ = 0 := by
    have hlyap := hhurw0.transpose.mul_infiniteControllabilityGramian_add_mul_transpose
      (C_c - D_c * K₀)ᵀ
    have hC0 : C_c - D_c * K₀ = 0 := by simp [C_c, D_c, K₀]
    simp only [hC0, Matrix.transpose_zero, Matrix.mul_zero, neg_zero] at hlyap
    rw [show P₀ = piEvalLyapunov A_c B_c C_c D_c K₀ from rfl, piEvalLyapunov_def,
      hC0, Matrix.transpose_zero]
    exact hhurw0.transpose.eq_zero_of_mul_add_mul_transpose_eq_zero hlyap
  have hK_neg : K₁_neg = -1 := by
    simp [K₁_neg, B_c, C_c, D_c, hP0]
  have hcl_neg : A_c - B_c * K₁_neg = 1 := by
    rw [hK_neg]
    simp [A_c, B_c]
  have hnot_hurw : ¬ (A_c - B_c * K₁_neg).IsHurwitzStable := by
    rw [hcl_neg]
    exact Matrix.not_isHurwitzStable_one
  have hK_pos : K₁_pos = 1 := by
    simp [K₁_pos, crossTermCareGain_def, B_c, C_c, D_c, hP0]
  have hcl_pos : A_c - B_c * K₁_pos = -1 := by
    rw [hK_pos]
    simp [A_c, B_c]
  have hhurw_pos : (A_c - B_c * K₁_pos).IsHurwitzStable := by
    rw [hcl_pos]
    exact Matrix.isHurwitzStable_neg_one
  exact ⟨hhurw0, hP0, hK_neg, hnot_hurw, hK_pos, hhurw_pos⟩

/-- **Counterexample 2 (`README.md` `## Formalization Notes` Note 2, positive semidefiniteness of
`P_{ic}^\star`, `template.tex`
lines 497, 518, 575)**: on the scalar system `n = m = p = q = 1` with `A = 0, B = 1, C = 1, D = 1,
E = 0, F = 0, S = 0, r = 1`, `Φ = 0`, `Ψ = 0`, and directed edge `0 → 1`, all standing
Assumptions 1–5 hold and `P_{ic}^\star = 0` is the symmetric stabilizing solution of the cross-term
CARE (`IsCrossTermStabilizingCARE`) with `P_{ic}^\star.PosSemidef`, yet `¬ P_{ic}^\star.PosDef`. -/
theorem errata_counterexample_posDef_vs_posSemidef :
    let plant : FollowerPlant 1 1 1 1 := ⟨0, 1, 1, 1, 0, 0⟩
    let S : Matrix (Fin 1) (Fin 1) ℝ := 0
    let G : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    let _ : DecidableRel G.Adj := fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))
    let A_c : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (augmentedA plant S 1 0)
    let B_c : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl (Fin 1)) (augmentedB plant)
    let C_c : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.reindex (Equiv.refl (Fin 1)) finSumFinEquiv (augmentedC plant 0)
    let D_c : Matrix (Fin 1) (Fin 1) ℝ := augmentedD plant
    let Pstar : Matrix (Fin 2) (Fin 2) ℝ := 0
    Assumption1 plant ∧
      Assumption2 plant ∧
      Assumption3 S ∧
      Assumption4 plant S ∧
      Assumption5 G ∧
      IsCrossTermStabilizingCARE A_c B_c C_c D_c Pstar ∧
      Pstar.PosSemidef ∧
      ¬ Pstar.PosDef := by
  intro plant S G _ A_c B_c C_c D_c Pstar
  have h1 : Assumption1 plant := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.isObservable_iff_unobservableSubmoduleUpTo_card]
      refine eq_bot_iff.mpr fun x hx ↦ ?_
      rw [Matrix.mem_unobservableSubmoduleUpTo_iff] at hx
      have hk0 := hx 0 (by decide)
      ext i; fin_cases i
      simpa [plant] using congrFun hk0 0
    · simp [plant]
  have h2 : Assumption2 plant := by
    refine ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), ?_⟩
    have hcl : plant.A - plant.B * 1 = -1 := by simp [plant]
    rw [hcl]
    exact Matrix.isHurwitzStable_neg_one
  have hS_char : S.charpoly = X := by
    simp [S, Matrix.charpoly, Matrix.charmatrix]
  have h3 : Assumption3 S := by
    intro μ hμ
    rw [hS_char, Polynomial.aeval_X] at hμ
    subst hμ
    simp
  have h4 : Assumption4 plant S := by
    intro μ hμ
    rw [hS_char, Polynomial.aeval_X] at hμ
    subst hμ
    let Mℝ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (plant.A - 0) plant.B plant.C plant.D
    have hmap : rosenbrockMatrix plant.A plant.B plant.C plant.D 0 = Mℝ.map (algebraMap ℝ ℂ) := by
      rw [rosenbrockMatrix_def, zero_smul]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        fin_cases i <;> fin_cases j <;> simp [Mℝ, plant]
    have hdetℝ : Mℝ.det ≠ 0 := by
      rw [Matrix.det_fromBlocks_of_mul_eq_left₂₂ (plant.A - 0) plant.C (H := 1) (by simp [plant])]
      simp [plant]
    have hdetℂ : (rosenbrockMatrix plant.A plant.B plant.C plant.D 0).det ≠ 0 := by
      rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact map_ne_zero_of_mem_nonZeroDivisors (algebraMap ℝ ℂ) (RingHom.injective _)
        (mem_nonZeroDivisors_of_ne_zero hdetℝ)
    have hunit : IsUnit (rosenbrockMatrix plant.A plant.B plant.C plant.D 0) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetℂ)
    simpa using Matrix.rank_of_isUnit _ hunit
  have h5 : Assumption5 G := by
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv⟩
      have hlt : ∀ {a b : Fin 2}, G.Adj a b → (a : ℕ) < (b : ℕ) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [G]
      have htrans : ∀ {a b : Fin 2}, Relation.TransGen G.Adj a b → (a : ℕ) < (b : ℕ) := by
        intro a b hab
        induction hab with
        | single h => exact hlt h
        | tail _ h ih => exact lt_trans ih (hlt h)
      exact lt_irrefl _ (htrans hv)
    · intro v; fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨rfl, rfl⟩
  have hmaxS : maxEigenvalueRe S = 0 := by
    simp [maxEigenvalueRe_def, hS_char]
  have hsymm0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
  have hsymm1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
  have hcare : IsCrossTermStabilizingCARE A_c B_c C_c D_c Pstar := by
    refine ⟨Matrix.isSymm_zero, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Pstar, crossTermCareResidual_def, A_c, B_c, C_c, D_c,
          augmentedA_def, augmentedB_def, augmentedC_def, augmentedD_def, plant]
    · have hcl : A_c - B_c * crossTermCareGain B_c C_c D_c Pstar = -1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Pstar, crossTermCareGain_def, A_c, B_c, C_c, D_c,
            augmentedA_def, augmentedB_def, augmentedC_def, augmentedD_def,
            auxiliaryDynamicsMatrix_def, hmaxS, hsymm0, hsymm1, Matrix.mul_apply, S, plant]
      rw [hcl]
      exact Matrix.isHurwitzStable_neg_one
  have hnot_posdef : ¬ Pstar.PosDef := by
    intro hpd
    have hpos := hpd.2 (x := Finsupp.single (0 : Fin 2) (1 : ℝ))
      (Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))
    simp [Pstar] at hpos
  exact ⟨h1, h2, h3, h4, h5, hcare, Matrix.PosSemidef.zero, hnot_posdef⟩

/-- **Counterexample 3 (`README.md` `## Formalization Notes` Note 3, Kronecker factorization in
Theorem 1, `template.tex`
lines 340–346)**:
1. For `N = 2, q = 1, S = 0, r = 1, α = (-1, -1), H = [[1, 0], [-1, 1]]`, the identity
   `(I_2 ⊗ S + Λ H ⊗ I_1) = (I_2 ⊗ (S - (λ_M(S) + r) I_1)) (U ⊗ I_1)` holds if and only if
   `U = H` (so any `U ≠ H` fails).
2. For `N = 2, q = 2, S = [[1, 2], [0, 1]], r = 1, α = (-2, -2), H = [[1, 0], [-1, 1]]`, there
   exists **no** matrix `U : Matrix (Fin 2) (Fin 2) ℝ` satisfying
   `I_2 ⊗ S + Λ H ⊗ I_2 = (I_2 ⊗ (S - (λ_M(S) + r) I_2)) (U ⊗ I_2)`. -/
theorem errata_counterexample_thm1_kronecker_factorization :
    (let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
     let α₁ : Fin 2 → ℝ := ![-1, -1]
     let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 1]
     ∀ U : Matrix (Fin 2) (Fin 2) ℝ,
       ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ S₁ +
           (Matrix.diagonal α₁ * H) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) =
         ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ auxiliaryDynamicsMatrix S₁ 1) *
           (U ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ))) ↔ U = H) ∧
    (let S₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
     let α₂ : Fin 2 → ℝ := ![-2, -2]
     let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 1]
     ∀ U : Matrix (Fin 2) (Fin 2) ℝ,
       ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ S₂ +
           (Matrix.diagonal α₂ * H) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠
         ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ auxiliaryDynamicsMatrix S₂ 1) *
           (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)))) := by
  refine ⟨?_, ?_⟩
  · intro S₁ α₁ H U
    have hmax1 : maxEigenvalueRe S₁ = 0 := by
      simp [maxEigenvalueRe_def, S₁, Matrix.charpoly, Matrix.charmatrix]
    constructor
    · intro heq
      ext i j
      have hentry := congrFun (congrFun heq (i, 0)) (j, 0)
      fin_cases i <;> fin_cases j <;>
        simp [S₁, α₁, H, auxiliaryDynamicsMatrix_def, hmax1, Matrix.mul_apply,
          Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hentry ⊢ <;>
        linarith
    · rintro rfl
      ext p q
      rcases p with ⟨i, k⟩
      rcases q with ⟨j, l⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [S₁, α₁, H, auxiliaryDynamicsMatrix_def, hmax1, Matrix.mul_apply,
          Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · intro S₂ α₂ H U heq
    have hS₂_char : S₂.charpoly = (X - 1) ^ 2 := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp [S₂, Matrix.charmatrix]
      ring
    have hmax2 : maxEigenvalueRe S₂ = 1 :=
      maxEigenvalueRe_eq_one_of_charpoly S₂ hS₂_char (by decide)
    have hentry01 := congrFun (congrFun heq (1, 0)) (0, 1)
    have hentry00 := congrFun (congrFun heq (1, 0)) (0, 0)
    simp [S₂, α₂, H, auxiliaryDynamicsMatrix_def, hmax2, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hentry01 hentry00
    linarith

end ErrataCounterexamples

end Papers.arxiv_2011_05663
