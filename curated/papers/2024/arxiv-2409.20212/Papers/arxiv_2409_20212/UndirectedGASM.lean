module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Candelier, "Graph matching based on
   similarities in structure and attributes", arXiv:2409.20212,
   https://arxiv.org/abs/2409.20212. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2409_20212.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Undirected GASM Iterative Procedure, Normalization, Complements, and Propagation

This module formalizes the undirected Graph Attributes and Structure Matching (GASM) algorithm
from Section 3.3, its isolated-vertex restoration in Section 3.6, its approximate normalization
factor in Section S1.2, and graph-distance information propagation related to Section 3.5 of
Raphaël Candelier, *Graph matching based on similarities in structure
and attributes* (`arXiv:2409.20212`).

## Main definitions

* `ugInitScore`, `ugStepY`, `ugStepX`, `ugScoreX`, `ugScoreY`: entrywise undirected GASM
  equations. Here `t = 0` corresponds to paper iteration `k = 1` (`X_1`),
  and `t` corresponds to `k = t + 1` (`X_{t+1}`).
* `ugInitMatrix`, `ugMatrixStepY`, `ugMatrixStepX`, `ugMatrixX`, `ugMatrixY`, `ugComplMatrixX`:
  matrix formulations with and without complement switching (`\label{eq:ug_init_mat}`–
  `\label{eq:ug_update_mat_X}`).
* `ugFinalScore`: post-iteration score matrix with isolated-vertex restoration.
* `approxNormFactorMax`, `approxNormFactor`.

## Main results

* `incidenceMatrix_col_sum_nonloop`, `incidenceMatrix_col_sum_selfLoop`: column sums of `R` are
  `2` for non-loops and `1` for self-loops (`main.tex:273`).
* `ugInitScore_eq_ugInitMatrix`, `ugScoreX_one_eq_ugMatrixX`, `ugMatrixX_eq_pow`: exact
  equivalence between entrywise and matrix GASM iterations and closed form
  `X_{t+1} = (R_A R_Aᵀ)^t X_1 (R_B R_Bᵀ)^t`.
* `undirected_compl_switch_iff`: optimality of the complement threshold
  `4(m_A + m_B) ≤ n_A(n_A+1) + n_B(n_B+1)`.
* `ugScoreX_isOptimalLAP_iff`, `ugFinalScore_isOptimalLAP_iff`: strict invariance of optimal LAP
  matchings under arbitrary positive step normalizations (`main.tex:262, 687`).
* `ugScoreX_isolated_eq_zero`: isolated vertices have score `0` at every iteration (`main.tex:369`).
* `ugMatrixX_sum_regular`: exact grand-sum growth factor `4 d_A d_B` on regular loopless graphs,
  explaining `\label{eq:normalization_1}` and `\label{eq:normalization}`.
* `incidenceGram_pow_pos_iff_dist_le`: exact graph-distance propagation characterization
  `((R Rᵀ)^t)_{uv} > 0 ↔ dist(u, v) ≤ t` on connected graphs with no isolated vertices.
* `ugMatrixX_aut_invariant`: automorphism equivariance under invariant attributes and noise.
-/

public section

namespace Papers.arxiv_2409_20212

open Matrix
open scoped Matrix

/-! ### Approximate Normalization Factor (Section S1.2, `main.tex:694-703`) -/

section NormalizationFactor

/-- Preliminary approximate normalization factor `f_x = max(4 d_A d_B, 1)`
(`\label{eq:normalization_1}`, `main.tex:694`). -/
def approxNormFactorMax (dA dB : ℝ) : ℝ :=
  max (4 * dA * dB) 1

/-- Improved approximate normalization factor `f_x = 4 d_A d_B + 1`
(`\label{eq:normalization}`, `main.tex:701`). -/
def approxNormFactor (dA dB : ℝ) : ℝ :=
  4 * dA * dB + 1

theorem approxNormFactorMax_eq (dA dB : ℝ) :
    approxNormFactorMax dA dB = max (4 * dA * dB) 1 := by
  rfl

theorem approxNormFactor_eq (dA dB : ℝ) :
    approxNormFactor dA dB = 4 * dA * dB + 1 := by
  rfl

/-- `max(4 d_A d_B, 1)` is always at least `1` and strictly positive. -/
theorem approxNormFactorMax_pos (dA dB : ℝ) : 0 < approxNormFactorMax dA dB := by
  rw [approxNormFactorMax_eq]
  exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)

/-- For nonnegative average degrees `d_A, d_B ≥ 0`, `4 d_A d_B + 1 ≥ 1 > 0`. -/
theorem approxNormFactor_pos {dA dB : ℝ} (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) :
    0 < approxNormFactor dA dB := by
  rw [approxNormFactor_eq]
  have h : 0 ≤ 4 * dA * dB := by positivity
  linarith

/-- For nonnegative average degrees, `max(4 d_A d_B, 1) ≤ 4 d_A d_B + 1`. -/
theorem approxNormFactorMax_le_approxNormFactor {dA dB : ℝ} (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) :
    approxNormFactorMax dA dB ≤ approxNormFactor dA dB := by
  rw [approxNormFactorMax_eq, approxNormFactor_eq]
  have h : 0 ≤ 4 * dA * dB := by positivity
  exact max_le (by linarith) (by linarith)

/-- Cumulative positive scaling factor `∏_{r < t} (1 / (f_x(r) * f_y(r)))` after `t` update
steps. -/
noncomputable def stepScaleFactor (fx fy : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ r ∈ Finset.range t, (1 / (fx r * fy r))

theorem stepScaleFactor_zero (fx fy : ℕ → ℝ) : stepScaleFactor fx fy 0 = 1 := by
  simp [stepScaleFactor]

theorem stepScaleFactor_succ (fx fy : ℕ → ℝ) (t : ℕ) :
    stepScaleFactor fx fy (t + 1) = (1 / (fx t * fy t)) * stepScaleFactor fx fy t := by
  rw [stepScaleFactor, Finset.prod_range_succ, mul_comm, stepScaleFactor]

theorem stepScaleFactor_one (t : ℕ) : stepScaleFactor (fun _ ↦ 1) (fun _ ↦ 1) t = 1 := by
  simp [stepScaleFactor]

theorem stepScaleFactor_const_one (fx : ℝ) (t : ℕ) :
    stepScaleFactor (fun _ ↦ fx) (fun _ ↦ 1) t = 1 / fx ^ t := by
  rw [stepScaleFactor]
  simp only [mul_one, Finset.prod_const, Finset.card_range, one_div, inv_pow]

theorem stepScaleFactor_pos {fx fy : ℕ → ℝ} {t : ℕ}
    (hfx : ∀ r < t, 0 < fx r) (hfy : ∀ r < t, 0 < fy r) :
    0 < stepScaleFactor fx fy t := by
  rw [stepScaleFactor]
  refine Finset.prod_pos fun r hr ↦ ?_
  have hrt : r < t := Finset.mem_range.mp hr
  have hx := hfx r hrt
  have hy := hfy r hrt
  positivity

/-- Scaling a score matrix by a strictly positive scalar preserves optimal LAP bijections
(`main.tex:262, 687`). -/
theorem isOptimalLAP_smul_iff {V_A V_B : Type*} [Fintype V_A]
    {c : ℝ} (hc : 0 < c) (X : Matrix V_A V_B ℝ) (e : V_A ≃ V_B) :
    IsOptimalLAP (c • X) e ↔ IsOptimalLAP X e := by
  have hscore : ∀ e' : V_A ≃ V_B, lapScoreBijection (c • X) e' = c * lapScoreBijection X e' := by
    intro e'
    simp only [lapScoreBijection_eq, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  simp only [isOptimalLAP_iff, hscore]
  constructor
  · intro h e'
    exact (mul_le_mul_iff_right₀ hc).mp (h e')
  · intro h e'
    exact mul_le_mul_of_nonneg_left (h e') hc.le

/-- Scaling a score matrix by a strictly positive scalar preserves optimal binary matching
matrices (`main.tex:262, 687`). -/
theorem isOptimalMatchingLAP_smul_iff {V_A V_B : Type*} [Fintype V_A] [Fintype V_B]
    {c : ℝ} (hc : 0 < c) (X M : Matrix V_A V_B ℝ) :
    IsOptimalMatchingLAP (c • X) M ↔ IsOptimalMatchingLAP X M := by
  have hscore : ∀ M' : Matrix V_A V_B ℝ, lapScore (c • X) M' = c * lapScore X M' := by
    intro M'
    simp only [lapScore_eq, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  simp only [isOptimalMatchingLAP_iff, hscore]
  constructor
  · rintro ⟨hM, hopt⟩
    exact ⟨hM, fun M' hM' ↦ (mul_le_mul_iff_right₀ hc).mp (hopt M' hM')⟩
  · rintro ⟨hM, hopt⟩
    exact ⟨hM, fun M' hM' ↦ mul_le_mul_of_nonneg_left (hopt M' hM') hc.le⟩

end NormalizationFactor

/-! ### Incidence Matrix `R` Properties (Section 3.3, `main.tex:266-273`) -/

section IncidenceProps

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every non-loop column of the unoriented incidence matrix `R` has sum `2` (`main.tex:273`). -/
theorem incidenceMatrix_col_sum_nonloop (G : UndirectedGraph V) (e : G.Edge) (hnd : ¬ e.1.IsDiag) :
    ∑ u : V, G.incidenceMatrix u e = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h ↦ hnd (Sym2.mk_isDiag_iff.mpr h)
    have hset : (Finset.univ.filter fun u : V ↦ u ∈ s(a, b)) = {a, b} := by
      ext u
      simp [Sym2.mem_iff]
    simp only [UndirectedGraph.incidenceMatrix_apply, Finset.sum_boole, hset,
      Finset.card_pair hab, Nat.cast_ofNat]

/-- Every self-loop column of the unoriented incidence matrix `R` has sum `1` (`main.tex:273`). -/
theorem incidenceMatrix_col_sum_selfLoop (G : UndirectedGraph V) (e : G.Edge) (hd : e.1.IsDiag) :
    ∑ u : V, G.incidenceMatrix u e = 1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a = b := Sym2.mk_isDiag_iff.mp hd
    subst hab
    have hset : (Finset.univ.filter fun u : V ↦ u ∈ s(a, a)) = {a} := by
      ext u
      simp [Sym2.mem_iff]
    simp only [UndirectedGraph.incidenceMatrix_apply, Finset.sum_boole, hset,
      Finset.card_singleton, Nat.cast_one]

/-- Diagonal entries of `R Rᵀ` count incident edges (counting self-loops once). -/
theorem incidenceMatrix_mul_transpose_diag (G : UndirectedGraph V) [DecidableRel G.Adj] (u : V) :
    (G.incidenceMatrix * G.incidenceMatrixᵀ) u u = ((G.incidentEdges u).card : ℝ) := by
  rw [Matrix.mul_apply]
  simp only [UndirectedGraph.incidenceMatrix_apply, Matrix.transpose_apply]
  have hterm : ∀ e : G.Edge,
      (if u ∈ e.1 then (1 : ℝ) else 0) * (if u ∈ e.1 then 1 else 0) =
        if u ∈ e.1 then 1 else 0 := by
    intro e; split_ifs <;> norm_num
  simp_rw [hterm]
  rw [Finset.sum_boole]
  congr 2
  ext e
  simp [UndirectedGraph.mem_incidentEdges_iff]

/-- Off-diagonal entries of `R Rᵀ` coincide with the adjacency matrix `Λ`. -/
theorem incidenceMatrix_mul_transpose_offDiag (G : UndirectedGraph V) [DecidableRel G.Adj]
    {u v : V} (hne : u ≠ v) :
    (G.incidenceMatrix * G.incidenceMatrixᵀ) u v = G.adjMatrix u v := by
  rw [Matrix.mul_apply, UndirectedGraph.adjMatrix_apply]
  simp only [UndirectedGraph.incidenceMatrix_apply, Matrix.transpose_apply]
  by_cases huv : G.Adj u v
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h]
    let e₀ : G.Edge := ⟨s(u, v), (G.hasEdge_mk u v).mpr huv⟩
    rw [Finset.sum_eq_single e₀]
    · simp [e₀]
    · intro e _ hene
      by_cases hu : u ∈ e.1
      · by_cases hv : v ∈ e.1
        · have heq : e.1 = s(u, v) := (Sym2.mem_and_mem_iff hne).mp ⟨hu, hv⟩
          exact absurd (Subtype.ext heq) hene
        · simp [hu, hv]
      · simp [hu]
    · intro hmem; exact absurd (Finset.mem_univ e₀) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    apply Finset.sum_eq_zero
    intro e _
    by_cases hu : u ∈ e.1
    · by_cases hv : v ∈ e.1
      · have heq : e.1 = s(u, v) := (Sym2.mem_and_mem_iff hne).mp ⟨hu, hv⟩
        have hadj : G.Adj u v := by
          have hhas := e.2
          rw [heq] at hhas
          exact (G.hasEdge_mk u v).mp hhas
        exact absurd hadj huv
      · simp [hu, hv]
    · simp [hu]

/-- Every entry of `R Rᵀ` is nonnegative. -/
theorem incidenceMatrix_mul_transpose_nonneg (G : UndirectedGraph V) [DecidableRel G.Adj]
    (u v : V) : 0 ≤ (G.incidenceMatrix * G.incidenceMatrixᵀ) u v := by
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  simp only [UndirectedGraph.incidenceMatrix_apply, Matrix.transpose_apply]
  split_ifs <;> norm_num

/-- `R Rᵀ` is positive semidefinite over `ℝ`. -/
theorem incidenceMatrix_mul_transpose_posSemidef (G : UndirectedGraph V) [DecidableRel G.Adj] :
    (G.incidenceMatrix * G.incidenceMatrixᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose G.incidenceMatrix

end IncidenceProps

/-- Complement edge count identity (`main.tex:285`): `2(m(G) + m(Gᶜ)) = n(n + 1)`. -/
theorem undirected_compl_edgeCount {V : Type*} [Fintype V]
    (G : UndirectedGraph V) [DecidableRel G.Adj] :
    2 * (G.edgeCount + G.compl.edgeCount) = Fintype.card V * (Fintype.card V + 1) := by
  classical
  have hcompl_set : G.compl.edgeFinset = Finset.univ.filter (fun e : Sym2 V ↦ ¬ G.HasEdge e) := by
    ext e
    simp [UndirectedGraph.mem_edgeFinset_iff, UndirectedGraph.compl_hasEdge]
  have hGset : G.edgeFinset = Finset.univ.filter G.HasEdge := by
    ext e
    simp [UndirectedGraph.mem_edgeFinset_iff]
  have hsum : G.edgeCount + G.compl.edgeCount = Fintype.card (Sym2 V) := by
    rw [UndirectedGraph.edgeCount_eq_card_edgeFinset, UndirectedGraph.edgeCount_eq_card_edgeFinset,
      hGset, hcompl_set]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ e ∈ (Finset.univ : Finset (Sym2 V)),
        (if G.HasEdge e then 1 else 0) + (if ¬ G.HasEdge e then 1 else 0) = 1 := by
      intro e _; by_cases he : G.HasEdge e <;> simp [he]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
  rw [hsum, Sym2.card, Nat.choose_two_right]
  have heven : 2 ∣ (Fintype.card V + 1) * Fintype.card V := by
    rcases Nat.even_or_odd (Fintype.card V) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨(Fintype.card V + 1) * k, by rw [hk]; ring⟩
    · exact ⟨(k + 1) * Fintype.card V, by rw [hk]; ring⟩
  have hmul := Nat.mul_div_cancel' heven
  simpa [Nat.add_sub_cancel, mul_comm] using hmul

/-- Optimality of the undirected complement-switching threshold (`\label{eq:def_incidence}`,
`main.tex:285`): `4(m_A + m_B) ≤ n_A(n_A + 1) + n_B(n_B + 1)` iff `G_A, G_B` have at most as many
edges combined as their complements. -/
theorem undirected_compl_switch_iff {V_A V_B : Type*}
    [Fintype V_A] [Fintype V_B]
    (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj] :
    4 * (G_A.edgeCount + G_B.edgeCount) ≤
      Fintype.card V_A * (Fintype.card V_A + 1) + Fintype.card V_B * (Fintype.card V_B + 1) ↔
    G_A.edgeCount + G_B.edgeCount ≤ G_A.compl.edgeCount + G_B.compl.edgeCount := by
  have hA := undirected_compl_edgeCount G_A
  have hB := undirected_compl_edgeCount G_B
  omega

/-! ### Undirected GASM Algorithm (Section 3.3 & Section 3.6) -/

section UndirectedGASM

variable {V_A V_B : Type*} [Fintype V_A] [Fintype V_B] [DecidableEq V_A] [DecidableEq V_B]

/-- Entrywise initialization `x_{uv}(1) = (ν_{uv} + h_{uv}) ∑_{i∈C_A(u), j∈C_B(v)} ε_{ij}`
(`\label{eq:ug_init_dvlp}`, `main.tex:247`). -/
def ugInitScore (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) : Matrix V_A V_B ℝ :=
  Matrix.of fun u v ↦
    (V u v + H u v) * ∑ i ∈ G_A.incidentEdges u, ∑ j ∈ G_B.incidentEdges v, E i j

/-- Entrywise edge-score update `y_{ij} = (1 / f_y) ∑_{u∈D_A(i), v∈D_B(j)} x_{uv}`
(`\label{eq:ug_update_dvlp_Y}`, `main.tex:256`). -/
noncomputable def ugStepY (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    (fy : ℝ) (X : Matrix V_A V_B ℝ) : Matrix G_A.Edge G_B.Edge ℝ :=
  Matrix.of fun i j ↦
    (1 / fy) * ∑ u ∈ G_A.edgeVertices i, ∑ v ∈ G_B.edgeVertices j, X u v

/-- Entrywise vertex-score update `x_{uv} = (1 / f_x) ∑_{i∈C_A(u), j∈C_B(v)} y_{ij}`
(`\label{eq:ug_update_dvlp_X}`, `main.tex:258`). -/
noncomputable def ugStepX (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (fx : ℝ) (Y : Matrix G_A.Edge G_B.Edge ℝ) : Matrix V_A V_B ℝ :=
  Matrix.of fun u v ↦
    (1 / fx) * ∑ i ∈ G_A.incidentEdges u, ∑ j ∈ G_B.incidentEdges v, Y i j

/-- Undirected GASM vertex score iterate `X_{t+1}` with per-step normalizations `fx, fy`
(`t = 0` is `X_1`, `\label{eq:ug_init_dvlp}`–`\label{eq:ug_update_dvlp_X}`). -/
noncomputable def ugScoreX (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ)
    (fx fy : ℕ → ℝ) : ℕ → Matrix V_A V_B ℝ
  | 0 => ugInitScore G_A G_B V H E
  | t + 1 => ugStepX G_A G_B (fx t) (ugStepY G_A G_B (fy t) (ugScoreX G_A G_B V H E fx fy t))

/-- Undirected GASM edge score iterate `Y_{t+2}` with per-step normalizations `fx, fy`. -/
noncomputable def ugScoreY (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ)
    (fx fy : ℕ → ℝ) (t : ℕ) : Matrix G_A.Edge G_B.Edge ℝ :=
  ugStepY G_A G_B (fy t) (ugScoreX G_A G_B V H E fx fy t)

/-- Matrix initialization `X_1 = (V + H) ⊙ (R_A E R_Bᵀ)` (`\label{eq:ug_init_mat}`,
`main.tex:275`). -/
def ugInitMatrix (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) : Matrix V_A V_B ℝ :=
  (V + H) ⊙ (G_A.incidenceMatrix * E * G_B.incidenceMatrixᵀ)

/-- Matrix edge-score update `Y = R_Aᵀ X R_B` (`\label{eq:ug_update_mat_Y_tmp}`,
`main.tex:276`). -/
def ugMatrixStepY (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    (X : Matrix V_A V_B ℝ) : Matrix G_A.Edge G_B.Edge ℝ :=
  G_A.incidenceMatrixᵀ * X * G_B.incidenceMatrix

/-- Matrix vertex-score update `X = R_A Y R_Bᵀ` (`\label{eq:ug_update_mat_X_tmp}`,
`main.tex:277`). -/
def ugMatrixStepX (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (Y : Matrix G_A.Edge G_B.Edge ℝ) : Matrix V_A V_B ℝ :=
  G_A.incidenceMatrix * Y * G_B.incidenceMatrixᵀ

/-- Unnormalized matrix GASM vertex score iterate `X_{t+1}` (`t = 0` is `X_1`). -/
def ugMatrixX (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) : ℕ → Matrix V_A V_B ℝ
  | 0 => ugInitMatrix G_A G_B V H E
  | t + 1 => ugMatrixStepX G_A G_B (ugMatrixStepY G_A G_B (ugMatrixX G_A G_B V H E t))

/-- Unnormalized matrix GASM edge score iterate `Y_{t+2}`. -/
def ugMatrixY (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) (t : ℕ) :
    Matrix G_A.Edge G_B.Edge ℝ :=
  ugMatrixStepY G_A G_B (ugMatrixX G_A G_B V H E t)

/-- Complement-switched matrix GASM vertex score iterate (`\label{eq:def_incidence}`,
`main.tex:284-295`): uses `R_A, R_B`
for initialization `t = 0`, and switches to `R̄_A, R̄_B` for updates `t ≥ 1` whenever
`4(m_A + m_B) > n_A(n_A+1) + n_B(n_B+1)`. -/
def ugComplMatrixX (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) : ℕ → Matrix V_A V_B ℝ
  | 0 => ugInitMatrix G_A G_B V H E
  | t + 1 =>
    let Xprev := ugComplMatrixX G_A G_B V H E t
    if 4 * (G_A.edgeCount + G_B.edgeCount) ≤
        Fintype.card V_A * (Fintype.card V_A + 1) + Fintype.card V_B * (Fintype.card V_B + 1) then
      ugMatrixStepX G_A G_B (ugMatrixStepY G_A G_B Xprev)
    else
      ugMatrixStepX G_A.compl G_B.compl (ugMatrixStepY G_A.compl G_B.compl Xprev)

/-- Post-iteration undirected GASM score matrix with isolated-vertex restoration
(`\label{eq:isolated_vertices}`, `main.tex:372`): for constant `fx` (with `fy = 1`),
sets `x_{u,v} ← ν_{u,v} / f_x^t` whenever `u` or `v` is isolated. -/
noncomputable def ugFinalScore (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ)
    (fx : ℝ) (t : ℕ) : Matrix V_A V_B ℝ :=
  Matrix.of fun u v ↦
    if (G_A.incidentEdges u).Nonempty ∧ (G_B.incidentEdges v).Nonempty then
      ugScoreX G_A G_B V H E (fun _ ↦ fx) (fun _ ↦ 1) t u v
    else
      V u v / fx ^ t

theorem ugScoreX_zero (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) (fx fy : ℕ → ℝ) :
    ugScoreX G_A G_B V H E fx fy 0 = ugInitScore G_A G_B V H E := by
  rfl

theorem ugScoreX_succ (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) (fx fy : ℕ → ℝ) (t : ℕ) :
    ugScoreX G_A G_B V H E fx fy (t + 1) =
      ugStepX G_A G_B (fx t) (ugStepY G_A G_B (fy t) (ugScoreX G_A G_B V H E fx fy t)) := by
  rfl

theorem ugMatrixX_zero (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) :
    ugMatrixX G_A G_B V H E 0 = ugInitMatrix G_A G_B V H E := by
  rfl

theorem ugInitMatrix_eq (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) :
    ugInitMatrix G_A G_B V H E = (V + H) ⊙ (G_A.incidenceMatrix * E * G_B.incidenceMatrixᵀ) := by
  rfl

theorem ugMatrixX_succ (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) (t : ℕ) :
    ugMatrixX G_A G_B V H E (t + 1) =
      ugMatrixStepX G_A G_B (ugMatrixStepY G_A G_B (ugMatrixX G_A G_B V H E t)) := by
  rfl

theorem ugMatrixStepY_eq (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    (X : Matrix V_A V_B ℝ) :
    ugMatrixStepY G_A G_B X = G_A.incidenceMatrixᵀ * X * G_B.incidenceMatrix := by
  rfl

theorem ugMatrixStepX_eq (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj] (Y : Matrix G_A.Edge G_B.Edge ℝ) :
    ugMatrixStepX G_A G_B Y = G_A.incidenceMatrix * Y * G_B.incidenceMatrixᵀ := by
  rfl

theorem ugMatrixY_eq (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) (t : ℕ) :
    ugMatrixY G_A G_B V H E t = ugMatrixStepY G_A G_B (ugMatrixX G_A G_B V H E t) := by
  rfl

theorem ugMatrixY_succ (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) (t : ℕ) :
    ugMatrixY G_A G_B V H E (t + 1) =
      ugMatrixStepY G_A G_B (ugMatrixStepX G_A G_B (ugMatrixY G_A G_B V H E t)) := by
  rfl

theorem ugComplMatrixX_zero (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) :
    ugComplMatrixX G_A G_B V H E 0 = ugInitMatrix G_A G_B V H E := by
  rfl

theorem ugComplMatrixX_succ (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) (t : ℕ) :
    ugComplMatrixX G_A G_B V H E (t + 1) =
      if 4 * (G_A.edgeCount + G_B.edgeCount) ≤
          Fintype.card V_A * (Fintype.card V_A + 1) +
            Fintype.card V_B * (Fintype.card V_B + 1) then
        ugMatrixStepX G_A G_B (ugMatrixStepY G_A G_B (ugComplMatrixX G_A G_B V H E t))
      else
        ugMatrixStepX G_A.compl G_B.compl
          (ugMatrixStepY G_A.compl G_B.compl (ugComplMatrixX G_A G_B V H E t)) := by
  rfl

private theorem ug_sum_bilinear_indicator {α β : Type*} [Fintype α] [Fintype β]
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (M : Matrix α β ℝ) :
    (∑ j : β, (∑ i : α, (if p i then (1 : ℝ) else 0) * M i j) * (if q j then 1 else 0)) =
      ∑ i ∈ Finset.univ.filter p, ∑ j ∈ Finset.univ.filter q, M i j := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hp : p i
  · simp only [hp, ↓reduceIte, one_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hq : q j <;> simp [hq]
  · simp [hp]

/-- Exact equivalence between entrywise initialization and matrix
initialization. -/
theorem ugInitScore_eq_ugInitMatrix (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) :
    ugInitScore G_A G_B V H E = ugInitMatrix G_A G_B V H E := by
  ext u v
  simp only [ugInitScore, ugInitMatrix, Matrix.of_apply, Matrix.hadamard_apply, Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, UndirectedGraph.incidenceMatrix_apply]
  rw [ug_sum_bilinear_indicator (fun i : G_A.Edge ↦ u ∈ i.1) (fun j : G_B.Edge ↦ v ∈ j.1) E]
  refine Finset.sum_congr ?_ fun i _ ↦ Finset.sum_congr ?_ fun j _ ↦ rfl
  · ext i; simp [UndirectedGraph.mem_incidentEdges_iff]
  · ext j; simp [UndirectedGraph.mem_incidentEdges_iff]

/-- Exact equivalence between entrywise edge-score update and
matrix edge-score update:
`ugStepY fy X = (1/fy) • R_Aᵀ X R_B`. -/
theorem ugStepY_eq_smul_ugMatrixStepY (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    (fy : ℝ) (X : Matrix V_A V_B ℝ) :
    ugStepY G_A G_B fy X = (1 / fy) • ugMatrixStepY G_A G_B X := by
  ext i j
  simp only [ugStepY, ugMatrixStepY, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, UndirectedGraph.incidenceMatrix_apply]
  rw [ug_sum_bilinear_indicator (fun u : V_A ↦ u ∈ i.1) (fun v : V_B ↦ v ∈ j.1) X]
  refine Finset.sum_congr ?_ fun u _ ↦ Finset.sum_congr ?_ fun v _ ↦ rfl
  · ext u; simp [UndirectedGraph.mem_edgeVertices_iff]
  · ext v; simp [UndirectedGraph.mem_edgeVertices_iff]

/-- Exact equivalence between entrywise vertex-score update and
matrix vertex-score update:
`ugStepX fx Y = (1/fx) • R_A Y R_Bᵀ`. -/
theorem ugStepX_eq_smul_ugMatrixStepX (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj] (fx : ℝ) (Y : Matrix G_A.Edge G_B.Edge ℝ) :
    ugStepX G_A G_B fx Y = (1 / fx) • ugMatrixStepX G_A G_B Y := by
  ext u v
  simp only [ugStepX, ugMatrixStepX, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, UndirectedGraph.incidenceMatrix_apply]
  rw [ug_sum_bilinear_indicator (fun i : G_A.Edge ↦ u ∈ i.1) (fun j : G_B.Edge ↦ v ∈ j.1) Y]
  refine Finset.sum_congr ?_ fun i _ ↦ Finset.sum_congr ?_ fun j _ ↦ rfl
  · ext i; simp [UndirectedGraph.mem_incidentEdges_iff]
  · ext j; simp [UndirectedGraph.mem_incidentEdges_iff]

/-- Exact scaling relation between normalized entrywise GASM iterates and unnormalized matrix
iterates (`main.tex:262, 687`). -/
theorem ugScoreX_eq_smul_ugMatrixX (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) (fx fy : ℕ → ℝ) (t : ℕ) :
    ugScoreX G_A G_B V H E fx fy t = stepScaleFactor fx fy t • ugMatrixX G_A G_B V H E t := by
  induction t with
  | zero =>
    rw [ugScoreX_zero, ugMatrixX_zero, stepScaleFactor_zero, one_smul,
      ugInitScore_eq_ugInitMatrix]
  | succ t ih =>
    rw [ugScoreX_succ, ugMatrixX_succ, ih, stepScaleFactor_succ,
      ugStepY_eq_smul_ugMatrixStepY, ugStepX_eq_smul_ugMatrixStepX]
    simp only [ugMatrixStepY, ugMatrixStepX, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    ring

/-- With unit normalizations `f_x = f_y = 1`, entrywise and matrix undirected GASM coincide
identically at every step (`main.tex:262-278`). -/
theorem ugScoreX_one_eq_ugMatrixX (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) (t : ℕ) :
    ugScoreX G_A G_B V H E (fun _ ↦ 1) (fun _ ↦ 1) t = ugMatrixX G_A G_B V H E t := by
  rw [ugScoreX_eq_smul_ugMatrixX]
  simp [stepScaleFactor]

/-- Exact two-step recurrence `X_{t+2} = (R_A R_Aᵀ) X_{t+1} (R_B R_Bᵀ)`. -/
theorem ugMatrixX_succ_eq_gram (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) (t : ℕ) :
    ugMatrixX G_A G_B V H E (t + 1) =
      (G_A.incidenceMatrix * G_A.incidenceMatrixᵀ) * ugMatrixX G_A G_B V H E t *
        (G_B.incidenceMatrix * G_B.incidenceMatrixᵀ) := by
  rw [ugMatrixX_succ, ugMatrixStepX, ugMatrixStepY]
  simp only [Matrix.mul_assoc]

/-- Closed-form matrix power representation `X_{t+1} = (R_A R_Aᵀ)^t X_1 (R_B R_Bᵀ)^t`. -/
theorem ugMatrixX_eq_pow (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) (t : ℕ) :
    ugMatrixX G_A G_B V H E t =
      (G_A.incidenceMatrix * G_A.incidenceMatrixᵀ) ^ t * ugInitMatrix G_A G_B V H E *
        (G_B.incidenceMatrix * G_B.incidenceMatrixᵀ) ^ t := by
  induction t with
  | zero => simp [ugMatrixX_zero]
  | succ t ih =>
    rw [ugMatrixX_succ_eq_gram, ih, pow_succ', pow_succ]
    simp only [Matrix.mul_assoc]

/-- Positive normalization invariance for undirected GASM (`main.tex:262, 687`):
optimal LAP bijections are strictly invariant to any choice of positive step normalizations
`f_x(r) > 0, f_y(r) > 0`. -/
theorem ugScoreX_isOptimalLAP_iff (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ)
    {fx fy : ℕ → ℝ} {t : ℕ} (hfx : ∀ r < t, 0 < fx r) (hfy : ∀ r < t, 0 < fy r)
    (e : V_A ≃ V_B) :
    IsOptimalLAP (ugScoreX G_A G_B V H E fx fy t) e ↔
      IsOptimalLAP (ugMatrixX G_A G_B V H E t) e := by
  rw [ugScoreX_eq_smul_ugMatrixX]
  exact isOptimalLAP_smul_iff (stepScaleFactor_pos hfx hfy) _ e

/-- Isolated vertices have score `0` at every iteration of undirected GASM (`main.tex:369`). -/
theorem ugScoreX_isolated_eq_zero (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ)
    (fx fy : ℕ → ℝ) (t : ℕ) {u : V_A} {v : V_B}
    (hiso : G_A.IsIsolated u ∨ G_B.IsIsolated v) :
    ugScoreX G_A G_B V H E fx fy t u v = 0 := by
  have hEmp : G_A.incidentEdges u = ∅ ∨ G_B.incidentEdges v = ∅ := by
    rcases hiso with hu | hv
    · left
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      exact (G_A.isIsolated_iff_forall_edge u).mp hu e ((G_A.mem_incidentEdges_iff u e).mp he)
    · right
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      exact (G_B.isIsolated_iff_forall_edge v).mp hv e ((G_B.mem_incidentEdges_iff v e).mp he)
  cases t with
  | zero =>
    rw [ugScoreX_zero, ugInitScore, Matrix.of_apply]
    rcases hEmp with hA | hB
    · simp [hA]
    · simp [hB]
  | succ t =>
    rw [ugScoreX_succ, ugStepX, Matrix.of_apply]
    rcases hEmp with hA | hB
    · simp [hA]
    · simp [hB]

/-- Under constant step normalization `fx` (with `fy = 1`), the post-restoration
score matrix (`\label{eq:isolated_vertices}`, `main.tex:372`) scales uniformly by `1 / fx^t`. -/
theorem ugFinalScore_eq_smul_unnormalized (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) (fx : ℝ) (t : ℕ) :
    ugFinalScore G_A G_B V H E fx t = (1 / fx ^ t) • ugFinalScore G_A G_B V H E 1 t := by
  ext u v
  simp only [ugFinalScore, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [ugScoreX_eq_smul_ugMatrixX, ugScoreX_one_eq_ugMatrixX]
    simp only [Matrix.smul_apply, smul_eq_mul]
    congr 1
    rw [stepScaleFactor]
    simp only [mul_one, Finset.prod_const, Finset.card_range, one_div, inv_pow]
  · simp [div_eq_mul_inv, mul_comm]

/-- Positive normalization invariance after isolated-vertex restoration
(`\label{eq:isolated_vertices}`, `main.tex:372, 687`): optimal LAP matchings on `ugFinalScore`
are strictly invariant to the choice of constant positive normalization `fx > 0`
(including `fx = 4 d_A d_B + 1`). -/
theorem ugFinalScore_isOptimalLAP_iff (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ)
    {fx : ℝ} (hfx : 0 < fx) (t : ℕ) (e : V_A ≃ V_B) :
    IsOptimalLAP (ugFinalScore G_A G_B V H E fx t) e ↔
      IsOptimalLAP (ugFinalScore G_A G_B V H E 1 t) e := by
  rw [ugFinalScore_eq_smul_unnormalized G_A G_B V H E fx t]
  exact isOptimalLAP_smul_iff (by positivity) _ e

/-! ### Exact Growth Factor `4 d_A d_B` on Regular Graphs (Section S1.2, `main.tex:689-703`) -/

private theorem incidenceGram_col_sum_regular {W : Type*} [Fintype W] [DecidableEq W]
    (G : UndirectedGraph W) [DecidableRel G.Adj] (hloop : ∀ w, ¬ G.Adj w w) {d : ℕ}
    (hreg : ∀ w : W, (G.incidentEdges w).card = d) (w' : W) :
    ∑ w : W, (G.incidenceMatrix * G.incidenceMatrixᵀ) w w' = 2 * (d : ℝ) := by
  calc ∑ w : W, (G.incidenceMatrix * G.incidenceMatrixᵀ) w w'
      = ∑ e : G.Edge, (∑ w : W, G.incidenceMatrix w e) * G.incidenceMatrix w' e := by
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        exact Finset.sum_comm
    _ = ∑ e : G.Edge, 2 * G.incidenceMatrix w' e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hnd : ¬ e.1.IsDiag := by
          intro hd
          rcases e with ⟨e, he⟩
          have hhas : G.HasEdge s(e.diagElem hd, e.diagElem hd) := by
            have hdiag : s(e.diagElem hd, e.diagElem hd) = e := Sym2.diag_diagElem hd
            rwa [hdiag]
          exact hloop _ ((G.hasEdge_mk _ _).mp hhas)
        rw [incidenceMatrix_col_sum_nonloop G e hnd]
    _ = 2 * ∑ e : G.Edge, G.incidenceMatrix w' e := by rw [← Finset.mul_sum]
    _ = 2 * (d : ℝ) := by
        simp only [UndirectedGraph.incidenceMatrix_apply, Finset.sum_boole]
        have hset : (Finset.univ.filter fun e : G.Edge ↦ w' ∈ e.1) = G.incidentEdges w' := by
          ext e; simp [UndirectedGraph.mem_incidentEdges_iff]
        rw [hset, hreg w']

/-- On loopless undirected graphs where every vertex of `G_A` has degree `d_A` and every vertex of
`G_B` has degree `d_B`, each GASM iteration multiplies the grand sum of vertex scores by the exact
factor `4 d_A d_B`, explaining the approximate normalization factor `f_x = 4 d_A d_B + 1`
(`\label{eq:normalization}`, `main.tex:689-703`). -/
theorem ugMatrixX_sum_regular (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (hloopA : ∀ u, ¬ G_A.Adj u u) (hloopB : ∀ v, ¬ G_B.Adj v v)
    {dA dB : ℕ}
    (hregA : ∀ u : V_A, (G_A.incidentEdges u).card = dA)
    (hregB : ∀ v : V_B, (G_B.incidentEdges v).card = dB)
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ) (t : ℕ) :
    ∑ u : V_A, ∑ v : V_B, ugMatrixX G_A G_B V H E (t + 1) u v =
      (4 * (dA : ℝ) * (dB : ℝ)) * ∑ u : V_A, ∑ v : V_B, ugMatrixX G_A G_B V H E t u v := by
  rw [ugMatrixX_succ_eq_gram]
  set A := G_A.incidenceMatrix * G_A.incidenceMatrixᵀ with hAdef
  set B := G_B.incidenceMatrix * G_B.incidenceMatrixᵀ with hBdef
  set X := ugMatrixX G_A G_B V H E t
  have hBsymm : ∀ v v', B v v' = B v' v := by
    intro v v'
    have hT : Bᵀ = B := by simp [B, Matrix.transpose_mul]
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hT v') v
  calc ∑ u : V_A, ∑ v : V_B, (A * X * B) u v
      = ∑ u : V_A, ∑ v : V_B, ∑ u' : V_A, ∑ v' : V_B, A u u' * X u' v' * B v' v := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_comm
    _ = ∑ u : V_A, ∑ u' : V_A, ∑ v : V_B, ∑ v' : V_B, A u u' * X u' v' * B v' v :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ = ∑ u' : V_A, ∑ u : V_A, ∑ v : V_B, ∑ v' : V_B, A u u' * X u' v' * B v' v :=
        Finset.sum_comm
    _ = ∑ u' : V_A, ∑ v' : V_B, ∑ u : V_A, ∑ v : V_B, A u u' * X u' v' * B v' v := by
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        conv_lhs =>
          arg 2; ext u
          rw [Finset.sum_comm]
        exact Finset.sum_comm
    _ = ∑ u' : V_A, ∑ v' : V_B,
          (∑ u : V_A, A u u') * X u' v' * (∑ v : V_B, B v' v) := by
        refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ u' : V_A, ∑ v' : V_B, (2 * (dA : ℝ)) * X u' v' * (2 * (dB : ℝ)) := by
        refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
        have hA' : ∑ u : V_A, A u u' = 2 * (dA : ℝ) := by
          rw [hAdef]
          exact incidenceGram_col_sum_regular G_A hloopA hregA u'
        have hB' : ∑ v : V_B, B v' v = 2 * (dB : ℝ) := by
          simp_rw [hBsymm v']
          rw [hBdef]
          exact incidenceGram_col_sum_regular G_B hloopB hregB v'
        rw [hA', hB']
    _ = (4 * (dA : ℝ) * (dB : ℝ)) * ∑ u' : V_A, ∑ v' : V_B, X u' v' := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
        ring

/-! ### Graph-Distance Information Propagation (Section 3.5, `main.tex:356-364`) -/

/-- Exact graph-distance propagation theorem for the undirected GASM operator `R Rᵀ`:
on a loopless graph `G` with no isolated vertices, `((R Rᵀ)^t)_{uv} > 0` iff `u` and `v` are
reachable with graph distance at most `t` (`main.tex:356-361`). -/
theorem incidenceGram_pow_pos_iff_dist_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnoiso : ∀ u : V, ∃ w : V, G.Adj u w) :
    let Gu := UndirectedGraph.ofSimpleGraph G
    let M := Gu.incidenceMatrix * Gu.incidenceMatrixᵀ
    ∀ (t : ℕ) (u v : V), 0 < (M ^ t) u v ↔ G.Reachable u v ∧ G.dist u v ≤ t := by
  intro Gu M
  have hM_nn : ∀ t u v, 0 ≤ (M ^ t) u v := by
    intro t
    induction t with
    | zero =>
      intro u v
      by_cases h : u = v <;> simp [h]
    | succ t ih =>
      intro u v
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ ↦
        mul_nonneg (incidenceMatrix_mul_transpose_nonneg Gu u w) (ih w v)
  have hM_pos_iff : ∀ u w : V, 0 < M u w ↔ u = w ∨ G.Adj u w := by
    intro u w
    by_cases huw : u = w
    · subst huw
      dsimp only [M]
      rw [incidenceMatrix_mul_transpose_diag]
      rcases hnoiso u with ⟨z, huz⟩
      have hne : (Gu.incidentEdges u).Nonempty :=
        ⟨⟨s(u, z), (Gu.hasEdge_mk u z).mpr huz⟩,
          (Gu.mem_incidentEdges_iff u _).mpr (Sym2.mem_mk_left u z)⟩
      have hpos : (0 : ℝ) < ((Gu.incidentEdges u).card : ℝ) :=
        Nat.cast_pos.mpr hne.card_pos
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hpos⟩
    · dsimp only [M]
      rw [incidenceMatrix_mul_transpose_offDiag Gu huw, UndirectedGraph.adjMatrix_apply]
      simp only [huw, false_or, Gu, UndirectedGraph.ofSimpleGraph_adj]
      by_cases hadj : G.Adj u w <;> simp [hadj]
  intro t
  induction t with
  | zero =>
    intro u v
    by_cases huv : u = v
    · subst huv
      simp
    · simp only [pow_zero, Matrix.one_apply_ne huv, lt_self_iff_false, false_iff, not_and]
      intro hreach hle
      have h0 : G.dist u v = 0 := Nat.le_zero.mp hle
      exact huv ((G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right (not_not.mpr hreach))
  | succ t ih =>
    intro u v
    rw [pow_succ', Matrix.mul_apply]
    have hsum_pos :
        0 < ∑ w : V, M u w * (M ^ t) w v ↔ ∃ w : V, 0 < M u w ∧ 0 < (M ^ t) w v := by
      rw [Finset.sum_pos_iff_of_nonneg (fun w _ ↦
        mul_nonneg (incidenceMatrix_mul_transpose_nonneg Gu u w) (hM_nn t w v))]
      constructor
      · rintro ⟨w, _, hpos⟩
        have h1 : 0 ≤ M u w := incidenceMatrix_mul_transpose_nonneg Gu u w
        have h2 : 0 ≤ (M ^ t) w v := hM_nn t w v
        have h1' : 0 < M u w :=
          lt_of_le_of_ne h1 fun heq ↦ by
            have heq' : (Gu.incidenceMatrix * Gu.incidenceMatrixᵀ) u w = 0 := heq.symm
            rw [heq', zero_mul] at hpos
            linarith
        have h2' : 0 < (M ^ t) w v :=
          lt_of_le_of_ne h2 fun heq ↦ by
            rw [← heq, mul_zero] at hpos
            linarith
        exact ⟨w, h1', h2'⟩
      · rintro ⟨w, h1, h2⟩
        exact ⟨w, Finset.mem_univ w, mul_pos h1 h2⟩
    rw [hsum_pos]
    constructor
    · rintro ⟨w, hMw, hMt⟩
      rcases (hM_pos_iff u w).mp hMw with rfl | huw
      · rcases (ih u v).mp hMt with ⟨hreach, hle⟩
        exact ⟨hreach, Nat.le_succ_of_le hle⟩
      · rcases (ih w v).mp hMt with ⟨hreach, hle⟩
        have hreach' : G.Reachable u v := huw.reachable.trans hreach
        obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
        have hdist : G.dist u v ≤ (SimpleGraph.Walk.cons huw p).length := G.dist_le _
        simp only [SimpleGraph.Walk.length_cons, hp] at hdist
        exact ⟨hreach', by omega⟩
    · rintro ⟨hreach, hle⟩
      obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
      cases p with
      | nil =>
        refine ⟨u, (hM_pos_iff u u).mpr (Or.inl rfl),
          (ih u u).mpr ⟨SimpleGraph.Reachable.refl u, ?_⟩⟩
        simp
      | @cons _ w _ huw p' =>
        have hdist_wv : G.dist w v ≤ p'.length := G.dist_le p'
        simp only [SimpleGraph.Walk.length_cons] at hp
        have hle' : G.dist w v ≤ t := by omega
        exact ⟨w, (hM_pos_iff u w).mpr (Or.inr huw), (ih w v).mpr ⟨p'.reachable, hle'⟩⟩

/-! ### Automorphism Equivariance of Undirected GASM (Section 4.1, `main.tex:406`) -/

/-- If `σ_A, σ_B` are graph automorphisms leaving `V`, `H`, and `E` invariant, then every
undirected GASM iterate `X_{t+1}` is `(σ_A, σ_B)`-invariant, formalizing the symmetry degeneracy
discussed in Section 4.1 (`main.tex:406`). -/
theorem ugMatrixX_aut_invariant (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (σ_A : V_A ≃ V_A) (σ_B : V_B ≃ V_B)
    (hσA : ∀ u u', G_A.Adj (σ_A u) (σ_A u') ↔ G_A.Adj u u')
    (hσB : ∀ v v', G_B.Adj (σ_B v) (σ_B v') ↔ G_B.Adj v v')
    (V H : Matrix V_A V_B ℝ) (E : Matrix G_A.Edge G_B.Edge ℝ)
    (hV : ∀ u v, V (σ_A u) (σ_B v) = V u v)
    (hH : ∀ u v, H (σ_A u) (σ_B v) = H u v)
    (hE : ∀ (i : G_A.Edge) (j : G_B.Edge)
      (hi : G_A.HasEdge (i.1.map σ_A)) (hj : G_B.HasEdge (j.1.map σ_B)),
      E ⟨i.1.map σ_A, hi⟩ ⟨j.1.map σ_B, hj⟩ = E i j) :
    ∀ (t : ℕ) (u : V_A) (v : V_B),
      ugMatrixX G_A G_B V H E t (σ_A u) (σ_B v) = ugMatrixX G_A G_B V H E t u v := by
  have hhasA : ∀ e : Sym2 V_A, G_A.HasEdge (e.map σ_A) ↔ G_A.HasEdge e := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      change G_A.HasEdge s(σ_A a, σ_A b) ↔ G_A.HasEdge s(a, b)
      rw [G_A.hasEdge_mk, G_A.hasEdge_mk]
      exact hσA a b
  have hhasB : ∀ e : Sym2 V_B, G_B.HasEdge (e.map σ_B) ↔ G_B.HasEdge e := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      change G_B.HasEdge s(σ_B a, σ_B b) ↔ G_B.HasEdge s(a, b)
      rw [G_B.hasEdge_mk, G_B.hasEdge_mk]
      exact hσB a b
  let eA : G_A.Edge ≃ G_A.Edge :=
    { toFun := fun i ↦ ⟨i.1.map σ_A, (hhasA i.1).mpr i.2⟩
      invFun := fun i ↦ ⟨i.1.map σ_A.symm, by
        have h := (hhasA (i.1.map σ_A.symm)).mp
        simpa [Sym2.map_map] using h (by simpa [Sym2.map_map] using i.2)⟩
      left_inv := fun i ↦ by ext; simp [Sym2.map_map]
      right_inv := fun i ↦ by ext; simp [Sym2.map_map] }
  let eB : G_B.Edge ≃ G_B.Edge :=
    { toFun := fun j ↦ ⟨j.1.map σ_B, (hhasB j.1).mpr j.2⟩
      invFun := fun j ↦ ⟨j.1.map σ_B.symm, by
        have h := (hhasB (j.1.map σ_B.symm)).mp
        simpa [Sym2.map_map] using h (by simpa [Sym2.map_map] using j.2)⟩
      left_inv := fun j ↦ by ext; simp [Sym2.map_map]
      right_inv := fun j ↦ by ext; simp [Sym2.map_map] }
  have hRA : ∀ u (i : G_A.Edge), G_A.incidenceMatrix (σ_A u) (eA i) = G_A.incidenceMatrix u i := by
    intro u i
    simp only [UndirectedGraph.incidenceMatrix_apply, eA, Equiv.coe_fn_mk]
    have hmem : σ_A u ∈ i.1.map σ_A ↔ u ∈ i.1 := by
      rw [Sym2.mem_map]
      exact ⟨fun ⟨a, ha, heq⟩ ↦ σ_A.injective heq ▸ ha, fun hu ↦ ⟨u, hu, rfl⟩⟩
    simp [hmem]
  have hRB : ∀ v (j : G_B.Edge), G_B.incidenceMatrix (σ_B v) (eB j) = G_B.incidenceMatrix v j := by
    intro v j
    simp only [UndirectedGraph.incidenceMatrix_apply, eB, Equiv.coe_fn_mk]
    have hmem : σ_B v ∈ j.1.map σ_B ↔ v ∈ j.1 := by
      rw [Sym2.mem_map]
      exact ⟨fun ⟨a, ha, heq⟩ ↦ σ_B.injective heq ▸ ha, fun hv ↦ ⟨v, hv, rfl⟩⟩
    simp [hmem]
  have hGramA : ∀ u u',
      (G_A.incidenceMatrix * G_A.incidenceMatrixᵀ) (σ_A u) (σ_A u') =
        (G_A.incidenceMatrix * G_A.incidenceMatrixᵀ) u u' := by
    intro u u'
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Equiv.sum_comp eA]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hRA, hRA]
  have hGramB : ∀ v v',
      (G_B.incidenceMatrix * G_B.incidenceMatrixᵀ) (σ_B v) (σ_B v') =
        (G_B.incidenceMatrix * G_B.incidenceMatrixᵀ) v v' := by
    intro v v'
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Equiv.sum_comp eB]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hRB, hRB]
  intro t
  induction t with
  | zero =>
    intro u v
    simp only [ugMatrixX_zero, ugInitMatrix, Matrix.hadamard_apply, Matrix.add_apply, hV, hH]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Equiv.sum_comp eB]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Equiv.sum_comp eA]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hRA]
      congr 1
      exact hE i j _ _
    · exact hRB v j
  | succ t ih =>
    intro u v
    rw [ugMatrixX_succ_eq_gram]
    set GA := G_A.incidenceMatrix * G_A.incidenceMatrixᵀ
    set GB := G_B.incidenceMatrix * G_B.incidenceMatrixᵀ
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp σ_B]
    refine Finset.sum_congr rfl fun v' _ ↦ ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp σ_A, hGramB]
    congr 1
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [hGramA, ih]

end UndirectedGASM

end Papers.arxiv_2409_20212
