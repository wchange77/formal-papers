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

public import Papers.arxiv_2409_20212.Defs
public import Papers.arxiv_2409_20212.UndirectedGASM

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed GASM Iterative Procedure, Source/Terminus Algebra, and Regular Growth

This module formalizes the directed Graph Attributes and Structure Matching (GASM) algorithm
from Section 3.4, its isolated-vertex restoration in Section 3.6, and its regular-graph growth
factor in Section S1.2 of Raphaël Candelier, *Graph matching based on similarities in
structure and attributes* (`arXiv:2409.20212`).

## Main definitions

* `dgInitScore`, `dgStepY`, `dgStepX`, `dgScoreX`, `dgScoreY`: entrywise directed GASM
  equations. Here `t = 0` corresponds to paper iteration `k = 1` (`X_1`),
  and `t` corresponds to `k = t + 1` (`X_{t+1}`).
* `dgInitMatrix`, `dgMatrixStepY`, `dgMatrixStepX`, `dgMatrixX`, `dgMatrixY`, `dgComplMatrixX`:
  matrix formulations with and without complement switching (`\label{eq:dg_init_mat}`–
  `\label{eq:dg_update_mat_X}`).
* `dgFinalScore`: post-iteration directed score matrix with isolated-vertex restoration.

## Main results

* `sourceMatrix_mul_terminusMatrix_transpose`: `S Tᵀ = Λ` (`main.tex:334`).
* `incidence_eq_max_source_terminus`: `max(S_{u,e}, T_{u,e}) = 1_{u ∈ {s(e), t(e)}}`
  (`R = S ∨ T`, `main.tex:334`).
* `directed_compl_switch_iff`: optimality of the complement threshold
  `2(m_A + m_B) ≤ n_A^2 + n_B^2`.
* `dgInitScore_eq_dgInitMatrix`, `dgScoreX_eq_smul_dgMatrixX`, `dgScoreX_one_eq_dgMatrixX`:
  exact equivalence between entrywise and matrix directed GASM iterations and positive
  normalization scaling.
* `dgMatrixX_succ_eq_expand`: exact expansion
  `X_{t+2} = D_A^{out} X_{t+1} D_B^{out} + D_A^{in} X_{t+1} D_B^{in} + Λ_A X_{t+1} Λ_Bᵀ +
  Λ_Aᵀ X_{t+1} Λ_B`.
* `dgStepX_selfLoop_double_count`: self-loops are counted twice in directed GASM vs. once in
  undirected GASM (`main.tex:318`).
* `dgScoreX_isOptimalLAP_iff`, `dgScoreX_isolated_eq_zero`, `dgFinalScore_isOptimalLAP_iff`.
* `dgMatrixX_sum_regular`: exact grand-sum growth factor `4 d_A d_B` on regular directed graphs.
-/

public section

namespace Papers.arxiv_2409_20212

open Matrix
open scoped Matrix

/-! ### Source-Edge and Terminus-Edge Matrix Identities (Section 3.4, `main.tex:320-341`) -/

section SourceTerminusAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every column of `S` sums to `1`. -/
theorem sourceMatrix_col_sum (G : Digraph V) (e : DirectedEdge G) :
    ∑ u : V, sourceMatrix G u e = 1 := by
  rw [Finset.sum_eq_single e.1.1]
  · simp [sourceMatrix_apply]
  · intro u _ hu
    simp [sourceMatrix_apply, Ne.symm hu]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every column of `T` sums to `1`. -/
theorem terminusMatrix_col_sum (G : Digraph V) (e : DirectedEdge G) :
    ∑ u : V, terminusMatrix G u e = 1 := by
  rw [Finset.sum_eq_single e.1.2]
  · simp [terminusMatrix_apply]
  · intro u _ hu
    simp [terminusMatrix_apply, Ne.symm hu]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Exact adjacency recovery `Λ = S Tᵀ` (`main.tex:334`). -/
theorem sourceMatrix_mul_terminusMatrix_transpose (G : Digraph V) [DecidableRel G.Adj] :
    sourceMatrix G * (terminusMatrix G)ᵀ = directedAdjMatrix G := by
  ext u v
  rw [Matrix.mul_apply, directedAdjMatrix_apply]
  simp only [sourceMatrix_apply, Matrix.transpose_apply, terminusMatrix_apply]
  by_cases huv : G.Adj u v
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h]
    let e₀ : DirectedEdge G := ⟨(u, v), huv⟩
    rw [Finset.sum_eq_single e₀]
    · simp [e₀]
    · intro e _ hene
      by_cases h1 : e.1.1 = u
      · by_cases h2 : e.1.2 = v
        · exact absurd (Subtype.ext (Prod.ext h1 h2)) hene
        · simp [h1, h2]
      · simp [h1]
    · intro hmem; exact absurd (Finset.mem_univ e₀) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    apply Finset.sum_eq_zero
    intro e _
    by_cases h1 : e.1.1 = u
    · by_cases h2 : e.1.2 = v
      · have : G.Adj u v := by
          have := e.2
          rwa [h1, h2] at this
        exact absurd this huv
      · simp [h1, h2]
    · simp [h1]

/-- Exact transpose adjacency recovery `T Sᵀ = Λᵀ`. -/
theorem terminusMatrix_mul_sourceMatrix_transpose (G : Digraph V) [DecidableRel G.Adj] :
    terminusMatrix G * (sourceMatrix G)ᵀ = (directedAdjMatrix G)ᵀ := by
  rw [← sourceMatrix_mul_terminusMatrix_transpose G, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- `S Sᵀ` is the diagonal out-degree matrix. -/
theorem sourceMatrix_mul_sourceMatrix_transpose (G : Digraph V) [DecidableRel G.Adj] :
    sourceMatrix G * (sourceMatrix G)ᵀ =
      Matrix.diagonal (fun u : V ↦ (directedOutDegree G u : ℝ)) := by
  ext u v
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [sourceMatrix_apply, Matrix.transpose_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, directedOutDegree_eq_card]
    have hterm : ∀ e : DirectedEdge G,
        (if e.1.1 = u then (1 : ℝ) else 0) * (if e.1.1 = u then 1 else 0) =
          if e.1.1 = u then 1 else 0 := by
      intro e; split_ifs <;> norm_num
    simp_rw [hterm, Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun e _ ↦ e.1.2) ?_ ?_ ?_
    · intro e he
      have h1 : e.1.1 = u := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ e.2⟩
    · intro e₁ he₁ e₂ he₂ h2
      have h1₁ : e₁.1.1 = u := (Finset.mem_filter.mp he₁).2
      have h1₂ : e₂.1.1 = u := (Finset.mem_filter.mp he₂).2
      exact Subtype.ext (Prod.ext (h1₁.trans h1₂.symm) h2)
    · intro w hw
      exact ⟨⟨(u, w), (Finset.mem_filter.mp hw).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    apply Finset.sum_eq_zero
    intro e _
    by_cases h1 : e.1.1 = u
    · simp [h1, huv]
    · simp [h1]

/-- `T Tᵀ` is the diagonal in-degree matrix. -/
theorem terminusMatrix_mul_terminusMatrix_transpose (G : Digraph V) [DecidableRel G.Adj] :
    terminusMatrix G * (terminusMatrix G)ᵀ =
      Matrix.diagonal (fun u : V ↦ (directedInDegree G u : ℝ)) := by
  ext u v
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [terminusMatrix_apply, Matrix.transpose_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, directedInDegree_eq_card]
    have hterm : ∀ e : DirectedEdge G,
        (if e.1.2 = u then (1 : ℝ) else 0) * (if e.1.2 = u then 1 else 0) =
          if e.1.2 = u then 1 else 0 := by
      intro e; split_ifs <;> norm_num
    simp_rw [hterm, Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun e _ ↦ e.1.1) ?_ ?_ ?_
    · intro e he
      have h2 : e.1.2 = u := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ e.2⟩
    · intro e₁ he₁ e₂ he₂ h1
      have h2₁ : e₁.1.2 = u := (Finset.mem_filter.mp he₁).2
      have h2₂ : e₂.1.2 = u := (Finset.mem_filter.mp he₂).2
      exact Subtype.ext (Prod.ext h1 (h2₁.trans h2₂.symm))
    · intro w hw
      exact ⟨⟨(w, u), (Finset.mem_filter.mp hw).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    apply Finset.sum_eq_zero
    intro e _
    by_cases h1 : e.1.2 = u
    · simp [h1, huv]
    · simp [h1]

end SourceTerminusAlgebra

/-- Underlying unoriented incidence indicator equals entrywise `max(S, T)` (`R = S ∨ T`,
`main.tex:334`). -/
theorem incidence_eq_max_source_terminus {V : Type*} [DecidableEq V]
    (G : Digraph V) (u : V) (e : DirectedEdge G) :
    max (sourceMatrix G u e) (terminusMatrix G u e) =
      if u ∈ s(e.1.1, e.1.2) then 1 else 0 := by
  simp only [sourceMatrix_apply, terminusMatrix_apply, Sym2.mem_iff]
  by_cases h1 : e.1.1 = u <;> by_cases h2 : e.1.2 = u
  · simp [h1, h2]
  · have h2' : u ≠ e.1.2 := Ne.symm h2
    simp [h1, h2, h2']
  · have h1' : u ≠ e.1.1 := Ne.symm h1
    simp [h1, h2, h1']
  · have h1' : u ≠ e.1.1 := Ne.symm h1
    have h2' : u ≠ e.1.2 := Ne.symm h2
    simp [h1, h2, h1', h2']

/-- Directed complement edge count identity (`main.tex:337`): `m(G) + m(Gᶜ) = n^2`. -/
theorem directed_compl_edgeCount {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] :
    directedEdgeCount G + directedEdgeCount Gᶜ = Fintype.card V ^ 2 := by
  have hG_set :
      directedEdgeFinset G = Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 := by
    ext p
    simp [mem_directedEdgeFinset_iff]
  have hcompl_set :
      directedEdgeFinset Gᶜ = Finset.univ.filter fun p : V × V ↦ ¬ G.Adj p.1 p.2 := by
    ext p
    simp [mem_directedEdgeFinset_iff, Digraph.compl_adj]
  rw [directedEdgeCount_eq_card, directedEdgeCount_eq_card, hcompl_set, hG_set]
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ p ∈ (Finset.univ : Finset (V × V)),
      (if G.Adj p.1 p.2 then 1 else 0) + (if ¬ G.Adj p.1 p.2 then 1 else 0) = 1 := by
    intro p _; by_cases hp : G.Adj p.1 p.2 <;> simp [hp]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_prod, sq]

/-- Optimality of the directed complement-switching threshold (`\label{eq:def_ST}`,
`main.tex:337`): `2(m_A + m_B) ≤ n_A^2 + n_B^2` iff `G_A, G_B` have at most as many directed
edges combined as their complements. -/
theorem directed_compl_switch_iff {V_A V_B : Type*}
    [Fintype V_A] [Fintype V_B]
    (G_A : Digraph V_A) (G_B : Digraph V_B) [DecidableRel G_A.Adj] [DecidableRel G_B.Adj] :
    2 * (directedEdgeCount G_A + directedEdgeCount G_B) ≤
      Fintype.card V_A ^ 2 + Fintype.card V_B ^ 2 ↔
    directedEdgeCount G_A + directedEdgeCount G_B ≤
      directedEdgeCount G_Aᶜ + directedEdgeCount G_Bᶜ := by
  classical
  have hA := directed_compl_edgeCount G_A
  have hB := directed_compl_edgeCount G_B
  omega

/-! ### Directed GASM Algorithm (Section 3.4 & Section 3.6) -/

section DirectedGASM

variable {V_A V_B : Type*} [Fintype V_A] [Fintype V_B] [DecidableEq V_A] [DecidableEq V_B]

/-- Outgoing directed edges of vertex `u`. -/
def outEdges (G : Digraph V_A) [DecidableRel G.Adj] (u : V_A) : Finset (DirectedEdge G) :=
  Finset.univ.filter fun e : DirectedEdge G ↦ e.1.1 = u

/-- Incoming directed edges of vertex `u`. -/
def inEdges (G : Digraph V_A) [DecidableRel G.Adj] (u : V_A) : Finset (DirectedEdge G) :=
  Finset.univ.filter fun e : DirectedEdge G ↦ e.1.2 = u

/-- Entrywise directed initialization (`\label{eq:dg_init_dvlp}`, `main.tex:305`). -/
def dgInitScore (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) :
    Matrix V_A V_B ℝ :=
  Matrix.of fun u v ↦
    (V u v + H u v) *
      ((∑ i ∈ outEdges G_A u, ∑ j ∈ outEdges G_B v, E i j) +
        (∑ i ∈ inEdges G_A u, ∑ j ∈ inEdges G_B v, E i j))

/-- Entrywise directed edge-score update (`\label{eq:dg_update_dvlp_Y}`, `main.tex:312`):
`y_{ij} = (1 / f_y) (x_{s(i)s(j)} + x_{t(i)t(j)})`. -/
noncomputable def dgStepY (G_A : Digraph V_A) (G_B : Digraph V_B)
    (fy : ℝ) (X : Matrix V_A V_B ℝ) : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ :=
  Matrix.of fun i j ↦ (1 / fy) * (X i.1.1 j.1.1 + X i.1.2 j.1.2)

/-- Entrywise directed vertex-score update (`\label{eq:dg_update_dvlp_X}`, `main.tex:314`). -/
noncomputable def dgStepX (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (fx : ℝ) (Y : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) : Matrix V_A V_B ℝ :=
  Matrix.of fun u v ↦
    (1 / fx) *
      ((∑ i ∈ outEdges G_A u, ∑ j ∈ outEdges G_B v, Y i j) +
        (∑ i ∈ inEdges G_A u, ∑ j ∈ inEdges G_B v, Y i j))

/-- Directed GASM vertex score iterate `X_{t+1}` with per-step normalizations `fx, fy`
(`t = 0` is `X_1`, `\label{eq:dg_init_dvlp}`–`\label{eq:dg_update_dvlp_X}`). -/
noncomputable def dgScoreX (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ)
    (fx fy : ℕ → ℝ) : ℕ → Matrix V_A V_B ℝ
  | 0 => dgInitScore G_A G_B V H E
  | t + 1 => dgStepX G_A G_B (fx t) (dgStepY G_A G_B (fy t) (dgScoreX G_A G_B V H E fx fy t))

/-- Directed GASM edge score iterate `Y_{t+2}`. -/
noncomputable def dgScoreY (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ)
    (fx fy : ℕ → ℝ) (t : ℕ) : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ :=
  dgStepY G_A G_B (fy t) (dgScoreX G_A G_B V H E fx fy t)

/-- Matrix directed initialization `X_1 = (V + H) ⊙ (S_A E S_Bᵀ + T_A E T_Bᵀ)`
(`\label{eq:dg_init_mat}`, `main.tex:345`). -/
def dgInitMatrix (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) :
    Matrix V_A V_B ℝ :=
  (V + H) ⊙ (sourceMatrix G_A * E * (sourceMatrix G_B)ᵀ +
    terminusMatrix G_A * E * (terminusMatrix G_B)ᵀ)

/-- Matrix directed edge-score update `Y = S_Aᵀ X S_B + T_Aᵀ X T_B`
(`\label{eq:dg_update_mat_Y}`, `main.tex:346`). -/
def dgMatrixStepY (G_A : Digraph V_A) (G_B : Digraph V_B)
    (X : Matrix V_A V_B ℝ) : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ :=
  (sourceMatrix G_A)ᵀ * X * sourceMatrix G_B + (terminusMatrix G_A)ᵀ * X * terminusMatrix G_B

/-- Matrix directed vertex-score update `X = S_A Y S_Bᵀ + T_A Y T_Bᵀ`
(`\label{eq:dg_update_mat_X}`, `main.tex:347`). -/
def dgMatrixStepX (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (Y : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) : Matrix V_A V_B ℝ :=
  sourceMatrix G_A * Y * (sourceMatrix G_B)ᵀ + terminusMatrix G_A * Y * (terminusMatrix G_B)ᵀ

/-- Unnormalized matrix directed GASM vertex score iterate `X_{t+1}` (`t = 0` is `X_1`). -/
def dgMatrixX (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) :
    ℕ → Matrix V_A V_B ℝ
  | 0 => dgInitMatrix G_A G_B V H E
  | t + 1 => dgMatrixStepX G_A G_B (dgMatrixStepY G_A G_B (dgMatrixX G_A G_B V H E t))

/-- Unnormalized matrix directed GASM edge score iterate `Y_{t+2}`. -/
def dgMatrixY (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) (t : ℕ) :
    Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ :=
  dgMatrixStepY G_A G_B (dgMatrixX G_A G_B V H E t)

/-- Complement-switched matrix directed GASM vertex score iterate (`\label{eq:def_ST}`,
`main.tex:336-348`). -/
def dgComplMatrixX (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) :
    ℕ → Matrix V_A V_B ℝ
  | 0 => dgInitMatrix G_A G_B V H E
  | t + 1 =>
    let Xprev := dgComplMatrixX G_A G_B V H E t
    if 2 * (directedEdgeCount G_A + directedEdgeCount G_B) ≤
        Fintype.card V_A ^ 2 + Fintype.card V_B ^ 2 then
      dgMatrixStepX G_A G_B (dgMatrixStepY G_A G_B Xprev)
    else
      dgMatrixStepX G_Aᶜ G_Bᶜ (dgMatrixStepY G_Aᶜ G_Bᶜ Xprev)

/-- Post-iteration directed GASM score matrix with isolated-vertex restoration
(`\label{eq:isolated_vertices}`, `main.tex:372`). -/
noncomputable def dgFinalScore (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ)
    (fx : ℝ) (t : ℕ) : Matrix V_A V_B ℝ :=
  Matrix.of fun u v ↦
    if ((outEdges G_A u).Nonempty ∨ (inEdges G_A u).Nonempty) ∧
        ((outEdges G_B v).Nonempty ∨ (inEdges G_B v).Nonempty) then
      dgScoreX G_A G_B V H E (fun _ ↦ fx) (fun _ ↦ 1) t u v
    else
      V u v / fx ^ t

theorem dgScoreX_zero (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ)
    (fx fy : ℕ → ℝ) :
    dgScoreX G_A G_B V H E fx fy 0 = dgInitScore G_A G_B V H E := by
  rfl

theorem dgScoreX_succ (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ)
    (fx fy : ℕ → ℝ) (t : ℕ) :
    dgScoreX G_A G_B V H E fx fy (t + 1) =
      dgStepX G_A G_B (fx t) (dgStepY G_A G_B (fy t) (dgScoreX G_A G_B V H E fx fy t)) := by
  rfl

theorem dgMatrixX_zero (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) :
    dgMatrixX G_A G_B V H E 0 = dgInitMatrix G_A G_B V H E := by
  rfl

theorem dgMatrixX_succ (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) (t : ℕ) :
    dgMatrixX G_A G_B V H E (t + 1) =
      dgMatrixStepX G_A G_B (dgMatrixStepY G_A G_B (dgMatrixX G_A G_B V H E t)) := by
  rfl

theorem dgMatrixStepY_eq (G_A : Digraph V_A) (G_B : Digraph V_B)
    (X : Matrix V_A V_B ℝ) :
    dgMatrixStepY G_A G_B X =
      (sourceMatrix G_A)ᵀ * X * sourceMatrix G_B +
        (terminusMatrix G_A)ᵀ * X * terminusMatrix G_B := by
  rfl

theorem dgMatrixStepX_eq (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (Y : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) :
    dgMatrixStepX G_A G_B Y =
      sourceMatrix G_A * Y * (sourceMatrix G_B)ᵀ +
        terminusMatrix G_A * Y * (terminusMatrix G_B)ᵀ := by
  rfl

theorem dgMatrixY_eq (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) (t : ℕ) :
    dgMatrixY G_A G_B V H E t = dgMatrixStepY G_A G_B (dgMatrixX G_A G_B V H E t) := by
  rfl

theorem dgMatrixY_succ (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) (t : ℕ) :
    dgMatrixY G_A G_B V H E (t + 1) =
      dgMatrixStepY G_A G_B (dgMatrixStepX G_A G_B (dgMatrixY G_A G_B V H E t)) := by
  rfl

theorem dgComplMatrixX_zero (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) :
    dgComplMatrixX G_A G_B V H E 0 = dgInitMatrix G_A G_B V H E := by
  rfl

theorem dgComplMatrixX_succ (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) (t : ℕ) :
    dgComplMatrixX G_A G_B V H E (t + 1) =
      if 2 * (directedEdgeCount G_A + directedEdgeCount G_B) ≤
          Fintype.card V_A ^ 2 + Fintype.card V_B ^ 2 then
        dgMatrixStepX G_A G_B (dgMatrixStepY G_A G_B (dgComplMatrixX G_A G_B V H E t))
      else
        dgMatrixStepX G_Aᶜ G_Bᶜ (dgMatrixStepY G_Aᶜ G_Bᶜ (dgComplMatrixX G_A G_B V H E t)) := by
  rfl

private theorem card_outEdges_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (w : W) :
    (outEdges G w).card = directedOutDegree G w := by
  rw [outEdges, directedOutDegree_eq_card]
  refine Finset.card_bij (fun e _ ↦ e.1.2) ?_ ?_ ?_
  · intro e he
    have h1 : e.1.1 = w := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ e.2⟩
  · intro e₁ he₁ e₂ he₂ h2
    have h1₁ : e₁.1.1 = w := (Finset.mem_filter.mp he₁).2
    have h1₂ : e₂.1.1 = w := (Finset.mem_filter.mp he₂).2
    exact Subtype.ext (Prod.ext (h1₁.trans h1₂.symm) h2)
  · intro z hz
    exact ⟨⟨(w, z), (Finset.mem_filter.mp hz).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

private theorem card_inEdges_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (w : W) :
    (inEdges G w).card = directedInDegree G w := by
  rw [inEdges, directedInDegree_eq_card]
  refine Finset.card_bij (fun e _ ↦ e.1.1) ?_ ?_ ?_
  · intro e he
    have h2 : e.1.2 = w := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ e.2⟩
  · intro e₁ he₁ e₂ he₂ h1
    have h2₁ : e₁.1.2 = w := (Finset.mem_filter.mp he₁).2
    have h2₂ : e₂.1.2 = w := (Finset.mem_filter.mp he₂).2
    exact Subtype.ext (Prod.ext h1 (h2₁.trans h2₂.symm))
  · intro z hz
    exact ⟨⟨(z, w), (Finset.mem_filter.mp hz).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

private theorem sum_bilinear_indicator {α β : Type*} [Fintype α] [Fintype β]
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

/-- Exact equivalence between entrywise directed initialization and
matrix directed initialization. -/
theorem dgInitScore_eq_dgInitMatrix (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) :
    dgInitScore G_A G_B V H E = dgInitMatrix G_A G_B V H E := by
  ext u v
  simp only [dgInitScore, dgInitMatrix, Matrix.of_apply, Matrix.hadamard_apply, Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sourceMatrix_apply, terminusMatrix_apply]
  rw [sum_bilinear_indicator (fun i : DirectedEdge G_A ↦ i.1.1 = u)
    (fun j : DirectedEdge G_B ↦ j.1.1 = v) E]
  rw [sum_bilinear_indicator (fun i : DirectedEdge G_A ↦ i.1.2 = u)
    (fun j : DirectedEdge G_B ↦ j.1.2 = v) E]
  rfl

/-- Closed-form directed initialization when edge attributes are absent (`E = J`):
`X_1(u, v) = (V_{u,v} + H_{u,v}) * (d^{out}_A(u) d^{out}_B(v) + d^{in}_A(u) d^{in}_B(v))`. -/
theorem dgInitMatrix_allOnes_E_apply (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj] (V H : Matrix V_A V_B ℝ) (u : V_A) (v : V_B) :
    dgInitMatrix G_A G_B V H (allOnesMatrix (DirectedEdge G_A) (DirectedEdge G_B)) u v =
      (V u v + H u v) *
        ((directedOutDegree G_A u : ℝ) * (directedOutDegree G_B v : ℝ) +
          (directedInDegree G_A u : ℝ) * (directedInDegree G_B v : ℝ)) := by
  rw [← dgInitScore_eq_dgInitMatrix]
  simp only [dgInitScore, Matrix.of_apply, allOnesMatrix_apply, Finset.sum_const, nsmul_eq_mul,
    mul_one, card_outEdges_eq, card_inEdges_eq]

/-- Exact equivalence between entrywise directed edge-score update
and matrix update. -/
theorem dgStepY_eq_smul_dgMatrixStepY (G_A : Digraph V_A) (G_B : Digraph V_B)
    (fy : ℝ) (X : Matrix V_A V_B ℝ) :
    dgStepY G_A G_B fy X = (1 / fy) • dgMatrixStepY G_A G_B X := by
  ext i j
  simp only [dgStepY, dgMatrixStepY, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply]
  congr 1
  have hS : ((sourceMatrix G_A)ᵀ * X * sourceMatrix G_B) i j = X i.1.1 j.1.1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.1.1]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i.1.1]
      · simp [sourceMatrix_apply]
      · intro u _ hu; simp [sourceMatrix_apply, Ne.symm hu]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro v _ hv; simp [sourceMatrix_apply, Ne.symm hv]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hT : ((terminusMatrix G_A)ᵀ * X * terminusMatrix G_B) i j = X i.1.2 j.1.2 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.1.2]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i.1.2]
      · simp [terminusMatrix_apply]
      · intro u _ hu; simp [terminusMatrix_apply, Ne.symm hu]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro v _ hv; simp [terminusMatrix_apply, Ne.symm hv]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hS, hT]

/-- Exact equivalence between entrywise directed vertex-score update and matrix update. -/
theorem dgStepX_eq_smul_dgMatrixStepX (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (fx : ℝ) (Y : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) :
    dgStepX G_A G_B fx Y = (1 / fx) • dgMatrixStepX G_A G_B Y := by
  ext u v
  simp only [dgStepX, dgMatrixStepX, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sourceMatrix_apply, terminusMatrix_apply]
  rw [sum_bilinear_indicator (fun i : DirectedEdge G_A ↦ i.1.1 = u)
    (fun j : DirectedEdge G_B ↦ j.1.1 = v) Y]
  rw [sum_bilinear_indicator (fun i : DirectedEdge G_A ↦ i.1.2 = u)
    (fun j : DirectedEdge G_B ↦ j.1.2 = v) Y]
  rfl

private theorem dgMatrixStepY_smul (G_A : Digraph V_A) (G_B : Digraph V_B)
    (c : ℝ) (X : Matrix V_A V_B ℝ) :
    dgMatrixStepY G_A G_B (c • X) = c • dgMatrixStepY G_A G_B X := by
  simp only [dgMatrixStepY, Matrix.mul_smul, Matrix.smul_mul, smul_add]

private theorem dgMatrixStepX_smul (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj] (c : ℝ)
    (Y : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) :
    dgMatrixStepX G_A G_B (c • Y) = c • dgMatrixStepX G_A G_B Y := by
  simp only [dgMatrixStepX, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- Exact scaling relation between normalized entrywise directed GASM iterates and unnormalized
matrix iterates (`main.tex:318, 687`). -/
theorem dgScoreX_eq_smul_dgMatrixX (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ)
    (fx fy : ℕ → ℝ) (t : ℕ) :
    dgScoreX G_A G_B V H E fx fy t = stepScaleFactor fx fy t • dgMatrixX G_A G_B V H E t := by
  induction t with
  | zero =>
    rw [dgScoreX_zero, dgMatrixX_zero, stepScaleFactor_zero, one_smul, dgInitScore_eq_dgInitMatrix]
  | succ t ih =>
    rw [dgScoreX_succ, dgMatrixX_succ, ih, stepScaleFactor_succ,
      dgStepY_eq_smul_dgMatrixStepY, dgStepX_eq_smul_dgMatrixStepX,
      dgMatrixStepY_smul, dgMatrixStepX_smul, dgMatrixStepX_smul, smul_smul, smul_smul]
    congr 1
    ring

/-- With unit normalizations `f_x = f_y = 1`, entrywise and matrix directed GASM coincide
identically at every step (`main.tex:318-348`). -/
theorem dgScoreX_one_eq_dgMatrixX (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) (t : ℕ) :
    dgScoreX G_A G_B V H E (fun _ ↦ 1) (fun _ ↦ 1) t = dgMatrixX G_A G_B V H E t := by
  rw [dgScoreX_eq_smul_dgMatrixX, stepScaleFactor_one, one_smul]

/-- Exact four-term algebraic expansion of one directed GASM update step:
`X_{t+2} = D_A^{out} X_{t+1} D_B^{out} + D_A^{in} X_{t+1} D_B^{in} + Λ_A X_{t+1} Λ_Bᵀ +
Λ_Aᵀ X_{t+1} Λ_B`. -/
theorem dgMatrixX_succ_eq_expand (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) (t : ℕ) :
    let X := dgMatrixX G_A G_B V H E t
    let DoutA := Matrix.diagonal fun u : V_A ↦ (directedOutDegree G_A u : ℝ)
    let DoutB := Matrix.diagonal fun v : V_B ↦ (directedOutDegree G_B v : ℝ)
    let DinA := Matrix.diagonal fun u : V_A ↦ (directedInDegree G_A u : ℝ)
    let DinB := Matrix.diagonal fun v : V_B ↦ (directedInDegree G_B v : ℝ)
    dgMatrixX G_A G_B V H E (t + 1) =
      DoutA * X * DoutB + directedAdjMatrix G_A * X * (directedAdjMatrix G_B)ᵀ +
        (directedAdjMatrix G_A)ᵀ * X * directedAdjMatrix G_B + DinA * X * DinB := by
  intro X DoutA DoutB DinA DinB
  rw [dgMatrixX_succ, dgMatrixStepX, dgMatrixStepY]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have h1 :
      sourceMatrix G_A * ((sourceMatrix G_A)ᵀ * (X * (sourceMatrix G_B * (sourceMatrix G_B)ᵀ))) =
        DoutA * X * DoutB := by
    rw [← Matrix.mul_assoc (sourceMatrix G_A) (sourceMatrix G_A)ᵀ,
      sourceMatrix_mul_sourceMatrix_transpose, sourceMatrix_mul_sourceMatrix_transpose,
      Matrix.mul_assoc]
  have h2 :
      sourceMatrix G_A *
          ((terminusMatrix G_A)ᵀ * (X * (terminusMatrix G_B * (sourceMatrix G_B)ᵀ))) =
        directedAdjMatrix G_A * X * (directedAdjMatrix G_B)ᵀ := by
    rw [← Matrix.mul_assoc (sourceMatrix G_A) (terminusMatrix G_A)ᵀ,
      sourceMatrix_mul_terminusMatrix_transpose, terminusMatrix_mul_sourceMatrix_transpose,
      Matrix.mul_assoc]
  have h3 :
      terminusMatrix G_A *
          ((sourceMatrix G_A)ᵀ * (X * (sourceMatrix G_B * (terminusMatrix G_B)ᵀ))) =
        (directedAdjMatrix G_A)ᵀ * X * directedAdjMatrix G_B := by
    rw [← Matrix.mul_assoc (terminusMatrix G_A) (sourceMatrix G_A)ᵀ,
      terminusMatrix_mul_sourceMatrix_transpose, sourceMatrix_mul_terminusMatrix_transpose,
      Matrix.mul_assoc]
  have h4 :
      terminusMatrix G_A *
          ((terminusMatrix G_A)ᵀ * (X * (terminusMatrix G_B * (terminusMatrix G_B)ᵀ))) =
        DinA * X * DinB := by
    rw [← Matrix.mul_assoc (terminusMatrix G_A) (terminusMatrix G_A)ᵀ,
      terminusMatrix_mul_terminusMatrix_transpose, terminusMatrix_mul_terminusMatrix_transpose,
      Matrix.mul_assoc]
  rw [h1, h2, h3, h4]
  simp only [Matrix.mul_assoc]
  abel

/-- Self-loop double-counting contrast (`main.tex:318`): a self-loop edge pair `(e_A, e_B)` with
weight `c` contributes `2 * c` in directed `dgStepX` (once via source and once via terminus),
whereas in undirected `ugStepX` it contributes `1 * c`. -/
theorem dgStepX_selfLoop_double_count (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    {u : V_A} {v : V_B} (hu : G_A.Adj u u) (hv : G_B.Adj v v) (c : ℝ) :
    let eA : DirectedEdge G_A := ⟨(u, u), hu⟩
    let eB : DirectedEdge G_B := ⟨(v, v), hv⟩
    let Y : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ :=
      Matrix.of fun i j ↦ if i = eA ∧ j = eB then c else 0
    dgStepX G_A G_B 1 Y u v = 2 * c := by
  intro eA eB Y
  simp only [dgStepX, Matrix.of_apply, div_one, one_mul]
  have heA_out : eA ∈ outEdges G_A u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have heB_out : eB ∈ outEdges G_B v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have heA_in : eA ∈ inEdges G_A u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have heB_in : eB ∈ inEdges G_B v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hout : ∑ i ∈ outEdges G_A u, ∑ j ∈ outEdges G_B v, Y i j = c := by
    rw [Finset.sum_eq_single eA]
    · rw [Finset.sum_eq_single eB]
      · simp [Y]
      · intro j _ hne; simp [Y, hne]
      · intro hmem; exact absurd heB_out hmem
    · intro i _ hne
      apply Finset.sum_eq_zero
      intro j _; simp [Y, hne]
    · intro hmem; exact absurd heA_out hmem
  have hin : ∑ i ∈ inEdges G_A u, ∑ j ∈ inEdges G_B v, Y i j = c := by
    rw [Finset.sum_eq_single eA]
    · rw [Finset.sum_eq_single eB]
      · simp [Y]
      · intro j _ hne; simp [Y, hne]
      · intro hmem; exact absurd heB_in hmem
    · intro i _ hne
      apply Finset.sum_eq_zero
      intro j _; simp [Y, hne]
    · intro hmem; exact absurd heA_in hmem
  rw [hout, hin]
  ring

/-- Positive normalization invariance for directed GASM (`main.tex:318, 687`). -/
theorem dgScoreX_isOptimalLAP_iff (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ)
    {fx fy : ℕ → ℝ} {t : ℕ} (hfx : ∀ r < t, 0 < fx r) (hfy : ∀ r < t, 0 < fy r)
    (e : V_A ≃ V_B) :
    IsOptimalLAP (dgScoreX G_A G_B V H E fx fy t) e ↔
      IsOptimalLAP (dgMatrixX G_A G_B V H E t) e := by
  rw [dgScoreX_eq_smul_dgMatrixX]
  exact isOptimalLAP_smul_iff (stepScaleFactor_pos hfx hfy) _ e

/-- Isolated vertices have score `0` at every iteration of directed GASM (`main.tex:369`). -/
theorem dgScoreX_isolated_eq_zero (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ)
    (fx fy : ℕ → ℝ) (t : ℕ) {u : V_A} {v : V_B}
    (hiso : IsDirectedIsolated G_A u ∨ IsDirectedIsolated G_B v) :
    dgScoreX G_A G_B V H E fx fy t u v = 0 := by
  have hEmp :
      (outEdges G_A u = ∅ ∧ inEdges G_A u = ∅) ∨
        (outEdges G_B v = ∅ ∧ inEdges G_B v = ∅) := by
    rw [isDirectedIsolated_iff, isDirectedIsolated_iff] at hiso
    rcases hiso with ⟨hout, hin⟩ | ⟨hout, hin⟩
    · left
      refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_,
        Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_⟩
      · have h1 : e.1.1 = u := (Finset.mem_filter.mp he).2
        exact hout e.1.2 (h1 ▸ e.2)
      · have h2 : e.1.2 = u := (Finset.mem_filter.mp he).2
        exact hin e.1.1 (h2 ▸ e.2)
    · right
      refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_,
        Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_⟩
      · have h1 : e.1.1 = v := (Finset.mem_filter.mp he).2
        exact hout e.1.2 (h1 ▸ e.2)
      · have h2 : e.1.2 = v := (Finset.mem_filter.mp he).2
        exact hin e.1.1 (h2 ▸ e.2)
  cases t with
  | zero =>
    rw [dgScoreX_zero, dgInitScore, Matrix.of_apply]
    rcases hEmp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  | succ t =>
    rw [dgScoreX_succ, dgStepX, Matrix.of_apply]
    rcases hEmp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- Positive normalization invariance after isolated-vertex restoration in directed GASM
(`\label{eq:isolated_vertices}`, `main.tex:372, 687`). -/
theorem dgFinalScore_isOptimalLAP_iff (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ)
    {fx : ℝ} (hfx : 0 < fx) (t : ℕ) (e : V_A ≃ V_B) :
    IsOptimalLAP (dgFinalScore G_A G_B V H E fx t) e ↔
      IsOptimalLAP (dgFinalScore G_A G_B V H E 1 t) e := by
  have hscale :
      dgFinalScore G_A G_B V H E fx t = (1 / fx ^ t) • dgFinalScore G_A G_B V H E 1 t := by
    ext u v
    simp only [dgFinalScore, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [dgScoreX_eq_smul_dgMatrixX, dgScoreX_one_eq_dgMatrixX, stepScaleFactor_const_one]
      simp only [Matrix.smul_apply, smul_eq_mul]
    · simp [div_eq_mul_inv, mul_comm]
  rw [hscale]
  exact isOptimalLAP_smul_iff (by positivity) _ e

/-! ### Exact Growth Factor `4 d_A d_B` on Regular Directed Graphs (Section S1.2) -/

/-- On directed graphs where every vertex of `G_A` has out-degree and in-degree `d_A` and every
vertex of `G_B` has out-degree and in-degree `d_B`, each directed GASM iteration multiplies the
grand sum of vertex scores by the exact factor `4 d_A d_B` (`\label{eq:normalization}`,
`main.tex:689-703`). -/
theorem dgMatrixX_sum_regular (G_A : Digraph V_A) (G_B : Digraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    {dA dB : ℕ}
    (houtA : ∀ u : V_A, directedOutDegree G_A u = dA)
    (hinA : ∀ u : V_A, directedInDegree G_A u = dA)
    (houtB : ∀ v : V_B, directedOutDegree G_B v = dB)
    (hinB : ∀ v : V_B, directedInDegree G_B v = dB)
    (V H : Matrix V_A V_B ℝ) (E : Matrix (DirectedEdge G_A) (DirectedEdge G_B) ℝ) (t : ℕ) :
    ∑ u : V_A, ∑ v : V_B, dgMatrixX G_A G_B V H E (t + 1) u v =
      (4 * (dA : ℝ) * (dB : ℝ)) * ∑ u : V_A, ∑ v : V_B, dgMatrixX G_A G_B V H E t u v := by
  have hsum_bilinear : ∀ (A : Matrix V_A V_A ℝ) (B : Matrix V_B V_B ℝ) (X : Matrix V_A V_B ℝ)
      (cA cB : ℝ),
      (∀ u', ∑ u : V_A, A u u' = cA) → (∀ v', ∑ v : V_B, B v' v = cB) →
      ∑ u : V_A, ∑ v : V_B, (A * X * B) u v = cA * cB * ∑ u' : V_A, ∑ v' : V_B, X u' v' := by
    intro A B X cA cB hA hB
    calc ∑ u : V_A, ∑ v : V_B, (A * X * B) u v
        = ∑ u : V_A, ∑ v : V_B, ∑ u' : V_A, ∑ v' : V_B, A u u' * X u' v' * B v' v := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_comm
      _ = ∑ u' : V_A, ∑ v' : V_B, (∑ u : V_A, A u u') * X u' v' * (∑ v : V_B, B v' v) := by
          calc ∑ u : V_A, ∑ v : V_B, ∑ u' : V_A, ∑ v' : V_B, A u u' * X u' v' * B v' v
              = ∑ u : V_A, ∑ u' : V_A, ∑ v : V_B, ∑ v' : V_B, A u u' * X u' v' * B v' v := by
                refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
            _ = ∑ u' : V_A, ∑ u : V_A, ∑ v : V_B, ∑ v' : V_B, A u u' * X u' v' * B v' v :=
                Finset.sum_comm
            _ = ∑ u' : V_A, ∑ v' : V_B, ∑ u : V_A, ∑ v : V_B, A u u' * X u' v' * B v' v := by
                refine Finset.sum_congr rfl fun u' _ ↦ ?_
                conv_lhs =>
                  arg 2; ext u
                  rw [Finset.sum_comm]
                exact Finset.sum_comm
            _ = ∑ u' : V_A, ∑ v' : V_B, (∑ u : V_A, A u u') * X u' v' * (∑ v : V_B, B v' v) := by
                refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
                simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ u' : V_A, ∑ v' : V_B, cA * X u' v' * cB := by
          refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
          rw [hA u', hB v']
      _ = cA * cB * ∑ u' : V_A, ∑ v' : V_B, X u' v' := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
          ring
  have hcol_adjA : ∀ u', ∑ u : V_A, directedAdjMatrix G_A u u' = (dA : ℝ) := by
    intro u'
    simp only [directedAdjMatrix_apply, Finset.sum_boole]
    rw [← directedInDegree_eq_card, hinA u']
  have hrow_adjA : ∀ u', ∑ u : V_A, (directedAdjMatrix G_A)ᵀ u u' = (dA : ℝ) := by
    intro u'
    simp only [Matrix.transpose_apply, directedAdjMatrix_apply, Finset.sum_boole]
    rw [← directedOutDegree_eq_card, houtA u']
  have hrow_adjB : ∀ v', ∑ v : V_B, directedAdjMatrix G_B v' v = (dB : ℝ) := by
    intro v'
    simp only [directedAdjMatrix_apply, Finset.sum_boole]
    rw [← directedOutDegree_eq_card, houtB v']
  have hcol_adjB : ∀ v', ∑ v : V_B, (directedAdjMatrix G_B)ᵀ v' v = (dB : ℝ) := by
    intro v'
    simp only [Matrix.transpose_apply, directedAdjMatrix_apply, Finset.sum_boole]
    rw [← directedInDegree_eq_card, hinB v']
  have hdiagOutA :
      ∀ u', ∑ u : V_A, Matrix.diagonal (fun x : V_A ↦ (directedOutDegree G_A x : ℝ)) u u' =
        (dA : ℝ) := by
    intro u'
    rw [Finset.sum_eq_single u']
    · simp [houtA u']
    · intro u _ hu; simp [Matrix.diagonal_apply_ne _ hu]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hdiagInA :
      ∀ u', ∑ u : V_A, Matrix.diagonal (fun x : V_A ↦ (directedInDegree G_A x : ℝ)) u u' =
        (dA : ℝ) := by
    intro u'
    rw [Finset.sum_eq_single u']
    · simp [hinA u']
    · intro u _ hu; simp [Matrix.diagonal_apply_ne _ hu]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hdiagOutB :
      ∀ v', ∑ v : V_B, Matrix.diagonal (fun x : V_B ↦ (directedOutDegree G_B x : ℝ)) v' v =
        (dB : ℝ) := by
    intro v'
    rw [Finset.sum_eq_single v']
    · simp [houtB v']
    · intro v _ hv; simp [Matrix.diagonal_apply_ne _ (Ne.symm hv)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hdiagInB :
      ∀ v', ∑ v : V_B, Matrix.diagonal (fun x : V_B ↦ (directedInDegree G_B x : ℝ)) v' v =
        (dB : ℝ) := by
    intro v'
    rw [Finset.sum_eq_single v']
    · simp [hinB v']
    · intro v _ hv; simp [Matrix.diagonal_apply_ne _ (Ne.symm hv)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hexp := dgMatrixX_succ_eq_expand G_A G_B V H E t
  dsimp only at hexp
  rw [hexp]
  simp only [Matrix.add_apply, Finset.sum_add_distrib]
  rw [hsum_bilinear _ _ _ (dA : ℝ) (dB : ℝ) hdiagOutA hdiagOutB,
    hsum_bilinear _ _ _ (dA : ℝ) (dB : ℝ) hcol_adjA hcol_adjB,
    hsum_bilinear _ _ _ (dA : ℝ) (dB : ℝ) hrow_adjA hrow_adjB,
    hsum_bilinear _ _ _ (dA : ℝ) (dB : ℝ) hdiagInA hdiagInB]
  ring

end DirectedGASM

end Papers.arxiv_2409_20212
