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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2109_03349.PerceptionExamples
public import Papers.arxiv_2109_03349.SubBasisRelaxation

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# Graph-Reduced Sparse Semidefinite Relaxation for Multiple Rotation Averaging

This module formalizes Supplementary Section A5 (`Further Reduction on Multiple Rotation Averaging`)
from Heng Yang and Luca Carlone, *Certifiably Optimal Outlier-Robust Geometric Perception:
Semidefinite Relaxations and Scalable Global Optimization* (`arXiv:2109.03349v1`), verified under
standard Lean axioms:

1. **Depth-`ζ` neighborhoods (`Supp. A5`)**: `mraCorruptedVertices`, depth-`ζ` neighbor sets
   `mraDepthNeighbors` on a `SimpleGraph (Fin n)` with monotonicity in `ζ` and full-graph
   coverage for `n - 1 ≤ ζ` on connected graphs, and active vertex sets `mraActiveDepthVertices`
   satisfying `|V_{(i,j)}^ζ ∩ V_Z| ≥ 2` and collapsing to `{i, j}` at `ζ = 0` (Lajoie et al.).
2. **Reduced basis & cardinality bounds (`Supp. A5`, `eq. (A19)`)**: `mraReducedBasisSet`, exact
   basis size `card_mraReducedBasisSet`, two-sided bounds `card_mraReducedBasisSet_2D_bounds` and
   `card_mraReducedBasisSet_3D_bounds`, and full `(SSR)` basis recovery on connected graphs.
3. **2D and 3D MRA reduced SDP (`mraReducedSsrSDP`)**: lower-bound relaxation inequalities,
   monotonicity in neighborhood depth `ζ`, rank-one optimality certificates, and exact equality with
   `T.ssrSDP.primalOptVal` for `n - 1 ≤ ζ` when `G` is connected.

## Source correspondence

Corresponds to `arXiv:2109.03349v1`:
- `\label{sec:app-reduce-mra}`, eqs. (A17)–(A19) (`sections/app-mra-reduction.tex`):
  `mraCorruptedVertices`, `mraDepthNeighbors`, `mraDepthNeighbors_mono`,
  `mraDepthNeighbors_eq_univ_of_connected`, `mraActiveDepthVertices`,
  `two_le_card_mraActiveDepthVertices`, `mraActiveDepthVertices_zero`, `mraReducedBasisSet`,
  `card_mraReducedBasisSet`, `card_mraReducedBasisSet_2D_bounds`,
  `card_mraReducedBasisSet_3D_bounds`, `mraReducedBasisSet_eq_univ_of_connected`,
  `PolyTLSProblem.mraReducedSsrSDP`, `mraReducedSsrSDP_2D_primalOptVal_le_optVal`,
  `mraReducedSsrSDP_2D_primalOptVal_le_ssrSDP`, `mraReducedSsrSDP_2D_primalOptVal_mono`,
  `mraReducedSsrSDP_2D_primalOptVal_eq_ssrSDP_of_connected`,
  `mraReducedSsrSDP_2D_optimality_certificate`, `mraReducedSsrSDP_3D_primalOptVal_le_optVal`,
  `mraReducedSsrSDP_3D_primalOptVal_le_ssrSDP`, `mraReducedSsrSDP_3D_primalOptVal_mono`,
  `mraReducedSsrSDP_3D_primalOptVal_eq_ssrSDP_of_connected`,
  `mraReducedSsrSDP_3D_optimality_certificate`.
-/

public section

namespace Papers.arxiv_2109_03349

open Optimization.SumOfSquares

/-! ### Graph-Reduced Monomial Basis for Multiple Rotation Averaging (`Supp. A5`) -/

section MRAGraphNeighborhoods

/-- Set `V_Z` of vertices incident to at least one corrupted measurement edge `edges k`. -/
def mraCorruptedVertices {n N : ℕ} (edges : Fin N → Fin n × Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ ∃ k : Fin N, (edges k).1 = v ∨ (edges k).2 = v

/-- Definitional equality for `mraCorruptedVertices`. -/
theorem mraCorruptedVertices_def {n N : ℕ} (edges : Fin N → Fin n × Fin n) :
    mraCorruptedVertices edges =
      Finset.univ.filter fun v ↦ ∃ k : Fin N, (edges k).1 = v ∨ (edges k).2 = v := by rfl

/-- Membership characterization for `mraCorruptedVertices`. -/
@[simp, grind =] theorem mem_mraCorruptedVertices_iff {n N : ℕ}
    {edges : Fin N → Fin n × Fin n} {v : Fin n} :
    v ∈ mraCorruptedVertices edges ↔ ∃ k : Fin N, (edges k).1 = v ∨ (edges k).2 = v := by
  simp [mraCorruptedVertices_def]

/-- Depth-`ζ` neighborhood `V_{(i,j)}^ζ` of an edge `(i, j)` in graph `G`:
`V_{(i,j)}^0 = {i, j}` and `V_{(i,j)}^{ζ+1} = {u | ∃ v ∈ V_{(i,j)}^ζ, G.Adj u v}`. -/
noncomputable def mraDepthNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    ℕ → Finset (Fin n)
  | 0 => {i, j}
  | ζ + 1 => by
      classical
      exact Finset.univ.filter fun u ↦ ∃ v ∈ mraDepthNeighbors G i j ζ, G.Adj u v

/-- Evaluation of `mraDepthNeighbors` at depth `0`. -/
@[simp, grind =] theorem mraDepthNeighbors_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (i j : Fin n) : mraDepthNeighbors G i j 0 = {i, j} := by rfl

/-- Membership characterization for `mraDepthNeighbors` at depth `0`. -/
theorem mem_mraDepthNeighbors_zero {n : ℕ} {G : SimpleGraph (Fin n)} {i j u : Fin n} :
    u ∈ mraDepthNeighbors G i j 0 ↔ u = i ∨ u = j := by simp

/-- Membership characterization for `mraDepthNeighbors` at depth `ζ + 1`. -/
@[simp, grind =] theorem mem_mraDepthNeighbors_succ {n : ℕ} {G : SimpleGraph (Fin n)}
    {i j u : Fin n} {ζ : ℕ} :
    u ∈ mraDepthNeighbors G i j (ζ + 1) ↔ ∃ v ∈ mraDepthNeighbors G i j ζ, G.Adj u v := by
  classical
  rw [mraDepthNeighbors]
  simp

private lemma exists_adj_mem_mraDepthNeighbors {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n}
    (hAdj : G.Adj i j) : ∀ (ζ : ℕ) (v : Fin n),
      v ∈ mraDepthNeighbors G i j ζ → ∃ w ∈ mraDepthNeighbors G i j ζ, G.Adj v w
  | 0, v, hv => by
      rcases mem_mraDepthNeighbors_zero.mp hv with rfl | rfl
      · exact ⟨j, mem_mraDepthNeighbors_zero.mpr (Or.inr rfl), hAdj⟩
      · exact ⟨i, mem_mraDepthNeighbors_zero.mpr (Or.inl rfl), hAdj.symm⟩
  | ζ + 1, v, hv => by
      obtain ⟨u, hu, huv⟩ := mem_mraDepthNeighbors_succ.mp hv
      obtain ⟨y, hy, huy⟩ := exists_adj_mem_mraDepthNeighbors hAdj ζ u hu
      exact ⟨u, mem_mraDepthNeighbors_succ.mpr ⟨y, hy, huy⟩, huv⟩

/-- Depth-`ζ` neighborhoods are nested (`V_{(i,j)}^ζ ⊆ V_{(i,j)}^{ζ+1}`) whenever `G.Adj i j`. -/
theorem mraDepthNeighbors_subset_succ {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n}
    (hAdj : G.Adj i j) (ζ : ℕ) :
    mraDepthNeighbors G i j ζ ⊆ mraDepthNeighbors G i j (ζ + 1) := fun v hv ↦
  let ⟨w, hw, hvw⟩ := exists_adj_mem_mraDepthNeighbors hAdj ζ v hv
  mem_mraDepthNeighbors_succ.mpr ⟨w, hw, hvw⟩

/-- Monotonicity of `mraDepthNeighbors` in depth `ζ` whenever `G.Adj i j`. -/
theorem mraDepthNeighbors_mono {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n}
    (hAdj : G.Adj i j) {ζ₁ ζ₂ : ℕ} (hζ : ζ₁ ≤ ζ₂) :
    mraDepthNeighbors G i j ζ₁ ⊆ mraDepthNeighbors G i j ζ₂ := by
  induction hζ with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (mraDepthNeighbors_subset_succ hAdj _)

/-- The left endpoint `i` belongs to `mraDepthNeighbors G i j ζ` for all `ζ` when `G.Adj i j`. -/
theorem left_mem_mraDepthNeighbors {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n}
    (hAdj : G.Adj i j) (ζ : ℕ) : i ∈ mraDepthNeighbors G i j ζ :=
  mraDepthNeighbors_mono hAdj (Nat.zero_le ζ) (mem_mraDepthNeighbors_zero.mpr (Or.inl rfl))

/-- The right endpoint `j` belongs to `mraDepthNeighbors G i j ζ` for all `ζ` when `G.Adj i j`. -/
theorem right_mem_mraDepthNeighbors {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n}
    (hAdj : G.Adj i j) (ζ : ℕ) : j ∈ mraDepthNeighbors G i j ζ :=
  mraDepthNeighbors_mono hAdj (Nat.zero_le ζ) (mem_mraDepthNeighbors_zero.mpr (Or.inr rfl))

private lemma walk_end_mem_mraDepthNeighbors {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n}
    {u v : Fin n} (w : G.Walk u v) : ∀ ζ₀ : ℕ,
      u ∈ mraDepthNeighbors G i j ζ₀ → v ∈ mraDepthNeighbors G i j (ζ₀ + w.length) := by
  induction w with
  | nil => intro ζ₀ hu; simpa using hu
  | @cons u u' v hadj w' ih =>
      intro ζ₀ hu
      have hu' : u' ∈ mraDepthNeighbors G i j (ζ₀ + 1) :=
        mem_mraDepthNeighbors_succ.mpr ⟨u, hu, hadj.symm⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 w'.length] using ih (ζ₀ + 1) hu'

/-- If `G` is connected and `G.Adj i j`, then `mraDepthNeighbors G i j ζ = Finset.univ` for every
depth `ζ ≥ n - 1`. -/
theorem mraDepthNeighbors_eq_univ_of_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hConn : G.Connected) {i j : Fin n} (hAdj : G.Adj i j) {ζ : ℕ} (hζ : n - 1 ≤ ζ) :
    mraDepthNeighbors G i j ζ = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro v
  obtain ⟨w⟩ := hConn i v
  let p := w.toPath
  have hlt : (p : G.Walk i v).length < n := by
    simpa [Fintype.card_fin] using p.isPath.length_lt
  have hv_mem := walk_end_mem_mraDepthNeighbors (j := j) (p : G.Walk i v) 0
    (mem_mraDepthNeighbors_zero.mpr (Or.inl rfl))
  rw [zero_add] at hv_mem
  exact mraDepthNeighbors_mono hAdj (by omega) hv_mem

/-- Active corrupted vertex set `V_{(i,j)}^ζ ∩ V_Z` attached to corrupted edge `edges k` at depth
`ζ`. -/
noncomputable def mraActiveDepthVertices {n N : ℕ} (G : SimpleGraph (Fin n))
    (edges : Fin N → Fin n × Fin n) (k : Fin N) (ζ : ℕ) : Finset (Fin n) :=
  mraDepthNeighbors G (edges k).1 (edges k).2 ζ ∩ mraCorruptedVertices edges

/-- Definitional equality for `mraActiveDepthVertices`. -/
theorem mraActiveDepthVertices_def {n N : ℕ} (G : SimpleGraph (Fin n))
    (edges : Fin N → Fin n × Fin n) (k : Fin N) (ζ : ℕ) :
    mraActiveDepthVertices G edges k ζ =
      mraDepthNeighbors G (edges k).1 (edges k).2 ζ ∩ mraCorruptedVertices edges := by rfl

/-- Membership characterization for `mraActiveDepthVertices`. -/
@[simp, grind =] theorem mem_mraActiveDepthVertices_iff {n N : ℕ} {G : SimpleGraph (Fin n)}
    {edges : Fin N → Fin n × Fin n} {k : Fin N} {ζ : ℕ} {v : Fin n} :
    v ∈ mraActiveDepthVertices G edges k ζ ↔
      v ∈ mraDepthNeighbors G (edges k).1 (edges k).2 ζ ∧ v ∈ mraCorruptedVertices edges := by
  simp [mraActiveDepthVertices_def]

/-- Monotonicity of `mraActiveDepthVertices` in depth `ζ` whenever
`G.Adj (edges k).1 (edges k).2`. -/
theorem mraActiveDepthVertices_mono {n N : ℕ} {G : SimpleGraph (Fin n)}
    {edges : Fin N → Fin n × Fin n} {k : Fin N} (hAdj : G.Adj (edges k).1 (edges k).2)
    {ζ₁ ζ₂ : ℕ} (hζ : ζ₁ ≤ ζ₂) :
    mraActiveDepthVertices G edges k ζ₁ ⊆ mraActiveDepthVertices G edges k ζ₂ :=
  Finset.inter_subset_inter_right (mraDepthNeighbors_mono hAdj hζ)

/-- Left endpoint `(edges k).1` belongs to `mraActiveDepthVertices G edges k ζ` for all `ζ`. -/
theorem left_mem_mraActiveDepthVertices {n N : ℕ} {G : SimpleGraph (Fin n)}
    {edges : Fin N → Fin n × Fin n} {k : Fin N} (hAdj : G.Adj (edges k).1 (edges k).2)
    (ζ : ℕ) : (edges k).1 ∈ mraActiveDepthVertices G edges k ζ :=
  mem_mraActiveDepthVertices_iff.mpr ⟨left_mem_mraDepthNeighbors hAdj ζ,
    mem_mraCorruptedVertices_iff.mpr ⟨k, Or.inl rfl⟩⟩

/-- Right endpoint `(edges k).2` belongs to `mraActiveDepthVertices G edges k ζ` for all `ζ`. -/
theorem right_mem_mraActiveDepthVertices {n N : ℕ} {G : SimpleGraph (Fin n)}
    {edges : Fin N → Fin n × Fin n} {k : Fin N} (hAdj : G.Adj (edges k).1 (edges k).2)
    (ζ : ℕ) : (edges k).2 ∈ mraActiveDepthVertices G edges k ζ :=
  mem_mraActiveDepthVertices_iff.mpr ⟨right_mem_mraDepthNeighbors hAdj ζ,
    mem_mraCorruptedVertices_iff.mpr ⟨k, Or.inr rfl⟩⟩

/-- Every active vertex set `mraActiveDepthVertices G edges k ζ` contains at least two vertices. -/
theorem two_le_card_mraActiveDepthVertices {n N : ℕ} {G : SimpleGraph (Fin n)}
    {edges : Fin N → Fin n × Fin n} {k : Fin N} (hAdj : G.Adj (edges k).1 (edges k).2)
    (ζ : ℕ) : 2 ≤ (mraActiveDepthVertices G edges k ζ).card := by
  have hpair : {(edges k).1, (edges k).2} ⊆ mraActiveDepthVertices G edges k ζ := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact left_mem_mraActiveDepthVertices hAdj ζ
    · exact right_mem_mraActiveDepthVertices hAdj ζ
  have hcard : ({(edges k).1, (edges k).2} : Finset (Fin n)).card = 2 :=
    Finset.card_pair (G.ne_of_adj hAdj)
  exact hcard ▸ Finset.card_le_card hpair

/-- Cardinality of `mraActiveDepthVertices G edges k ζ` is bounded above by `(mraCorruptedVertices
edges).card`. -/
theorem card_mraActiveDepthVertices_le {n N : ℕ} (G : SimpleGraph (Fin n))
    (edges : Fin N → Fin n × Fin n) (k : Fin N) (ζ : ℕ) :
    (mraActiveDepthVertices G edges k ζ).card ≤ (mraCorruptedVertices edges).card :=
  Finset.card_le_card Finset.inter_subset_right

/-- At `ζ = 0`, `mraActiveDepthVertices G edges k 0` collapses to `{(edges k).1, (edges k).2}`
(recovering the hand-crafted relaxation of Lajoie et al.). -/
theorem mraActiveDepthVertices_zero {n N : ℕ} (G : SimpleGraph (Fin n))
    (edges : Fin N → Fin n × Fin n) (k : Fin N) :
    mraActiveDepthVertices G edges k 0 = {(edges k).1, (edges k).2} := by
  ext v; simp only [mem_mraActiveDepthVertices_iff, mem_mraDepthNeighbors_zero, Finset.mem_insert,
    Finset.mem_singleton, mem_mraCorruptedVertices_iff, and_iff_left_iff_imp]
  rintro (rfl | rfl)
  · exact ⟨k, Or.inl rfl⟩
  · exact ⟨k, Or.inr rfl⟩

/-- Vertex index `⟨a.1 / dimRot, _⟩` associated with coordinate `a : Fin (dimRot * n)`. -/
def mraVertexOfVar {dimRot n : ℕ} (a : Fin (dimRot * n)) : Fin n :=
  ⟨a.1 / dimRot, by
    rcases Nat.eq_zero_or_pos dimRot with h0 | _
    · exfalso; have := a.isLt; simp [h0] at this
    · exact Nat.div_lt_of_lt_mul a.isLt⟩

/-- Definitional equality for `mraVertexOfVar`. -/
theorem mraVertexOfVar_val {dimRot n : ℕ} (a : Fin (dimRot * n)) :
    (mraVertexOfVar a).1 = a.1 / dimRot := by rfl

/-- `mraVertexOfVar` recovers `v` from `mra2DVarIdx v j`. -/
@[simp, grind =] theorem mraVertexOfVar_mra2DVarIdx {n : ℕ} (v : Fin n) (j : Fin 2) :
    mraVertexOfVar (dimRot := 2) (mra2DVarIdx v j) = v := by
  ext; simp only [mraVertexOfVar_val, mra2DVarIdx_def]; omega

/-- `mraVertexOfVar` recovers `v` from `mra3DVarIdx v a`. -/
@[simp, grind =] theorem mraVertexOfVar_mra3DVarIdx {n : ℕ} (v : Fin n) (a : Fin 9) :
    mraVertexOfVar (dimRot := 9) (mra3DVarIdx v a) = v := by
  ext; simp only [mraVertexOfVar_val, mra3DVarIdx_def]; omega

private def mraVarEquiv (dimRot n : ℕ) : Fin n × Fin dimRot ≃ Fin (dimRot * n) where
  toFun p := ⟨dimRot * p.1.1 + p.2.1, by
    have hp1 := p.1.isLt; have hp2 := p.2.isLt
    calc dimRot * p.1.1 + p.2.1 < dimRot * p.1.1 + dimRot := by omega
      _ = dimRot * (p.1.1 + 1) := by ring
      _ ≤ dimRot * n := Nat.mul_le_mul_left dimRot hp1⟩
  invFun a := (mraVertexOfVar a, ⟨a.1 % dimRot, by
    rcases Nat.eq_zero_or_pos dimRot with h0 | hp
    · exfalso; have := a.isLt; simp [h0] at this
    · exact Nat.mod_lt a.1 hp⟩)
  left_inv p := by
    have hpos : 0 < dimRot := Nat.pos_of_ne_zero fun h0 ↦ by have := p.2.isLt; simp [h0] at this
    ext
    · simp only [mraVertexOfVar_val]
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · simp [Nat.mod_eq_of_lt p.2.isLt]
  right_inv a := by
    have h := Nat.div_add_mod a.1 dimRot
    ext; dsimp [mraVertexOfVar]; omega

/-- Graph-reduced sparse basis subset of `SparseBasisIdx (dimRot * n) N` keeping `(none, none)`,
`(some a, none)`, `(none, some k)`, and `(some a, some k)` iff `mraVertexOfVar a` belongs to
`mraActiveDepthVertices G edges k ζ`. -/
noncomputable def mraReducedBasisSet (dimRot : ℕ) {n N : ℕ} (G : SimpleGraph (Fin n))
    (edges : Fin N → Fin n × Fin n) (ζ : ℕ) : Finset (SparseBasisIdx (dimRot * n) N) :=
  Finset.univ.filter fun u ↦
    ∀ a : Fin (dimRot * n), ∀ k : Fin N,
      u = (some a, some k) → mraVertexOfVar a ∈ mraActiveDepthVertices G edges k ζ

/-- Membership characterization for `mraReducedBasisSet`. -/
@[simp, grind =] theorem mem_mraReducedBasisSet_iff (dimRot : ℕ) {n N : ℕ}
    {G : SimpleGraph (Fin n)} {edges : Fin N → Fin n × Fin n} {ζ : ℕ}
    {u : SparseBasisIdx (dimRot * n) N} :
    u ∈ mraReducedBasisSet dimRot G edges ζ ↔
      ∀ a k, u = (some a, some k) → mraVertexOfVar a ∈ mraActiveDepthVertices G edges k ζ := by
  simp [mraReducedBasisSet]

/-- `mraReducedBasisSet dimRot G edges ζ` always satisfies `HasOrderOneBasis`. -/
theorem hasOrderOneBasis_mraReducedBasisSet (dimRot : ℕ) {n N : ℕ} (G : SimpleGraph (Fin n))
    (edges : Fin N → Fin n × Fin n) (ζ : ℕ) :
    HasOrderOneBasis (mraReducedBasisSet dimRot G edges ζ) :=
  hasOrderOneBasis_iff.mpr ⟨by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Monotonicity of `mraReducedBasisSet` in depth `ζ` whenever
`∀ k, G.Adj (edges k).1 (edges k).2`. -/
theorem mraReducedBasisSet_mono (dimRot : ℕ) {n N : ℕ} {G : SimpleGraph (Fin n)}
    {edges : Fin N → Fin n × Fin n} (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    {ζ₁ ζ₂ : ℕ} (hζ : ζ₁ ≤ ζ₂) :
    mraReducedBasisSet dimRot G edges ζ₁ ⊆ mraReducedBasisSet dimRot G edges ζ₂ := by
  intro u hu
  rw [mem_mraReducedBasisSet_iff] at hu ⊢
  intro a k heq
  exact mraActiveDepthVertices_mono (hE k) hζ (hu a k heq)

/-- Exact cardinality formula `1 + dimRot * n + N + ∑ k, dimRot * |V_{(i,j)}^ζ ∩ V_Z|` for the
graph-reduced sparse basis size `n₁`. -/
theorem card_mraReducedBasisSet (dimRot : ℕ) {n N : ℕ} (G : SimpleGraph (Fin n))
    (edges : Fin N → Fin n × Fin n) (ζ : ℕ) :
    (mraReducedBasisSet dimRot G edges ζ).card =
      1 + dimRot * n + N + ∑ k : Fin N, dimRot * (mraActiveDepthVertices G edges k ζ).card := by
  let S := mraReducedBasisSet dimRot G edges ζ
  have hpart : S.card =
      (S.filter fun u ↦ u.2.isNone).card + (S.filter fun u ↦ ¬u.2.isNone).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun u ↦ u.2.isNone)).symm
  have h1 : S.filter (fun u ↦ u.2.isNone) = Finset.univ.image fun o : Option (Fin (dimRot * n)) ↦
      (o, none) := by
    ext ⟨o₁, o₂⟩; rcases o₂ with _ | k <;> simp [S]
  have h1c : (S.filter fun u ↦ u.2.isNone).card = 1 + dimRot * n := by
    rw [h1, Finset.card_image_of_injective _ fun a b h ↦ by simpa using h]
    simp [add_comm]
  let T' := S.filter fun u ↦ ¬u.2.isNone
  have h2 : T'.card =
      (T'.filter fun u ↦ u.1.isNone).card + (T'.filter fun u ↦ ¬u.1.isNone).card :=
    (Finset.card_filter_add_card_filter_not (s := T') (p := fun u ↦ u.1.isNone)).symm
  have h2a : T'.filter (fun u ↦ u.1.isNone) = Finset.univ.image fun k : Fin N ↦ (none, some k) := by
    ext ⟨o₁, o₂⟩; rcases o₁ with _ | a <;> rcases o₂ with _ | k <;> simp [T', S]
  have h2ac : (T'.filter fun u ↦ u.1.isNone).card = N := by
    rw [h2a, Finset.card_image_of_injective _ fun a b h ↦ by simpa using h]
    simp
  have h2b : T'.filter (fun u ↦ ¬u.1.isNone) =
      (Finset.univ.sigma fun k : Fin N ↦
        (mraActiveDepthVertices G edges k ζ ×ˢ (Finset.univ : Finset (Fin dimRot)))).image
          fun p ↦ (some (mraVarEquiv dimRot n p.2), some p.1) := by
    ext ⟨o₁, o₂⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ,
      Finset.mem_product, true_and, T', S]
    refine ⟨?_, ?_⟩
    · rcases o₁ with _ | a <;> rcases o₂ with _ | k
      · simp
      · simp
      · simp
      · intro h; obtain ⟨⟨hmem, _⟩, _⟩ := h
        rw [mem_mraReducedBasisSet_iff] at hmem
        refine ⟨⟨k, ((mraVarEquiv dimRot n).symm a).1, ((mraVarEquiv dimRot n).symm a).2⟩,
          ⟨?_, trivial⟩, ?_⟩
        · simpa [mraVarEquiv] using hmem a k rfl
        · simp [Equiv.apply_symm_apply]
    · rintro ⟨⟨k, v, b⟩, ⟨hv, _⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨⟨(mem_mraReducedBasisSet_iff dimRot).mpr fun _ _ h ↦ ?_, by simp⟩, by simp⟩
      obtain ⟨ha, hk⟩ := Prod.mk.inj h
      have hva : mraVertexOfVar (mraVarEquiv dimRot n (v, b)) = v :=
        congrArg Prod.fst ((mraVarEquiv dimRot n).left_inv (v, b))
      have ha' := Option.some.inj ha
      have hk' := Option.some.inj hk
      rw [← ha', ← hk']
      change mraVertexOfVar (mraVarEquiv dimRot n (v, b)) ∈ mraActiveDepthVertices G edges k ζ
      rw [hva]
      exact hv
  have hinj2b : Function.Injective (fun p : (k : Fin N) × (Fin n × Fin dimRot) ↦
      (some (mraVarEquiv dimRot n p.2), some p.1)) := fun p₁ p₂ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hk : p₁.1 = p₂.1 := Option.some.inj h2
    have hv : p₁.2 = p₂.2 := (mraVarEquiv dimRot n).injective (Option.some.inj h1)
    rcases p₁; rcases p₂; simp only at hk hv; subst hk; subst hv; rfl
  have h2bc : (T'.filter fun u ↦ ¬u.1.isNone).card =
      ∑ k : Fin N, dimRot * (mraActiveDepthVertices G edges k ζ).card := by
    rw [h2b, Finset.card_image_of_injective _ hinj2b, Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [hpart, h1c, h2, h2ac, h2bc]; ring

/-- Two-sided cardinality bounds `1 + 2 n + 5 N ≤ n₁ ≤ 1 + 2 n + N (1 + 2 |V_Z|)` (`eq. (A19)`) for
2D graph-reduced MRA. -/
theorem card_mraReducedBasisSet_2D_bounds {n N : ℕ} {G : SimpleGraph (Fin n)}
    {edges : Fin N → Fin n × Fin n} (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2) (ζ : ℕ) :
    1 + 2 * n + 5 * N ≤ (mraReducedBasisSet 2 G edges ζ).card ∧
      (mraReducedBasisSet 2 G edges ζ).card ≤
        1 + 2 * n + N * (1 + 2 * (mraCorruptedVertices edges).card) := by
  rw [card_mraReducedBasisSet]
  have hlo : 4 * N ≤ ∑ k : Fin N, 2 * (mraActiveDepthVertices G edges k ζ).card := by
    calc 4 * N = ∑ _k : Fin N, 2 * 2 := by simp [mul_comm]
      _ ≤ ∑ k : Fin N, 2 * (mraActiveDepthVertices G edges k ζ).card :=
        Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left 2
          (two_le_card_mraActiveDepthVertices (hE k) ζ)
  have hhi : (∑ k : Fin N, 2 * (mraActiveDepthVertices G edges k ζ).card) ≤
      N * (2 * (mraCorruptedVertices edges).card) := by
    calc (∑ k : Fin N, 2 * (mraActiveDepthVertices G edges k ζ).card)
        ≤ ∑ _k : Fin N, 2 * (mraCorruptedVertices edges).card :=
          Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left 2
            (card_mraActiveDepthVertices_le G edges k ζ)
      _ = N * (2 * (mraCorruptedVertices edges).card) := by simp
  refine ⟨by omega, ?_⟩
  calc 1 + 2 * n + N + ∑ k : Fin N, 2 * (mraActiveDepthVertices G edges k ζ).card
      ≤ 1 + 2 * n + N + N * (2 * (mraCorruptedVertices edges).card) := Nat.add_le_add_left hhi _
    _ = 1 + 2 * n + N * (1 + 2 * (mraCorruptedVertices edges).card) := by ring

/-- Exact depth-`0` basis size `1 + 2 n + 5 N` for 2D MRA (recovering Lajoie et al.). -/
theorem card_mraReducedBasisSet_zero_2D {n N : ℕ} {G : SimpleGraph (Fin n)}
    {edges : Fin N → Fin n × Fin n} (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2) :
    (mraReducedBasisSet 2 G edges 0).card = 1 + 2 * n + 5 * N := by
  rw [card_mraReducedBasisSet]
  have hcard : ∀ k : Fin N, (mraActiveDepthVertices G edges k 0).card = 2 := fun k ↦ by
    rw [mraActiveDepthVertices_zero, Finset.card_pair (G.ne_of_adj (hE k))]
  simp_rw [hcard]; simp; ring

/-- Two-sided cardinality bounds `1 + 9 n + 19 N ≤ n₁ ≤ 1 + 9 n + N (1 + 9 |V_Z|)` for 3D
graph-reduced MRA. -/
theorem card_mraReducedBasisSet_3D_bounds {n N : ℕ} {G : SimpleGraph (Fin n)}
    {edges : Fin N → Fin n × Fin n} (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2) (ζ : ℕ) :
    1 + 9 * n + 19 * N ≤ (mraReducedBasisSet 9 G edges ζ).card ∧
      (mraReducedBasisSet 9 G edges ζ).card ≤
        1 + 9 * n + N * (1 + 9 * (mraCorruptedVertices edges).card) := by
  rw [card_mraReducedBasisSet]
  have hlo : 18 * N ≤ ∑ k : Fin N, 9 * (mraActiveDepthVertices G edges k ζ).card := by
    calc 18 * N = ∑ _k : Fin N, 9 * 2 := by simp [mul_comm]
      _ ≤ ∑ k : Fin N, 9 * (mraActiveDepthVertices G edges k ζ).card :=
        Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left 9
          (two_le_card_mraActiveDepthVertices (hE k) ζ)
  have hhi : (∑ k : Fin N, 9 * (mraActiveDepthVertices G edges k ζ).card) ≤
      N * (9 * (mraCorruptedVertices edges).card) := by
    calc (∑ k : Fin N, 9 * (mraActiveDepthVertices G edges k ζ).card)
        ≤ ∑ _k : Fin N, 9 * (mraCorruptedVertices edges).card :=
          Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left 9
            (card_mraActiveDepthVertices_le G edges k ζ)
      _ = N * (9 * (mraCorruptedVertices edges).card) := by simp
  refine ⟨by omega, ?_⟩
  calc 1 + 9 * n + N + ∑ k : Fin N, 9 * (mraActiveDepthVertices G edges k ζ).card
      ≤ 1 + 9 * n + N + N * (9 * (mraCorruptedVertices edges).card) := Nat.add_le_add_left hhi _
    _ = 1 + 9 * n + N * (1 + 9 * (mraCorruptedVertices edges).card) := by ring

/-- Exact depth-`0` basis size `1 + 9 n + 19 N` for 3D MRA. -/
theorem card_mraReducedBasisSet_zero_3D {n N : ℕ} {G : SimpleGraph (Fin n)}
    {edges : Fin N → Fin n × Fin n} (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2) :
    (mraReducedBasisSet 9 G edges 0).card = 1 + 9 * n + 19 * N := by
  rw [card_mraReducedBasisSet]
  have hcard : ∀ k : Fin N, (mraActiveDepthVertices G edges k 0).card = 2 := fun k ↦ by
    rw [mraActiveDepthVertices_zero, Finset.card_pair (G.ne_of_adj (hE k))]
  simp_rw [hcard]; simp; ring

/-- When `G` is connected, `mraCorruptedVertices edges = Finset.univ`, and `n - 1 ≤ ζ`, the
graph-reduced basis recovers the full `SparseBasisIdx (dimRot * n) N`. -/
theorem mraReducedBasisSet_eq_univ_of_connected (dimRot : ℕ) {n N : ℕ} {G : SimpleGraph (Fin n)}
    (hConn : G.Connected) {edges : Fin N → Fin n × Fin n}
    (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hVZ : mraCorruptedVertices edges = Finset.univ) {ζ : ℕ} (hζ : n - 1 ≤ ζ) :
    mraReducedBasisSet dimRot G edges ζ = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro u; rw [mem_mraReducedBasisSet_iff]
  intro a k _
  rw [mem_mraActiveDepthVertices_iff, mraDepthNeighbors_eq_univ_of_connected hConn (hE k) hζ, hVZ]
  exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩

end MRAGraphNeighborhoods

/-! ### Support Extraction and Graph-Reduced 2D/3D MRA Semidefinite Relaxations -/

section MRASubBasisReduction

private lemma support_C_mul_subset_mra {σ : Type*} (c : ℝ)
    (p : MvPolynomial σ ℝ) : (MvPolynomial.C c * p).support ⊆ p.support := by
  rw [MvPolynomial.C_mul']; exact MvPolynomial.support_smul

private lemma support_sub_subset_mra {σ : Type*} [DecidableEq σ] (p q : MvPolynomial σ ℝ) :
    (p - q).support ⊆ p.support ∪ q.support := by
  have hsub : p - q = p + (-1 : ℝ) • q := by rw [neg_one_smul, sub_eq_add_neg]
  exact hsub ▸ Finset.Subset.trans MvPolynomial.support_add
    (Finset.union_subset_union_right MvPolynomial.support_smul)

private lemma eval_aeval_mvPoly {σ : Type*} (f : σ → MvPolynomial σ ℝ) (q : MvPolynomial σ ℝ)
    (x : σ → ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval f q) =
      MvPolynomial.eval (fun a ↦ MvPolynomial.eval x (f a)) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p a hp => simp [map_mul, hp]

/-- Semantic variable-support extraction over `ℝ`: if `eval x p = eval (fun a ↦ if a ∈ S then x a
else 0) p` for every `x`, then every variable appearing in any monomial of `p.support` lies in
`S`. -/
theorem support_vars_subset_of_eval_ite {σ : Type*} [DecidableEq σ] (S : Finset σ)
    (p : MvPolynomial σ ℝ)
    (heval : ∀ x : σ → ℝ, MvPolynomial.eval x p =
      MvPolynomial.eval (fun a ↦ if a ∈ S then x a else 0) p) :
    ∀ γ ∈ p.support, ∀ a : σ, γ a ≠ 0 → a ∈ S := by
  let f : σ → MvPolynomial σ ℝ := fun a ↦ if a ∈ S then MvPolynomial.X a else 0
  have hp_eq : p = MvPolynomial.aeval f p := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [eval_aeval_mvPoly, heval x]
    refine congrArg (fun g ↦ MvPolynomial.eval g p) (funext fun a ↦ ?_)
    dsimp only [f]; split_ifs <;> simp
  have haeval_mon (γ : σ →₀ ℕ) (c : ℝ) :
      MvPolynomial.aeval f (MvPolynomial.monomial γ c) =
        if ∀ a ∈ γ.support, a ∈ S then MvPolynomial.monomial γ c else 0 := by
    rw [MvPolynomial.aeval_monomial]
    change MvPolynomial.C c * ∏ a ∈ γ.support, (f a) ^ (γ a) = _
    split_ifs with hS
    · have hprod : ∏ a ∈ γ.support, (f a) ^ (γ a) = MvPolynomial.monomial γ 1 := by
        calc ∏ a ∈ γ.support, (f a) ^ (γ a)
            = ∏ a ∈ γ.support, (MvPolynomial.X a : MvPolynomial σ ℝ) ^ (γ a) :=
              Finset.prod_congr rfl fun a ha ↦ by simp [f, hS a ha]
          _ = MvPolynomial.monomial γ 1 := MvPolynomial.prod_X_pow_eq_monomial
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
    · push Not at hS; obtain ⟨a, ha, hna⟩ := hS
      have h0 : (f a) ^ (γ a) = 0 := by
        simp [f, hna, zero_pow (Finsupp.mem_support_iff.mp ha)]
      rw [Finset.prod_eq_zero ha h0, mul_zero]
  have hp_sum : p = ∑ γ ∈ p.support,
      if ∀ a ∈ γ.support, a ∈ S then MvPolynomial.monomial γ (p.coeff γ) else 0 := by
    conv_lhs => rw [hp_eq, p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ haeval_mon γ (p.coeff γ)
  intro δ hδ a ha
  rw [hp_sum] at hδ
  obtain ⟨γ, _, hδγ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hδ)
  split_ifs at hδγ with hS
  · have hdeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hδγ)
    subst hdeq
    exact hS a (Finsupp.mem_support_iff.mpr ha)
  · simp at hδγ

private lemma mra_mul_X_inr_subset {dimRot n N : ℕ} (G : SimpleGraph (Fin n))
    (edges : Fin N → Fin n × Fin n) (ζ : ℕ) (k : Fin N)
    {q : MvPolynomial (Fin (dimRot * n)) ℝ} (hq_deg : q.totalDegree ≤ 2)
    (hq_vars : ∀ γ ∈ q.support, ∀ a : Fin (dimRot * n), γ a ≠ 0 →
      mraVertexOfVar a ∈ mraActiveDepthVertices G edges k ζ) :
    (MvPolynomial.X (Sum.inr k) * MvPolynomial.rename Sum.inl q).support ⊆
      subBasisMomentMonomials (mraReducedBasisSet dimRot G edges ζ) := by
  intro β hβ
  have hβ' : β ∈ (MvPolynomial.rename Sum.inl q *
      MvPolynomial.monomial (Finsupp.single (Sum.inr k) 1) 1).support := by
    simpa [mul_comm, MvPolynomial.X] using hβ
  have hne := MvPolynomial.mem_support_iff.mp hβ'
  rw [MvPolynomial.coeff_mul_monomial'] at hne
  split_ifs at hne with hle
  · rw [mul_one] at hne
    have hδ := MvPolynomial.mem_support_iff.mpr hne
    rw [MvPolynomial.support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hδ
    obtain ⟨γ, hγ, hγeq⟩ := hδ
    have hβ_eq : β = Finsupp.mapDomain Sum.inl γ + Finsupp.single (Sum.inr k) 1 := by
      rw [hγeq, tsub_add_cancel_of_le hle]
    have hdeg : (∑ a : Fin (dimRot * n), γ a) ≤ 2 := by
      have ht : γ.degree ≤ 2 := (MvPolynomial.le_totalDegree hγ).trans hq_deg
      change ∑ a ∈ γ.support, γ a ≤ 2 at ht
      rwa [Finset.sum_subset (Finset.subset_univ γ.support)
        fun _ _ hs ↦ Finsupp.notMem_support_iff.mp hs] at ht
    have hmem : (Finsupp.mapDomain Sum.inl γ : (Fin (dimRot * n) ⊕ Fin N) →₀ ℕ) ∈
        sparseMomentMonomials (dimRot * n) N := by
      rw [mem_sparseMomentMonomials_iff]
      exact ⟨by simp [Finsupp.mapDomain_apply' Set.univ γ (Set.subset_univ _)
          Sum.inl_injective.injOn, hdeg],
        by simp [Finsupp.mapDomain_of_notMem_range]⟩
    rw [sparseMomentMonomials_def, Finset.mem_image] at hmem
    obtain ⟨⟨u, w⟩, _, huw⟩ := hmem
    have hγ_pair : ∃ ox₁ ox₂ : Option (Fin (dimRot * n)),
        (∀ a, γ a = Option.elim ox₁ 0 (fun b ↦ Finsupp.single b 1 a) +
          Option.elim ox₂ 0 (fun b ↦ Finsupp.single b 1 a)) ∧
        (∀ a, ox₁ = some a → γ a ≠ 0) ∧ (∀ a, ox₂ = some a → γ a ≠ 0) := by
      refine ⟨u.1, w.1, fun a ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩ <;>
        have ha' := congrArg (fun f : (Fin (dimRot * n) ⊕ Fin N) →₀ ℕ ↦ f (Sum.inl a)) huw <;>
        simp only [Finsupp.add_apply, sparseBasisMonomial_def, Finsupp.mapDomain_apply' Set.univ γ
          (Set.subset_univ _) Sum.inl_injective.injOn (Set.mem_univ a)] at ha'
      · rw [← ha']; rcases u.1 with _ | b₁ <;> rcases w.1 with _ | b₂ <;> rcases u.2 with _ | _ <;>
          rcases w.2 with _ | _ <;> simp [Finsupp.single_apply]
      · rw [ha] at ha'; rcases w.1 with _ | b₂ <;> rcases u.2 with _ | _ <;>
          rcases w.2 with _ | _ <;> simp at ha' <;> omega
      · rw [ha] at ha'; rcases u.1 with _ | b₁ <;> rcases u.2 with _ | _ <;>
          rcases w.2 with _ | _ <;> simp at ha' <;> omega
    obtain ⟨ox₁, ox₂, hox, hnz₁, hnz₂⟩ := hγ_pair
    let u₁ : SparseBasisIdx (dimRot * n) N := (ox₁, some k)
    let u₂ : SparseBasisIdx (dimRot * n) N := (ox₂, none)
    have hu₁ : u₁ ∈ mraReducedBasisSet dimRot G edges ζ := by
      rw [mem_mraReducedBasisSet_iff]; intro a k' heq'; obtain ⟨ha, hk⟩ := Prod.mk.inj heq'
      have hkk : k = k' := Option.some.inj hk; subst hkk
      exact hq_vars γ hγ a (hnz₁ a ha)
    have hu₂ : u₂ ∈ mraReducedBasisSet dimRot G edges ζ := by simp [u₂]
    convert add_sparseBasisMonomial_mem_subBasis hu₁ hu₂ using 1
    rw [hβ_eq]; ext s; rcases s with a | i
    · rw [Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.mapDomain_apply' Set.univ γ (Set.subset_univ _) Sum.inl_injective.injOn
          (Set.mem_univ a),
        Finsupp.single_apply, hox a]
      rcases ox₁ with _ | b₁ <;> rcases ox₂ with _ | b₂ <;>
        simp [u₁, u₂, sparseBasisMonomial_def, Finsupp.single_apply]
    · rcases ox₁ with _ | b₁ <;> rcases ox₂ with _ | b₂ <;>
        simp [u₁, u₂, sparseBasisMonomial_def, Finsupp.mapDomain_of_notMem_range]
  · exact absurd rfl hne

private lemma mra2DEdgeSqPoly_vars_subset {n : ℕ}
    (e : Fin n × Fin n × Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ γ ∈ (mra2DEdgeSqPoly e).support, ∀ a : Fin (2 * n), γ a ≠ 0 →
      mraVertexOfVar a = e.1 ∨ mraVertexOfVar a = e.2.1 := by
  let S : Finset (Fin (2 * n)) := Finset.univ.filter fun a ↦
    mraVertexOfVar a = e.1 ∨ mraVertexOfVar a = e.2.1
  have hev : ∀ x : Fin (2 * n) → ℝ,
      MvPolynomial.eval x (mra2DEdgeSqPoly e) =
        MvPolynomial.eval (fun a ↦ if a ∈ S then x a else 0) (mra2DEdgeSqPoly e) := fun x ↦ by
    simp only [eval_mra2DEdgeSqPoly, mra2DRot_apply]
    have h1 : (fun j : Fin 2 ↦ x (mra2DVarIdx e.1 j)) =
        fun j : Fin 2 ↦ if mra2DVarIdx e.1 j ∈ S then x (mra2DVarIdx e.1 j) else 0 := by
      funext j; have hm : mra2DVarIdx e.1 j ∈ S := by simp [S]
      simp [hm]
    have h2 : (fun j : Fin 2 ↦ x (mra2DVarIdx e.2.1 j)) =
        fun j : Fin 2 ↦ if mra2DVarIdx e.2.1 j ∈ S then x (mra2DVarIdx e.2.1 j) else 0 := by
      funext j; have hm : mra2DVarIdx e.2.1 j ∈ S := by simp [S]
      simp [hm]
    rw [h1, h2]
  intro γ hγ a ha
  simpa [S] using support_vars_subset_of_eval_ite S (mra2DEdgeSqPoly e) hev γ hγ a ha

private lemma mra3DEdgeSqPoly_vars_subset {n : ℕ}
    (e : Fin n × Fin n × Matrix (Fin 3) (Fin 3) ℝ) :
    ∀ γ ∈ (mra3DEdgeSqPoly e).support, ∀ a : Fin (9 * n), γ a ≠ 0 →
      mraVertexOfVar a = e.1 ∨ mraVertexOfVar a = e.2.1 := by
  let S : Finset (Fin (9 * n)) := Finset.univ.filter fun a ↦
    mraVertexOfVar a = e.1 ∨ mraVertexOfVar a = e.2.1
  have hev : ∀ x : Fin (9 * n) → ℝ,
      MvPolynomial.eval x (mra3DEdgeSqPoly e) =
        MvPolynomial.eval (fun a ↦ if a ∈ S then x a else 0) (mra3DEdgeSqPoly e) := fun x ↦ by
    simp only [eval_mra3DEdgeSqPoly, mra3DRot_apply]
    have h1 : (fun j : Fin 9 ↦ x (mra3DVarIdx e.1 j)) =
        fun j : Fin 9 ↦ if mra3DVarIdx e.1 j ∈ S then x (mra3DVarIdx e.1 j) else 0 := by
      funext j; have hm : mra3DVarIdx e.1 j ∈ S := by simp [S]
      simp [hm]
    have h2 : (fun j : Fin 9 ↦ x (mra3DVarIdx e.2.1 j)) =
        fun j : Fin 9 ↦ if mra3DVarIdx e.2.1 j ∈ S then x (mra3DVarIdx e.2.1 j) else 0 := by
      funext j; have hm : mra3DVarIdx e.2.1 j ∈ S := by simp [S]
      simp [hm]
    rw [h1, h2]
  intro γ hγ a ha
  simpa [S] using support_vars_subset_of_eval_ite S (mra3DEdgeSqPoly e) hev γ hγ a ha

end MRASubBasisReduction

namespace PolyTLSProblem

/-- Graph-reduced multi-block SDP relaxation for `2D` or `3D` multiple rotation averaging at
neighborhood depth `ζ`. -/
noncomputable def mraReducedSsrSDP {dimRot n N lh : ℕ} (T : PolyTLSProblem (dimRot * n) N lh 0)
    (G : SimpleGraph (Fin n)) (edges : Fin N → Fin n × Fin n) (ζ : ℕ) :
    MultiBlockSDP (Option (Fin 0))
      (T.SubBasisBlockIdx (mraReducedBasisSet dimRot G edges ζ))
      (T.subBasisConstraintCount (mraReducedBasisSet dimRot G edges ζ)) :=
  T.subBasisSsrSDP (mraReducedBasisSet dimRot G edges ζ)
    (hasOrderOneBasis_mraReducedBasisSet dimRot G edges ζ)

/-- Definitional equality for `PolyTLSProblem.mraReducedSsrSDP`. -/
theorem mraReducedSsrSDP_def {dimRot n N lh : ℕ} (T : PolyTLSProblem (dimRot * n) N lh 0)
    (G : SimpleGraph (Fin n)) (edges : Fin N → Fin n × Fin n) (ζ : ℕ) :
    T.mraReducedSsrSDP G edges ζ = T.subBasisSsrSDP (mraReducedBasisSet dimRot G edges ζ)
      (hasOrderOneBasis_mraReducedBasisSet dimRot G edges ζ) := by rfl

/-- Graph-reduced rank-one lifting into `T.mraReducedSsrSDP G edges ζ`. -/
noncomputable def mraReducedSsrLift {dimRot n N lh : ℕ} (T : PolyTLSProblem (dimRot * n) N lh 0)
    (G : SimpleGraph (Fin n)) (edges : Fin N → Fin n × Fin n) (ζ : ℕ)
    (x : Fin (dimRot * n) → ℝ) (θ : Fin N → ℝ) :
    PiLp 2 fun b ↦
      Matrix.SymmFrobenius
        (T.SubBasisBlockIdx (mraReducedBasisSet dimRot G edges ζ) b) :=
  T.subBasisSsrLift (mraReducedBasisSet dimRot G edges ζ) x θ

/-- Definitional equality for `PolyTLSProblem.mraReducedSsrLift`. -/
theorem mraReducedSsrLift_def {dimRot n N lh : ℕ} (T : PolyTLSProblem (dimRot * n) N lh 0)
    (G : SimpleGraph (Fin n)) (edges : Fin N → Fin n × Fin n) (ζ : ℕ)
    (x : Fin (dimRot * n) → ℝ) (θ : Fin N → ℝ) :
    T.mraReducedSsrLift G edges ζ x θ =
      T.subBasisSsrLift (mraReducedBasisSet dimRot G edges ζ) x θ := by rfl

/-- For any quadratic-constrained problem and order-one sub-basis `BSub`, every equality
constraint has support inside `subBasisMomentMonomials BSub`. -/
theorem support_eqConstraint_subset_subBasis {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    {BSub : Finset (SparseBasisIdx d N)} (hB : HasOrderOneBasis BSub)
    (hQ : T.IsQuadraticConstrained) (k : Fin lh ⊕ Fin N) :
    (T.toSemialgebraicPOP.eqCon k).support ⊆ subBasisMomentMonomials BSub := by
  have hB' := hasOrderOneBasis_iff.mp hB
  have hQ' := T.isQuadraticConstrained_iff.mp hQ
  rcases k with i | i
  · rw [T.toSemialgebraicPOP_eqCon_inl]
    exact support_rename_inl_subset_subBasis hB (hQ'.2.2.1 i)
  · rw [T.toSemialgebraicPOP_eqCon_inr]
    refine Finset.Subset.trans (support_sub_subset_mra _ _) (Finset.union_subset ?_ ?_)
    · intro α hα; rw [MvPolynomial.X_pow_eq_monomial] at hα
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)]
      exact two_inr_mem_subBasisMomentMonomials hB i
    · intro α hα; rw [MvPolynomial.support_one, Finset.mem_singleton] at hα
      subst hα; exact zero_mem_subBasisMomentMonomials hB'.1

/-- For any quadratic-constrained problem and order-one sub-basis `BSub`, every inequality
constraint has support inside `subBasisMomentMonomials BSub`. -/
theorem support_ineqConstraint_subset_subBasis {d N lh lg : ℕ} (T : PolyTLSProblem d N lh lg)
    {BSub : Finset (SparseBasisIdx d N)} (hB : HasOrderOneBasis BSub)
    (hQ : T.IsQuadraticConstrained) (j : Fin lg) :
    (T.toSemialgebraicPOP.ineqCon j).support ⊆ subBasisMomentMonomials BSub := by
  have hQ' := T.isQuadraticConstrained_iff.mp hQ
  rw [T.toSemialgebraicPOP_ineqCon]
  exact support_rename_inl_subset_subBasis hB (hQ'.2.2.2 j)

private theorem support_obj_subset_mra_general {dimRot n N lh : ℕ}
    (T : PolyTLSProblem (dimRot * n) N lh 0) (G : SimpleGraph (Fin n))
    (edges : Fin N → Fin n × Fin n) (ζ : ℕ) (hQ : T.IsQuadraticConstrained)
    (hVars : ∀ k : Fin N, ∀ γ ∈ (T.resSq k).support, ∀ a : Fin (dimRot * n), γ a ≠ 0 →
      mraVertexOfVar a ∈ mraActiveDepthVertices G edges k ζ) :
    T.toSemialgebraicPOP.obj.support ⊆
      subBasisMomentMonomials (mraReducedBasisSet dimRot G edges ζ) := by
  let BSub := mraReducedBasisSet dimRot G edges ζ
  have hB : HasOrderOneBasis BSub := hasOrderOneBasis_mraReducedBasisSet dimRot G edges ζ
  have hB' := hasOrderOneBasis_iff.mp hB
  have hQ' := T.isQuadraticConstrained_iff.mp hQ
  rw [T.toSemialgebraicPOP_def]
  refine Finset.Subset.trans MvPolynomial.support_add
    (Finset.union_subset ?_ (support_rename_inl_subset_subBasis hB hQ'.2.1))
  refine Finset.Subset.trans MvPolynomial.support_sum (Finset.biUnion_subset.mpr fun k _ ↦ ?_)
  refine Finset.Subset.trans MvPolynomial.support_add (Finset.union_subset ?_ ?_)
  · let r : MvPolynomial (Fin (dimRot * n) ⊕ Fin N) ℝ :=
      MvPolynomial.C (((T.beta k) ^ 2)⁻¹) * MvPolynomial.rename Sum.inl (T.resSq k)
    have hr_sub : r.support ⊆ (MvPolynomial.rename Sum.inl (T.resSq k)).support :=
      support_C_mul_subset_mra _ _
    have hrew : MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X (Sum.inr k)) * r =
        MvPolynomial.C (1 / 2 : ℝ) * (r + MvPolynomial.X (Sum.inr k) * r) := by ring
    rw [hrew]
    refine Finset.Subset.trans (support_C_mul_subset_mra _ _)
      (Finset.Subset.trans MvPolynomial.support_add (Finset.union_subset ?_ ?_))
    · exact hr_sub.trans (support_rename_inl_subset_subBasis hB (hQ'.1 k))
    · have hmul_sub : (MvPolynomial.X (Sum.inr k) * r).support ⊆
          (MvPolynomial.X (Sum.inr k) * MvPolynomial.rename Sum.inl (T.resSq k)).support := by
        intro β hβ
        have hrew2 : MvPolynomial.X (Sum.inr k) * r =
            MvPolynomial.C (((T.beta k) ^ 2)⁻¹) *
              (MvPolynomial.X (Sum.inr k) * MvPolynomial.rename Sum.inl (T.resSq k)) := by
          dsimp only [r]; ring
        rw [hrew2] at hβ
        exact support_C_mul_subset_mra _ _ hβ
      exact hmul_sub.trans (mra_mul_X_inr_subset G edges ζ k (hQ'.1 k) (hVars k))
  · refine Finset.Subset.trans (support_C_mul_subset_mra _ _)
      (Finset.Subset.trans (support_sub_subset_mra _ _) (Finset.union_subset ?_ ?_))
    · intro α hα; rw [MvPolynomial.support_one, Finset.mem_singleton] at hα
      subst hα; exact zero_mem_subBasisMomentMonomials hB'.1
    · intro α hα; rw [MvPolynomial.support_X, Finset.mem_singleton] at hα
      subst hα; exact single_inr_mem_subBasisMomentMonomials hB k

end PolyTLSProblem

private lemma adj_meas_of_hEdges {n N : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    {edges : Fin N → Fin n × Fin n} {meas : Fin N → Fin n × Fin n × α}
    (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1)) (k : Fin N) :
    G.Adj (meas k).1 (meas k).2.1 := by
  have hfst : (meas k).1 = (edges k).1 := congrArg Prod.fst (hEdges k).symm
  have hsnd : (meas k).2.1 = (edges k).2 := congrArg Prod.snd (hEdges k).symm
  rw [hfst, hsnd]; exact hE k

section MRA2DReduction
variable {n N M : ℕ} {G : SimpleGraph (Fin n)}
  (meas : Fin N → Fin n × Fin n × Matrix (Fin 2) (Fin 2) ℝ) (beta : Fin N → ℝ)
  (odom : Fin M → Fin n × Fin n × Matrix (Fin 2) (Fin 2) ℝ)
  {edges : Fin N → Fin n × Fin n}

private lemma multiRotAvg2D_vars_mem (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1)) (ζ : ℕ) (k : Fin N) :
    ∀ γ ∈ ((multiRotAvg2DTLS meas beta odom).resSq k).support,
      ∀ a : Fin (2 * n), γ a ≠ 0 →
        mraVertexOfVar a ∈ mraActiveDepthVertices G edges k ζ := by
  intro γ hγ a ha
  rw [multiRotAvg2DTLS_def] at hγ
  rcases mra2DEdgeSqPoly_vars_subset (meas k) γ hγ a ha with h1 | h2
  · have hfst : (meas k).1 = (edges k).1 := congrArg Prod.fst (hEdges k).symm
    rw [h1, hfst]; exact left_mem_mraActiveDepthVertices (hE k) ζ
  · have hsnd : (meas k).2.1 = (edges k).2 := congrArg Prod.snd (hEdges k).symm
    rw [h2, hsnd]; exact right_mem_mraActiveDepthVertices (hE k) ζ

/-- Every objective monomial of `multiRotAvg2DTLS` belongs to `subBasisMomentMonomials` of
`mraReducedBasisSet 2 G edges ζ`. -/
theorem support_obj_subset_mraReducedBasisSet_2D
    (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1)) (ζ : ℕ) :
    (multiRotAvg2DTLS meas beta odom).toSemialgebraicPOP.obj.support ⊆
      subBasisMomentMonomials (mraReducedBasisSet 2 G edges ζ) := by
  have hQ := (multiRotAvg2D_expressible_and_archimedean meas beta odom G
    (adj_meas_of_hEdges hE hEdges)).2.2.2.1
  exact PolyTLSProblem.support_obj_subset_mra_general _ G edges ζ hQ
    (multiRotAvg2D_vars_mem meas beta odom hE hEdges ζ)

/-- Graph-reduced 2D MRA lower bound: `mraReducedSsrSDP` lower-bounds `popInf` for all `ζ : ℕ`. -/
theorem mraReducedSsrSDP_2D_primalOptVal_le_optVal
    (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1)) (ζ : ℕ) :
    ((multiRotAvg2DTLS meas beta odom).mraReducedSsrSDP G edges ζ).primalOptVal ≤
      (multiRotAvg2DTLS meas beta odom).toSemialgebraicPOP.popInf := by
  have hQ := (multiRotAvg2D_expressible_and_archimedean meas beta odom G
    (adj_meas_of_hEdges hE hEdges)).2.2.2.1
  exact (multiRotAvg2DTLS meas beta odom).subBasisSsrSDP_primalOptVal_le_optVal
    (hasOrderOneBasis_mraReducedBasisSet 2 G edges ζ) hQ
    (support_obj_subset_mraReducedBasisSet_2D meas beta odom hE hEdges ζ)

/-- Hierarchy bound for 2D MRA: `mraReducedSsrSDP` lower-bounds full `(SSR)` `ssrSDP.primalOptVal`.
-/
theorem mraReducedSsrSDP_2D_primalOptVal_le_ssrSDP
    (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1)) (ζ : ℕ) :
    ((multiRotAvg2DTLS meas beta odom).mraReducedSsrSDP G edges ζ).primalOptVal ≤
      (multiRotAvg2DTLS meas beta odom).ssrSDP.primalOptVal := by
  have hQ := (multiRotAvg2D_expressible_and_archimedean meas beta odom G
    (adj_meas_of_hEdges hE hEdges)).2.2.2.1
  exact (multiRotAvg2DTLS meas beta odom).subBasisSsrSDP_primalOptVal_le_ssrSDP_primalOptVal
    (hasOrderOneBasis_mraReducedBasisSet 2 G edges ζ) hQ
    (support_obj_subset_mraReducedBasisSet_2D meas beta odom hE hEdges ζ)

/-- Depth monotonicity of 2D graph-reduced MRA relaxations (`ζ₁ ≤ ζ₂`). -/
theorem mraReducedSsrSDP_2D_primalOptVal_mono
    (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1)) {ζ₁ ζ₂ : ℕ} (hζ : ζ₁ ≤ ζ₂) :
    ((multiRotAvg2DTLS meas beta odom).mraReducedSsrSDP G edges ζ₁).primalOptVal ≤
      ((multiRotAvg2DTLS meas beta odom).mraReducedSsrSDP G edges ζ₂).primalOptVal := by
  have hQ := (multiRotAvg2D_expressible_and_archimedean meas beta odom G
    (adj_meas_of_hEdges hE hEdges)).2.2.2.1
  exact (multiRotAvg2DTLS meas beta odom).subBasisSsrSDP_primalOptVal_mono
    (hasOrderOneBasis_mraReducedBasisSet 2 G edges ζ₁)
    (hasOrderOneBasis_mraReducedBasisSet 2 G edges ζ₂)
    (mraReducedBasisSet_mono 2 hE hζ) hQ
    (support_obj_subset_mraReducedBasisSet_2D meas beta odom hE hEdges ζ₁)

/-- Connectedness equivalence for 2D MRA: when `G` is connected, `mraCorruptedVertices edges =
Finset.univ`, and `n - 1 ≤ ζ`, `mraReducedSsrSDP` has the same optimal value as full `(SSR)`. -/
theorem mraReducedSsrSDP_2D_primalOptVal_eq_ssrSDP_of_connected
    (hConn : G.Connected) (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1))
    (hVZ : mraCorruptedVertices edges = Finset.univ) {ζ : ℕ} (hζ : n - 1 ≤ ζ) :
    ((multiRotAvg2DTLS meas beta odom).mraReducedSsrSDP G edges ζ).primalOptVal =
      (multiRotAvg2DTLS meas beta odom).ssrSDP.primalOptVal :=
  le_antisymm (mraReducedSsrSDP_2D_primalOptVal_le_ssrSDP meas beta odom hE hEdges ζ)
    ((multiRotAvg2DTLS meas beta odom).ssrSDP_primalOptVal_le_subBasisSsrSDP_of_eq_univ
      (hasOrderOneBasis_mraReducedBasisSet 2 G edges ζ)
      (mraReducedBasisSet_eq_univ_of_connected 2 hConn hE hVZ hζ))

/-- Rank-one optimality certificate for 2D graph-reduced MRA (`mraReducedSsrSDP`). -/
theorem mraReducedSsrSDP_2D_optimality_certificate
    (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1)) (ζ : ℕ)
    {XStar : PiLp 2 fun b ↦ Matrix.SymmFrobenius
      ((multiRotAvg2DTLS meas beta odom).SubBasisBlockIdx (mraReducedBasisSet 2 G edges ζ) b)}
    (hOpt : ((multiRotAvg2DTLS meas beta odom).mraReducedSsrSDP G edges ζ).IsPrimalOptimal XStar)
    (hr : (XStar.ofLp none).toMatrix.rank = 1) :
    ((multiRotAvg2DTLS meas beta odom).mraReducedSsrSDP G edges ζ).primalOptVal =
        (multiRotAvg2DTLS meas beta odom).toSemialgebraicPOP.popInf ∧
      ∃ p : (Fin (2 * n) → ℝ) × (Fin N → ℝ),
        (multiRotAvg2DTLS meas beta odom).toSemialgebraicPOP.IsGlobalMinimizer
          (Sum.elim p.1 p.2) ∧
        XStar = (multiRotAvg2DTLS meas beta odom).mraReducedSsrLift G edges ζ p.1 p.2 := by
  have hQ := (multiRotAvg2D_expressible_and_archimedean meas beta odom G
    (adj_meas_of_hEdges hE hEdges)).2.2.2.1
  have hB := hasOrderOneBasis_mraReducedBasisSet 2 G edges ζ
  exact (multiRotAvg2DTLS meas beta odom).subBasisSsrSDP_optimality_certificate hB hQ
    (support_obj_subset_mraReducedBasisSet_2D meas beta odom hE hEdges ζ)
    (fun k ↦ (multiRotAvg2DTLS meas beta odom).support_eqConstraint_subset_subBasis hB hQ k)
    (fun j ↦ Fin.elim0 j) hOpt hr

end MRA2DReduction

section MRA3DReduction
variable {n N M : ℕ} {G : SimpleGraph (Fin n)}
  (meas : Fin N → Fin n × Fin n × Matrix (Fin 3) (Fin 3) ℝ) (beta : Fin N → ℝ)
  (odom : Fin M → Fin n × Fin n × Matrix (Fin 3) (Fin 3) ℝ)
  {edges : Fin N → Fin n × Fin n}

private lemma multiRotAvg3D_vars_mem (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1)) (ζ : ℕ) (k : Fin N) :
    ∀ γ ∈ ((multiRotAvg3DTLS meas beta odom).resSq k).support,
      ∀ a : Fin (9 * n), γ a ≠ 0 →
        mraVertexOfVar a ∈ mraActiveDepthVertices G edges k ζ := by
  intro γ hγ a ha
  rw [multiRotAvg3DTLS_def] at hγ
  rcases mra3DEdgeSqPoly_vars_subset (meas k) γ hγ a ha with h1 | h2
  · have hfst : (meas k).1 = (edges k).1 := congrArg Prod.fst (hEdges k).symm
    rw [h1, hfst]; exact left_mem_mraActiveDepthVertices (hE k) ζ
  · have hsnd : (meas k).2.1 = (edges k).2 := congrArg Prod.snd (hEdges k).symm
    rw [h2, hsnd]; exact right_mem_mraActiveDepthVertices (hE k) ζ

/-- Every objective monomial of `multiRotAvg3DTLS` belongs to `subBasisMomentMonomials` of
`mraReducedBasisSet 9 G edges ζ`. -/
theorem support_obj_subset_mraReducedBasisSet_3D
    (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1)) (ζ : ℕ) :
    (multiRotAvg3DTLS meas beta odom).toSemialgebraicPOP.obj.support ⊆
      subBasisMomentMonomials (mraReducedBasisSet 9 G edges ζ) := by
  have hQ := (multiRotAvg3D_expressible_and_archimedean meas beta odom G
    (adj_meas_of_hEdges hE hEdges)).2.2.2.1
  exact PolyTLSProblem.support_obj_subset_mra_general _ G edges ζ hQ
    (multiRotAvg3D_vars_mem meas beta odom hE hEdges ζ)

/-- Graph-reduced 3D MRA lower bound: `mraReducedSsrSDP` lower-bounds `popInf` for all `ζ : ℕ`. -/
theorem mraReducedSsrSDP_3D_primalOptVal_le_optVal
    (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1)) (ζ : ℕ) :
    ((multiRotAvg3DTLS meas beta odom).mraReducedSsrSDP G edges ζ).primalOptVal ≤
      (multiRotAvg3DTLS meas beta odom).toSemialgebraicPOP.popInf := by
  have hQ := (multiRotAvg3D_expressible_and_archimedean meas beta odom G
    (adj_meas_of_hEdges hE hEdges)).2.2.2.1
  exact (multiRotAvg3DTLS meas beta odom).subBasisSsrSDP_primalOptVal_le_optVal
    (hasOrderOneBasis_mraReducedBasisSet 9 G edges ζ) hQ
    (support_obj_subset_mraReducedBasisSet_3D meas beta odom hE hEdges ζ)

/-- Hierarchy bound for 3D MRA: `mraReducedSsrSDP` lower-bounds full `(SSR)` `ssrSDP.primalOptVal`.
-/
theorem mraReducedSsrSDP_3D_primalOptVal_le_ssrSDP
    (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1)) (ζ : ℕ) :
    ((multiRotAvg3DTLS meas beta odom).mraReducedSsrSDP G edges ζ).primalOptVal ≤
      (multiRotAvg3DTLS meas beta odom).ssrSDP.primalOptVal := by
  have hQ := (multiRotAvg3D_expressible_and_archimedean meas beta odom G
    (adj_meas_of_hEdges hE hEdges)).2.2.2.1
  exact (multiRotAvg3DTLS meas beta odom).subBasisSsrSDP_primalOptVal_le_ssrSDP_primalOptVal
    (hasOrderOneBasis_mraReducedBasisSet 9 G edges ζ) hQ
    (support_obj_subset_mraReducedBasisSet_3D meas beta odom hE hEdges ζ)

/-- Depth monotonicity of 3D graph-reduced MRA relaxations (`ζ₁ ≤ ζ₂`). -/
theorem mraReducedSsrSDP_3D_primalOptVal_mono
    (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1)) {ζ₁ ζ₂ : ℕ} (hζ : ζ₁ ≤ ζ₂) :
    ((multiRotAvg3DTLS meas beta odom).mraReducedSsrSDP G edges ζ₁).primalOptVal ≤
      ((multiRotAvg3DTLS meas beta odom).mraReducedSsrSDP G edges ζ₂).primalOptVal := by
  have hQ := (multiRotAvg3D_expressible_and_archimedean meas beta odom G
    (adj_meas_of_hEdges hE hEdges)).2.2.2.1
  exact (multiRotAvg3DTLS meas beta odom).subBasisSsrSDP_primalOptVal_mono
    (hasOrderOneBasis_mraReducedBasisSet 9 G edges ζ₁)
    (hasOrderOneBasis_mraReducedBasisSet 9 G edges ζ₂)
    (mraReducedBasisSet_mono 9 hE hζ) hQ
    (support_obj_subset_mraReducedBasisSet_3D meas beta odom hE hEdges ζ₁)

/-- Connectedness equivalence for 3D MRA: when `G` is connected, `mraCorruptedVertices edges =
Finset.univ`, and `n - 1 ≤ ζ`, `mraReducedSsrSDP` has the same optimal value as full `(SSR)`. -/
theorem mraReducedSsrSDP_3D_primalOptVal_eq_ssrSDP_of_connected
    (hConn : G.Connected) (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1))
    (hVZ : mraCorruptedVertices edges = Finset.univ) {ζ : ℕ} (hζ : n - 1 ≤ ζ) :
    ((multiRotAvg3DTLS meas beta odom).mraReducedSsrSDP G edges ζ).primalOptVal =
      (multiRotAvg3DTLS meas beta odom).ssrSDP.primalOptVal :=
  le_antisymm (mraReducedSsrSDP_3D_primalOptVal_le_ssrSDP meas beta odom hE hEdges ζ)
    ((multiRotAvg3DTLS meas beta odom).ssrSDP_primalOptVal_le_subBasisSsrSDP_of_eq_univ
      (hasOrderOneBasis_mraReducedBasisSet 9 G edges ζ)
      (mraReducedBasisSet_eq_univ_of_connected 9 hConn hE hVZ hζ))

/-- Rank-one optimality certificate for 3D graph-reduced MRA (`mraReducedSsrSDP`). -/
theorem mraReducedSsrSDP_3D_optimality_certificate
    (hE : ∀ k : Fin N, G.Adj (edges k).1 (edges k).2)
    (hEdges : ∀ k : Fin N, edges k = ((meas k).1, (meas k).2.1)) (ζ : ℕ)
    {XStar : PiLp 2 fun b ↦ Matrix.SymmFrobenius
      ((multiRotAvg3DTLS meas beta odom).SubBasisBlockIdx (mraReducedBasisSet 9 G edges ζ) b)}
    (hOpt : ((multiRotAvg3DTLS meas beta odom).mraReducedSsrSDP G edges ζ).IsPrimalOptimal XStar)
    (hr : (XStar.ofLp none).toMatrix.rank = 1) :
    ((multiRotAvg3DTLS meas beta odom).mraReducedSsrSDP G edges ζ).primalOptVal =
        (multiRotAvg3DTLS meas beta odom).toSemialgebraicPOP.popInf ∧
      ∃ p : (Fin (9 * n) → ℝ) × (Fin N → ℝ),
        (multiRotAvg3DTLS meas beta odom).toSemialgebraicPOP.IsGlobalMinimizer
          (Sum.elim p.1 p.2) ∧
        XStar = (multiRotAvg3DTLS meas beta odom).mraReducedSsrLift G edges ζ p.1 p.2 := by
  have hQ := (multiRotAvg3D_expressible_and_archimedean meas beta odom G
    (adj_meas_of_hEdges hE hEdges)).2.2.2.1
  have hB := hasOrderOneBasis_mraReducedBasisSet 9 G edges ζ
  exact (multiRotAvg3DTLS meas beta odom).subBasisSsrSDP_optimality_certificate hB hQ
    (support_obj_subset_mraReducedBasisSet_3D meas beta odom hE hEdges ζ)
    (fun k ↦ (multiRotAvg3DTLS meas beta odom).support_eqConstraint_subset_subBasis hB hQ k)
    (fun j ↦ Fin.elim0 j) hOpt hr

end MRA3DReduction

end Papers.arxiv_2109_03349
