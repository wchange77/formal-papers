module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Weighted Graph Laplacians, Algebraic Connectivity, and State-Dependent Communication Model

This module formalizes the graph-theoretic preliminaries, Laplacian spectral theory, spanning-tree
connectivity criterion, and state-dependent exponential communication model for multi-agent
networks from Section 2 (together with the spanning-tree connectivity remark in Section 1) of
Rajdeep Dutta and Daniel Pack, *"Role of Iso-connectivity Topologies in Multi-agent Interactions"*
(arXiv:1606.03641v1).

## Main declarations

- **Weighted graph degree, adjacency, and Laplacian matrices**:
  `degVec`, `degMatrix`, `adjMatrix`,
  `lapMatrix`, `lapMatrix_simpleGraphWeight`,
  `lapMatrix_mulVec_eq_formalLaplacian`,
  `lapMatrix_mulVec_eq_neg_graphLaplacian`,
  `isSymm_lapMatrix`, `isHermitian_lapMatrix`,
  `lapMatrix_mulVec_one`, `one_vecMul_lapMatrix`,
  `dotProduct_lapMatrix_mulVec_eq_half_sum`, `posSemidef_lapMatrix`,
  `lapMatrix_mulVec_eq_zero_iff_forall_reachable`,
  `lapMatrix_mulVec_eq_zero_iff_const_of_connected`,
  `eigenvalues₀_last_lapMatrix_eq_zero`,
  `eq_lapMatrix_iff_of_isSymm_of_mulVec_one`
  (building on `WeightedGraph.isGraphWeight_finite_iff` and `WeightedGraph.IsGraphWeight`).
- **Laplacian spectrum, algebraic connectivity, Fiedler vectors, and spanning trees**:
  `ascLapSpectrum`, `algebraicConnectivity`,
  `algebraicConnectivity_eq_ascLapSpectrum_one`,
  `algebraicConnectivity_nonneg`,
  `algebraicConnectivity_le_largestEigenvalue`,
  `algebraicConnectivity_simpleGraphWeight_eq`,
  `exists_fiedler_eigenvector`,
  `algebraicConnectivity_mul_dotProduct_le`,
  `isLeast_algebraicConnectivity`,
  `algebraicConnectivity_pos_iff_connected`,
  `algebraicConnectivity_pos_iff_exists_spanningTree`.
- **State-dependent exponential communication model**:
  `expCommWeight`, `strictAntiOn_expCommWeight`,
  `injOn_expCommWeight`, `stateAdjMatrix`,
  `isGraphWeight_stateAdjMatrix`, `stateLapMatrix`,
  `stateAdjMatrixDeriv`, `hasDerivAt_stateAdjMatrix_entry`,
  `hasDerivAt_stateLapMatrix`, concrete `Fin 2` witnesses in
  `EuclideanSpace ℝ (Fin 2)`, and `witnessDiscPos_ascLapSpectrum_zero_eq_one`.

## Source correspondence

Corresponds to `sijdm_rd.tex` (`arXiv:1606.03641v1`):
- Line 59 (Introduction) & line 131 (Section 2.1):
  `algebraicConnectivity_pos_iff_connected`,
  `algebraicConnectivity_pos_iff_exists_spanningTree`.
- Section 2.1, lines 77–80:
  `isSymm_lapMatrix`, `posSemidef_lapMatrix`,
  `eigenvalues₀_last_lapMatrix_eq_zero`, `ascLapSpectrum`,
  `algebraicConnectivity`, `exists_fiedler_eigenvector`.
- Eq. (1) (lines 83–86), Eq. (2) (lines 89–96), Eq. (3) (lines 98–106),
  degree display (lines 112–115), and Eq. (4) (lines 120–128):
  `degVec`, `degMatrix`, `adjMatrix`,
  `lapMatrix`, `expCommWeight`, `stateAdjMatrix`,
  `stateLapMatrix`, `hasDerivAt_stateAdjMatrix_entry`,
  `hasDerivAt_stateLapMatrix`.

## Formalization notes

- In `sijdm_rd.tex` line 79, the ascending Laplacian eigenvalues are written with a strict
  first inequality $\lambda_1 < \lambda_2 \le \dots \le \lambda_n$, which holds for connected
  graphs ($n \ge 2$) but fails for disconnected graphs where $\lambda_1 = \lambda_2 = 0$
  (`witnessDiscPos_ascLapSpectrum_zero_eq_one` and
  `ascLapSpectrum_mono`).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_1606_03641

open WeightedGraph

/-! ### 1. Weighted Graph Degree, Adjacency, and Laplacian Matrices -/

section WeightedMatrices

variable {V : Type*}

section AdjMatrix

variable [DecidableEq V]

/-- The weighted adjacency matrix $A(w)$ with zero diagonal and $(A(w))_{i,j} = w(i, j)$ for
$i \ne j$. -/
def adjMatrix (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else w i j

/-- Definitional unfolding of `adjMatrix`. -/
lemma adjMatrix_def (w : V → V → ℝ) :
    adjMatrix w = Matrix.of fun i j ↦ if i = j then 0 else w i j := rfl

@[simp, grind =] lemma adjMatrix_apply_self (w : V → V → ℝ) (i : V) :
    adjMatrix w i i = 0 := by simp [adjMatrix]

@[simp, grind =] lemma adjMatrix_apply_of_ne (w : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    adjMatrix w i j = w i j := by simp [adjMatrix, hij]

/-- When $w$ vanishes on the diagonal, `adjMatrix w` agrees directly with
`Matrix.of w`. -/
theorem adjMatrix_eq_of {w : V → V → ℝ} (hdiag : ∀ i, w i i = 0) :
    adjMatrix w = Matrix.of w := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hdiag]
  · simp [hij]

end AdjMatrix

section LapMatrix

variable [Fintype V] [DecidableEq V]

/-- The weighted vertex degree $d_i = \sum_{j \ne i} w(i, j)$ on a finite vertex set `V`. -/
noncomputable def degVec (w : V → V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, w i j

/-- Definitional unfolding of `degVec`. -/
lemma degVec_def (w : V → V → ℝ) :
    degVec w = fun i ↦ ∑ j ∈ Finset.univ.erase i, w i j := rfl

@[simp, grind =] lemma degVec_apply (w : V → V → ℝ) (i : V) :
    degVec w i = ∑ j ∈ Finset.univ.erase i, w i j := rfl

/-- When $w(i, i) = 0$, the off-diagonal degree sum `degVec w i` equals the full sum
$\sum_{j \in V} w(i, j)$. -/
theorem degVec_eq_sum_univ {w : V → V → ℝ} {i : V} (hii : w i i = 0) :
    degVec w i = ∑ j : V, w i j := by
  rw [degVec_apply, ← Finset.add_sum_erase Finset.univ (fun j ↦ w i j) (Finset.mem_univ i),
    hii, zero_add]

/-- The weighted degree matrix $D(w) = \mathrm{diag}(d_i)$. -/
noncomputable def degMatrix (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (degVec w)

/-- Definitional unfolding of `degMatrix`. -/
lemma degMatrix_def (w : V → V → ℝ) :
    degMatrix w = Matrix.diagonal (degVec w) := rfl

lemma degMatrix_apply_self_eq_degVec (w : V → V → ℝ) (i : V) :
    degMatrix w i i = degVec w i := by simp [degMatrix]

@[simp, grind =] lemma degMatrix_apply_self (w : V → V → ℝ) (i : V) :
    degMatrix w i i = ∑ j ∈ Finset.univ.erase i, w i j := by simp [degMatrix]

@[simp, grind =] lemma degMatrix_apply_of_ne (w : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    degMatrix w i j = 0 := by simp [degMatrix, hij]

/-- The weighted graph Laplacian matrix $L(w) = D(w) - A(w)$. -/
noncomputable def lapMatrix (w : V → V → ℝ) : Matrix V V ℝ :=
  degMatrix w - adjMatrix w

/-- Definitional unfolding of `lapMatrix`. -/
lemma lapMatrix_def (w : V → V → ℝ) :
    lapMatrix w = degMatrix w - adjMatrix w := rfl

/-- Decomposition of the weighted Laplacian matrix as $L(w) = D(w) - A(w)$. -/
theorem lapMatrix_eq_sub (w : V → V → ℝ) :
    lapMatrix w = degMatrix w - adjMatrix w := rfl

@[simp, grind =] lemma lapMatrix_apply_self (w : V → V → ℝ) (i : V) :
    lapMatrix w i i = ∑ j ∈ Finset.univ.erase i, w i j := by
  simp [lapMatrix]

@[simp, grind =] lemma lapMatrix_apply_of_ne (w : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    lapMatrix w i j = -w i j := by
  simp [lapMatrix, hij]

/-- Entrywise action of `lapMatrix w` on a vertex function `f : V → ℝ`:
$(L(w) f)_i = \sum_{j \in V} w(i, j) (f_i - f_j)$. -/
theorem lapMatrix_mulVec_apply (w : V → V → ℝ) (f : V → ℝ) (i : V) :
    (lapMatrix w *ᵥ f) i = ∑ j : V, w i j * (f i - f j) := by
  rw [Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ lapMatrix w i j * f j) (Finset.mem_univ i),
    lapMatrix_apply_self, Finset.sum_mul]
  have hoff : ∑ j ∈ Finset.univ.erase i, lapMatrix w i j * f j =
      -∑ j ∈ Finset.univ.erase i, w i j * f j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [lapMatrix_apply_of_ne w (Finset.ne_of_mem_erase hj).symm]; ring
  rw [hoff, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  have hterm : ∑ j ∈ Finset.univ.erase i, (w i j * f i - w i j * f j) =
      ∑ j ∈ Finset.univ.erase i, w i j * (f i - f j) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hterm, ← Finset.add_sum_erase Finset.univ (fun j ↦ w i j * (f i - f j))
    (Finset.mem_univ i), sub_self, mul_zero, zero_add]

/-- On a finite simple graph `G`, `lapMatrix (simpleGraphWeight G)` coincides with
`G.lapMatrix ℝ`. -/
theorem lapMatrix_simpleGraphWeight (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapMatrix (simpleGraphWeight G) = G.lapMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [lapMatrix_apply_self]
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte,
      sub_zero, SimpleGraph.degree, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    rw [← Finset.sum_subset (s₁ := G.neighborFinset i) (s₂ := Finset.univ.erase i)
      (f := fun k ↦ simpleGraphWeight G i k)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact simpleGraphWeight_of_adj ((G.mem_neighborFinset i k).mp hk)
    · intro k hk
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset i k).mp hk)).symm,
        Finset.mem_univ k⟩
    · intro k _ hk
      exact simpleGraphWeight_of_not_adj fun h ↦ hk ((G.mem_neighborFinset i k).mpr h)
  · rw [lapMatrix_apply_of_ne _ hij]
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply_ne _ hij, zero_sub, SimpleGraph.adjMatrix_apply]
    by_cases hadj : G.Adj i j
    · simp [hadj]
    · simp [hadj]

/-- On a finite vertex set, `lapMatrix w *ᵥ f` agrees with the formal graph
Laplacian `WeightedGraph.formalLaplacian w f`. -/
theorem lapMatrix_mulVec_eq_formalLaplacian (w : V → V → ℝ) (f : V → ℝ) :
    lapMatrix w *ᵥ f = formalLaplacian w f := by
  ext i
  rw [lapMatrix_mulVec_apply, formalLaplacian_def, tsum_fintype]

/-- On a finite vertex set, `lapMatrix w *ᵥ f` equals the negated PDE graph
Laplacian `-WeightedGraph.graphLaplacian w f`. -/
theorem lapMatrix_mulVec_eq_neg_graphLaplacian (w : V → V → ℝ) (f : V → ℝ) :
    lapMatrix w *ᵥ f = -graphLaplacian w f := by
  ext i
  rw [lapMatrix_mulVec_eq_formalLaplacian, Pi.neg_apply,
    graphLaplacian_eq_neg_formalLaplacian, neg_neg]

/-- For symmetric weights `w`, `lapMatrix w` is symmetric. -/
theorem isSymm_lapMatrix (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) :
    (lapMatrix w).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [lapMatrix_apply_of_ne w (Ne.symm hij), lapMatrix_apply_of_ne w hij, hw j i]

/-- For symmetric weights `w`, `lapMatrix w` is Hermitian. -/
theorem isHermitian_lapMatrix (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) :
    (lapMatrix w).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_lapMatrix w hw)

/-- The all-ones vector lies in the right kernel of `lapMatrix w`. -/
theorem lapMatrix_mulVec_one (w : V → V → ℝ) :
    lapMatrix w *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  simp [lapMatrix_mulVec_apply]

/-- For symmetric weights `w`, the all-ones vector lies in the left kernel of
`lapMatrix w`. -/
theorem one_vecMul_lapMatrix (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) :
    (1 : V → ℝ) ᵥ* lapMatrix w = 0 := by
  rw [← Matrix.mulVec_transpose, (isSymm_lapMatrix w hw).eq, lapMatrix_mulVec_one]

/-- Quadratic-form identity for symmetric weights:
$x^\top L(w) x = \frac{1}{2} \sum_{i, j} w(i, j) (x_i - x_j)^2$. -/
theorem dotProduct_lapMatrix_mulVec_eq_half_sum {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i)
    (x : V → ℝ) :
    x ⬝ᵥ (lapMatrix w *ᵥ x) = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, w i j * (x i - x j) ^ 2 := by
  have h1 : x ⬝ᵥ (lapMatrix w *ᵥ x) = ∑ i : V, ∑ j : V, x i * w i j * (x i - x j) := by
    simp only [dotProduct, lapMatrix_mulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : x ⬝ᵥ (lapMatrix w *ᵥ x) = -∑ i : V, ∑ j : V, x j * w i j * (x i - x j) := by
    rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hw j i]; ring
  have hsum : 2 * (x ⬝ᵥ (lapMatrix w *ᵥ x)) =
      ∑ i : V, ∑ j : V, w i j * (x i - x j) ^ 2 := by
    have hadd : 2 * (x ⬝ᵥ (lapMatrix w *ᵥ x)) =
        (∑ i : V, ∑ j : V, x i * w i j * (x i - x j)) -
          ∑ i : V, ∑ j : V, x j * w i j * (x i - x j) := by linarith [h1, h2]
    rw [hadd, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- For nonnegative symmetric weights `w`, `lapMatrix w` is positive semidefinite.
-/
theorem posSemidef_lapMatrix {w : V → V → ℝ} (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hw_symm : ∀ i j, w i j = w j i) :
    (lapMatrix w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_lapMatrix w hw_symm) fun x ↦ ?_
  rw [star_trivial, dotProduct_lapMatrix_mulVec_eq_half_sum hw_symm]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hw_nonneg i j) (sq_nonneg _))

/-- Kernel characterization of `lapMatrix w` for any finite graph weight:
$L(w) x = 0$ if and only if $x$ is constant on every connected component of `supportGraph w hw`. -/
theorem lapMatrix_mulVec_eq_zero_iff_forall_reachable {w : V → V → ℝ} (hw : IsGraphWeight w)
    {x : V → ℝ} :
    lapMatrix w *ᵥ x = 0 ↔ ∀ i j : V, (supportGraph w hw).Reachable i j → x i = x j := by
  constructor
  · intro hx
    have hq : ∑ i : V, ∑ j : V, w i j * (x i - x j) ^ 2 = 0 := by
      have hdot : x ⬝ᵥ (lapMatrix w *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
      rw [dotProduct_lapMatrix_mulVec_eq_half_sum hw.symm] at hdot
      linarith
    have hterm : ∀ i j : V, w i j * (x i - x j) ^ 2 = 0 := fun i j ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw.nonneg a b) (sq_nonneg _)).mp
        hq i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (hw.nonneg i b) (sq_nonneg _)).mp hi j (Finset.mem_univ j)
    have hadj : ∀ i j : V, (supportGraph w hw).Adj i j → x i = x j := fun i j h ↦ by
      have hpos : 0 < w i j := (supportGraph_adj w hw i j).mp h
      have hsq : (x i - x j) ^ 2 = 0 := (mul_eq_zero.mp (hterm i j)).resolve_left hpos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    intro i j ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  · intro hreach
    ext i
    rw [lapMatrix_mulVec_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases eq_or_lt_of_le (hw.nonneg i j) with h0 | hpos
    · rw [← h0, zero_mul]
    · have hij : x i = x j := hreach i j ((supportGraph_adj w hw i j).mpr hpos).reachable
      rw [hij, sub_self, mul_zero]

/-- On a connected finite weighted graph, the kernel of `lapMatrix w` consists
precisely of the constant vectors. -/
theorem lapMatrix_mulVec_eq_zero_iff_const_of_connected {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) {x : V → ℝ} :
    lapMatrix w *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c := by
  rw [lapMatrix_mulVec_eq_zero_iff_forall_reachable hw]
  constructor
  · intro h
    obtain ⟨i₀⟩ := hconn.nonempty
    exact ⟨x i₀, funext fun i ↦ h i i₀ (hconn i i₀)⟩
  · rintro ⟨c, rfl⟩ _ _ _; rfl

/-- On any nonempty finite vertex set, the smallest eigenvalue $\lambda_1$ of
`lapMatrix w` is zero for nonnegative symmetric weights `w`. -/
theorem eigenvalues₀_last_lapMatrix_eq_zero [Nonempty V] {w : V → V → ℝ}
    (hw_nonneg : ∀ i j, 0 ≤ w i j) (hw_symm : ∀ i j, w i j = w j i) :
    (isHermitian_lapMatrix w hw_symm).eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ = 0 := by
  let hH := isHermitian_lapMatrix w hw_symm
  let hpsd := posSemidef_lapMatrix hw_nonneg hw_symm
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let lastIdx : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have hnn : 0 ≤ hH.eigenvalues₀ lastIdx := by
    have heq : hH.eigenvalues₀ lastIdx = hH.eigenvalues (e lastIdx) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [heq]
    exact hpsd.eigenvalues_nonneg (e lastIdx)
  refine le_antisymm ?_ hnn
  by_contra! hpos
  have hall_pos : ∀ i : Fin (Fintype.card V), 0 < hH.eigenvalues₀ i := fun i ↦
    hpos.trans_le (hH.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)))
  have hdet_ne : (lapMatrix w).det ≠ 0 := by
    rw [hH.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
    have hv : hH.eigenvalues v = hH.eigenvalues₀ (e.symm v) := rfl
    rw [hv]
    exact (hall_pos (e.symm v)).ne'
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdet_zero : (lapMatrix w).det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (i := v₀)
      (lapMatrix_mulVec_one w) (by simp)
  exact hdet_ne hdet_zero

/-- Characterization of weighted graph Laplacians: a symmetric matrix
$L \in \mathbb{R}^{V \times V}$ is the Laplacian `lapMatrix w` of a graph weight `w`
if and only if $L \mathbf{1} = 0$ and every off-diagonal entry is nonpositive. -/
theorem eq_lapMatrix_iff_of_isSymm_of_mulVec_one {L : Matrix V V ℝ} (hL : L.IsSymm) :
    (L *ᵥ (1 : V → ℝ) = 0 ∧ ∀ i j : V, i ≠ j → L i j ≤ 0) ↔
      ∃ w : V → V → ℝ, IsGraphWeight w ∧ L = lapMatrix w := by
  constructor
  · rintro ⟨hL1, hLoff⟩
    let w : V → V → ℝ := fun i j ↦ if i = j then 0 else -L i j
    have hw : IsGraphWeight w := by
      rw [isGraphWeight_finite_iff]
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ by simp [w]⟩
      · dsimp only [w]
        split_ifs with hij
        · exact le_rfl
        · exact neg_nonneg.mpr (hLoff i j hij)
      · dsimp only [w]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij, hL.apply i j]
    refine ⟨w, hw, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [lapMatrix_apply_self]
      have hrow : L i i + ∑ k ∈ Finset.univ.erase i, L i k = 0 := by
        have hi := congr_fun hL1 i
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at hi
        rwa [Finset.add_sum_erase Finset.univ (fun k ↦ L i k) (Finset.mem_univ i)]
      have hsum : ∑ k ∈ Finset.univ.erase i, w i k = -∑ k ∈ Finset.univ.erase i, L i k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : i ≠ k := (Finset.ne_of_mem_erase hk).symm
        simp [w, hki]
      linarith
    · rw [lapMatrix_apply_of_ne w hij]
      simp [w, hij]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨lapMatrix_mulVec_one w, fun i j hij ↦ ?_⟩
    rw [lapMatrix_apply_of_ne w hij]
    exact neg_nonpos.mpr (hw.nonneg i j)

end LapMatrix

end WeightedMatrices

/-! ### 2. Laplacian Spectrum, Algebraic Connectivity, Fiedler Vectors, and Spanning Trees -/

section SpectralTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ascending Laplacian spectrum $0 = \lambda_1 \le \lambda_2 \le \dots \le \lambda_n$ of
`lapMatrix w` for symmetric weights `w`, indexed by `Fin (Fintype.card V)`. -/
noncomputable def ascLapSpectrum (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) :
    Fin (Fintype.card V) → ℝ :=
  fun k ↦ (isHermitian_lapMatrix w hw).eigenvalues₀ k.rev

/-- Definitional unfolding of `ascLapSpectrum`. -/
lemma ascLapSpectrum_def (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) :
    ascLapSpectrum w hw = fun k ↦ (isHermitian_lapMatrix w hw).eigenvalues₀ k.rev := rfl

@[simp, grind =] lemma ascLapSpectrum_apply (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (k : Fin (Fintype.card V)) :
    ascLapSpectrum w hw k = (isHermitian_lapMatrix w hw).eigenvalues₀ k.rev := rfl

/-- The ascending Laplacian eigenvalues `ascLapSpectrum` are monotonically
nondecreasing. -/
theorem ascLapSpectrum_mono (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) :
    Monotone (ascLapSpectrum w hw) := fun _ _ hij ↦
  (isHermitian_lapMatrix w hw).eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every ascending Laplacian eigenvalue of a nonnegative symmetric graph weight is nonnegative. -/
theorem ascLapSpectrum_nonneg {w : V → V → ℝ} (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hw_symm : ∀ i j, w i j = w j i) (k : Fin (Fintype.card V)) :
    0 ≤ ascLapSpectrum w hw_symm k := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heq : ascLapSpectrum w hw_symm k =
      (isHermitian_lapMatrix w hw_symm).eigenvalues (e k.rev) := by
    simp [ascLapSpectrum_apply, Matrix.IsHermitian.eigenvalues, e]
  rw [heq]
  exact (posSemidef_lapMatrix hw_nonneg hw_symm).eigenvalues_nonneg (e k.rev)

/-- On any nonempty finite vertex set, the smallest ascending Laplacian eigenvalue is zero. -/
theorem ascLapSpectrum_zero [Nonempty V] {w : V → V → ℝ} (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hw_symm : ∀ i j, w i j = w j i) :
    ascLapSpectrum w hw_symm ⟨0, Fintype.card_pos⟩ = 0 := by
  rw [ascLapSpectrum_apply]
  convert eigenvalues₀_last_lapMatrix_eq_zero hw_nonneg hw_symm using 2
  ext
  simp [Fin.val_rev]

/-- The algebraic connectivity $\lambda_2$ (second smallest Laplacian eigenvalue) of a finite
weighted graph with symmetric weights `w` on at least two vertices. -/
noncomputable def algebraicConnectivity (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (hcard : 2 ≤ Fintype.card V) : ℝ :=
  Matrix.secondSmallestEigenvalue (isHermitian_lapMatrix w hw) hcard

/-- Definitional unfolding of `algebraicConnectivity`. -/
lemma algebraicConnectivity_def (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (hcard : 2 ≤ Fintype.card V) :
    algebraicConnectivity w hw hcard =
      Matrix.secondSmallestEigenvalue (isHermitian_lapMatrix w hw) hcard := rfl

/-- Identification of `algebraicConnectivity` with index `1` of
`ascLapSpectrum`. -/
theorem algebraicConnectivity_eq_ascLapSpectrum_one (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (hcard : 2 ≤ Fintype.card V) :
    algebraicConnectivity w hw hcard = ascLapSpectrum w hw ⟨1, hcard⟩ := by
  rw [algebraicConnectivity_def, Matrix.secondSmallestEigenvalue_def, ascLapSpectrum_apply]
  exact congrArg (isHermitian_lapMatrix w hw).eigenvalues₀
    (Fin.ext (by simp [Fin.val_rev]))

/-- Algebraic connectivity is nonnegative for nonnegative symmetric graph weights. -/
theorem algebraicConnectivity_nonneg {w : V → V → ℝ} (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hw_symm : ∀ i j, w i j = w j i) (hcard : 2 ≤ Fintype.card V) :
    0 ≤ algebraicConnectivity w hw_symm hcard := by
  rw [algebraicConnectivity_eq_ascLapSpectrum_one]
  exact ascLapSpectrum_nonneg hw_nonneg hw_symm _

/-- Algebraic connectivity is bounded above by the largest Laplacian eigenvalue $\lambda_n$. -/
theorem algebraicConnectivity_le_largestEigenvalue [Nonempty V] (w : V → V → ℝ)
    (hw : ∀ i j, w i j = w j i) (hcard : 2 ≤ Fintype.card V) :
    algebraicConnectivity w hw hcard ≤
      Matrix.largestEigenvalue (isHermitian_lapMatrix w hw) :=
  Matrix.secondSmallestEigenvalue_le_largestEigenvalue (isHermitian_lapMatrix w hw) hcard

omit [Fintype V] [DecidableEq V] in
/-- Symmetry of the $\{0, 1\}$-valued simple-graph weight `WeightedGraph.simpleGraphWeight G`. -/
theorem simpleGraphWeight_symm (G : SimpleGraph V) (i j : V) :
    simpleGraphWeight G i j = simpleGraphWeight G j i := by
  classical simp [simpleGraphWeight_eq_ite, G.adj_comm]

private lemma eigenvalues₀_congr {A B : Matrix V V ℝ} (hAB : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst hAB; rfl

/-- For any finite simple graph `G` on at least two vertices, `algebraicConnectivity`
of `WeightedGraph.simpleGraphWeight G` equals `SimpleGraph.algebraicConnectivity`. -/
theorem algebraicConnectivity_simpleGraphWeight_eq [Nontrivial V] (G : SimpleGraph V) :
    algebraicConnectivity (simpleGraphWeight G) (simpleGraphWeight_symm G)
      Fintype.one_lt_card = G.algebraicConnectivity := by
  classical
  rw [algebraicConnectivity_eq_ascLapSpectrum_one,
    ← G.ascLapEigenvalue_one_eq_algebraicConnectivity,
    ascLapSpectrum_apply, SimpleGraph.ascLapEigenvalue_apply]
  have hcongr := eigenvalues₀_congr (lapMatrix_simpleGraphWeight G)
    (isHermitian_lapMatrix (simpleGraphWeight G) (simpleGraphWeight_symm G))
    (G.isHermitian_lapMatrix ℝ)
  exact congr_fun hcongr _

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := by
      apply PiLp.ext; intro x
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      exact congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

private lemma exists_disagreement_eigendata {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hcard : 2 ≤ Fintype.card V) :
    let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
    let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
    ∃ (bW : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ W)
      (lamW : Fin (Fintype.card V - 1) → ℝ),
      Antitone lamW ∧
      (∀ j, 0 ≤ lamW j) ∧
      (∀ j, lapMatrix w *ᵥ ⇑(bW j : EuclideanSpace ℝ V) =
        lamW j • ⇑(bW j : EuclideanSpace ℝ V)) ∧
      lamW ⟨Fintype.card V - 2, by omega⟩ = algebraicConnectivity w hw.symm hcard := by
  intro ones W
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (lapMatrix w)
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_lapMatrix w hw.symm)
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    simpa [L, Matrix.toLpLin_apply, ones, Pi.one_def] using
      congr_fun (lapMatrix_mulVec_one w) x
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := hne
    have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀; simp [ones] at hv₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd; omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hLW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hLW_symm.eigenvalues hm
  have hlamW_eig : ∀ j, lapMatrix w *ᵥ ⇑(bW j : EuclideanSpace ℝ V) =
      lamW j • ⇑(bW j : EuclideanSpace ℝ V) := fun j ↦
    congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
  have hlamW_nn : ∀ j : Fin (n - 1), 0 ≤ lamW j := fun j ↦ by
    let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have hpsd := (posSemidef_lapMatrix hw.nonneg hw.symm).dotProduct_mulVec_nonneg u
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    rw [star_trivial] at hpsd
    change 0 ≤ u ⬝ᵥ (lapMatrix w *ᵥ u) at hpsd
    rw [hlamW_eig j, dotProduct_smul, smul_eq_mul, hu1, mul_one] at hpsd
    exact hpsd
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) else c • ones
  let lam : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then lamW ⟨k.val, hk⟩ else 0
  have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones, n]
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [Bvec, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa [hij] using orthonormal_iff_ite.mp bW.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [Bvec, hi, hj, ↓reduceDIte, hij, ↓reduceIte, inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨i.val, hi⟩).2, mul_zero]
    · have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have horth : ⟪ones, (bW ⟨j.val, hj⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨j.val, hj⟩).2
      simp only [Bvec, hi, hj, ↓reduceDIte, hij, ↓reduceIte, inner_smul_left, starRingEnd_apply,
        star_trivial, horth, mul_zero]
    · have heq : i = j := Fin.ext (by omega)
      simp only [Bvec, hj, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hones_sq, c]
      have hne0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp; rw [Real.sq_sqrt hn_pos.le]
  let B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
  have hBk : ∀ k : Fin n, B k = Bvec k := fun k ↦ by dsimp [B]; rw [OrthonormalBasis.coe_mk]
  have hBeig : ∀ k : Fin n, lapMatrix w *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    rw [hBk k]
    by_cases hk : k.val < n - 1
    · simp only [Bvec, lam, hk, ↓reduceDIte]; exact hlamW_eig ⟨k.val, hk⟩
    · simp only [Bvec, lam, hk, ↓reduceDIte, zero_smul]
      exact congrArg WithLp.ofLp (show L (c • ones) = 0 by rw [map_smul, hL_ones, smul_zero])
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    by_cases hj : j.val < n - 1
    · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
      simp only [lam, hi, hj, ↓reduceDIte]
      exact hLW_symm.eigenvalues_antitone hm (by exact hij)
    · by_cases hi : i.val < n - 1
      · simp only [lam, hi, hj, ↓reduceDIte]; exact hlamW_nn ⟨i.val, hi⟩
      · simp only [lam, hi, hj, ↓reduceDIte, le_rfl]
  have heig0 : (isHermitian_lapMatrix w hw.symm).eigenvalues₀ = lam :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone (isHermitian_lapMatrix w hw.symm)
      B lam hlam_anti hBeig
  refine ⟨bW, lamW, hLW_symm.eigenvalues_antitone hm, hlamW_nn, hlamW_eig, ?_⟩
  rw [algebraicConnectivity_def, Matrix.secondSmallestEigenvalue_def, heig0]
  dsimp only [lam]
  split_ifs with hlt
  · rfl
  · omega

/-- Existence of a unit, mean-zero Fiedler eigenvector `vF : V → ℝ` attaining
`algebraicConnectivity w hw.symm hcard`. -/
theorem exists_fiedler_eigenvector {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ vF : V → ℝ, vF ⬝ᵥ vF = 1 ∧ (∑ i : V, vF i = 0) ∧
      lapMatrix w *ᵥ vF = (algebraicConnectivity w hw.symm hcard) • vF ∧
      vF ⬝ᵥ (lapMatrix w *ᵥ vF) = algebraicConnectivity w hw.symm hcard := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  obtain ⟨bW, lamW, _, _, hlamW_eig, hlamW_eq⟩ := exists_disagreement_eigendata hw hcard
  let kmin : Fin (Fintype.card V - 1) := ⟨Fintype.card V - 2, by omega⟩
  let vF : V → ℝ := ⇑(bW kmin : EuclideanSpace ℝ V)
  have hvF1 : vF ⬝ᵥ vF = 1 := by
    have hnorm : ‖(bW kmin : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
      change ‖(bW kmin : (ℝ ∙ ones)ᗮ)‖ ^ 2 = 1; rw [bW.orthonormal.1 kmin, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [dotProduct, sq, vF, Real.norm_eq_abs, sq_abs] using hnorm
  have hvF0 : ∑ i : V, vF i = 0 := by
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW kmin).2
    rw [PiLp.inner_apply] at horth
    simpa [ones, vF] using horth
  have hvFeig : lapMatrix w *ᵥ vF = (algebraicConnectivity w hw.symm hcard) • vF := by
    rw [← hlamW_eq]
    exact hlamW_eig kmin
  have hvFray : vF ⬝ᵥ (lapMatrix w *ᵥ vF) = algebraicConnectivity w hw.symm hcard := by
    rw [hvFeig, dotProduct_smul, smul_eq_mul, hvF1, mul_one]
  exact ⟨vF, hvF1, hvF0, hvFeig, hvFray⟩

/-- Rayleigh lower bound on the mean-zero subspace: if `∑ i, y i = 0`, then
$\lambda_2 (y \cdot y) \le y^\top L(w) y$. -/
theorem algebraicConnectivity_mul_dotProduct_le {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hcard : 2 ≤ Fintype.card V) {y : V → ℝ} (hy : ∑ i : V, y i = 0) :
    algebraicConnectivity w hw.symm hcard * (y ⬝ᵥ y) ≤ y ⬝ᵥ (lapMatrix w *ᵥ y) := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  obtain ⟨bW, lamW, hlamW_anti, _, hlamW_eig, hlamW_eq⟩ := exists_disagreement_eigendata hw hcard
  let kmin : Fin (Fintype.card V - 1) := ⟨Fintype.card V - 2, by omega⟩
  have hmin : ∀ j : Fin (Fintype.card V - 1),
      algebraicConnectivity w hw.symm hcard ≤ lamW j := fun j ↦ by
    rw [← hlamW_eq]
    exact hlamW_anti (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
  let v : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hv_mem : v ∈ W := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply]
    simpa [ones, v] using hy
  let wv : W := ⟨v, hv_mem⟩
  have hrepr : wv = ∑ j : Fin (Fintype.card V - 1), ⟪bW j, wv⟫_ℝ • bW j :=
    (bW.sum_repr' wv).symm
  have hnorm : y ⬝ᵥ y = ∑ j : Fin (Fintype.card V - 1), ⟪bW j, wv⟫_ℝ ^ 2 := by
    have hv_norm : ‖wv‖ ^ 2 = y ⬝ᵥ y := by
      change ‖v‖ ^ 2 = y ⬝ᵥ y
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq, v, Real.norm_eq_abs]
    have hparseval := bW.sum_sq_norm_inner_right wv
    simp only [Real.norm_eq_abs, sq_abs] at hparseval
    rw [hparseval, hv_norm]
  have hquad : y ⬝ᵥ (lapMatrix w *ᵥ y) =
      ∑ j : Fin (Fintype.card V - 1), lamW j * ⟪bW j, wv⟫_ℝ ^ 2 := by
    have hv_sum : v = ∑ j : Fin (Fintype.card V - 1),
        ⟪bW j, wv⟫_ℝ • (bW j : EuclideanSpace ℝ V) := by
      have := congrArg Subtype.val hrepr
      simpa [wv] using this
    have hLv : lapMatrix w *ᵥ y =
        ∑ j : Fin (Fintype.card V - 1),
          (⟪bW j, wv⟫_ℝ * lamW j) • ⇑(bW j : EuclideanSpace ℝ V) := by
      have hy_eq : y = ∑ j : Fin (Fintype.card V - 1),
          ⟪bW j, wv⟫_ℝ • ⇑(bW j : EuclideanSpace ℝ V) := by
        have := congrArg WithLp.ofLp hv_sum
        simpa [v] using this
      conv_lhs => rw [hy_eq]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul, hlamW_eig j, smul_smul]
    calc y ⬝ᵥ (lapMatrix w *ᵥ y)
        = ⟪v, WithLp.toLp 2 (lapMatrix w *ᵥ y)⟫_ℝ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = ⟪v, ∑ j : Fin (Fintype.card V - 1),
            (⟪bW j, wv⟫_ℝ * lamW j) • (bW j : EuclideanSpace ℝ V)⟫_ℝ := by
          congr 1; apply PiLp.ext; intro i
          have h := congrFun hLv i
          simpa using h
      _ = ∑ j : Fin (Fintype.card V - 1),
            (⟪bW j, wv⟫_ℝ * lamW j) * ⟪wv, bW j⟫_ℝ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_right]; rfl
      _ = ∑ j : Fin (Fintype.card V - 1), lamW j * ⟪bW j, wv⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_comm wv (bW j)]; ring
  rw [hnorm, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hmin j) (sq_nonneg _)

/-- Variational Rayleigh characterization: `algebraicConnectivity w hw.symm hcard`
is the minimum of the Rayleigh quotient $u^\top L(w) u$ over unit mean-zero vectors $u$. -/
theorem isLeast_algebraicConnectivity {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hcard : 2 ≤ Fintype.card V) :
    IsLeast {r : ℝ | ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ (∑ i : V, u i = 0) ∧
        r = u ⬝ᵥ (lapMatrix w *ᵥ u)}
      (algebraicConnectivity w hw.symm hcard) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨vF, hv1, hv0, _, hvray⟩ := exists_fiedler_eigenvector hw hcard
    exact ⟨vF, hv1, hv0, hvray.symm⟩
  · rintro r ⟨u, hu1, hu0, rfl⟩
    have hle := algebraicConnectivity_mul_dotProduct_le hw hcard hu0
    rwa [hu1, mul_one] at hle

/-- Fiedler's connectivity criterion for weighted graphs: on at least two vertices,
$0 < \lambda_2(w)$ if and only if the support graph `supportGraph w hw` is connected. -/
theorem algebraicConnectivity_pos_iff_connected {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hcard : 2 ≤ Fintype.card V) :
    0 < algebraicConnectivity w hw.symm hcard ↔ (supportGraph w hw).Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro hpos
    by_contra hnc
    obtain ⟨x₀⟩ := (inferInstance : Nonempty V)
    have hnotall : ¬ ∀ y : V, (supportGraph w hw).Reachable x₀ y := fun hall ↦
      hnc ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩
    push Not at hnotall
    obtain ⟨y₀, hy₀⟩ := hnotall
    classical
    let s : Finset V := Finset.univ.filter fun x ↦ (supportGraph w hw).Reachable x₀ x
    have hx₀_mem : x₀ ∈ s := by simp [s]
    have hy₀_nmem : y₀ ∉ s := by simp [s, hy₀]
    set a : ℝ := (s.card : ℝ)
    set b : ℝ := ((Finset.univ \ s).card : ℝ)
    have hb_pos : 0 < b := Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨y₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₀, hy₀_nmem⟩⟩)
    let u : V → ℝ := fun x ↦ if x ∈ s then b else -a
    have hu0 : ∑ x : V, u x = 0 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ s) (f := u)]
      have h1 : ∑ x ∈ s, u x = a * b := by
        calc ∑ x ∈ s, u x = ∑ _x ∈ s, b := Finset.sum_congr rfl fun x hx ↦ by simp [u, hx]
          _ = a * b := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ x ∈ Finset.univ \ s, u x = -(b * a) := by
        calc ∑ x ∈ Finset.univ \ s, u x = ∑ _x ∈ Finset.univ \ s, (-a) :=
              Finset.sum_congr rfl fun x hx ↦ by simp [u, (Finset.mem_sdiff.mp hx).2]
          _ = -(b * a) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [h1, h2]; ring
    have hu_sq_pos : 0 < u ⬝ᵥ u := by
      have hsum : 0 < ∑ x : V, u x * u x :=
        Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨x₀, Finset.mem_univ x₀, by
          simp [u, hx₀_mem, mul_pos hb_pos hb_pos]⟩
      simpa [dotProduct] using hsum
    have hray0 : u ⬝ᵥ (lapMatrix w *ᵥ u) = 0 := by
      rw [dotProduct_lapMatrix_mulVec_eq_half_sum hw.symm]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
      rcases eq_or_lt_of_le (hw.nonneg i j) with h0 | hwij
      · rw [← h0, zero_mul]
      · have hadj : (supportGraph w hw).Adj i j := (supportGraph_adj w hw i j).mpr hwij
        have hiff : i ∈ s ↔ j ∈ s := by
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
        simp [u, hiff]
    have hle := algebraicConnectivity_mul_dotProduct_le hw hcard hu0
    rw [hray0] at hle
    linarith [mul_pos hpos hu_sq_pos]
  · intro hconn
    by_contra hnp
    have hzero : algebraicConnectivity w hw.symm hcard = 0 :=
      le_antisymm (not_lt.mp hnp) (algebraicConnectivity_nonneg hw.nonneg hw.symm hcard)
    obtain ⟨vF, hv1, hv0, heig, _⟩ := exists_fiedler_eigenvector hw hcard
    rw [hzero, zero_smul] at heig
    obtain ⟨c, rfl⟩ := (lapMatrix_mulVec_eq_zero_iff_const_of_connected hw hconn).mp heig
    have hsum : (Fintype.card V : ℝ) * c = 0 := by simpa using hv0
    have hc0 : c = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    subst hc0
    simp [dotProduct] at hv1

/-- Spanning-tree connectivity equivalence: on at least two vertices, $0 < \lambda_2(w)$ if and
only if the support graph `supportGraph w hw` contains a spanning tree. -/
theorem algebraicConnectivity_pos_iff_exists_spanningTree {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hcard : 2 ≤ Fintype.card V) :
    0 < algebraicConnectivity w hw.symm hcard ↔
      ∃ T : SimpleGraph V, T ≤ supportGraph w hw ∧ T.IsTree := by
  rw [algebraicConnectivity_pos_iff_connected hw hcard]
  exact ⟨fun hconn ↦ hconn.exists_isTree_le, fun ⟨_, hle, hT⟩ ↦ hT.connected.mono hle⟩

end SpectralTheory

/-! ### 3. State-Dependent Exponential Communication Model -/

section StateDependentModel

/-- The exponential communication weight function $f(d) = e^{-(\sigma / R) d}$ for $d \le R$ and
$f(d) = 0$ for $d > R$. -/
noncomputable def expCommWeight (σ R d : ℝ) : ℝ :=
  if d ≤ R then Real.exp (-(σ / R) * d) else 0

/-- Definitional unfolding of `expCommWeight`. -/
lemma expCommWeight_def (σ R d : ℝ) :
    expCommWeight σ R d = if d ≤ R then Real.exp (-(σ / R) * d) else 0 := rfl

/-- Evaluation of `expCommWeight` within communication range $d \le R$. -/
lemma expCommWeight_of_le {σ R d : ℝ} (h : d ≤ R) :
    expCommWeight σ R d = Real.exp (-(σ / R) * d) := by
  simp [expCommWeight_def, h]

/-- Evaluation of `expCommWeight` beyond communication range $R < d$. -/
lemma expCommWeight_of_gt {σ R d : ℝ} (h : R < d) :
    expCommWeight σ R d = 0 := by
  simp [expCommWeight_def, not_le.mpr h]

/-- `expCommWeight` is always nonnegative. -/
theorem expCommWeight_nonneg (σ R d : ℝ) : 0 ≤ expCommWeight σ R d := by
  rw [expCommWeight_def]
  split_ifs <;> positivity

/-- Within nonnegative decay rate $\sigma \ge 0$, positive range $R > 0$, and distance $d \ge 0$,
`expCommWeight σ R d ≤ 1`. -/
theorem expCommWeight_le_one {σ R d : ℝ} (hσ : 0 ≤ σ) (hR : 0 < R) (hd : 0 ≤ d) :
    expCommWeight σ R d ≤ 1 := by
  rw [expCommWeight_def]
  split_ifs with h
  · rw [Real.exp_le_one_iff]
    have hsr : 0 ≤ σ / R := div_nonneg hσ hR.le
    nlinarith
  · exact zero_le_one

/-- Within communication range $d \le R$, `expCommWeight` is strictly positive. -/
theorem expCommWeight_pos_of_le {σ R d : ℝ} (h : d ≤ R) :
    0 < expCommWeight σ R d := by
  rw [expCommWeight_of_le h]
  exact Real.exp_pos _

/-- For $\sigma > 0$ and $R > 0$, `expCommWeight σ R` is strictly decreasing on
$[0, R]$. -/
theorem strictAntiOn_expCommWeight {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) :
    StrictAntiOn (expCommWeight σ R) (Set.Icc 0 R) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  rw [expCommWeight_of_le hd₁.2, expCommWeight_of_le hd₂.2, Real.exp_lt_exp]
  have hsr : 0 < σ / R := div_pos hσ hR
  nlinarith

/-- For $\sigma > 0$ and $R > 0$, `expCommWeight σ R` is injective on $[0, R]$. -/
theorem injOn_expCommWeight {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) :
    Set.InjOn (expCommWeight σ R) (Set.Icc 0 R) :=
  (strictAntiOn_expCommWeight hσ hR).injOn

section StateMatrices

variable {V E : Type*} [DecidableEq V] [NormedAddCommGroup E]

/-- The state-dependent exponential adjacency matrix $A_n(\mathbf{x})$ with
$(A_n(\mathbf{x}))_{i, j} = \mathrm{expCommWeight}\ \sigma\ R\ \|x_i - x_j\|$ for $i \ne j$ and
$0$ on the diagonal. -/
noncomputable def stateAdjMatrix (σ R : ℝ) (x : V → E) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else expCommWeight σ R ‖x i - x j‖

/-- Definitional unfolding of `stateAdjMatrix`. -/
lemma stateAdjMatrix_def (σ R : ℝ) (x : V → E) :
    stateAdjMatrix σ R x =
      Matrix.of fun i j ↦ if i = j then 0 else expCommWeight σ R ‖x i - x j‖ := rfl

@[simp, grind =] lemma stateAdjMatrix_apply_self (σ R : ℝ) (x : V → E) (i : V) :
    stateAdjMatrix σ R x i i = 0 := by simp [stateAdjMatrix]

@[simp, grind =] lemma stateAdjMatrix_apply_of_ne (σ R : ℝ) (x : V → E) {i j : V} (hij : i ≠ j) :
    stateAdjMatrix σ R x i j = expCommWeight σ R ‖x i - x j‖ := by simp [stateAdjMatrix, hij]

/-- On a finite vertex set, the entries of `stateAdjMatrix σ R x` define a graph
weight `WeightedGraph.IsGraphWeight`. -/
theorem isGraphWeight_stateAdjMatrix [Finite V] (σ R : ℝ) (x : V → E) :
    IsGraphWeight (fun i j ↦ stateAdjMatrix σ R x i j) := by
  rw [isGraphWeight_finite_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ stateAdjMatrix_apply_self σ R x i⟩
  · by_cases hij : i = j
    · subst hij; simp
    · rw [stateAdjMatrix_apply_of_ne σ R x hij]; exact expCommWeight_nonneg σ R _
  · by_cases hij : i = j
    · subst hij; rfl
    · rw [stateAdjMatrix_apply_of_ne σ R x hij, stateAdjMatrix_apply_of_ne σ R x (Ne.symm hij),
        norm_sub_rev]

section StateLaplacian

variable [Fintype V]

/-- The state-dependent Laplacian matrix $L_n(\mathbf{x}) = D_n(\mathbf{x}) - A_n(\mathbf{x})$
induced by agent states `x : V → E`. -/
noncomputable def stateLapMatrix (σ R : ℝ) (x : V → E) : Matrix V V ℝ :=
  lapMatrix (fun i j ↦ stateAdjMatrix σ R x i j)

/-- Definitional unfolding of `stateLapMatrix`. -/
lemma stateLapMatrix_def (σ R : ℝ) (x : V → E) :
    stateLapMatrix σ R x = lapMatrix (fun i j ↦ stateAdjMatrix σ R x i j) := rfl

@[simp, grind =] lemma stateLapMatrix_apply_self (σ R : ℝ) (x : V → E) (i : V) :
    stateLapMatrix σ R x i i = ∑ j ∈ Finset.univ.erase i, expCommWeight σ R ‖x i - x j‖ := by
  rw [stateLapMatrix_def, lapMatrix_apply_self]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact stateAdjMatrix_apply_of_ne σ R x (Finset.ne_of_mem_erase hj).symm

@[simp, grind =] lemma stateLapMatrix_apply_of_ne (σ R : ℝ) (x : V → E) {i j : V} (hij : i ≠ j) :
    stateLapMatrix σ R x i j = -expCommWeight σ R ‖x i - x j‖ := by
  rw [stateLapMatrix_def, lapMatrix_apply_of_ne _ hij, stateAdjMatrix_apply_of_ne σ R x hij]

/-- `stateLapMatrix σ R x` is symmetric. -/
theorem isSymm_stateLapMatrix (σ R : ℝ) (x : V → E) :
    (stateLapMatrix σ R x).IsSymm :=
  isSymm_lapMatrix _ (isGraphWeight_stateAdjMatrix σ R x).symm

/-- `stateLapMatrix σ R x` is Hermitian. -/
theorem isHermitian_stateLapMatrix (σ R : ℝ) (x : V → E) :
    (stateLapMatrix σ R x).IsHermitian :=
  isHermitian_lapMatrix _ (isGraphWeight_stateAdjMatrix σ R x).symm

/-- `stateLapMatrix σ R x` is positive semidefinite. -/
theorem posSemidef_stateLapMatrix (σ R : ℝ) (x : V → E) :
    (stateLapMatrix σ R x).PosSemidef :=
  posSemidef_lapMatrix (isGraphWeight_stateAdjMatrix σ R x).nonneg
    (isGraphWeight_stateAdjMatrix σ R x).symm

/-- The all-ones vector lies in the kernel of `stateLapMatrix σ R x`. -/
theorem stateLapMatrix_mulVec_one (σ R : ℝ) (x : V → E) :
    stateLapMatrix σ R x *ᵥ (1 : V → ℝ) = 0 :=
  lapMatrix_mulVec_one _

end StateLaplacian

end StateMatrices

section TrajectoryDerivative

variable {V E : Type*} [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Time-derivative matrix of `stateAdjMatrix σ R (x t)` for agent positions `x`
with velocity `x'` at a given time (zero on the diagonal and off-diagonal entries equal to
$-(\sigma / R) a_{ij} \langle x_i - x_j, x'_i - x'_j \rangle / \|x_i - x_j\|$). -/
noncomputable def stateAdjMatrixDeriv (σ R : ℝ) (x x' : V → E) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else -(σ / R) * stateAdjMatrix σ R x i j * (⟪x i - x j, x' i - x' j⟫_ℝ / ‖x i - x j‖)

/-- Definitional unfolding of `stateAdjMatrixDeriv`. -/
lemma stateAdjMatrixDeriv_def (σ R : ℝ) (x x' : V → E) :
    stateAdjMatrixDeriv σ R x x' =
      Matrix.of fun i j ↦
        if i = j then 0
        else -(σ / R) * stateAdjMatrix σ R x i j * (⟪x i - x j, x' i - x' j⟫_ℝ / ‖x i - x j‖) :=
  rfl

@[simp, grind =] lemma stateAdjMatrixDeriv_apply_self (σ R : ℝ) (x x' : V → E) (i : V) :
    stateAdjMatrixDeriv σ R x x' i i = 0 := by simp [stateAdjMatrixDeriv]

@[simp, grind =] lemma stateAdjMatrixDeriv_apply_of_ne (σ R : ℝ) (x x' : V → E) {i j : V}
    (hij : i ≠ j) :
    stateAdjMatrixDeriv σ R x x' i j =
      -(σ / R) * expCommWeight σ R ‖x i - x j‖ * (⟪x i - x j, x' i - x' j⟫_ℝ / ‖x i - x j‖) := by
  simp [stateAdjMatrixDeriv, hij]

/-- `stateAdjMatrixDeriv σ R x x'` is symmetric. -/
theorem isSymm_stateAdjMatrixDeriv (σ R : ℝ) (x x' : V → E) :
    (stateAdjMatrixDeriv σ R x x').IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [stateAdjMatrixDeriv_apply_of_ne σ R x x' (Ne.symm hij),
      stateAdjMatrixDeriv_apply_of_ne σ R x x' hij]
    have hinner : ⟪x j - x i, x' j - x' i⟫_ℝ = ⟪x i - x j, x' i - x' j⟫_ℝ := by
      rw [← neg_sub (x i) (x j), ← neg_sub (x' i) (x' j), inner_neg_neg]
    rw [hinner, norm_sub_rev]

/-- Entrywise trajectory differentiability of `stateAdjMatrix` at `t₀` away from
collisions ($x_i(t_0) \ne x_j(t_0)$) and range-cutoff spheres ($\|x_i(t_0) - x_j(t_0)\| \ne R$).
-/
theorem hasDerivAt_stateAdjMatrix_entry {x : ℝ → V → E} {x' : V → E} {t₀ : ℝ} (σ R : ℝ)
    (i j : V) (hi : HasDerivAt (fun t ↦ x t i) (x' i) t₀)
    (hj : HasDerivAt (fun t ↦ x t j) (x' j) t₀)
    (hpos : i ≠ j → x t₀ i ≠ x t₀ j) (hneR : i ≠ j → ‖x t₀ i - x t₀ j‖ ≠ R) :
    HasDerivAt (fun t ↦ stateAdjMatrix σ R (x t) i j)
      (stateAdjMatrixDeriv σ R (x t₀) x' i j) t₀ := by
  by_cases hij : i = j
  · subst hij
    simpa using hasDerivAt_const t₀ (0 : ℝ)
  · rw [stateAdjMatrixDeriv_apply_of_ne σ R (x t₀) x' hij]
    have hdiff : HasDerivAt (fun t ↦ x t i - x t j) (x' i - x' j) t₀ := hi.sub hj
    have hnorm_sq : HasDerivAt (fun t ↦ ‖x t i - x t j‖ ^ 2)
        (2 * ⟪x t₀ i - x t₀ j, x' i - x' j⟫_ℝ) t₀ :=
      hdiff.norm_sq
    have hd_ne : x t₀ i - x t₀ j ≠ 0 := sub_ne_zero.mpr (hpos hij)
    have hsq_ne : ‖x t₀ i - x t₀ j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd_ne)
    have hnorm_raw : HasDerivAt (fun t ↦ Real.sqrt (‖x t i - x t j‖ ^ 2))
        ((2 * ⟪x t₀ i - x t₀ j, x' i - x' j⟫_ℝ) / (2 * Real.sqrt (‖x t₀ i - x t₀ j‖ ^ 2))) t₀ :=
      hnorm_sq.sqrt hsq_ne
    have hnorm_eq : (fun t ↦ Real.sqrt (‖x t i - x t j‖ ^ 2)) = fun t ↦ ‖x t i - x t j‖ :=
      funext fun t ↦ Real.sqrt_sq (norm_nonneg _)
    have hderiv_eq : (2 * ⟪x t₀ i - x t₀ j, x' i - x' j⟫_ℝ) /
        (2 * Real.sqrt (‖x t₀ i - x t₀ j‖ ^ 2)) =
        ⟪x t₀ i - x t₀ j, x' i - x' j⟫_ℝ / ‖x t₀ i - x t₀ j‖ := by
      rw [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero]
    rw [hnorm_eq, hderiv_eq] at hnorm_raw
    have hcont : ContinuousAt (fun t ↦ ‖x t i - x t j‖) t₀ := hnorm_raw.continuousAt
    rcases (hneR hij).lt_or_gt with hlt | hgt
    · have hev : ∀ᶠ t in nhds t₀, stateAdjMatrix σ R (x t) i j =
          Real.exp (-(σ / R) * ‖x t i - x t j‖) := by
        filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with t ht
        rw [stateAdjMatrix_apply_of_ne σ R (x t) hij, expCommWeight_of_le ht.le]
      have hexp : HasDerivAt (fun t ↦ Real.exp (-(σ / R) * ‖x t i - x t j‖))
          (Real.exp (-(σ / R) * ‖x t₀ i - x t₀ j‖) *
            (-(σ / R) * (⟪x t₀ i - x t₀ j, x' i - x' j⟫_ℝ / ‖x t₀ i - x t₀ j‖))) t₀ :=
        (hnorm_raw.const_mul (-(σ / R))).exp
      have hexp' := hexp.congr_of_eventuallyEq hev
      rw [expCommWeight_of_le hlt.le]
      convert hexp' using 1
      ring
    · have hev : ∀ᶠ t in nhds t₀, stateAdjMatrix σ R (x t) i j = 0 := by
        filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with t ht
        rw [stateAdjMatrix_apply_of_ne σ R (x t) hij, expCommWeight_of_gt ht]
      have h0 : HasDerivAt (fun t ↦ stateAdjMatrix σ R (x t) i j) 0 t₀ :=
        (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hev
      rw [expCommWeight_of_gt hgt]
      simpa using h0

/-- Entrywise trajectory differentiability of `stateLapMatrix` at `t₀` away from
collisions and range-cutoff spheres. -/
theorem hasDerivAt_stateLapMatrix_entry [Fintype V] {x : ℝ → V → E} {x' : V → E} {t₀ : ℝ}
    (σ R : ℝ) (i j : V) (hx : ∀ k, HasDerivAt (fun t ↦ x t k) (x' k) t₀)
    (hpos : ∀ a b, a ≠ b → x t₀ a ≠ x t₀ b)
    (hneR : ∀ a b, a ≠ b → ‖x t₀ a - x t₀ b‖ ≠ R) :
    HasDerivAt (fun t ↦ stateLapMatrix σ R (x t) i j)
      (lapMatrix (fun a b ↦ stateAdjMatrixDeriv σ R (x t₀) x' a b) i j) t₀ := by
  have hadj : ∀ a b : V,
      HasDerivAt (fun t ↦ stateAdjMatrix σ R (x t) a b)
        (stateAdjMatrixDeriv σ R (x t₀) x' a b) t₀ :=
    fun a b ↦ hasDerivAt_stateAdjMatrix_entry σ R a b (hx a) (hx b) (hpos a b) (hneR a b)
  by_cases hij : i = j
  · subst hij
    have hfun : (fun t ↦ stateLapMatrix σ R (x t) i i) =
        fun t ↦ ∑ k ∈ Finset.univ.erase i, stateAdjMatrix σ R (x t) i k := funext fun t ↦ by
      rw [stateLapMatrix_def, lapMatrix_apply_self]
    rw [hfun, lapMatrix_apply_self]
    exact HasDerivAt.fun_sum fun k _ ↦ hadj i k
  · have hfun : (fun t ↦ stateLapMatrix σ R (x t) i j) =
        fun t ↦ -stateAdjMatrix σ R (x t) i j := funext fun t ↦ by
      rw [stateLapMatrix_def, lapMatrix_apply_of_ne _ hij]
    rw [hfun, lapMatrix_apply_of_ne _ hij]
    exact (hadj i j).neg

open scoped Matrix.Norms.Elementwise in
/-- Matrix-valued trajectory differentiability of `stateLapMatrix` (in the
elementwise supremum norm `Matrix.Norms.Elementwise`) at `t₀` away from collisions and range-cutoff
spheres. -/
theorem hasDerivAt_stateLapMatrix [Fintype V] {x : ℝ → V → E} {x' : V → E} {t₀ : ℝ}
    (σ R : ℝ) (hx : ∀ i, HasDerivAt (fun t ↦ x t i) (x' i) t₀)
    (hpos : ∀ i j, i ≠ j → x t₀ i ≠ x t₀ j)
    (hneR : ∀ i j, i ≠ j → ‖x t₀ i - x t₀ j‖ ≠ R) :
    HasDerivAt (fun t ↦ stateLapMatrix σ R (x t))
      (lapMatrix (fun i j ↦ stateAdjMatrixDeriv σ R (x t₀) x' i j)) t₀ := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  exact hasDerivAt_stateLapMatrix_entry σ R i j hx hpos hneR

end TrajectoryDerivative

end StateDependentModel

/-! ### 4. Concrete Two-Agent Non-Vacuity Witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Two-agent configuration in `EuclideanSpace ℝ (Fin 2)` at `(0, 0)` and `(1, 0)`, at pairwise
distance `1`. -/
noncomputable def witnessConnPos : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if i = 0 then 0 else WithLp.toLp 2 (Pi.single 0 (1 : ℝ))

/-- Two-agent configuration in `EuclideanSpace ℝ (Fin 2)` at `(0, 0)` and `(3, 0)`, at pairwise
distance `3`. -/
noncomputable def witnessDiscPos : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if i = 0 then 0 else WithLp.toLp 2 (Pi.single 0 (3 : ℝ))

private lemma norm_toLp_piSingle_zero (c : ℝ) :
    ‖WithLp.toLp 2 (Pi.single 0 c : Fin 2 → ℝ)‖ = |c| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, sq_abs]

/-- At `σ = 1, R = 2`, the support graph of `witnessConnPos` is connected. -/
theorem supportGraph_witnessConnPos_connected :
    (supportGraph (fun i j ↦ stateAdjMatrix 1 2 witnessConnPos i j)
      (isGraphWeight_stateAdjMatrix 1 2 witnessConnPos)).Connected := by
  have hdist : ‖witnessConnPos 0 - witnessConnPos 1‖ = 1 := by
    have h0 : witnessConnPos 0 = 0 := by simp [witnessConnPos]
    have h1 : witnessConnPos 1 = WithLp.toLp 2 (Pi.single 0 (1 : ℝ)) := by simp [witnessConnPos]
    rw [h0, h1, zero_sub, norm_neg, norm_toLp_piSingle_zero, abs_one]
  have h01 : (supportGraph (fun i j ↦ stateAdjMatrix 1 2 witnessConnPos i j)
      (isGraphWeight_stateAdjMatrix 1 2 witnessConnPos)).Adj 0 1 := by
    rw [supportGraph_adj, stateAdjMatrix_apply_of_ne _ _ _ (by decide), hdist]
    exact expCommWeight_pos_of_le (by norm_num)
  refine ⟨fun a b ↦ ?_⟩
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl 1

/-- Positive non-vacuity witness: at `σ = 1, R = 2`, `witnessConnPos` has strictly
positive algebraic connectivity. -/
theorem algebraicConnectivity_witnessConnPos_pos :
    0 < algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 witnessConnPos i j)
      (isGraphWeight_stateAdjMatrix 1 2 witnessConnPos).symm (by simp) :=
  (algebraicConnectivity_pos_iff_connected
    (isGraphWeight_stateAdjMatrix 1 2 witnessConnPos) (by simp)).mpr
    supportGraph_witnessConnPos_connected

/-- At `σ = 1, R = 2`, the support graph of `witnessDiscPos` is disconnected. -/
theorem not_supportGraph_witnessDiscPos_connected :
    ¬ (supportGraph (fun i j ↦ stateAdjMatrix 1 2 witnessDiscPos i j)
      (isGraphWeight_stateAdjMatrix 1 2 witnessDiscPos)).Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn 0 1
  have h0 : witnessDiscPos 0 = 0 := by simp [witnessDiscPos]
  have h1 : witnessDiscPos 1 = WithLp.toLp 2 (Pi.single 0 (3 : ℝ)) := by simp [witnessDiscPos]
  have hdist01 : ‖witnessDiscPos 0 - witnessDiscPos 1‖ = 3 := by
    rw [h0, h1, zero_sub, norm_neg, norm_toLp_piSingle_zero]; norm_num
  have hdist10 : ‖witnessDiscPos 1 - witnessDiscPos 0‖ = 3 := by
    rw [norm_sub_rev, hdist01]
  have hadj : ∀ a b : Fin 2,
      ¬ (supportGraph (fun i j ↦ stateAdjMatrix 1 2 witnessDiscPos i j)
        (isGraphWeight_stateAdjMatrix 1 2 witnessDiscPos)).Adj a b := by
    intro a b hab
    rw [supportGraph_adj] at hab
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · simp at hab
    · rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), hdist01,
        expCommWeight_of_gt (by norm_num)] at hab
      exact lt_irrefl 0 hab
    · rw [stateAdjMatrix_apply_of_ne _ _ _ (by decide), hdist10,
        expCommWeight_of_gt (by norm_num)] at hab
      exact lt_irrefl 0 hab
    · simp at hab
  cases p with
  | cons h _ => exact hadj _ _ h

/-- Disconnected non-vacuity witness: at `σ = 1, R = 2`, `witnessDiscPos` has zero
algebraic connectivity. -/
theorem algebraicConnectivity_witnessDiscPos_eq_zero :
    algebraicConnectivity (fun i j ↦ stateAdjMatrix 1 2 witnessDiscPos i j)
      (isGraphWeight_stateAdjMatrix 1 2 witnessDiscPos).symm (by simp) = 0 := by
  refine le_antisymm ?_ (algebraicConnectivity_nonneg
    (isGraphWeight_stateAdjMatrix 1 2 witnessDiscPos).nonneg
    (isGraphWeight_stateAdjMatrix 1 2 witnessDiscPos).symm (by simp))
  by_contra! hpos
  exact not_supportGraph_witnessDiscPos_connected
    ((algebraicConnectivity_pos_iff_connected
      (isGraphWeight_stateAdjMatrix 1 2 witnessDiscPos) (by simp)).mp hpos)

/-- Disconnected counterexample to strict first eigenvalue gap $\lambda_1 < \lambda_2$: on
`witnessDiscPos` at $\sigma = 1, R = 2$, both $\lambda_1$ and $\lambda_2$ equal `0`.
-/
theorem witnessDiscPos_ascLapSpectrum_zero_eq_one :
    ascLapSpectrum (fun i j ↦ stateAdjMatrix 1 2 witnessDiscPos i j)
        (isGraphWeight_stateAdjMatrix 1 2 witnessDiscPos).symm 0 =
      ascLapSpectrum (fun i j ↦ stateAdjMatrix 1 2 witnessDiscPos i j)
        (isGraphWeight_stateAdjMatrix 1 2 witnessDiscPos).symm 1 := by
  have hw := isGraphWeight_stateAdjMatrix 1 2 witnessDiscPos
  have h0 : ascLapSpectrum (fun i j ↦ stateAdjMatrix 1 2 witnessDiscPos i j) hw.symm 0 = 0 :=
    ascLapSpectrum_zero hw.nonneg hw.symm
  have h1 : ascLapSpectrum (fun i j ↦ stateAdjMatrix 1 2 witnessDiscPos i j) hw.symm 1 = 0 := by
    have hidx : (1 : Fin (Fintype.card (Fin 2))) = ⟨1, by simp⟩ := rfl
    rw [hidx, ← algebraicConnectivity_eq_ascLapSpectrum_one (hcard := by simp)]
    exact algebraicConnectivity_witnessDiscPos_eq_zero
  exact h0.trans h1.symm

open scoped Matrix.Norms.Elementwise in
/-- Non-vacuity witness for trajectory differentiation: moving agent `1` linearly along the first
coordinate axis at `t₀ = 0` with `σ = 1, R = 2` satisfies all hypotheses of
`hasDerivAt_stateLapMatrix`. -/
theorem hasDerivAt_stateLapMatrix_witness :
    let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun t i ↦
      if i = 0 then 0 else WithLp.toLp 2 (Pi.single 0 (t + 1))
    let x' : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then 0 else WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
    HasDerivAt (fun t ↦ stateLapMatrix 1 2 (x t))
      (lapMatrix (fun i j ↦ stateAdjMatrixDeriv 1 2 (x 0) x' i j)) 0 := by
  intro x x'
  have hx : ∀ i : Fin 2, HasDerivAt (fun t ↦ x t i) (x' i) 0 := by
    intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa [x, x'] using hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
    · have heq : (fun t : ℝ ↦ x t 1) =
          fun t : ℝ ↦ (t + 1) • WithLp.toLp 2 (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) := by
        ext t k
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [x]
      have hx1 : x' 1 = WithLp.toLp 2 (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) := rfl
      rw [heq, hx1]
      have hscal : HasDerivAt (fun t : ℝ ↦ t + 1) 1 0 := (hasDerivAt_id' (0 : ℝ)).add_const 1
      simpa using hscal.smul_const (WithLp.toLp 2 (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ))
  have hpos : ∀ i j : Fin 2, i ≠ j → x 0 i ≠ x 0 j := by
    intro i j hij h
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hij rfl
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x] at hc
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x] at hc
    · exact hij rfl
  have h0 : x 0 0 = 0 := by simp [x]
  have h1 : x 0 1 = WithLp.toLp 2 (Pi.single 0 (1 : ℝ)) := by simp [x]
  have hdist01 : ‖x 0 0 - x 0 1‖ = 1 := by
    rw [h0, h1, zero_sub, norm_neg, norm_toLp_piSingle_zero, abs_one]
  have hdist10 : ‖x 0 1 - x 0 0‖ = 1 := by
    rw [norm_sub_rev, hdist01]
  have hneR : ∀ i j : Fin 2, i ≠ j → ‖x 0 i - x 0 j‖ ≠ (2 : ℝ) := by
    intro i j hij
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact (hij rfl).elim
    · rw [hdist01]; norm_num
    · rw [hdist10]; norm_num
    · exact (hij rfl).elim
  exact hasDerivAt_stateLapMatrix 1 2 hx hpos hneR

end Witnesses

end Papers.arxiv_1606_03641
