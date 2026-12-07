module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Xiangke Wang, Ziyan Luo, "Dual
   Quaternion Matrices in Multi-Agent Formation Control", arXiv:2204.01229,
   https://arxiv.org/abs/2204.01229. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01229.DualQuatMatrix
public import Papers.arxiv_2204_01229.FormationGraph
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Dual Quaternion Laplacian Matrices and Multi-Agent Formation Control

This module formalizes Sections 4 and 5 of Qi, Wang, and Luo (`arXiv:2204.01229`):

1. **Geršgorin-type theorem (`\ref{Gershgorin}`)**: every eigenvalue `λ̂ ∈ ℝ[ε]` of a Hermitian
   dual quaternion matrix `Ĥ ∈ ℍ[ℝ[ε]]^{n × n}` belongs to at least one Geršgorin disc
   `S_i = { λ̂ ∈ ℝ[ε] : |λ̂ - ĥ_{ii}| ≤ ∑_{j ≠ i} |ĥ_{ij}| }`.
2. **Dual quaternion adjacency and Laplacian matrices (`\ref{PSD}`)**: given an undirected
   mutual visibility graph `G : SimpleGraph V` with degree matrix `D(G)` and a dual quaternion
   adjacency matrix `Ĥ` (`IsDualQuatAdjMatrix G Ĥ`), the dual quaternion Laplacian matrix
   `L̂(Ĥ) = D(G) - Ĥ` is Hermitian, all its eigenvalues are nonnegative dual numbers, and
   `L̂(Ĥ)` is positive semi-definite (`IsDualQuatPSD (dualQuatLaplacian G Ĥ)`).
3. **Closed-loop multi-agent formation kinematics and asymptotic stability (Section 5)**:
   under the distributed Laplacian feedback `û_i = -(L̂ ẑ)_i`, the closed-loop trajectory
   `ẑ(t) = U diag(e^{-σ_1 t}, ..., e^{-σ_n t}) U^* ẑ(0)` solves `d/dt ẑ(t) = -L̂ ẑ(t)` and
   converges exponentially to the equilibrium manifold `ker(L̂)` whenever `L̂` has one zero
   eigenvalue and `n - 1` appreciable positive eigenvalues.
4. **Intended-domain non-vacuity and source discrepancies**: a 3-agent rigid-body cycle `K_3`
   demonstrating joint non-vacuity of all hypotheses, plus compiling counterexamples for the
   source discrepancies documented in `README.md` (`## Formalization Notes`).

## Main declarations

- `gershgorinDisc`, `IsHermitian.eigenvalue_mem_gershgorinDisc` (`\ref{Gershgorin}`).
- `degreeMatrix`, `IsDualQuatAdjMatrix`, `relConfigAdj_isDualQuatAdjMatrix`,
  `realAdjMatrix_isDualQuatAdjMatrix`, `dualQuatLaplacian`, `dualQuatLaplacian_isHermitian`,
  `dualQuatLaplacian_eigenvalue_nonneg`, `dualQuatLaplacian_isDualQuatPSD` (`\ref{PSD}`).
- `dualExpNeg`, `laplacianFlow`, `hasDerivAt_laplacianFlow`, `tendsto_laplacianFlow_atTop`,
  `tendsto_dualQuatLaplacianFlow_atTop`, `exists_unitary_diag_laplacianFlow_tendsto_atTop`,
  `laplacianLimit_eq_single_eigenvector_of_unique_zero`,
  `relConfigAdj_laplacian_unique_zero_eigenvalue`,
  `neg_dualQuatLaplacian_mulVec_eq_neighbor_sum`
  (Section 5 closed-loop ODE and asymptotic convergence).
- `threeAgentCycle_nonvacuous`, `erratum_logAdj_not_isDualQuatAdjMatrix`,
  `erratum_principalLogAdj_not_isDualQuatAdjMatrix`,
  `erratum_logAdj_laplacian_not_isDualQuatPSD`, `erratum_controlLaw_mismatch`.

## Source correspondence

- `main.tex`, Section 4 (`\ref{Gershgorin}`, `\ref{PSD}`) and
  Section 5 (`\eqref{control}`).
-/

public section

namespace Papers.arxiv_2204_01229

open DualNumber TrivSqZeroExt Filter Topology
open scoped Quaternion Matrix RealInnerProductSpace DualNumber.Order

private lemma coe_dualNumber_mul_comm (mu : ℝ[ε]) (q : ℍ[ℝ[ε]]) :
    (mu : ℍ[ℝ[ε]]) * q = q * (mu : ℍ[ℝ[ε]]) := by
  apply dqExt <;> ext <;> simp <;> ring

private lemma quat_re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### 1. Geršgorin-type theorem for Hermitian dual quaternion matrices (`\ref{Gershgorin}`) -/

section Gershgorin

private lemma dualNorm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ[ε]]) :
    Quaternion.dualNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Quaternion.dualNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [(Quaternion.dualNorm_eq_zero_iff 0).mpr rfl]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (dualNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma dual_le_of_mul_le_of_fst_pos {p q r : ℝ[ε]} (hr : 0 < r.fst)
    (h : p * r ≤ q * r) : p ≤ q := by
  have hr_app : DualNumber.IsAppreciable r := DualNumber.isAppreciable_iff.mpr hr.ne'
  have hr_pos : (0 : ℝ[ε]) < r := DualNumber.lt_of_fst_lt hr
  have hrinv_nn : (0 : ℝ[ε]) ≤ Ring.inverse r :=
    (DualNumber.ringInverse_pos_of_pos_of_isAppreciable hr_pos hr_app).le
  have h' := DualNumber.mul_le_mul_of_nonneg_left h hrinv_nn
  rw [mul_comm (Ring.inverse r) (p * r), mul_comm (Ring.inverse r) (q * r),
    mul_assoc, mul_assoc, DualNumber.mul_ringInverse_of_isAppreciable hr_app,
    mul_one, mul_one] at h'
  exact h'

private lemma dualAbs_sub_self_le_nonneg {mu r : ℝ[ε]}
    (h : DualNumber.dualAbs (mu - r) ≤ r) : (0 : ℝ[ε]) ≤ mu := by
  have h1 : -r ≤ mu - r := (DualNumber.dualAbs_le_iff.mp h).1
  simpa using add_le_add_right h1 r

/-- The `i`-th Geršgorin disc `S_i = { λ̂ ∈ ℝ[ε] : |λ̂ - ĥ_{ii}| ≤ ∑_{j ≠ i} |ĥ_{ij}| }`
of a dual quaternion matrix `Ĥ` (`\ref{Gershgorin}`). -/
noncomputable def gershgorinDisc {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℍ[ℝ[ε]]) (i : n) : Set ℝ[ε] :=
  { lam : ℝ[ε] |
    DualNumber.dualAbs (lam - (H i i).re) ≤
      ∑ j ∈ Finset.univ.erase i, Quaternion.dualNorm (H i j) }

/-- Defining formula for `gershgorinDisc`. -/
theorem gershgorinDisc_def {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℍ[ℝ[ε]]) (i : n) :
    gershgorinDisc H i =
      { lam : ℝ[ε] |
        DualNumber.dualAbs (lam - (H i i).re) ≤
          ∑ j ∈ Finset.univ.erase i, Quaternion.dualNorm (H i j) } := by
  unfold gershgorinDisc
  rfl

/-- **Theorem `\ref{Gershgorin}` (Geršgorin-type theorem for Hermitian dual quaternion matrices)**:
every eigenvalue `λ̂ ∈ ℝ[ε]` of a Hermitian matrix `Ĥ : Matrix n n ℍ[ℝ[ε]]` lies in
`gershgorinDisc Ĥ i` for at least one index `i : n`. -/
theorem IsHermitian.eigenvalue_mem_gershgorinDisc {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℍ[ℝ[ε]]} (hH : H.IsHermitian) {lam : ℝ[ε]}
    (hlam : IsDualQuatEigenvalue H lam) :
    ∃ i : n, lam ∈ gershgorinDisc H i := by
  rw [isDualQuatEigenvalue_def, isDualQuatRightEigenvalue_def] at hlam
  obtain ⟨x, hx⟩ := hlam
  obtain ⟨hx_app, hx_eig⟩ := (isDualQuatRightEigenpair_iff H (lam : ℍ[ℝ[ε]]) x).mp hx
  obtain ⟨j₀, hj₀⟩ := (isAppreciableVec_def x).mp hx_app
  have : Nonempty n := ⟨j₀⟩
  obtain ⟨i, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ Quaternion.dualNorm (x j)) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  simp only [gershgorinDisc_def, Set.mem_ofPred_eq]
  have hrow : ∑ j : n, H i j * x j = (lam : ℍ[ℝ[ε]]) * x i := by
    have h1 := congrFun hx_eig i
    simp only [Matrix.mulVec, dotProduct] at h1
    rw [h1, coe_dualNumber_mul_comm]
  have hsplit : H i i * x i + ∑ j ∈ Finset.univ.erase i, H i j * x j = (lam : ℍ[ℝ[ε]]) * x i := by
    rwa [Finset.add_sum_erase Finset.univ (fun j ↦ H i j * x j) (Finset.mem_univ i)]
  have hHii : H i i = ((H i i).re : ℍ[ℝ[ε]]) := by
    have hstar : star (H i i) = H i i := congr_fun₂ hH.eq i i
    obtain ⟨d, hd⟩ := (star_eq_self_iff_exists_dualNumber (H i i)).mp hstar
    have hd_eq : (H i i).re = d := by ext <;> simp [hd]
    rw [hd_eq, hd]
  have hdiff : ((lam - (H i i).re : ℝ[ε]) : ℍ[ℝ[ε]]) * x i =
      ∑ j ∈ Finset.univ.erase i, H i j * x j := by
    have hsub : (lam : ℍ[ℝ[ε]]) * x i - H i i * x i =
        ∑ j ∈ Finset.univ.erase i, H i j * x j := (eq_sub_of_add_eq' hsplit).symm
    rw [← hsub, hHii, ← sub_mul]
    congr 1
    ext <;> simp
  have habs_eq : DualNumber.dualAbs (lam - (H i i).re) * Quaternion.dualNorm (x i) =
      Quaternion.dualNorm (∑ j ∈ Finset.univ.erase i, H i j * x j) := by
    rw [← dualNorm_coe_dual, ← Quaternion.dualNorm_mul, hdiff]
  have habs_rhs :
      Quaternion.dualNorm (∑ j ∈ Finset.univ.erase i, H i j * x j) ≤
        (∑ j ∈ Finset.univ.erase i, Quaternion.dualNorm (H i j)) * Quaternion.dualNorm (x i) := by
    refine (dualNorm_finset_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Quaternion.dualNorm_mul]
    exact DualNumber.mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j))
      (dualNorm_nonneg (H i j))
  rw [← habs_eq] at habs_rhs
  have hj₀_pos : 0 < (Quaternion.dualNorm (x j₀)).fst := by
    have hpos := dualNorm_pos_of_isAppreciable hj₀
    have happ := isAppreciable_iff_isAppreciable_dualNorm.mp hj₀
    rcases DualNumber.pos_iff.mp hpos with h1 | ⟨h1, _⟩
    · exact h1
    · exact absurd h1 (DualNumber.isAppreciable_iff.mp happ)
  have hi_pos : 0 < (Quaternion.dualNorm (x i)).fst := by
    rcases DualNumber.le_def.mp (hi_max j₀ (Finset.mem_univ j₀)) with hlt | ⟨heq, _⟩
    · exact lt_trans hj₀_pos hlt
    · exact heq ▸ hj₀_pos
  exact dual_le_of_mul_le_of_fst_pos hi_pos habs_rhs

end Gershgorin

/-! ### 2. Dual quaternion Laplacian matrices and PSD theorem (`\ref{PSD}`) -/

section LaplacianMatrices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree matrix `D(G) ∈ ℍ[ℝ[ε]]^{V × V}` of an undirected mutual visibility graph `G`,
diagonal with `D(G)_{ii} = d(i)` (Section 4). -/
def degreeMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℍ[ℝ[ε]] :=
  Matrix.diagonal fun i ↦ (G.degree i : ℍ[ℝ[ε]])

@[simp] theorem degreeMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    degreeMatrix G i j = if i = j then (G.degree i : ℍ[ℝ[ε]]) else 0 := by
  simp [degreeMatrix, Matrix.diagonal_apply]

theorem degreeMatrix_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeMatrix G).IsHermitian := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.conjTranspose_apply, degreeMatrix_apply]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    simp [h, hji]

/-- A matrix `Ĥ ∈ ℍ[ℝ[ε]]^{V × V}` is a **dual quaternion adjacency matrix** of `G` (Section 4)
if `Ĥ` is Hermitian, traceless (`Ĥ_{ii} = 0`), `Ĥ_{ij}` is a unit dual quaternion whenever
`G.Adj i j`, and `Ĥ_{ij} = 0` otherwise. -/
def IsDualQuatAdjMatrix (G : SimpleGraph V) (H : Matrix V V ℍ[ℝ[ε]]) : Prop :=
  H.IsHermitian ∧
    (∀ i : V, H i i = 0) ∧
    (∀ i j : V, G.Adj i j → isUnitDualQuat (H i j)) ∧
    (∀ i j : V, ¬ G.Adj i j → H i j = 0)

section
omit [Fintype V] [DecidableEq V]

/-- Defining formula for `IsDualQuatAdjMatrix`. -/
theorem isDualQuatAdjMatrix_def (G : SimpleGraph V) (H : Matrix V V ℍ[ℝ[ε]]) :
    IsDualQuatAdjMatrix G H ↔
      H.IsHermitian ∧
        (∀ i : V, H i i = 0) ∧
        (∀ i j : V, G.Adj i j → isUnitDualQuat (H i j)) ∧
        (∀ i j : V, ¬ G.Adj i j → H i j = 0) :=
  Iff.rfl

/-- Equivalence between `IsDualQuatAdjMatrix` and the upper-triangular `i < j` formulation in
`main.tex` (Section 4, line 467). -/
theorem isDualQuatAdjMatrix_iff_lt [LinearOrder V] (G : SimpleGraph V)
    (H : Matrix V V ℍ[ℝ[ε]]) :
    IsDualQuatAdjMatrix G H ↔
      H.IsHermitian ∧
        (∀ i : V, H i i = 0) ∧
        (∀ i j : V, i < j → G.Adj i j → isUnitDualQuat (H i j)) ∧
        (∀ i j : V, ¬ G.Adj i j → H i j = 0) := by
  rw [isDualQuatAdjMatrix_def]
  refine ⟨fun ⟨hh, hd, hu, hz⟩ ↦ ⟨hh, hd, fun i j _ hij ↦ hu i j hij, hz⟩,
    fun ⟨hh, hd, hu, hz⟩ ↦ ⟨hh, hd, fun i j hij ↦ ?_, hz⟩⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hu i j hlt hij
  · exact absurd hij (G.loopless.irrefl i)
  · have hji : G.Adj j i := (G.adj_comm i j).mp hij
    have hstar : H i j = star (H j i) := (congr_fun₂ hh.eq i j).symm
    rw [hstar]
    exact isUnitDualQuat_star (hu j i hgt hji)

/-- The relative configuration adjacency matrix `Ĉ(G)` of any unit dual quaternion assignment
is a dual quaternion adjacency matrix of `G`. -/
theorem relConfigAdj_isDualQuatAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : V → ℍ[ℝ[ε]]} (hq : ∀ v, isUnitDualQuat (q v)) :
    IsDualQuatAdjMatrix G (relConfigAdj G q) := by
  refine ⟨relConfigAdj_isHermitian G q,
    fun i ↦ relConfigAdj_diag_eq_zero G q i,
    fun i j hij ↦ relConfigAdj_entry_isUnitDualQuat G hq hij,
    fun i j hij ↦ by simp [relConfigAdj_apply, hij]⟩

/-- The real `(0, 1)`-adjacency matrix of any simple graph `G` is a dual quaternion adjacency
matrix of `G`. -/
theorem realAdjMatrix_isDualQuatAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsDualQuatAdjMatrix G
      (Matrix.of fun i j : V ↦ if G.Adj i j then (1 : ℍ[ℝ[ε]]) else 0) := by
  refine ⟨Matrix.ext fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hij : G.Adj i j
    · have hji : G.Adj j i := (G.adj_comm i j).mp hij
      simp [hij, hji]
    · have hji : ¬ G.Adj j i := fun h ↦ hij ((G.adj_comm i j).mpr h)
      simp [hij, hji]
  · simp
  · simp [hij, isUnitDualQuat_one]
  · simp [hij]

end

/-- The **dual quaternion Laplacian matrix** `L̂(Ĥ) = D(G) - Ĥ` associated with a dual quaternion
adjacency matrix `Ĥ` of `G` (Section 4). -/
def dualQuatLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix V V ℍ[ℝ[ε]]) : Matrix V V ℍ[ℝ[ε]] :=
  degreeMatrix G - H

/-- Defining formula for `dualQuatLaplacian`. -/
theorem dualQuatLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix V V ℍ[ℝ[ε]]) :
    dualQuatLaplacian G H = degreeMatrix G - H := by
  unfold dualQuatLaplacian
  rfl

@[simp] theorem dualQuatLaplacian_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix V V ℍ[ℝ[ε]]) (i j : V) :
    dualQuatLaplacian G H i j = (if i = j then (G.degree i : ℍ[ℝ[ε]]) else 0) - H i j := by
  simp [dualQuatLaplacian_def]

theorem dualQuatLaplacian_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Matrix V V ℍ[ℝ[ε]]} (hH : H.IsHermitian) :
    (dualQuatLaplacian G H).IsHermitian := by
  rw [dualQuatLaplacian_def, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    (degreeMatrix_isHermitian G).eq, hH.eq]

/-- Every eigenvalue `μ̂ ∈ ℝ[ε]` of a dual quaternion Laplacian matrix `L̂(Ĥ)` is a nonnegative
dual number (via Theorem `\ref{Gershgorin}`). -/
theorem dualQuatLaplacian_eigenvalue_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Matrix V V ℍ[ℝ[ε]]} (hH : IsDualQuatAdjMatrix G H) {mu : ℝ[ε]}
    (hmu : IsDualQuatEigenvalue (dualQuatLaplacian G H) mu) :
    (0 : ℝ[ε]) ≤ mu := by
  have hLherm := dualQuatLaplacian_isHermitian G hH.1
  obtain ⟨i, hi⟩ := IsHermitian.eigenvalue_mem_gershgorinDisc hLherm hmu
  simp only [gershgorinDisc_def, Set.mem_ofPred_eq] at hi
  have hdiag : (dualQuatLaplacian G H i i).re = (G.degree i : ℝ[ε]) := by
    simp only [dualQuatLaplacian_apply, ↓reduceIte, hH.2.1 i, sub_zero]
    ext <;> simp
  have hoff : ∑ j ∈ Finset.univ.erase i, Quaternion.dualNorm (dualQuatLaplacian G H i j) =
      (G.degree i : ℝ[ε]) := by
    have hterm : ∀ j ∈ Finset.univ.erase i,
        Quaternion.dualNorm (dualQuatLaplacian G H i j) = if G.Adj i j then (1 : ℝ[ε]) else 0 := by
      intro j hj
      have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simp only [dualQuatLaplacian_apply, hne, ↓reduceIte, zero_sub, dualNorm_neg]
      by_cases hadj : G.Adj i j
      · simp only [hadj, ↓reduceIte]
        exact (isUnitDualQuat_iff_dualNorm_eq_one _).mp (hH.2.2.1 i j hadj)
      · simp only [hadj, ↓reduceIte, hH.2.2.2 i j hadj]
        exact (Quaternion.dualNorm_eq_zero_iff 0).mpr rfl
    rw [Finset.sum_congr rfl hterm]
    have hfilter : (∑ j ∈ Finset.univ.erase i, if G.Adj i j then (1 : ℝ[ε]) else (0 : ℝ[ε])) =
        (((Finset.univ.erase i).filter (fun j ↦ G.Adj i j)).card : ℝ[ε]) := by
      simp [Finset.sum_boole]
    rw [hfilter]
    congr 1
    have hset : (Finset.univ.erase i).filter (fun j ↦ G.Adj i j) = G.neighborFinset i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h |>.symm, h⟩⟩
    rw [hset, SimpleGraph.card_neighborFinset_eq_degree]
  rw [hdiag, hoff] at hi
  exact dualAbs_sub_self_le_nonneg hi

/-- **Theorem `\ref{PSD}` (Positive semi-definiteness of Dual Quaternion Laplacian Matrices)**:
for every undirected graph `G` and dual quaternion adjacency matrix `Ĥ`, the dual quaternion
Laplacian matrix `L̂(Ĥ) = D(G) - Ĥ` is Hermitian, all its eigenvalues are nonnegative dual
numbers, and `L̂(Ĥ)` is positive semi-definite (`IsDualQuatPSD (dualQuatLaplacian G Ĥ)`). -/
theorem dualQuatLaplacian_isDualQuatPSD (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Matrix V V ℍ[ℝ[ε]]} (hH : IsDualQuatAdjMatrix G H) :
    IsDualQuatPSD (dualQuatLaplacian G H) ∧
      (∀ mu : ℝ[ε], IsDualQuatEigenvalue (dualQuatLaplacian G H) mu → (0 : ℝ[ε]) ≤ mu) := by
  have hLherm := dualQuatLaplacian_isHermitian G hH.1
  rw [IsHermitian.isDualQuatPSD_iff_forall_eigenvalue_nonneg hLherm]
  exact ⟨fun mu hmu ↦ dualQuatLaplacian_eigenvalue_nonneg G hH hmu,
    fun mu hmu ↦ dualQuatLaplacian_eigenvalue_nonneg G hH hmu⟩

private lemma quat_re_star_mul_self (a : ℍ[ℝ]) : (star a * a).re = ‖a‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq a
  rw [Quaternion.inner_def] at h
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star] at h ⊢
  linarith

private lemma dualQuatLaplacian_primal_quadForm_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Matrix V V ℍ[ℝ[ε]]} (hH : IsDualQuatAdjMatrix G H) (x₀ : V → ℍ[ℝ]) :
    2 * (quatQuadForm (Matrix.quatDualFst (dualQuatLaplacian G H)) x₀).re =
      ∑ i : V, ∑ j ∈ G.neighborFinset i, ‖x₀ i - qPrimal (H i j) * x₀ j‖ ^ 2 := by
  let L₀ := Matrix.quatDualFst (dualQuatLaplacian G H)
  let H₀ : V → V → ℍ[ℝ] := fun i j ↦ qPrimal (H i j)
  have hH₀_norm : ∀ i j : V, G.Adj i j → ‖H₀ i j‖ = 1 := fun i j hij ↦
    ((isUnitDualQuat_iff_norm_and_orth (H i j)).mp (hH.2.2.1 i j hij)).1
  have hterm : ∀ i j : V, G.Adj i j →
      ‖x₀ i - H₀ i j * x₀ j‖ ^ 2 =
        ‖x₀ i‖ ^ 2 + ‖x₀ j‖ ^ 2 - 2 * (star (x₀ i) * H₀ i j * x₀ j).re := by
    intro i j hij
    have h1 : ‖x₀ i - H₀ i j * x₀ j‖ ^ 2 =
        (star (x₀ i - H₀ i j * x₀ j) * (x₀ i - H₀ i j * x₀ j)).re :=
      (quat_re_star_mul_self _).symm
    have hunit : star (H₀ i j) * H₀ i j = 1 := by
      have hsq : (star (H₀ i j) * H₀ i j).re = 1 := by
        rw [quat_re_star_mul_self, hH₀_norm i j hij, one_pow]
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star] at hsq
      ext <;> simp <;> linarith
    have hmid : (star (x₀ i) * H₀ i j * x₀ j + star (x₀ j) * star (H₀ i j) * x₀ i).re =
        2 * (star (x₀ i) * H₀ i j * x₀ j).re := by
      have hstar : star (star (x₀ j) * star (H₀ i j) * x₀ i) =
          star (x₀ i) * H₀ i j * x₀ j := by
        simp [star_mul, mul_assoc]
      have hre : (star (x₀ j) * star (H₀ i j) * x₀ i).re =
          (star (x₀ i) * H₀ i j * x₀ j).re := by
        have h := congrArg QuaternionAlgebra.re hstar
        simp only [QuaternionAlgebra.re_star, zero_mul, add_zero] at h
        exact h
      rw [QuaternionAlgebra.re_add, hre]
      ring
    rw [h1, star_sub, sub_mul, mul_sub, mul_sub]
    simp only [QuaternionAlgebra.re_sub, star_mul, mul_assoc]
    have hprod : (star (x₀ j) * (star (H₀ i j) * (H₀ i j * x₀ j))).re = ‖x₀ j‖ ^ 2 := by
      rw [← mul_assoc (star (H₀ i j)), hunit, one_mul, quat_re_star_mul_self]
    simp only [mul_assoc, QuaternionAlgebra.re_add] at hmid
    rw [quat_re_star_mul_self, hprod]
    linarith [hmid]
  have hsum_adj : (∑ i : V, ∑ j ∈ G.neighborFinset i, ‖x₀ i - H₀ i j * x₀ j‖ ^ 2) =
      (∑ i : V, (G.degree i : ℝ) * ‖x₀ i‖ ^ 2) +
        (∑ i : V, ∑ j ∈ G.neighborFinset i, ‖x₀ j‖ ^ 2) -
        2 * ∑ i : V, ∑ j ∈ G.neighborFinset i, (star (x₀ i) * H₀ i j * x₀ j).re := by
    have hcongr : (∑ i : V, ∑ j ∈ G.neighborFinset i, ‖x₀ i - H₀ i j * x₀ j‖ ^ 2) =
        ∑ i : V, ∑ j ∈ G.neighborFinset i,
          (‖x₀ i‖ ^ 2 + ‖x₀ j‖ ^ 2 - 2 * (star (x₀ i) * H₀ i j * x₀ j).re) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      exact hterm i j ((G.mem_neighborFinset i j).mp hj)
    rw [hcongr]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, ← Finset.mul_sum]
  have hswap_norm : (∑ i : V, ∑ j ∈ G.neighborFinset i, ‖x₀ j‖ ^ 2) =
      ∑ i : V, (G.degree i : ℝ) * ‖x₀ i‖ ^ 2 := by
    have hite : ∀ i : V, (∑ j ∈ G.neighborFinset i, ‖x₀ j‖ ^ 2) =
        ∑ j : V, if G.Adj i j then ‖x₀ j‖ ^ 2 else 0 := fun i ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp [SimpleGraph.mem_neighborFinset]
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hite' : (∑ i : V, if G.Adj i j then ‖x₀ j‖ ^ 2 else 0) =
        ∑ i ∈ G.neighborFinset j, ‖x₀ j‖ ^ 2 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
    rw [hite', Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hqf : (quatQuadForm L₀ x₀).re =
      (∑ i : V, (G.degree i : ℝ) * ‖x₀ i‖ ^ 2) -
        ∑ i : V, ∑ j ∈ G.neighborFinset i, (star (x₀ i) * H₀ i j * x₀ j).re := by
    rw [quatQuadForm_def, quatVecInner_def, quat_re_finset_sum]
    have hrow : ∀ i : V, (star (x₀ i) * (L₀ *ᵥ x₀) i).re =
        (G.degree i : ℝ) * ‖x₀ i‖ ^ 2 -
          ∑ j ∈ G.neighborFinset i, (star (x₀ i) * H₀ i j * x₀ j).re := fun i ↦ by
      have hmv : (L₀ *ᵥ x₀) i = ∑ j : V, L₀ i j * x₀ j := rfl
      have hL₀_ij : ∀ j : V, L₀ i j =
          qPrimal (if i = j then (G.degree i : ℍ[ℝ[ε]]) else 0) - H₀ i j := fun j ↦ by
        dsimp only [L₀, H₀]
        rw [Matrix.quatDualFst_apply, dualQuatLaplacian_apply, ← qPrimal_def]
        exact qPrimal_sub _ _
      have hterm_re : ∀ j : V,
          (star (x₀ i) * (L₀ i j * x₀ j)).re =
            (star (x₀ i) *
              (qPrimal (if i = j then (G.degree i : ℍ[ℝ[ε]]) else 0) * x₀ j)).re -
              (star (x₀ i) * (H₀ i j * x₀ j)).re := fun j ↦ by
        rw [hL₀_ij j, sub_mul, mul_sub, QuaternionAlgebra.re_sub]
      rw [hmv, Finset.mul_sum, quat_re_finset_sum]
      simp_rw [hterm_re, Finset.sum_sub_distrib]
      congr 1
      · have hdiag_term : ∀ j : V,
            (star (x₀ i) *
              (qPrimal (if i = j then (G.degree i : ℍ[ℝ[ε]]) else 0) * x₀ j)).re =
              if i = j then (G.degree i : ℝ) * ‖x₀ i‖ ^ 2 else 0 := fun j ↦ by
          by_cases hij : i = j
          · subst hij
            have hqp_nat : qPrimal (G.degree i : ℍ[ℝ[ε]]) = ((G.degree i : ℝ) : ℍ[ℝ]) := by
              rw [qPrimal_def]
              ext <;> simp
            have hcoe : ((G.degree i : ℝ) : ℍ[ℝ]) * x₀ i = (G.degree i : ℝ) • x₀ i :=
              Quaternion.coe_mul_eq_smul (G.degree i : ℝ) (x₀ i)
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              hqp_nat, hcoe, mul_smul_comm, QuaternionAlgebra.re_smul, smul_eq_mul,
              quat_re_star_mul_self]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
              qPrimal_zero, zero_mul, mul_zero, QuaternionAlgebra.re_zero]
        rw [Finset.sum_congr rfl fun j _ ↦ hdiag_term j]
        simp
      · have hoff_term : ∀ j : V, (star (x₀ i) * (H₀ i j * x₀ j)).re =
            if G.Adj i j then (star (x₀ i) * H₀ i j * x₀ j).re else 0 := fun j ↦ by
          by_cases hadj : G.Adj i j
          · simp [hadj, mul_assoc]
          · have h0 : H₀ i j = 0 := by simp [H₀, hH.2.2.2 i j hadj]
            simp [hadj, h0]
        simp_rw [hoff_term]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp [SimpleGraph.mem_neighborFinset]
    simp_rw [hrow, Finset.sum_sub_distrib]
  rw [hsum_adj, hswap_norm, hqf]
  ring

/-- **Section 5 spectral property of dual quaternion Laplacians**: every eigenvalue `μ̂ ∈ ℝ[ε]`
of a dual quaternion Laplacian matrix `L̂(Ĥ)` is either exact zero (`μ̂ = 0`) or appreciable and
strictly positive (`0 < μ̂ ∧ DualNumber.IsAppreciable μ̂`); no dual quaternion Laplacian has a
nonzero infinitesimal eigenvalue. -/
theorem dualQuatLaplacian_eigenvalue_zero_or_appreciable_pos
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Matrix V V ℍ[ℝ[ε]]} (hH : IsDualQuatAdjMatrix G H) {mu : ℝ[ε]}
    (hmu : IsDualQuatEigenvalue (dualQuatLaplacian G H) mu) :
    mu = 0 ∨ ((0 : ℝ[ε]) < mu ∧ DualNumber.IsAppreciable mu) := by
  have hnn := dualQuatLaplacian_eigenvalue_nonneg G hH hmu
  rcases DualNumber.nonneg_iff.mp hnn with hpos | ⟨hfst0, _⟩
  · exact Or.inr ⟨DualNumber.lt_of_fst_lt hpos, DualNumber.isAppreciable_iff.mpr hpos.ne'⟩
  · left
    rw [isDualQuatEigenvalue_def, isDualQuatRightEigenvalue_def] at hmu
    obtain ⟨x, hx⟩ := hmu
    have heig : IsDualQuatEigenpair (dualQuatLaplacian G H) mu x :=
      (isDualQuatEigenpair_def _ _ _).mpr hx
    have hLherm := dualQuatLaplacian_isHermitian G hH.1
    have hp := hx.primal_rightEigenpair
    let x₀ : V → ℍ[ℝ] := fun i ↦ qPrimal (x i)
    have hAx₀ : Matrix.quatDualFst (dualQuatLaplacian G H) *ᵥ x₀ = 0 := by
      funext i
      have hi := congrFun ((Matrix.isRightEigenpair_iff _ _ _).mp hp).2 i
      simpa [x₀, hfst0] using hi
    have hqf0 : (quatQuadForm (Matrix.quatDualFst (dualQuatLaplacian G H)) x₀).re = 0 := by
      simp [hAx₀]
    have hsum_eq :
        ∑ i : V, ∑ j ∈ G.neighborFinset i, ‖x₀ i - qPrimal (H i j) * x₀ j‖ ^ 2 = 0 := by
      rw [← dualQuatLaplacian_primal_quadForm_eq G hH x₀, hqf0, mul_zero]
    have hterm_zero : ∀ i : V, ∀ j ∈ G.neighborFinset i,
        ‖x₀ i - qPrimal (H i j) * x₀ j‖ ^ 2 = 0 := fun i j hj ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp hsum_eq i (Finset.mem_univ i)) j hj
    have hedge : ∀ i j : V, G.Adj i j → x₀ i = qPrimal (H i j) * x₀ j := fun i j hij ↦ by
      have hsq0 := hterm_zero i j ((G.mem_neighborFinset i j).mpr hij)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    have hray := heig.dualPart_eq_rayleigh hLherm
    have hL1_diag : ∀ i : V, Matrix.quatDualSnd (dualQuatLaplacian G H) i i = 0 := fun i ↦ by
      rw [Matrix.quatDualSnd_apply, dualQuatLaplacian_apply]
      simp only [↓reduceIte, hH.2.1 i, sub_zero]
      ext <;> simp
    have hL1_off : ∀ i j : V, i ≠ j →
        Matrix.quatDualSnd (dualQuatLaplacian G H) i j = -qDual (H i j) := fun i j hij ↦ by
      rw [Matrix.quatDualSnd_apply, dualQuatLaplacian_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_sub, ← qDual_def, qDual_neg]
    have hL1_nadj : ∀ i j : V, ¬ G.Adj i j →
        Matrix.quatDualSnd (dualQuatLaplacian G H) i j = 0 := fun i j hij ↦ by
      by_cases heq : i = j
      · subst heq; exact hL1_diag i
      · rw [hL1_off i j heq, hH.2.2.2 i j hij, qDual_zero, neg_zero]
    have hquad_snd : (quatQuadForm (Matrix.quatDualSnd (dualQuatLaplacian G H)) x₀).re = 0 := by
      rw [quatQuadForm_def, quatVecInner_def]
      have hre_sum :
          (∑ i : V, star (x₀ i) * (Matrix.quatDualSnd (dualQuatLaplacian G H) *ᵥ x₀) i).re =
            ∑ i : V, ∑ j : V,
              (star (x₀ i) * Matrix.quatDualSnd (dualQuatLaplacian G H) i j * x₀ j).re := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [quat_re_finset_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [quat_re_finset_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc]
      rw [hre_sum]
      have hadj_only : ∀ i j : V,
          (star (x₀ i) * Matrix.quatDualSnd (dualQuatLaplacian G H) i j * x₀ j).re =
            if G.Adj i j then -(star (x₀ i) * qDual (H i j) * x₀ j).re else 0 := fun i j ↦ by
        by_cases hij : G.Adj i j
        · have hne : i ≠ j := G.ne_of_adj hij
          rw [hL1_off i j hne]
          simp [hij]
        · rw [hL1_nadj i j hij]
          simp [hij]
      simp_rw [hadj_only]
      have hsymm : ∀ i j : V,
          (if G.Adj i j then -(star (x₀ i) * qDual (H i j) * x₀ j).re else 0) +
            (if G.Adj j i then -(star (x₀ j) * qDual (H j i) * x₀ i).re else 0) = 0 := fun i j ↦ by
        by_cases hij : G.Adj i j
        · have hji : G.Adj j i := (G.adj_comm i j).mp hij
          simp only [hij, hji, ↓reduceIte]
          have hxi : x₀ i = qPrimal (H i j) * x₀ j := hedge i j hij
          have hH_herm : star (H i j) = H j i := congr_fun₂ hH.1.eq j i
          have hH1_ji : qDual (H j i) = star (qDual (H i j)) := by
            simpa using congrArg qDual hH_herm.symm
          have hterm1 : (star (x₀ i) * qDual (H i j) * x₀ j).re =
              (star (x₀ j) * (star (qPrimal (H i j)) * qDual (H i j)) * x₀ j).re := by
            rw [hxi, star_mul]
            simp only [mul_assoc]
          have hterm2 : (star (x₀ j) * qDual (H j i) * x₀ i).re =
              (star (x₀ j) * (star (qDual (H i j)) * qPrimal (H i j)) * x₀ j).re := by
            rw [hxi, hH1_ji]
            simp only [mul_assoc]
          have horth' : star (qPrimal (H i j)) * qDual (H i j) +
              star (qDual (H i j)) * qPrimal (H i j) = 0 :=
            ((isUnitDualQuat_iff_norm_and_star_orth (H i j)).mp (hH.2.2.1 i j hij)).2
          rw [hterm1, hterm2]
          have hadd : (star (x₀ j) * (star (qPrimal (H i j)) * qDual (H i j)) * x₀ j).re +
              (star (x₀ j) * (star (qDual (H i j)) * qPrimal (H i j)) * x₀ j).re =
              (star (x₀ j) * (star (qPrimal (H i j)) * qDual (H i j) +
                star (qDual (H i j)) * qPrimal (H i j)) * x₀ j).re := by
            simp only [mul_add, add_mul, QuaternionAlgebra.re_add]
          linarith [show (star (x₀ j) * (star (qPrimal (H i j)) * qDual (H i j) +
            star (qDual (H i j)) * qPrimal (H i j)) * x₀ j).re = 0 by rw [horth']; simp]
        · have hji : ¬ G.Adj j i := fun h ↦ hij ((G.adj_comm i j).mpr h)
          simp [hij, hji]
      have hdouble : (∑ i : V, ∑ j : V,
          if G.Adj i j then -(star (x₀ i) * qDual (H i j) * x₀ j).re else 0) +
          (∑ i : V, ∑ j : V,
            if G.Adj i j then -(star (x₀ i) * qDual (H i j) * x₀ j).re else 0) = 0 := by
        nth_rw 2 [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun j _ ↦ hsymm i j
      linarith
    have hsnd0 : mu.snd = 0 := by
      rw [hray, hquad_snd, zero_div]
    exact TrivSqZeroExt.ext hfst0 hsnd0

end LaplacianMatrices

/-! ### 3. Multi-agent formation control dynamics and asymptotic stability (Section 5) -/

section FormationDynamics

/-- Dual-number exponential `e^{-s t} = e^{-a t} (1 - b t ε) ∈ ℝ[ε]` for `s = a + b ε ∈ ℝ[ε]`
and time `t : ℝ` (Section 5). -/
noncomputable def dualExpNeg (s : ℝ[ε]) (t : ℝ) : ℝ[ε] :=
  Real.exp (-s.fst * t) • (1 : ℝ[ε]) - (Real.exp (-s.fst * t) * s.snd * t) • (inr (1 : ℝ) : ℝ[ε])

@[simp] theorem dualExpNeg_zero_eigenvalue (t : ℝ) : dualExpNeg 0 t = 1 := by
  simp [dualExpNeg]

theorem dualExpNeg_zero_time (s : ℝ[ε]) : dualExpNeg s 0 = 1 := by
  simp [dualExpNeg]

/-- Derivative identity for the primal and dual quaternion parts of `e^{-s t} c` in `ℍ[ℝ]`. -/
theorem hasDerivAt_dualExpNeg_mul (s : ℝ[ε]) (c : ℍ[ℝ[ε]]) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ qPrimal ((dualExpNeg s u : ℍ[ℝ[ε]]) * c))
      (qPrimal (((-s * dualExpNeg s t : ℝ[ε]) : ℍ[ℝ[ε]]) * c)) t ∧
    HasDerivAt (fun u : ℝ ↦ qDual ((dualExpNeg s u : ℍ[ℝ[ε]]) * c))
      (qDual (((-s * dualExpNeg s t : ℝ[ε]) : ℍ[ℝ[ε]]) * c)) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ -s.fst * u) (-s.fst) t := by
    simpa using (hasDerivAt_id t).const_mul (-s.fst)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-s.fst * u))
      (Real.exp (-s.fst * t) * (-s.fst)) t :=
    (Real.hasDerivAt_exp (-s.fst * t)).comp t hlin
  have hlin2 : HasDerivAt (fun u : ℝ ↦ s.snd * u) s.snd t := by
    simpa using (hasDerivAt_id t).const_mul s.snd
  have hprod : HasDerivAt (fun u : ℝ ↦ Real.exp (-s.fst * u) * (s.snd * u))
      ((Real.exp (-s.fst * t) * (-s.fst)) * (s.snd * t) +
        Real.exp (-s.fst * t) * s.snd) t :=
    hexp.mul hlin2
  refine ⟨?_, ?_⟩
  · have hfun : (fun u : ℝ ↦ qPrimal ((dualExpNeg s u : ℍ[ℝ[ε]]) * c)) =
        fun u : ℝ ↦ Real.exp (-s.fst * u) • qPrimal c := by
      funext u
      ext <;> simp [dualExpNeg, qPrimal_mul, qPrimal_coe_dual]
    rw [hfun]
    have hd := hexp.smul_const (qPrimal c)
    convert hd using 1
    ext <;> simp [dualExpNeg, qPrimal_mul, qPrimal_coe_dual] <;> ring
  · have hfun : (fun u : ℝ ↦ qDual ((dualExpNeg s u : ℍ[ℝ[ε]]) * c)) =
        fun u : ℝ ↦ Real.exp (-s.fst * u) • qDual c -
          (Real.exp (-s.fst * u) * (s.snd * u)) • qPrimal c := by
      funext u
      ext <;> simp [dualExpNeg, qDual_mul, qPrimal_coe_dual, qDual_coe_dual] <;> ring
    rw [hfun]
    have hd := (hexp.smul_const (qDual c)).sub (hprod.smul_const (qPrimal c))
    convert hd using 1
    ext <;> simp [dualExpNeg, qDual_mul, qPrimal_coe_dual, qDual_coe_dual] <;> ring

private lemma qPrimal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ[ε]]) :
    qPrimal (∑ i ∈ s, f i) = ∑ i ∈ s, qPrimal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma qDual_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ[ε]]) :
    qDual (∑ i ∈ s, f i) = ∑ i ∈ s, qDual (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma tendsto_finset_sum' {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) (f : ι → ℝ → α) (l : ι → α)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Exponential decay `e^{-s t} → 0` as `t → +∞` whenever `s.fst > 0`. -/
theorem tendsto_dualExpNeg_atTop_of_pos {s : ℝ[ε]} (hs : 0 < s.fst) :
    Tendsto (fun t : ℝ ↦ dualExpNeg s t) atTop (nhds 0) := by
  have hscale : Tendsto (fun t : ℝ ↦ s.fst * t) atTop atTop :=
    tendsto_id.const_mul_atTop hs
  have h0 : Tendsto (fun x : ℝ ↦ x ^ 0 * Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 : Tendsto (fun x : ℝ ↦ x ^ 1 * Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-s.fst * t)) atTop (nhds 0) := by
    have hc := h0.comp hscale
    simpa [Function.comp_def, neg_mul] using hc
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-s.fst * t) * s.snd * t) atTop (nhds 0) := by
    have hc : Tendsto (fun t : ℝ ↦ (s.snd / s.fst) * ((s.fst * t) ^ 1 * Real.exp (-(s.fst * t))))
        atTop (nhds 0) := by
      simpa [Function.comp_def] using (h1.comp hscale).const_mul (s.snd / s.fst)
    have hs_ne : s.fst ≠ 0 := ne_of_gt hs
    have hfun : (fun t : ℝ ↦ (s.snd / s.fst) * ((s.fst * t) ^ 1 * Real.exp (-(s.fst * t)))) =
        fun t : ℝ ↦ Real.exp (-s.fst * t) * s.snd * t := by
      funext t
      simp only [pow_one, neg_mul]
      field_simp
    rwa [hfun] at hc
  have hsum : Tendsto (fun t : ℝ ↦
      Real.exp (-s.fst * t) • (1 : ℝ[ε]) -
        (Real.exp (-s.fst * t) * s.snd * t) • (inr (1 : ℝ) : ℝ[ε])) atTop (nhds 0) := by
    have ha := hexp0.smul_const (1 : ℝ[ε])
    have hb := hexp1.smul_const (inr (1 : ℝ) : ℝ[ε])
    simpa using ha.sub hb
  exact hsum

/-- Explicit closed-loop trajectory `ẑ(t) = U diag(e^{-σ_1 t}, ..., e^{-σ_n t}) U^* ẑ_0`
solving `d/dt ẑ(t) = -L̂ ẑ(t)` (Section 5, `\eqref{control}`). -/
noncomputable def laplacianFlow {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℍ[ℝ[ε]]) (sigma : n → ℝ[ε]) (z₀ : n → ℍ[ℝ[ε]]) (t : ℝ) :
    n → ℍ[ℝ[ε]] :=
  (U * Matrix.diagonal (fun i ↦ (dualExpNeg (sigma i) t : ℍ[ℝ[ε]])) * Uᴴ) *ᵥ z₀

theorem laplacianFlow_zero {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℍ[ℝ[ε]]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ[ε]]))
    (sigma : n → ℝ[ε]) (z₀ : n → ℍ[ℝ[ε]]) :
    laplacianFlow U sigma z₀ 0 = z₀ := by
  have hU_mul_h : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).2
  simp [laplacianFlow, dualExpNeg_zero_time, hU_mul_h]

private lemma mul_diagonal_mulVec_entry {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℍ[ℝ[ε]]) (d : n → ℝ[ε]) (w : n → ℍ[ℝ[ε]]) (i : n) :
    ((U * Matrix.diagonal fun k ↦ (d k : ℍ[ℝ[ε]])) *ᵥ w) i =
      ∑ k : n, (d k : ℍ[ℝ[ε]]) * (U i k * w k) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : (∑ k : n, U i m * (if m = k then (d m : ℍ[ℝ[ε]]) else 0) * w k) =
      U i m * (d m : ℍ[ℝ[ε]]) * w m := by
    simp
  rw [h1, ← coe_dualNumber_mul_comm (d m) (U i m), mul_assoc]

private lemma laplacianFlow_entry_eq {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℍ[ℝ[ε]]) (sigma : n → ℝ[ε]) (z₀ : n → ℍ[ℝ[ε]]) (i : n) (u : ℝ) :
    laplacianFlow U sigma z₀ u i =
      ∑ k : n, (dualExpNeg (sigma k) u : ℍ[ℝ[ε]]) * (U i k * (Uᴴ *ᵥ z₀) k) := by
  unfold laplacianFlow
  have hmv := congrFun
    (Matrix.mulVec_mulVec z₀ (U * Matrix.diagonal fun k ↦ (dualExpNeg (sigma k) u : ℍ[ℝ[ε]])) Uᴴ) i
  exact hmv.symm.trans (mul_diagonal_mulVec_entry U (fun k ↦ dualExpNeg (sigma k) u) (Uᴴ *ᵥ z₀) i)

/-- **Closed-loop multi-agent dynamics (Section 5)**: for any Hermitian Laplacian `L̂` with
unitary diagonalization `U^* L̂ U = diag(σ_1, ..., σ_n)`, the trajectory
`ẑ(t) = laplacianFlow U σ z₀ t` satisfies `d/dt ẑ_i(t) = -(L̂ ẑ(t))_i` (in both primal and dual
quaternion components) for every agent `i` and all `t : ℝ`. -/
theorem hasDerivAt_laplacianFlow {n : Type*} [Fintype n] [DecidableEq n]
    {L U : Matrix n n ℍ[ℝ[ε]]} {sigma : n → ℝ[ε]}
    (hU : U ∈ unitary (Matrix n n ℍ[ℝ[ε]]))
    (hdiag : Uᴴ * L * U = Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])))
    (z₀ : n → ℍ[ℝ[ε]]) (i : n) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ qPrimal (laplacianFlow U sigma z₀ u i))
      (qPrimal (-(L *ᵥ laplacianFlow U sigma z₀ t) i)) t ∧
    HasDerivAt (fun u : ℝ ↦ qDual (laplacianFlow U sigma z₀ u i))
      (qDual (-(L *ᵥ laplacianFlow U sigma z₀ t) i)) t := by
  have hU_mul_h : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).2
  have hUhU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).1
  have hL_eq : L = U * Matrix.diagonal (fun k ↦ (sigma k : ℍ[ℝ[ε]])) * Uᴴ := by
    calc L = (U * Uᴴ) * L * (U * Uᴴ) := by rw [hU_mul_h, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * L * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k ↦ (sigma k : ℍ[ℝ[ε]])) * Uᴴ := by rw [hdiag]
  let w : n → ℍ[ℝ[ε]] := Uᴴ *ᵥ z₀
  have hrhs : -(L *ᵥ laplacianFlow U sigma z₀ t) i =
      ∑ k : n, (((-sigma k * dualExpNeg (sigma k) t : ℝ[ε]) : ℍ[ℝ[ε]]) * (U i k * w k)) := by
    have hLflow : L *ᵥ laplacianFlow U sigma z₀ t =
        ((U * Matrix.diagonal (fun k ↦
          ((sigma k * dualExpNeg (sigma k) t : ℝ[ε]) : ℍ[ℝ[ε]]))) * Uᴴ) *ᵥ z₀ := by
      simp only [laplacianFlow, Matrix.mulVec_mulVec]
      congr 1
      calc L * (U * Matrix.diagonal (fun k ↦ (dualExpNeg (sigma k) t : ℍ[ℝ[ε]])) * Uᴴ)
          = (U * Matrix.diagonal (fun k ↦ (sigma k : ℍ[ℝ[ε]])) * Uᴴ) *
              (U * Matrix.diagonal (fun k ↦ (dualExpNeg (sigma k) t : ℍ[ℝ[ε]])) * Uᴴ) := by
              rw [hL_eq]
        _ = U * (Matrix.diagonal (fun k ↦ (sigma k : ℍ[ℝ[ε]])) * (Uᴴ * U) *
              Matrix.diagonal (fun k ↦ (dualExpNeg (sigma k) t : ℍ[ℝ[ε]]))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k ↦ (sigma k : ℍ[ℝ[ε]])) *
              Matrix.diagonal (fun k ↦ (dualExpNeg (sigma k) t : ℍ[ℝ[ε]]))) * Uᴴ := by
              rw [hUhU, Matrix.mul_one]
        _ = U * Matrix.diagonal (fun k ↦
              ((sigma k * dualExpNeg (sigma k) t : ℝ[ε]) : ℍ[ℝ[ε]])) * Uᴴ := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal]
              refine Matrix.diagonal_eq_diagonal_iff.mpr fun k ↦ ?_
              ext <;> simp
    have hmv := congrFun (Matrix.mulVec_mulVec z₀
      (U * Matrix.diagonal fun k ↦ ((sigma k * dualExpNeg (sigma k) t : ℝ[ε]) : ℍ[ℝ[ε]])) Uᴴ) i
    rw [hLflow, ← hmv,
      mul_diagonal_mulVec_entry U (fun k ↦ sigma k * dualExpNeg (sigma k) t) (Uᴴ *ᵥ z₀) i]
    simp only [← Finset.sum_neg_distrib, w]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    apply dqExt <;> ext <;> simp
  refine ⟨?_, ?_⟩
  · have hfn : (fun u : ℝ ↦ qPrimal (laplacianFlow U sigma z₀ u i)) =
        fun u : ℝ ↦ ∑ k : n, qPrimal ((dualExpNeg (sigma k) u : ℍ[ℝ[ε]]) * (U i k * w k)) := by
      funext u
      rw [laplacianFlow_entry_eq, qPrimal_finset_sum]
    rw [hfn, hrhs, qPrimal_finset_sum]
    exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_dualExpNeg_mul (sigma k) (U i k * w k) t).1
  · have hfn : (fun u : ℝ ↦ qDual (laplacianFlow U sigma z₀ u i)) =
        fun u : ℝ ↦ ∑ k : n, qDual ((dualExpNeg (sigma k) u : ℍ[ℝ[ε]]) * (U i k * w k)) := by
      funext u
      rw [laplacianFlow_entry_eq, qDual_finset_sum]
    rw [hfn, hrhs, qDual_finset_sum]
    exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_dualExpNeg_mul (sigma k) (U i k * w k) t).2

/-- Equilibrium projection `ẑ^* = U diag(1_{σ_k = 0}) U^* ẑ_0` onto `ker(L̂)`. -/
noncomputable def laplacianLimit {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℍ[ℝ[ε]]) (sigma : n → ℝ[ε]) (z₀ : n → ℍ[ℝ[ε]]) :
    n → ℍ[ℝ[ε]] := by
  classical
  exact (U * Matrix.diagonal (fun k ↦ if sigma k = 0 then (1 : ℍ[ℝ[ε]]) else 0) * Uᴴ) *ᵥ z₀

/-- The equilibrium state `ẑ^* = laplacianLimit U σ z₀` lies in `ker(L̂)` (`L̂ ẑ^* = 0`). -/
theorem dualQuatLaplacian_mulVec_laplacianLimit {n : Type*} [Fintype n] [DecidableEq n]
    {L U : Matrix n n ℍ[ℝ[ε]]} {sigma : n → ℝ[ε]}
    (hU : U ∈ unitary (Matrix n n ℍ[ℝ[ε]]))
    (hdiag : Uᴴ * L * U = Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])))
    (z₀ : n → ℍ[ℝ[ε]]) :
    L *ᵥ laplacianLimit U sigma z₀ = 0 := by
  classical
  have hU_mul_h : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).2
  have hUhU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).1
  have hL_eq : L = U * Matrix.diagonal (fun k ↦ (sigma k : ℍ[ℝ[ε]])) * Uᴴ := by
    calc L = (U * Uᴴ) * L * (U * Uᴴ) := by rw [hU_mul_h, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * L * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k ↦ (sigma k : ℍ[ℝ[ε]])) * Uᴴ := by rw [hdiag]
  unfold laplacianLimit
  rw [Matrix.mulVec_mulVec]
  have hzero : L * (U * Matrix.diagonal (fun k ↦ if sigma k = 0 then (1 : ℍ[ℝ[ε]]) else 0) * Uᴴ) =
      0 := by
    calc L * (U * Matrix.diagonal (fun k ↦ if sigma k = 0 then (1 : ℍ[ℝ[ε]]) else 0) * Uᴴ)
        = (U * Matrix.diagonal (fun k ↦ (sigma k : ℍ[ℝ[ε]])) * Uᴴ) *
            (U * Matrix.diagonal (fun k ↦ if sigma k = 0 then (1 : ℍ[ℝ[ε]]) else 0) * Uᴴ) := by
            rw [hL_eq]
      _ = U * (Matrix.diagonal (fun k ↦ (sigma k : ℍ[ℝ[ε]])) * (Uᴴ * U) *
            Matrix.diagonal (fun k ↦ if sigma k = 0 then (1 : ℍ[ℝ[ε]]) else 0)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k ↦ (sigma k : ℍ[ℝ[ε]])) *
            Matrix.diagonal (fun k ↦ if sigma k = 0 then (1 : ℍ[ℝ[ε]]) else 0)) * Uᴴ := by
            rw [hUhU, Matrix.mul_one]
      _ = 0 := by
            rw [Matrix.diagonal_mul_diagonal]
            have hd0 : Matrix.diagonal (fun k : n ↦
                (sigma k : ℍ[ℝ[ε]]) * if sigma k = 0 then (1 : ℍ[ℝ[ε]]) else 0) = 0 := by
              refine Matrix.ext fun a b ↦ ?_
              simp only [Matrix.diagonal_apply, Matrix.zero_apply]
              by_cases hab : a = b
              · subst hab
                simp only [↓reduceIte]
                by_cases hsk : sigma a = 0 <;> simp [hsk]
              · simp [hab]
            rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
  rw [hzero, Matrix.zero_mulVec]

/-- **Asymptotic stability of multi-agent formation control (Section 5)**: if `L̂` is positive
semi-definite with eigenvalues `σ_1, ..., σ_n` where every nonzero eigenvalue is appreciable
and positive (`σ_k = 0 ∨ 0 < σ_k.fst`), then the closed-loop trajectory `ẑ(t)` converges as
`t → +∞` (in both primal and dual quaternion components) to the equilibrium configuration
`ẑ^* ∈ ker(L̂)`. -/
theorem tendsto_laplacianFlow_atTop {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℍ[ℝ[ε]]) {sigma : n → ℝ[ε]}
    (hspec : ∀ k : n, sigma k = 0 ∨ 0 < (sigma k).fst)
    (z₀ : n → ℍ[ℝ[ε]]) (i : n) :
    Tendsto (fun t : ℝ ↦ qPrimal (laplacianFlow U sigma z₀ t i)) atTop
      (nhds (qPrimal (laplacianLimit U sigma z₀ i))) ∧
    Tendsto (fun t : ℝ ↦ qDual (laplacianFlow U sigma z₀ t i)) atTop
      (nhds (qDual (laplacianLimit U sigma z₀ i))) := by
  classical
  let w : n → ℍ[ℝ[ε]] := Uᴴ *ᵥ z₀
  have hlim_expand :
      laplacianLimit U sigma z₀ i =
        ∑ k : n, (if sigma k = 0 then (1 : ℍ[ℝ[ε]]) else 0) * (U i k * w k) := by
    have hdiag_eq :
        (Matrix.diagonal fun k : n ↦ if sigma k = 0 then (1 : ℍ[ℝ[ε]]) else 0) =
          Matrix.diagonal fun k : n ↦
            ((if sigma k = 0 then (1 : ℝ[ε]) else 0 : ℝ[ε]) : ℍ[ℝ[ε]]) := by
      refine Matrix.diagonal_eq_diagonal_iff.mpr fun k ↦ ?_
      by_cases hsk : sigma k = 0 <;> simp [hsk]
    have h1 : laplacianLimit U sigma z₀ i =
        ((U * Matrix.diagonal fun k ↦
          ((if sigma k = 0 then (1 : ℝ[ε]) else 0 : ℝ[ε]) : ℍ[ℝ[ε]])) *ᵥ (Uᴴ *ᵥ z₀)) i := by
      unfold laplacianLimit
      rw [hdiag_eq]
      exact (congrFun (Matrix.mulVec_mulVec z₀
        (U * Matrix.diagonal fun k ↦
          ((if sigma k = 0 then (1 : ℝ[ε]) else 0 : ℝ[ε]) : ℍ[ℝ[ε]])) Uᴴ) i).symm
    rw [h1, mul_diagonal_mulVec_entry]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hsk : sigma k = 0 <;> simp [hsk, w]
  refine ⟨?_, ?_⟩
  · have hfn : (fun t : ℝ ↦ qPrimal (laplacianFlow U sigma z₀ t i)) =
        fun t : ℝ ↦ ∑ k : n, qPrimal ((dualExpNeg (sigma k) t : ℍ[ℝ[ε]]) * (U i k * w k)) := by
      funext t
      rw [laplacianFlow_entry_eq, qPrimal_finset_sum]
    rw [hfn, hlim_expand, qPrimal_finset_sum]
    refine tendsto_finset_sum' Finset.univ _ _ fun k _ ↦ ?_
    rcases hspec k with h0 | hpos
    · simp [h0]
    · have hne0 : sigma k ≠ 0 := fun h ↦ by simp [h] at hpos
      simp only [hne0, ↓reduceIte, zero_mul, qPrimal_zero]
      have ht := tendsto_dualExpNeg_atTop_of_pos hpos
      have hfst : Tendsto (fun u : ℝ ↦ (dualExpNeg (sigma k) u).fst) atTop (nhds 0) :=
        (TrivSqZeroExt.continuous_fst.tendsto 0).comp ht
      have hrew : (fun u : ℝ ↦ qPrimal ((dualExpNeg (sigma k) u : ℍ[ℝ[ε]]) * (U i k * w k))) =
          fun u : ℝ ↦ (dualExpNeg (sigma k) u).fst • qPrimal (U i k * w k) := by
        funext u
        ext <;> simp [qPrimal_mul, qPrimal_coe_dual]
      rw [hrew]
      simpa using hfst.smul_const (qPrimal (U i k * w k))
  · have hfn : (fun t : ℝ ↦ qDual (laplacianFlow U sigma z₀ t i)) =
        fun t : ℝ ↦ ∑ k : n, qDual ((dualExpNeg (sigma k) t : ℍ[ℝ[ε]]) * (U i k * w k)) := by
      funext t
      rw [laplacianFlow_entry_eq, qDual_finset_sum]
    rw [hfn, hlim_expand, qDual_finset_sum]
    refine tendsto_finset_sum' Finset.univ _ _ fun k _ ↦ ?_
    rcases hspec k with h0 | hpos
    · simp [h0]
    · have hne0 : sigma k ≠ 0 := fun h ↦ by simp [h] at hpos
      simp only [hne0, ↓reduceIte, zero_mul, qDual_zero]
      have ht := tendsto_dualExpNeg_atTop_of_pos hpos
      have hfst : Tendsto (fun u : ℝ ↦ (dualExpNeg (sigma k) u).fst) atTop (nhds 0) :=
        (TrivSqZeroExt.continuous_fst.tendsto 0).comp ht
      have hsnd : Tendsto (fun u : ℝ ↦ (dualExpNeg (sigma k) u).snd) atTop (nhds 0) :=
        (TrivSqZeroExt.continuous_snd.tendsto 0).comp ht
      have hrew : (fun u : ℝ ↦ qDual ((dualExpNeg (sigma k) u : ℍ[ℝ[ε]]) * (U i k * w k))) =
          fun u : ℝ ↦ (dualExpNeg (sigma k) u).fst • qDual (U i k * w k) +
            (dualExpNeg (sigma k) u).snd • qPrimal (U i k * w k) := by
        funext u
        ext <;> simp [qDual_mul, qPrimal_coe_dual, qDual_coe_dual] <;> ring
      rw [hrew]
      have h1 := hfst.smul_const (qDual (U i k * w k))
      have h2 := hsnd.smul_const (qPrimal (U i k * w k))
      simpa using h1.add h2

/-- **Unconditional asymptotic convergence of dual quaternion Laplacian formation dynamics**:
for any undirected graph `G`, dual quaternion adjacency matrix `Ĥ`, and unitary diagonalization
`U^* L̂(Ĥ) U = diag(σ_1, ..., σ_n)`, every eigenvalue `σ_k` is either `0` or appreciable positive,
so the closed-loop trajectory `ẑ(t)` converges as `t → +∞` (in both primal and dual parts) to
`ẑ^* ∈ ker(L̂(Ĥ))`. -/
theorem tendsto_dualQuatLaplacianFlow_atTop
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {H U : Matrix V V ℍ[ℝ[ε]]} {sigma : V → ℝ[ε]}
    (hH : IsDualQuatAdjMatrix G H)
    (hU : U ∈ unitary (Matrix V V ℍ[ℝ[ε]]))
    (hdiag : Uᴴ * dualQuatLaplacian G H * U =
      Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])))
    (z₀ : V → ℍ[ℝ[ε]]) (i : V) :
    Tendsto (fun t : ℝ ↦ qPrimal (laplacianFlow U sigma z₀ t i)) atTop
      (nhds (qPrimal (laplacianLimit U sigma z₀ i))) ∧
    Tendsto (fun t : ℝ ↦ qDual (laplacianFlow U sigma z₀ t i)) atTop
      (nhds (qDual (laplacianLimit U sigma z₀ i))) := by
  have hspec : ∀ k : V, sigma k = 0 ∨ 0 < (sigma k).fst := by
    intro k
    have heig : IsDualQuatEigenvalue (dualQuatLaplacian G H) (sigma k) :=
      (isDualQuatEigenvalue_def _ _).mpr ((isDualQuatRightEigenvalue_def _ _).mpr
        ⟨fun r ↦ U r k, (isDualQuatRightEigenpair_def _ _ _).mpr
          (Matrix.IsDualQuatRightEigenpair.col_of_conjTranspose_mul_mul_eq_diagonal
            hU hdiag k)⟩)
    rcases dualQuatLaplacian_eigenvalue_zero_or_appreciable_pos G hH heig with
      h0 | ⟨hpos, happ⟩
    · exact Or.inl h0
    · rcases DualNumber.pos_iff.mp hpos with hfst | ⟨hfst0, _⟩
      · exact Or.inr hfst
      · exact absurd hfst0 (DualNumber.isAppreciable_iff.mp happ)
  exact tendsto_laplacianFlow_atTop U hspec z₀ i

/-- **Existence of unitary diagonalization and convergent closed-loop formation dynamics**:
for any finite undirected graph `G` and dual quaternion adjacency matrix `Ĥ`, there exist a
unitary matrix `U` and dual-number eigenvalues `σ` diagonalizing `L̂(Ĥ)` such that for every
initial configuration `ẑ_0`, `laplacianFlow U σ ẑ_0` starts at `ẑ_0`, solves
`d/dt ẑ_i(t) = -(L̂(Ĥ) ẑ(t))_i`, and converges as `t → +∞` to
`laplacianLimit U σ ẑ_0 ∈ ker(L̂(Ĥ))`. -/
theorem exists_unitary_diag_laplacianFlow_tendsto_atTop
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Matrix V V ℍ[ℝ[ε]]} (hH : IsDualQuatAdjMatrix G H) :
    ∃ (U : Matrix V V ℍ[ℝ[ε]]) (sigma : V → ℝ[ε]),
      U ∈ unitary (Matrix V V ℍ[ℝ[ε]]) ∧
      Uᴴ * dualQuatLaplacian G H * U = Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])) ∧
      ∀ z₀ : V → ℍ[ℝ[ε]],
        laplacianFlow U sigma z₀ 0 = z₀ ∧
        dualQuatLaplacian G H *ᵥ laplacianLimit U sigma z₀ = 0 ∧
        (∀ (i : V) (t : ℝ),
          HasDerivAt (fun u : ℝ ↦ qPrimal (laplacianFlow U sigma z₀ u i))
            (qPrimal (-(dualQuatLaplacian G H *ᵥ laplacianFlow U sigma z₀ t) i)) t ∧
          HasDerivAt (fun u : ℝ ↦ qDual (laplacianFlow U sigma z₀ u i))
            (qDual (-(dualQuatLaplacian G H *ᵥ laplacianFlow U sigma z₀ t) i)) t) ∧
        (∀ i : V,
          Tendsto (fun t : ℝ ↦ qPrimal (laplacianFlow U sigma z₀ t i)) atTop
            (nhds (qPrimal (laplacianLimit U sigma z₀ i))) ∧
          Tendsto (fun t : ℝ ↦ qDual (laplacianFlow U sigma z₀ t i)) atTop
            (nhds (qDual (laplacianLimit U sigma z₀ i)))) := by
  obtain ⟨U, sigma, hU, hdiag, _⟩ :=
    IsHermitian.exists_unitary_diag_fintype (dualQuatLaplacian_isHermitian G hH.1)
  refine ⟨U, sigma, hU, hdiag, fun z₀ ↦ ⟨laplacianFlow_zero hU sigma z₀,
    dualQuatLaplacian_mulVec_laplacianLimit hU hdiag z₀,
    fun i t ↦ hasDerivAt_laplacianFlow hU hdiag z₀ i t,
    fun i ↦ tendsto_dualQuatLaplacianFlow_atTop G hH hU hdiag z₀ i⟩⟩

/-- When `σ` has a unique zero eigenvalue at index `k₀`, the equilibrium limit
`laplacianLimit U σ z₀` projects onto the single eigenvector column `U · k₀`. -/
theorem laplacianLimit_eq_single_eigenvector_of_unique_zero
    {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℍ[ℝ[ε]]) {sigma : n → ℝ[ε]} {k₀ : n}
    (hk₀ : sigma k₀ = 0) (huniq : ∀ k : n, sigma k = 0 → k = k₀)
    (z₀ : n → ℍ[ℝ[ε]]) (i : n) :
    laplacianLimit U sigma z₀ i = U i k₀ * (Uᴴ *ᵥ z₀) k₀ := by
  classical
  have hdiag :
      (Matrix.diagonal fun k : n ↦ if sigma k = 0 then (1 : ℍ[ℝ[ε]]) else 0) =
        Matrix.diagonal fun k : n ↦
          ((if k = k₀ then (1 : ℝ[ε]) else 0 : ℝ[ε]) : ℍ[ℝ[ε]]) := by
    refine Matrix.diagonal_eq_diagonal_iff.mpr fun k ↦ ?_
    by_cases hk : k = k₀
    · subst hk; simp [hk₀]
    · have hne : sigma k ≠ 0 := fun h ↦ hk (huniq k h)
      simp [hk, hne]
  have h1 : laplacianLimit U sigma z₀ i =
      ((U * Matrix.diagonal fun k : n ↦
        ((if k = k₀ then (1 : ℝ[ε]) else 0 : ℝ[ε]) : ℍ[ℝ[ε]])) *ᵥ (Uᴴ *ᵥ z₀)) i := by
    unfold laplacianLimit
    rw [hdiag]
    exact (congrFun (Matrix.mulVec_mulVec z₀
      (U * Matrix.diagonal fun k : n ↦
        ((if k = k₀ then (1 : ℝ[ε]) else 0 : ℝ[ε]) : ℍ[ℝ[ε]])) Uᴴ) i).symm
  rw [h1, mul_diagonal_mulVec_entry]
  have hterm : ∀ k : n,
      ((if k = k₀ then (1 : ℝ[ε]) else 0 : ℝ[ε]) : ℍ[ℝ[ε]]) * (U i k * (Uᴴ *ᵥ z₀) k) =
        if k = k₀ then U i k₀ * (Uᴴ *ᵥ z₀) k₀ else 0 := fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; simp
    · simp [hk]
  simp [hterm]

private lemma relConfigAdj_mulVec_star_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : V → ℍ[ℝ[ε]]} (hq : ∀ v, isUnitDualQuat (q v)) :
    dualQuatLaplacian G (relConfigAdj G q) *ᵥ (fun v ↦ star (q v)) = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, dualQuatLaplacian_apply, sub_mul,
    Finset.sum_sub_distrib]
  have hdiag : (∑ j : V, (if i = j then (G.degree i : ℍ[ℝ[ε]]) else 0) * star (q j)) =
      (G.degree i : ℍ[ℝ[ε]]) * star (q i) := by simp
  have hoff : ∑ j : V, relConfigAdj G q i j * star (q j) = (G.degree i : ℍ[ℝ[ε]]) * star (q i) := by
    have hterm : ∀ j : V, relConfigAdj G q i j * star (q j) =
        if G.Adj i j then star (q i) else 0 := fun j ↦ by
      by_cases hij : G.Adj i j
      · simp [relConfigAdj_apply, hij, relConfig_def, mul_assoc,
          isUnitDualQuat_mul_star_self (hq j)]
      · simp [relConfigAdj_apply, hij]
    simp_rw [hterm, ← Finset.sum_filter]
    have hset : Finset.univ.filter (fun j ↦ G.Adj i j) = G.neighborFinset i := by
      ext j; simp [SimpleGraph.mem_neighborFinset]
    rw [hset, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  rw [hdiag, hoff, sub_self]

private lemma walk_eq_star_mul_of_adj_relConfig {V : Type*} {G : SimpleGraph V}
    {q₀ x₀ : V → ℍ[ℝ]} (hq₀ : ∀ v, q₀ v * star (q₀ v) = 1)
    (hedge : ∀ u v : V, G.Adj u v → x₀ u = (star (q₀ u) * q₀ v) * x₀ v)
    {u v : V} (p : G.Walk u v) :
    q₀ u * x₀ u = q₀ v * x₀ v := by
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    rw [← ih, hedge a b hab, ← mul_assoc, ← mul_assoc, hq₀ a, one_mul]

/-- **Connected unique-zero eigenvalue and rendezvous convergence (Section 5)**: for any
connected undirected graph `G` and unit dual quaternion pose assignment `q̂`, the relative
configuration Laplacian `L̂(Ĉ(G))` has a unique zero eigenvalue `σ_{k₀} = 0`, all remaining `n - 1`
eigenvalues `σ_k` (`k ≠ k₀`) are appreciable and strictly positive, and the closed-loop trajectory
converges as `t → +∞` to the single-eigenvector projection `U_{·, k₀} (U^* ẑ_0)_{k₀}`. -/
theorem relConfigAdj_laplacian_unique_zero_eigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {q : V → ℍ[ℝ[ε]]} (hq : ∀ v, isUnitDualQuat (q v)) :
    ∃ (U : Matrix V V ℍ[ℝ[ε]]) (sigma : V → ℝ[ε]) (k₀ : V),
      U ∈ unitary (Matrix V V ℍ[ℝ[ε]]) ∧
      Uᴴ * dualQuatLaplacian G (relConfigAdj G q) * U =
        Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])) ∧
      sigma k₀ = 0 ∧
      (∀ k : V, k ≠ k₀ → (0 : ℝ[ε]) < sigma k ∧ DualNumber.IsAppreciable (sigma k)) ∧
      ∀ (z₀ : V → ℍ[ℝ[ε]]) (i : V),
        Tendsto (fun t : ℝ ↦ qPrimal (laplacianFlow U sigma z₀ t i)) atTop
          (nhds (qPrimal (U i k₀ * (Uᴴ *ᵥ z₀) k₀))) ∧
        Tendsto (fun t : ℝ ↦ qDual (laplacianFlow U sigma z₀ t i)) atTop
          (nhds (qDual (U i k₀ * (Uᴴ *ᵥ z₀) k₀))) := by
  have hadj : IsDualQuatAdjMatrix G (relConfigAdj G q) := relConfigAdj_isDualQuatAdjMatrix G hq
  obtain ⟨U, sigma, hU, hdiag, heig⟩ :=
    IsHermitian.exists_unitary_diag_fintype (dualQuatLaplacian_isHermitian G hadj.1)
  have : Nonempty V := hconn.nonempty
  let v₀ : V := Classical.arbitrary V
  have hzero_eig : IsDualQuatRightEigenvalue (dualQuatLaplacian G (relConfigAdj G q)) 0 :=
    (isDualQuatRightEigenvalue_def _ _).mpr ⟨fun v ↦ star (q v),
      (isDualQuatRightEigenpair_iff _ _ _).mpr
        ⟨(isAppreciableVec_def _).mpr
          ⟨v₀, isUnitDualQuat_isAppreciable (isUnitDualQuat_star (hq v₀))⟩,
        by rw [relConfigAdj_mulVec_star_eq_zero G hq]; funext i; simp⟩⟩
  obtain ⟨k₀, hk₀_coe⟩ := all_rightEigenvalues_in_diag hU hdiag hzero_eig
  have hk₀ : sigma k₀ = 0 := by simpa using congrArg (fun z : ℍ[ℝ[ε]] ↦ z.re) hk₀_coe.symm
  let q₀ : V → ℍ[ℝ] := fun v ↦ qPrimal (q v)
  have hq₀_sm : ∀ v : V, star (q₀ v) * q₀ v = 1 := fun v ↦ by
    simpa [q₀] using congrArg qPrimal (isUnitDualQuat_star_mul_self (hq v))
  have hq₀_ms : ∀ v : V, q₀ v * star (q₀ v) = 1 := fun v ↦ by
    simpa [q₀] using congrArg qPrimal (isUnitDualQuat_mul_star_self (hq v))
  have hcol_form : ∀ k : V, sigma k = 0 →
      ∃ c : ℍ[ℝ], c ≠ 0 ∧ ∀ i : V, qPrimal (U i k) = star (q₀ i) * c := by
    intro k hsk
    have hp := (Matrix.isRightEigenpair_iff _ _ _).mp
      (((isDualQuatEigenpair_def _ _ _).mp (heig k)).primal_rightEigenpair)
    let x₀ : V → ℍ[ℝ] := fun i ↦ qPrimal (U i k)
    have hLx₀ : Matrix.quatDualFst (dualQuatLaplacian G (relConfigAdj G q)) *ᵥ x₀ = 0 := by
      funext i; simpa [x₀, hsk] using congrFun hp.2 i
    have hsum_eq : ∑ i : V, ∑ j ∈ G.neighborFinset i,
        ‖x₀ i - qPrimal (relConfigAdj G q i j) * x₀ j‖ ^ 2 = 0 := by
      have hqf0 :
          (quatQuadForm (Matrix.quatDualFst (dualQuatLaplacian G (relConfigAdj G q))) x₀).re =
            0 := by
        simp [hLx₀]
      rw [← dualQuatLaplacian_primal_quadForm_eq G hadj x₀, hqf0, mul_zero]
    have hedge : ∀ u v : V, G.Adj u v → x₀ u = (star (q₀ u) * q₀ v) * x₀ v := by
      intro u v huv
      have hterm0 : ‖x₀ u - qPrimal (relConfigAdj G q u v) * x₀ v‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_eq u (Finset.mem_univ u))
          v ((G.mem_neighborFinset u v).mpr huv)
      simpa [q₀, relConfigAdj_apply, huv, relConfig_def] using
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0))
    have hx_walk : ∀ i : V, x₀ i = star (q₀ i) * (q₀ v₀ * x₀ v₀) := fun i ↦ by
      obtain ⟨p⟩ := hconn.preconnected v₀ i
      calc x₀ i = (star (q₀ i) * q₀ i) * x₀ i := by rw [hq₀_sm i, one_mul]
        _ = star (q₀ i) * (q₀ i * x₀ i) := mul_assoc _ _ _
        _ = star (q₀ i) * (q₀ v₀ * x₀ v₀) := by
            rw [walk_eq_star_mul_of_adj_relConfig hq₀_ms hedge p]
    exact ⟨q₀ v₀ * x₀ v₀, fun hc0 ↦ hp.1 (funext fun i ↦ by simp [x₀, hx_walk i, hc0]), hx_walk⟩
  have huniq : ∀ k : V, sigma k = 0 → k = k₀ := by
    intro k hsk
    by_contra hne
    obtain ⟨c₁, hc₁, hcol₁⟩ := hcol_form k hsk
    obtain ⟨c₂, hc₂, hcol₂⟩ := hcol_form k₀ hk₀
    have horth := (mem_unitary_iff_orthonormal_cols U).mp hU k k₀
    simp only [hne, ↓reduceIte] at horth
    have hfst_orth : ∑ i : V, star (qPrimal (U i k)) * qPrimal (U i k₀) = 0 := by
      simpa [dualVecInner_def, qPrimal_finset_sum] using congrArg qPrimal horth
    have hsum_c : (Fintype.card V : ℍ[ℝ]) * (star c₁ * c₂) = 0 := by
      have hterm : ∀ i : V, star (qPrimal (U i k)) * qPrimal (U i k₀) = star c₁ * c₂ := fun i ↦ by
        rw [hcol₁ i, hcol₂ i, star_mul, star_star]
        calc (star c₁ * q₀ i) * (star (q₀ i) * c₂)
            = star c₁ * (q₀ i * star (q₀ i)) * c₂ := by simp only [mul_assoc]
          _ = star c₁ * c₂ := by rw [hq₀_ms i, mul_one]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        at hfst_orth
      exact hfst_orth
    have hcard_ne : (Fintype.card V : ℍ[ℝ]) ≠ 0 := by
      intro h0
      have hre := congrArg QuaternionAlgebra.re h0
      simp only [QuaternionAlgebra.re_natCast, QuaternionAlgebra.re_zero, Nat.cast_eq_zero] at hre
      exact Fintype.card_pos.ne' hre
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hsum_c).resolve_left hcard_ne) with hsc₁ | hc₂'
    · exact hc₁ (star_eq_zero.mp hsc₁)
    · exact hc₂ hc₂'
  have hpos_all : ∀ k : V, k ≠ k₀ → (0 : ℝ[ε]) < sigma k ∧ DualNumber.IsAppreciable (sigma k) :=
    fun k hk ↦ (dualQuatLaplacian_eigenvalue_zero_or_appreciable_pos G hadj
      ((isDualQuatEigenvalue_def _ _).mpr ((isDualQuatRightEigenvalue_def _ _).mpr
        ⟨fun r ↦ U r k, (isDualQuatEigenpair_def _ _ _).mp (heig k)⟩))).resolve_left
      fun h0 ↦ hk (huniq k h0)
  refine ⟨U, sigma, k₀, hU, hdiag, hk₀, hpos_all, fun z₀ i ↦ ?_⟩
  have hconv := tendsto_dualQuatLaplacianFlow_atTop G hadj hU hdiag z₀ i
  rwa [laplacianLimit_eq_single_eigenvector_of_unique_zero U hk₀ huniq z₀ i] at hconv

/-- **Repaired distributed Laplacian control law (Section 5, eq. (26) `\eqref{control}`)**: for any
`G`, dual quaternion adjacency matrix `Ĥ`, and state `ẑ`,
`-(L̂(Ĥ) ẑ)_i = ∑_{j ∈ N(i)} (-L̂(Ĥ)_{ij} ẑ_j - ẑ_i) = ∑_{j ∈ N(i)} (Ĥ_{ij} ẑ_j - ẑ_i)`. -/
theorem neg_dualQuatLaplacian_mulVec_eq_neighbor_sum
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Matrix V V ℍ[ℝ[ε]]} (hH : IsDualQuatAdjMatrix G H)
    (z : V → ℍ[ℝ[ε]]) (i : V) :
    -(dualQuatLaplacian G H *ᵥ z) i =
      ∑ j ∈ G.neighborFinset i, (-dualQuatLaplacian G H i j * z j - z i) ∧
    -(dualQuatLaplacian G H *ᵥ z) i =
      ∑ j ∈ G.neighborFinset i, (H i j * z j - z i) := by
  have h2 : -(dualQuatLaplacian G H *ᵥ z) i =
      ∑ j ∈ G.neighborFinset i, (H i j * z j - z i) := by
    have hsplit : (dualQuatLaplacian G H *ᵥ z) i =
        dualQuatLaplacian G H i i * z i +
          ∑ j ∈ Finset.univ.erase i, dualQuatLaplacian G H i j * z j := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.add_sum_erase Finset.univ
        (fun j ↦ dualQuatLaplacian G H i j * z j) (Finset.mem_univ i)).symm
    have hdiag : dualQuatLaplacian G H i i * z i = (G.degree i : ℍ[ℝ[ε]]) * z i := by
      simp [dualQuatLaplacian_apply, hH.2.1 i]
    have hoff_term : ∀ j ∈ Finset.univ.erase i,
        dualQuatLaplacian G H i j * z j = if G.Adj i j then -(H i j * z j) else 0 := by
      intro j hj
      have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simp only [dualQuatLaplacian_apply, hne, ↓reduceIte, zero_sub, neg_mul]
      by_cases hadj : G.Adj i j
      · simp [hadj]
      · simp [hadj, hH.2.2.2 i j hadj]
    have hoff : ∑ j ∈ Finset.univ.erase i, dualQuatLaplacian G H i j * z j =
        ∑ j ∈ G.neighborFinset i, -(H i j * z j) := by
      rw [Finset.sum_congr rfl hoff_term, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
    have hdeg : (G.degree i : ℍ[ℝ[ε]]) * z i = ∑ _j ∈ G.neighborFinset i, z i := by
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [hsplit, hdiag, hoff, hdeg, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_neg, add_comm, ← sub_eq_add_neg]
  have h1 : ∑ j ∈ G.neighborFinset i, (-dualQuatLaplacian G H i j * z j - z i) =
      ∑ j ∈ G.neighborFinset i, (H i j * z j - z i) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [dualQuatLaplacian_apply, G.ne_of_adj ((G.mem_neighborFinset i j).mp hj)]
  exact ⟨h2.trans h1.symm, h2⟩

/-- Target formation error dynamics: if `L̂ v̂ = 0` and `d/dt ẑ = -L̂ ẑ`, then the formation error
`ê(t) = ẑ(t) - v̂` satisfies `d/dt ê(t) = -L̂ ê(t)`. -/
theorem hasDerivAt_formationError {n : Type*} [Fintype n]
    {L : Matrix n n ℍ[ℝ[ε]]} {z : ℝ → n → ℍ[ℝ[ε]]} {v : n → ℍ[ℝ[ε]]} {t : ℝ}
    (hv : L *ᵥ v = 0)
    (hz : ∀ i : n,
      HasDerivAt (fun u : ℝ ↦ qPrimal (z u i)) (qPrimal (-(L *ᵥ z t) i)) t ∧
      HasDerivAt (fun u : ℝ ↦ qDual (z u i)) (qDual (-(L *ᵥ z t) i)) t) (i : n) :
    HasDerivAt (fun u : ℝ ↦ qPrimal (z u i - v i)) (qPrimal (-(L *ᵥ (z t - v)) i)) t ∧
    HasDerivAt (fun u : ℝ ↦ qDual (z u i - v i)) (qDual (-(L *ᵥ (z t - v)) i)) t := by
  have hLv : (L *ᵥ (z t - v)) i = (L *ᵥ z t) i := by rw [Matrix.mulVec_sub, hv, sub_zero]
  exact ⟨by simpa [qPrimal_sub, hLv] using (hz i).1.sub_const (qPrimal (v i)),
    by simpa [qDual_sub, hLv] using (hz i).2.sub_const (qDual (v i))⟩

end FormationDynamics

/-! ### 4. Intended-domain non-vacuity witness and source discrepancies -/

section ExamplesAndDiscrepancies

/-- **Intended-domain non-vacuity witness (`K_3` 3-agent rigid-body cycle)**:
three agents on the complete graph `⊤ : SimpleGraph (Fin 3)` with distinct unit dual quaternion
poses `q̂_0 = 1`, `q̂_1 = i + (1/2) ε j`, `q̂_2 = j + (1/2) ε k` have a valid dual quaternion
adjacency matrix `Ĉ(K_3)`, a positive semi-definite Hermitian dual quaternion Laplacian
`L̂ = D(K_3) - Ĉ(K_3)`, and a nontrivial kernel equilibrium `L̂ q̂^* = 0`. -/
theorem threeAgentCycle_nonvacuous :
    let G : SimpleGraph (Fin 3) := ⊤
    let q : Fin 3 → ℍ[ℝ[ε]] := ![1, dqMk ⟨0, 1, 0, 0⟩ ⟨0, 0, 1 / 2, 0⟩,
      dqMk ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 1 / 2⟩]
    let L := dualQuatLaplacian G (relConfigAdj G q)
    (∀ v, isUnitDualQuat (q v)) ∧
      IsDualQuatAdjMatrix G (relConfigAdj G q) ∧
      IsDualQuatPSD L ∧
      L *ᵥ (fun v ↦ star (q v)) = 0 := by
  intro G q L
  have hq : ∀ v : Fin 3, isUnitDualQuat (q v) := by
    intro v
    fin_cases v <;> dsimp
    · exact isUnitDualQuat_one
    · rw [isUnitDualQuat_iff_norm_and_orth]
      refine ⟨?_, by ext <;> simp [q]⟩
      have h1 : inner ℝ (qPrimal (q 1)) (qPrimal (q 1)) = 1 := by
        rw [Quaternion.inner_def]; simp [q]
      nlinarith [real_inner_self_eq_norm_sq (qPrimal (q 1)), norm_nonneg (qPrimal (q 1))]
    · rw [isUnitDualQuat_iff_norm_and_orth]
      refine ⟨?_, by ext <;> simp [q]⟩
      have h1 : inner ℝ (qPrimal (q 2)) (qPrimal (q 2)) = 1 := by
        rw [Quaternion.inner_def]; simp [q]
      nlinarith [real_inner_self_eq_norm_sq (qPrimal (q 2)), norm_nonneg (qPrimal (q 2))]
  have hadj := relConfigAdj_isDualQuatAdjMatrix G hq
  exact ⟨hq, hadj, (dualQuatLaplacian_isDualQuatPSD G hadj).1,
    relConfigAdj_mulVec_star_eq_zero G hq⟩

/-- **Source discrepancy 1 counterexample (`main.tex`, Section 4,
line 467)**: the paper states that the logarithm adjacency matrix `Ln̂(G)` is a dual quaternion
adjacency matrix (whose off-diagonal edge entries are unit dual quaternions). For a pure translation
(`θ_{01} = 0`, unit axis `x_{01} = (1, 0, 0)`, `p^b_{01} = (1, 0, 0)`), `Ln̂(G)_{01} = (1/2) ε i`
is infinitesimal with magnitude `0 ≠ 1`, so `Ln̂(G)` is not a dual quaternion adjacency matrix. -/
theorem erratum_logAdj_not_isDualQuatAdjMatrix :
    let G : SimpleGraph (Fin 2) := ⊤
    let theta : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let axis : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ !₂[1, 0, 0]
    let p_b : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      fun i j ↦ if i < j then !₂[1, 0, 0] else !₂[-1, 0, 0]
    (∀ i j, ‖axis i j‖ = 1) ∧
      ¬ IsDualQuatAdjMatrix G (logAdj G theta axis p_b) := by
  intro G theta axis p_b
  refine ⟨fun i j ↦ ?_, fun h ↦ ?_⟩
  · have hsq : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp
    change ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1
    nlinarith [norm_nonneg (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))]
  · have hadj01 : G.Adj 0 1 := by simp [G]
    have hunit := h.2.2.1 0 1 hadj01
    have h0 : qPrimal (logAdj G theta axis p_b 0 1) = 0 := by
      simp [logAdj_apply, hadj01, dualQuatLog_def, theta]
    exact isAppreciable_iff.mp (isUnitDualQuat_isAppreciable hunit) h0

/-- **Counterexample for principal logarithm adjacency matrix (`principalLogAdj`)**:
even when `logAdj` is replaced by `principalLogAdj` (which is unconditionally Hermitian), a pure
translation `q̂_0 = 1`, `q̂_1 = 1 + (1/2) ε i` on `K_2` yields a pure-infinitesimal edge entry
`principalLogAdj G q̂ 0 1 = (1/2) ε i`, so `principalLogAdj G q̂` is not a dual quaternion
adjacency matrix either. -/
theorem erratum_principalLogAdj_not_isDualQuatAdjMatrix :
    let G : SimpleGraph (Fin 2) := ⊤
    let q : Fin 2 → ℍ[ℝ[ε]] := ![1, rigidPose 1 (Quaternion.ofVec !₂[1, 0, 0])]
    (∀ v, isUnitDualQuat (q v)) ∧
      ¬ IsDualQuatAdjMatrix G (principalLogAdj G q) := by
  intro G q
  refine ⟨fun v ↦ ?_, fun h ↦ ?_⟩
  · fin_cases v
    · exact isUnitDualQuat_one
    · exact rigidPose_isUnitDualQuat norm_one (by simp)
  · have hadj01 : G.Adj 0 1 := by simp [G]
    have hunit := h.2.2.1 0 1 hadj01
    have him0 : (qPrimal (relConfig (q 0) (q 1))).im = 0 := by
      ext <;> simp [q, relConfig_def]
    have h0 : qPrimal (principalLogAdj G q 0 1) = 0 := by
      simp [principalLogAdj_apply, hadj01, dualQuatPrincipalLog_of_im_eq_zero him0]
    exact isAppreciable_iff.mp (isUnitDualQuat_isAppreciable hunit) h0

/-- **Counterexample showing `D(G) - Ln̂(G)` need not be positive semi-definite**:
for `G = K_2` with pure rotation angle `θ_{01} = 4` radians about the `z`-axis (`θ_{10} = -4`,
`p^b = 0`), `Ln̂(G)` is Hermitian, yet `D(G) - Ln̂(G)` fails `IsDualQuatPSD` (evaluated on
`x̂ = (1, -k)^⊤`, its quadratic form has primal scalar part `-2 < 0`). -/
theorem erratum_logAdj_laplacian_not_isDualQuatPSD :
    let G : SimpleGraph (Fin 2) := ⊤
    let q : Fin 2 → ℍ[ℝ[ε]] := ![1, rigidPose (Quaternion.axisAngleQuat !₂[0, 0, 1] 2) 0]
    let theta : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i < j then 4 else if j < i then -4 else 0
    let axis : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ !₂[0, 0, 1]
    let p_b : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ 0
    (∀ v, isUnitDualQuat (q v)) ∧
      (logAdj G theta axis p_b).IsHermitian ∧
      ¬ IsDualQuatPSD (dualQuatLaplacian G (logAdj G theta axis p_b)) := by
  intro G q theta axis p_b
  have hunit : ∀ v : Fin 2, isUnitDualQuat (q v) := by
    intro v
    fin_cases v
    · exact isUnitDualQuat_one
    · refine rigidPose_isUnitDualQuat ?_ rfl
      have haxis : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
        have hsq : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
          simp
        nlinarith [norm_nonneg (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))]
      have hsq : ‖Quaternion.axisAngleQuat !₂[0, 0, 1] 2‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, Quaternion.inner_def]
        have hns := Quaternion.normSq_axisAngleQuat haxis 2
        rw [Quaternion.normSq_def'] at hns
        simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
          QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
        linarith
      nlinarith [norm_nonneg (Quaternion.axisAngleQuat !₂[0, 0, 1] 2)]
  have hherm : (logAdj G theta axis p_b).IsHermitian := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> apply dqExt <;> ext <;>
      simp [Matrix.conjTranspose_apply, logAdj_apply, G, theta, dualQuatLog_def,
        axis, p_b, Quaternion.ofVec_def] <;> norm_num
  have hnpsd : ¬ IsDualQuatPSD (dualQuatLaplacian G (logAdj G theta axis p_b)) := by
    intro hpsd
    let x : Fin 2 → ℍ[ℝ[ε]] := ![1, -dqMk ⟨0, 0, 0, 1⟩ 0]
    have hnonneg := ((isDualQuatPSD_iff _).mp hpsd).2 x
    have hfst_neg : (dualQuadForm (dualQuatLaplacian G (logAdj G theta axis p_b)) x).re.fst =
        -2 := by
      have hdeg0 : G.degree 0 = 1 := by decide
      have hdeg1 : G.degree 1 = 1 := by decide
      simp only [dualQuadForm_def, dualVecInner_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      change (qPrimal (star (x 0) * (dualQuatLaplacian G (logAdj G theta axis p_b) 0 0 * x 0 +
          dualQuatLaplacian G (logAdj G theta axis p_b) 0 1 * x 1) +
        star (x 1) * (dualQuatLaplacian G (logAdj G theta axis p_b) 1 0 * x 0 +
          dualQuatLaplacian G (logAdj G theta axis p_b) 1 1 * x 1))).re = -2
      simp only [qPrimal_add, qPrimal_mul, qPrimal_star, dualQuatLaplacian_apply, hdeg0, hdeg1,
        logAdj_apply, G, theta, axis, p_b, dualQuatLog_def, x]
      norm_num [Quaternion.ofVec_def, Quaternion.mkVec_def]
    have hfst_le := DualNumber.fst_mono hnonneg
    rw [fst_zero, hfst_neg] at hfst_le
    linarith
  exact ⟨hunit, hherm, hnpsd⟩

/-- **Source discrepancy 3 counterexample (`main.tex`, Section 5,
eq. (26) `\eqref{control}`)**: the paper writes `û_i = ∑_{(i,j) ∈ E} l̂_{ij} (ẑ_j - ẑ_i)` and
asserts this equals `-(L̂ ẑ)_i`. For the 2-agent complete graph `K_2` with unit dual quaternion
edge weight `ĥ_{01} = -1` (`l̂_{01} = 1`) and state `ẑ = (0, 1)^⊤`, eq. (26) gives
`û_0 = 1 · (1 - 0) = 1`, whereas `-(L̂ ẑ)_0 = -(1 · 0 + 1 · 1) = -1 ≠ 1`. The repaired control
law is `û_i = ∑_{(i,j) ∈ E} (-l̂_{ij} ẑ_j - ẑ_i) = -(L̂ ẑ)_i`. -/
theorem erratum_controlLaw_mismatch :
    let G : SimpleGraph (Fin 2) := ⊤
    let H : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]] := !![0, -1; -1, 0]
    let L := dualQuatLaplacian G H
    let z : Fin 2 → ℍ[ℝ[ε]] := ![0, 1]
    IsDualQuatAdjMatrix G H ∧
      L 0 1 * (z 1 - z 0) ≠ -(L *ᵥ z) 0 ∧
      (-L 0 1 * z 1 - z 0) = -(L *ᵥ z) 0 := by
  intro G H L z
  have hadj : IsDualQuatAdjMatrix G H := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]
    · intro i; fin_cases i <;> simp [H]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [G, H, isUnitDualQuat_iff_norm_and_orth]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [G, H]
  have hneq : L 0 1 * (z 1 - z 0) ≠ -(L *ᵥ z) 0 := by
    intro heq
    have hre := congrArg (fun q : ℍ[ℝ[ε]] ↦ q.re.fst) heq
    simp [L, H, z, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hre
    linarith
  have hrep : (-L 0 1 * z 1 - z 0) = -(L *ᵥ z) 0 := by
    simp [L, H, z, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hadj, hneq, hrep⟩

end ExamplesAndDiscrepancies

end Papers.arxiv_2204_01229
