module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Gesine Reinert, David Wipf,
   Mihai Cucuringu, "Robust Angular Synchronization via Directed Graph Neural Networks",
   arXiv:2310.05842 (v1), https://arxiv.org/abs/2310.05842. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Matrix.Normed

/-!
# Loss and Evaluation Definitions for Angular Synchronization (`arXiv:2310.05842v1`)

This module defines the angular arithmetic, offset graph predicates, upset and cycle-inconsistency
loss functions, confidence reweighting operators, edge-to-group assignments, and phase- and
permutation-invariant Mean Square Error objectives from Sections 3, 4.1–4.3, and Appendix A.1 of
Yixuan He, Gesine Reinert, David Wipf, and Mihai Cucuringu,
*Robust Angular Synchronization via Directed Graph Neural Networks* (`arXiv:2310.05842v1`),
under standard Lean axioms:

1. **Angular arithmetic and offset graphs (Section 3)**:
   `modTwoPi`, `circleDist`, `noiselessOffset`, `IsOneSidedAdjacency`, and `IsOffsetAdjacency`.
2. **Loss and evaluation for angular synchronization, `k = 1` (Section 4.1)**:
   `estDiffMatrix`, `residualMatrix`, `nonzeroCount`, `upsetLoss`, `angularBox`, and `angularMSE`.
3. **Cycle consistency and general `k`-synchronization losses (Sections 4.2–4.3, Appendix A.1)**:
   `activeTriangles`, `cycleInconsistencyLevel`, `kEstDiffMatrix`, `kGroupResidualMatrix`,
   `kResidualMatrix`, `kUpsetLoss`, `kAngularBox`, `rawConfidenceMatrix`, `normConfidenceMatrix`,
   `reweightedAdj`, `reweightedSkewAdj`, `edgeGroupAssign`, `groupReweightedAdj`, `groupTriangles`,
   `triangleAngleSum`, `groupCycleLoss`, `cycleLoss`, `unweightedSkewAdj`, `fixedGroupAdj`,
   `fixedGroupCycleLoss`, `fixedCycleLoss`, `unweightedGroupAdj`, `unweightedGroupCycleLoss`,
   `unweightedCycleLoss`, `reweightedFixedGroupAdj`, `reweightedFixedGroupCycleLoss`,
   `reweightedFixedCycleLoss`, `IsStrictEdgeGroupAssign`, and `kAngularMSE`.

## Main declarations

- `Papers.arxiv_2310_05842.modTwoPi`, `Papers.arxiv_2310_05842.circleDist`,
  `Papers.arxiv_2310_05842.IsOffsetAdjacency`.
- `Papers.arxiv_2310_05842.upsetLoss`, `Papers.arxiv_2310_05842.angularMSE`.
- `Papers.arxiv_2310_05842.kUpsetLoss`, `Papers.arxiv_2310_05842.edgeGroupAssign`,
  `Papers.arxiv_2310_05842.cycleLoss`, `Papers.arxiv_2310_05842.fixedCycleLoss`,
  `Papers.arxiv_2310_05842.unweightedCycleLoss`,
  `Papers.arxiv_2310_05842.reweightedFixedCycleLoss`,
  `Papers.arxiv_2310_05842.IsStrictEdgeGroupAssign`,
  `Papers.arxiv_2310_05842.kAngularMSE`.

## Source correspondence

Anchored to `ICLR2024.tex` (`arXiv:2310.05842v1`):

- Section 3 (`ICLR2024.tex:192-201`): `modTwoPi`, `modTwoPi_def`, `modTwoPi_mem_Ico`,
  `modTwoPi_nonneg`, `modTwoPi_lt_two_pi`, `noiselessOffset`, `noiselessOffset_def`,
  `IsOneSidedAdjacency`, `isOneSidedAdjacency_def`, `isOneSidedAdjacency_iff`,
  `IsOffsetAdjacency`, `isOffsetAdjacency_def`, `isOffsetAdjacency_iff`.
- Section 4.1 (Eqs. (1) and (2), `ICLR2024.tex:205-237, 478`):
  `circleDist`, `circleDist_def`, `estDiffMatrix`, `estDiffMatrix_def`, `estDiffMatrix_apply`,
  `residualMatrix`, `residualMatrix_def`, `residualMatrix_apply`, `residualMatrix_of_eq_zero`,
  `residualMatrix_of_ne_zero`, `nonzeroCount`, `nonzeroCount_def`, `nonzeroCount_pos_iff`,
  `upsetLoss`, `upsetLoss_def`, `angularBox`, `angularBox_def`, `mem_angularBox_iff`,
  `angularMSE`, `angularMSE_def`.
- Section 4.2 (`ICLR2024.tex:240-256`):
  `activeTriangles`, `mem_activeTriangles_iff`, `cycleInconsistencyLevel`,
  `cycleInconsistencyLevel_def`.
- Section 4.3 and Appendix A.1 (Eqs. (4) and (5), `ICLR2024.tex:258-303, 487-495`):
  `kEstDiffMatrix`, `kEstDiffMatrix_apply`, `kGroupResidualMatrix`, `kGroupResidualMatrix_apply`,
  `kResidualMatrix`, `kResidualMatrix_apply`, `kUpsetLoss`, `kUpsetLoss_def`, `kAngularBox`,
  `mem_kAngularBox_iff`, `rawConfidenceMatrix`, `rawConfidenceMatrix_apply`,
  `rawConfidenceMatrix_of_eq_zero`, `rawConfidenceMatrix_of_ne_zero`, `normConfidenceMatrix`,
  `normConfidenceMatrix_apply`, `reweightedAdj`, `reweightedAdj_apply`, `reweightedSkewAdj`,
  `reweightedSkewAdj_apply`, `edgeGroupAssign`, `edgeGroupAssign_symm`, `edgeGroupAssign_score_le`,
  `groupReweightedAdj`, `groupReweightedAdj_apply`, `groupTriangles`, `groupTriangles_def`,
  `triangleAngleSum`, `triangleAngleSum_apply`, `groupCycleLoss`, `groupCycleLoss_def`,
  `cycleLoss`, `cycleLoss_def`, `unweightedSkewAdj`, `unweightedSkewAdj_apply`, `fixedGroupAdj`,
  `fixedGroupAdj_apply`, `fixedGroupCycleLoss`, `fixedGroupCycleLoss_def`, `fixedCycleLoss`,
  `fixedCycleLoss_def`, `unweightedGroupAdj`, `unweightedGroupAdj_apply`,
  `unweightedGroupCycleLoss`, `unweightedGroupCycleLoss_def`, `unweightedCycleLoss`,
  `unweightedCycleLoss_def`, `reweightedFixedGroupAdj`, `reweightedFixedGroupAdj_apply`,
  `reweightedFixedGroupCycleLoss`, `reweightedFixedGroupCycleLoss_def`,
  `reweightedFixedCycleLoss`, `reweightedFixedCycleLoss_def`, `IsStrictEdgeGroupAssign`,
  `isStrictEdgeGroupAssign_def`, `isStrictEdgeGroupAssign_iff`, `kAngularMSE`, `kAngularMSE_def`.
-/

public section

namespace Papers.arxiv_2310_05842

open scoped BigOperators Matrix Matrix.Norms.Frobenius

/-! ### 1. Angular Arithmetic and Offset Adjacency Matrices (Section 3) -/

/-- Canonical reduction `x mod 2π` into the half-open interval `[0, 2π)`. -/
noncomputable def modTwoPi (x : ℝ) : ℝ :=
  toIcoMod Real.two_pi_pos 0 x

/-- Definitional unfolding of `modTwoPi` in terms of `toIcoMod`. -/
theorem modTwoPi_def (x : ℝ) : modTwoPi x = toIcoMod Real.two_pi_pos 0 x := by rfl

/-- Every reduced angle `modTwoPi x` lies in `[0, 2π)`. -/
theorem modTwoPi_mem_Ico (x : ℝ) : modTwoPi x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  simpa [modTwoPi_def] using toIcoMod_mem_Ico Real.two_pi_pos (0 : ℝ) x

/-- Nonnegativity of `modTwoPi x`. -/
theorem modTwoPi_nonneg (x : ℝ) : 0 ≤ modTwoPi x :=
  (modTwoPi_mem_Ico x).1

/-- Strict upper bound `modTwoPi x < 2π`. -/
theorem modTwoPi_lt_two_pi (x : ℝ) : modTwoPi x < 2 * Real.pi :=
  (modTwoPi_mem_Ico x).2

/-- Wrap-around angular residual `min(x mod 2π, (-x) mod 2π)` in `[0, π]`. -/
noncomputable def circleDist (x : ℝ) : ℝ :=
  min (modTwoPi x) (modTwoPi (-x))

/-- Definitional unfolding of `circleDist`. -/
theorem circleDist_def (x : ℝ) : circleDist x = min (modTwoPi x) (modTwoPi (-x)) := by rfl

/-- Noiseless angular offset `(θ_i - θ_j) mod 2π` between node angles `θ : Fin n → ℝ`. -/
noncomputable def noiselessOffset {n : ℕ} (θ : Fin n → ℝ) (i j : Fin n) : ℝ :=
  modTwoPi (θ i - θ j)

/-- Definitional unfolding of `noiselessOffset`. -/
theorem noiselessOffset_def {n : ℕ} (θ : Fin n → ℝ) (i j : Fin n) :
    noiselessOffset θ i j = modTwoPi (θ i - θ j) := by rfl

/-- One-sided sparsification predicate: zero diagonal and at most one of `A i j` and `A j i`
nonzero for every pair `(i, j)`. -/
def IsOneSidedAdjacency {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i : Fin n, A i i = 0) ∧ ∀ i j : Fin n, A i j = 0 ∨ A j i = 0

/-- Definitional unfolding of `IsOneSidedAdjacency`. -/
theorem isOneSidedAdjacency_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsOneSidedAdjacency A ↔
      (∀ i : Fin n, A i i = 0) ∧ ∀ i j : Fin n, A i j = 0 ∨ A j i = 0 := by rfl

/-- Simplification equivalence for `IsOneSidedAdjacency`. -/
theorem isOneSidedAdjacency_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsOneSidedAdjacency A ↔
      (∀ i : Fin n, A i i = 0) ∧ ∀ i j : Fin n, A i j = 0 ∨ A j i = 0 := by rfl

/-- Directed offset adjacency matrix predicate: one-sided with all entries in `[0, 2π)`. -/
def IsOffsetAdjacency {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsOneSidedAdjacency A ∧ ∀ i j : Fin n, A i j ∈ Set.Ico (0 : ℝ) (2 * Real.pi)

/-- Definitional unfolding of `IsOffsetAdjacency`. -/
theorem isOffsetAdjacency_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsOffsetAdjacency A ↔
      IsOneSidedAdjacency A ∧ ∀ i j : Fin n, A i j ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by rfl

/-- Simplification equivalence for `IsOffsetAdjacency`. -/
theorem isOffsetAdjacency_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsOffsetAdjacency A ↔
      IsOneSidedAdjacency A ∧ ∀ i j : Fin n, A i j ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by rfl

/-! ### 2. Loss and Evaluation for Angular Synchronization, `k = 1` (Section 4.1) -/

/-- Estimated pairwise angular difference matrix `T_{i,j} = (r_i - r_j) mod 2π`. -/
noncomputable def estDiffMatrix {n : ℕ} (r : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ modTwoPi (r i - r j)

/-- Definitional unfolding of `estDiffMatrix`. -/
theorem estDiffMatrix_def {n : ℕ} (r : Fin n → ℝ) :
    estDiffMatrix r = Matrix.of fun i j ↦ modTwoPi (r i - r j) := by rfl

/-- Entrywise evaluation of `estDiffMatrix`. -/
@[simp]
theorem estDiffMatrix_apply {n : ℕ} (r : Fin n → ℝ) (i j : Fin n) :
    estDiffMatrix r i j = modTwoPi (r i - r j) := by rfl

/-- Residual matrix `M`: `min((T_{i,j} - A_{i,j}) mod 2π, (A_{i,j} - T_{i,j}) mod 2π)` on active
edges `A_{i,j} ≠ 0`, and `0` where `A_{i,j} = 0`. -/
noncomputable def residualMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    have _ := Classical.dec (A i j = 0)
    if A i j = 0 then 0
    else min (modTwoPi (estDiffMatrix r i j - A i j)) (modTwoPi (A i j - estDiffMatrix r i j))

/-- Definitional unfolding of `residualMatrix`. -/
theorem residualMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    residualMatrix A r = Matrix.of fun i j ↦
      have _ := Classical.dec (A i j = 0)
      if A i j = 0 then 0
      else min (modTwoPi (estDiffMatrix r i j - A i j))
        (modTwoPi (A i j - estDiffMatrix r i j)) := by
  rfl

/-- Entrywise formula for `residualMatrix`. -/
theorem residualMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (i j : Fin n) :
    residualMatrix A r i j =
      (have _ := Classical.dec (A i j = 0)
       if A i j = 0 then 0
       else min (modTwoPi (estDiffMatrix r i j - A i j))
         (modTwoPi (A i j - estDiffMatrix r i j))) := by rfl

/-- At inactive entries `A i j = 0`, `residualMatrix A r i j` vanishes. -/
@[simp]
theorem residualMatrix_of_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (r : Fin n → ℝ)
    {i j : Fin n} (h : A i j = 0) :
    residualMatrix A r i j = 0 := by
  simp [residualMatrix_apply, h]

/-- At active entries `A i j ≠ 0`, `residualMatrix A r i j` equals the wrap-around discrepancy
between `estDiffMatrix r i j` and `A i j`. -/
theorem residualMatrix_of_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (r : Fin n → ℝ)
    {i j : Fin n} (h : A i j ≠ 0) :
    residualMatrix A r i j =
      min (modTwoPi (estDiffMatrix r i j - A i j)) (modTwoPi (A i j - estDiffMatrix r i j)) := by
  simp [residualMatrix_apply, h]

/-- Number `t` of nonzero entries in an adjacency matrix `A`. -/
noncomputable def nonzeroCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ A p.1 p.2 ≠ 0).card

/-- Definitional characterization of `nonzeroCount`. -/
theorem nonzeroCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    nonzeroCount A =
      (have _ := Classical.decPred fun p : Fin n × Fin n ↦ A p.1 p.2 ≠ 0
       ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ A p.1 p.2 ≠ 0).card) := by
  unfold nonzeroCount
  congr

/-- Positivity of `nonzeroCount A` holds if and only if `A` has at least one nonzero entry. -/
theorem nonzeroCount_pos_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    0 < nonzeroCount A ↔ ∃ i j : Fin n, A i j ≠ 0 := by
  classical
  unfold nonzeroCount
  simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]

/-- Upset loss `‖residualMatrix A r‖ / nonzeroCount A` for angular synchronization. -/
noncomputable def upsetLoss {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) : ℝ :=
  ‖residualMatrix A r‖ / (nonzeroCount A : ℝ)

/-- Definitional unfolding of `upsetLoss`. -/
theorem upsetLoss_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    upsetLoss A r = ‖residualMatrix A r‖ / (nonzeroCount A : ℝ) := by rfl

/-- Closed hypercube `[0, 2π]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def angularBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {r | ∀ i : Fin n, r i ∈ Set.Icc (0 : ℝ) (2 * Real.pi)}

/-- Definitional unfolding of `angularBox`. -/
theorem angularBox_def (n : ℕ) :
    angularBox n = {r : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, r i ∈ Set.Icc 0 (2 * Real.pi)} := by
  rfl

/-- Membership characterization for `angularBox`. -/
@[simp]
theorem mem_angularBox_iff {n : ℕ} {r : EuclideanSpace ℝ (Fin n)} :
    r ∈ angularBox n ↔ ∀ i : Fin n, r i ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by rfl

/-- Phase-invariant Mean Square Error minimizing `∑_i circleDist(r_i + θ₀ - R_i)²` over
`θ₀ ∈ [0, 2π)`. -/
noncomputable def angularMSE {n : ℕ} (r R : Fin n → ℝ) : ℝ :=
  sInf ((fun θ₀ : ℝ ↦ ∑ i : Fin n, circleDist (r i + θ₀ - R i) ^ 2) ''
    Set.Ico (0 : ℝ) (2 * Real.pi))

/-- Definitional unfolding of `angularMSE`. -/
theorem angularMSE_def {n : ℕ} (r R : Fin n → ℝ) :
    angularMSE r R =
      sInf ((fun θ₀ : ℝ ↦ ∑ i : Fin n, circleDist (r i + θ₀ - R i) ^ 2) ''
        Set.Ico (0 : ℝ) (2 * Real.pi)) := by rfl

/-! ### 3. Cycle Consistency and General `k`-Synchronization Losses (Sections 4.2–4.3, App. A.1) -/

/-- Finset of active directed 3-cycles `(i, j, q)` satisfying `A_{i,j} · A_{j,q} · A_{q,i} > 0`. -/
noncomputable def activeTriangles {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Fin n × Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun t ↦ 0 < A t.1 t.2.1 * A t.2.1 t.2.2 * A t.2.2 t.1

/-- Membership characterization for `activeTriangles`. -/
@[simp]
theorem mem_activeTriangles_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {t : Fin n × Fin n × Fin n} :
    t ∈ activeTriangles A ↔ 0 < A t.1 t.2.1 * A t.2.1 t.2.2 * A t.2.2 t.1 := by
  classical
  simp [activeTriangles]

/-- Average modular 3-cycle sum `(1 / |𝕋|) ∑_{(i,j,q) ∈ 𝕋} ((A_{i,j} + A_{j,q} + A_{q,i}) mod 2π)`
over active directed 3-cycles. -/
noncomputable def cycleInconsistencyLevel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ t ∈ activeTriangles A, modTwoPi (A t.1 t.2.1 + A t.2.1 t.2.2 + A t.2.2 t.1)) /
    ((activeTriangles A).card : ℝ)

/-- Definitional unfolding of `cycleInconsistencyLevel`. -/
theorem cycleInconsistencyLevel_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    cycleInconsistencyLevel A =
      (∑ t ∈ activeTriangles A, modTwoPi (A t.1 t.2.1 + A t.2.1 t.2.2 + A t.2.2 t.1)) /
        ((activeTriangles A).card : ℝ) := by rfl

/-- Group-`l` estimated angular difference matrix `T^{(l)}_{i,j} = (r_{i,l} - r_{j,l}) mod 2π`. -/
noncomputable def kEstDiffMatrix {n k : ℕ} (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) :
    Matrix (Fin n) (Fin n) ℝ :=
  estDiffMatrix fun i ↦ r i l

/-- Entrywise evaluation of `kEstDiffMatrix`. -/
@[simp]
theorem kEstDiffMatrix_apply {n k : ℕ} (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) :
    kEstDiffMatrix r l i j = modTwoPi (r i l - r j l) := by rfl

/-- Group-`l` residual matrix `M^{(l)}` comparing column `l` of `r` against `A`. -/
noncomputable def kGroupResidualMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  residualMatrix A fun i ↦ r i l

/-- Entrywise evaluation of `kGroupResidualMatrix`. -/
@[simp]
theorem kGroupResidualMatrix_apply {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) :
    kGroupResidualMatrix A r l i j = residualMatrix A (fun u ↦ r u l) i j := by rfl

/-- Pointwise minimum residual matrix `M_{i,j} = min_{l ∈ Fin k} M^{(l)}_{i,j}` across the `k`
estimated angle groups. -/
noncomputable def kResidualMatrix {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    Finset.univ.inf' Finset.univ_nonempty fun l : Fin k ↦ kGroupResidualMatrix A r l i j

/-- Entrywise evaluation of `kResidualMatrix`. -/
@[simp]
theorem kResidualMatrix_apply {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    kResidualMatrix A r i j =
      Finset.univ.inf' Finset.univ_nonempty fun l : Fin k ↦ kGroupResidualMatrix A r l i j := by rfl

/-- General `k`-synchronization upset loss `‖kResidualMatrix A r‖ / nonzeroCount A`. -/
noncomputable def kUpsetLoss {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ‖kResidualMatrix A r‖ / (nonzeroCount A : ℝ)

/-- Definitional unfolding of `kUpsetLoss`. -/
theorem kUpsetLoss_def {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) :
    kUpsetLoss A r = ‖kResidualMatrix A r‖ / (nonzeroCount A : ℝ) := by rfl

/-- Closed box `[0, 2π]^{n × k}` for general `k`-synchronization angle matrices. -/
def kAngularBox (n k : ℕ) : Set (Matrix (Fin n) (Fin k) ℝ) :=
  {r | ∀ (i : Fin n) (l : Fin k), r i l ∈ Set.Icc (0 : ℝ) (2 * Real.pi)}

/-- Membership characterization for `kAngularBox`. -/
@[simp]
theorem mem_kAngularBox_iff {n k : ℕ} {r : Matrix (Fin n) (Fin k) ℝ} :
    r ∈ kAngularBox n k ↔ ∀ (i : Fin n) (l : Fin k), r i l ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  rfl

/-- Unnormalized edge confidence matrix `C_{i,j} = (1 / (1 + M_{i,j})) · 1(A_{i,j} ≠ 0)`. -/
noncomputable def rawConfidenceMatrix {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    have _ := Classical.dec (A i j = 0)
    if A i j = 0 then 0 else 1 / (1 + kResidualMatrix A r i j)

/-- Entrywise formula for `rawConfidenceMatrix`. -/
theorem rawConfidenceMatrix_apply {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    rawConfidenceMatrix A r i j =
      (have _ := Classical.dec (A i j = 0)
       if A i j = 0 then 0 else 1 / (1 + kResidualMatrix A r i j)) := by rfl

/-- At inactive entries `A i j = 0`, `rawConfidenceMatrix A r i j` vanishes. -/
@[simp]
theorem rawConfidenceMatrix_of_eq_zero {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (r : Matrix (Fin n) (Fin k) ℝ) {i j : Fin n} (h : A i j = 0) :
    rawConfidenceMatrix A r i j = 0 := by
  simp [rawConfidenceMatrix_apply, h]

/-- At active entries `A i j ≠ 0`, `rawConfidenceMatrix A r i j` equals
`1 / (1 + kResidualMatrix A r i j)`. -/
theorem rawConfidenceMatrix_of_ne_zero {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (r : Matrix (Fin n) (Fin k) ℝ) {i j : Fin n} (h : A i j ≠ 0) :
    rawConfidenceMatrix A r i j = 1 / (1 + kResidualMatrix A r i j) := by
  simp [rawConfidenceMatrix_apply, h]

/-- Normalized edge confidence matrix
`C̃_{i,j} = C_{i,j} · (∑_{u,v} A_{u,v}) / (∑_{u,v} A_{u,v} · C_{u,v})`. -/
noncomputable def normConfidenceMatrix {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    rawConfidenceMatrix A r i j *
      ((∑ u : Fin n, ∑ v : Fin n, A u v) /
        (∑ u : Fin n, ∑ v : Fin n, A u v * rawConfidenceMatrix A r u v))

/-- Entrywise evaluation of `normConfidenceMatrix`. -/
@[simp]
theorem normConfidenceMatrix_apply {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    normConfidenceMatrix A r i j =
      rawConfidenceMatrix A r i j *
        ((∑ u : Fin n, ∑ v : Fin n, A u v) /
          (∑ u : Fin n, ∑ v : Fin n, A u v * rawConfidenceMatrix A r u v)) := by rfl

/-- Confidence-reweighted adjacency matrix `A ⊙ C̃` (entrywise Hadamard product). -/
noncomputable def reweightedAdj {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i j * normConfidenceMatrix A r i j

/-- Entrywise evaluation of `reweightedAdj`. -/
@[simp]
theorem reweightedAdj_apply {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    reweightedAdj A r i j = A i j * normConfidenceMatrix A r i j := by rfl

/-- Denoised skew-modular adjacency matrix `Ã = ((A ⊙ C̃) - (A ⊙ C̃)ᵀ) mod 2π`. -/
noncomputable def reweightedSkewAdj {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ modTwoPi (reweightedAdj A r i j - reweightedAdj A r j i)

/-- Entrywise evaluation of `reweightedSkewAdj`. -/
@[simp]
theorem reweightedSkewAdj_apply {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    reweightedSkewAdj A r i j = modTwoPi (reweightedAdj A r i j - reweightedAdj A r j i) := by rfl

private noncomputable def edgeGroupScore {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) (l : Fin k) : ℝ :=
  kGroupResidualMatrix A r l i j + kGroupResidualMatrix A r l j i

/-- Symmetric edge-to-group assignment minimizing `M^{(l)}_{i,j} + M^{(l)}_{j,i}` across
`l : Fin k` (which equals `argmin_l M^{(l)}_{i,j}` on active edges of one-sided graphs while
satisfying `g(j, i) = g(i, j)`), breaking ties deterministically by the least index in `Fin k`. -/
noncomputable def edgeGroupAssign {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) : Fin k := by
  classical
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (edgeGroupScore A r i j)
  have hne : (Finset.univ.filter fun l : Fin k ↦ edgeGroupScore A r i j l = m).Nonempty := by
    obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (edgeGroupScore A r i j)
    exact ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hl₀.symm⟩⟩
  exact (Finset.univ.filter fun l : Fin k ↦ edgeGroupScore A r i j l = m).min' hne

/-- Symmetry `edgeGroupAssign A r j i = edgeGroupAssign A r i j` of the estimated edge-group
assignment. -/
theorem edgeGroupAssign_symm {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    edgeGroupAssign A r j i = edgeGroupAssign A r i j := by
  have hscore : edgeGroupScore A r j i = edgeGroupScore A r i j := by
    ext l
    simp [edgeGroupScore, add_comm]
  simp only [edgeGroupAssign, hscore]

/-- `edgeGroupAssign` attains the minimum symmetrized residual across all `l : Fin k`. -/
theorem edgeGroupAssign_score_le {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) (l : Fin k) :
    kGroupResidualMatrix A r (edgeGroupAssign A r i j) i j +
        kGroupResidualMatrix A r (edgeGroupAssign A r i j) j i ≤
      kGroupResidualMatrix A r l i j + kGroupResidualMatrix A r l j i := by
  classical
  unfold edgeGroupAssign
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (edgeGroupScore A r i j)
  have hne : (Finset.univ.filter fun u : Fin k ↦ edgeGroupScore A r i j u = m).Nonempty := by
    obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (edgeGroupScore A r i j)
    exact ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hl₀.symm⟩⟩
  have hmem :=
    Finset.min'_mem (Finset.univ.filter fun u : Fin k ↦ edgeGroupScore A r i j u = m) hne
  have heq :
      edgeGroupScore A r i j
          ((Finset.univ.filter fun u : Fin k ↦ edgeGroupScore A r i j u = m).min' hne) = m :=
    (Finset.mem_filter.mp hmem).2
  change edgeGroupScore A r i j
      ((Finset.univ.filter fun u : Fin k ↦ edgeGroupScore A r i j u = m).min' hne) ≤
    edgeGroupScore A r i j l
  rw [heq]
  exact Finset.inf'_le (edgeGroupScore A r i j) (Finset.mem_univ l)

/-- If `l₀` attains the minimum symmetrized residual and every strictly smaller index `l < l₀`
has strictly larger symmetrized residual, then `edgeGroupAssign A r i j = l₀`. -/
theorem edgeGroupAssign_eq_of_le {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) {l₀ : Fin k}
    (hle : ∀ l : Fin k, kGroupResidualMatrix A r l₀ i j + kGroupResidualMatrix A r l₀ j i ≤
      kGroupResidualMatrix A r l i j + kGroupResidualMatrix A r l j i)
    (hlt : ∀ l : Fin k, l < l₀ →
      kGroupResidualMatrix A r l₀ i j + kGroupResidualMatrix A r l₀ j i <
        kGroupResidualMatrix A r l i j + kGroupResidualMatrix A r l j i) :
    edgeGroupAssign A r i j = l₀ := by
  classical
  unfold edgeGroupAssign
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (edgeGroupScore A r i j)
  have hm : m = edgeGroupScore A r i j l₀ :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ l₀)) (Finset.le_inf' _ _ fun l _ ↦ hle l)
  have hne : (Finset.univ.filter fun l : Fin k ↦ edgeGroupScore A r i j l = m).Nonempty :=
    ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hm.symm⟩⟩
  refine le_antisymm (Finset.min'_le _ l₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hm.symm⟩)) ?_
  have hmem := Finset.min'_mem (Finset.univ.filter fun l : Fin k ↦ edgeGroupScore A r i j l = m) hne
  have heq := (Finset.mem_filter.mp hmem).2
  by_contra! hlt_min
  exact (hlt _ hlt_min).ne' (heq.trans hm)

/-- Group-`l` estimated denoised adjacency matrix `Ã^{(l)}_{i,j} = 1(g(i, j) = l) · Ã_{i,j}`. -/
noncomputable def groupReweightedAdj {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if edgeGroupAssign A r i j = l then reweightedSkewAdj A r i j else 0

/-- Entrywise evaluation of `groupReweightedAdj`. -/
@[simp]
theorem groupReweightedAdj_apply {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) :
    groupReweightedAdj A r l i j =
      if edgeGroupAssign A r i j = l then reweightedSkewAdj A r i j else 0 := by rfl

/-- Finset `𝕋^{(l)}` of active directed 3-cycles in estimated group `l`. -/
noncomputable def groupTriangles {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) : Finset (Fin n × Fin n × Fin n) :=
  activeTriangles (groupReweightedAdj A r l)

/-- Definitional unfolding of `groupTriangles`. -/
theorem groupTriangles_def {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) :
    groupTriangles A r l = activeTriangles (groupReweightedAdj A r l) := by rfl

/-- Directed 3-cycle sum `S^{(l)}_{i,j,q} = Ã^{(l)}_{i,j} + Ã^{(l)}_{j,q} + Ã^{(l)}_{q,i}`. -/
noncomputable def triangleAngleSum {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (t : Fin n × Fin n × Fin n) : ℝ :=
  groupReweightedAdj A r l t.1 t.2.1 +
    groupReweightedAdj A r l t.2.1 t.2.2 +
    groupReweightedAdj A r l t.2.2 t.1

/-- Entrywise evaluation of `triangleAngleSum`. -/
@[simp]
theorem triangleAngleSum_apply {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (t : Fin n × Fin n × Fin n) :
    triangleAngleSum A r l t =
      groupReweightedAdj A r l t.1 t.2.1 +
        groupReweightedAdj A r l t.2.1 t.2.2 +
        groupReweightedAdj A r l t.2.2 t.1 := by rfl

/-- Group-`l` cycle inconsistency loss averaging `circleDist(S^{(l)}_{i,j,q})` over `𝕋^{(l)}`. -/
noncomputable def groupCycleLoss {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) : ℝ :=
  (∑ t ∈ groupTriangles A r l, circleDist (triangleAngleSum A r l t)) /
    ((groupTriangles A r l).card : ℝ)

/-- Definitional unfolding of `groupCycleLoss`. -/
theorem groupCycleLoss_def {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) :
    groupCycleLoss A r l =
      (∑ t ∈ groupTriangles A r l, circleDist (triangleAngleSum A r l t)) /
        ((groupTriangles A r l).card : ℝ) := by rfl

/-- Total cycle inconsistency loss `(1 / k) ∑_{l=1}^k groupCycleLoss A r l`. -/
noncomputable def cycleLoss {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  (∑ l : Fin k, groupCycleLoss A r l) / (k : ℝ)

/-- Definitional unfolding of `cycleLoss`. -/
theorem cycleLoss_def {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) :
    cycleLoss A r = (∑ l : Fin k, groupCycleLoss A r l) / (k : ℝ) := by rfl

/-- Unweighted skew-modular adjacency matrix `(A - Aᵀ) mod 2π` omitting confidence reweighting. -/
noncomputable def unweightedSkewAdj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ modTwoPi (A i j - A j i)

/-- Entrywise evaluation of `unweightedSkewAdj`. -/
@[simp]
theorem unweightedSkewAdj_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    unweightedSkewAdj A i j = modTwoPi (A i j - A j i) := by rfl

/-- Fixed-assignment group-`l` skew-modular adjacency matrix `1(g(i, j) = l) · ((A - Aᵀ) mod 2π)`.
-/
noncomputable def fixedGroupAdj {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → Fin n → Fin k) (l : Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if g i j = l then unweightedSkewAdj A i j else 0

/-- Entrywise evaluation of `fixedGroupAdj`. -/
@[simp]
theorem fixedGroupAdj_apply {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → Fin n → Fin k) (l : Fin k) (i j : Fin n) :
    fixedGroupAdj A g l i j = if g i j = l then unweightedSkewAdj A i j else 0 := by rfl

/-- Group-`l` cycle inconsistency loss evaluated on fixed unweighted group matrices
`fixedGroupAdj A g l` (omitting confidence reweighting `C̃`). -/
noncomputable def fixedGroupCycleLoss {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → Fin n → Fin k) (l : Fin k) : ℝ :=
  let A_l := fixedGroupAdj A g l
  (∑ t ∈ activeTriangles A_l, circleDist (A_l t.1 t.2.1 + A_l t.2.1 t.2.2 + A_l t.2.2 t.1)) /
    ((activeTriangles A_l).card : ℝ)

/-- Definitional unfolding of `fixedGroupCycleLoss`. -/
theorem fixedGroupCycleLoss_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → Fin n → Fin k) (l : Fin k) :
    fixedGroupCycleLoss A g l =
      (∑ t ∈ activeTriangles (fixedGroupAdj A g l),
        circleDist (fixedGroupAdj A g l t.1 t.2.1 + fixedGroupAdj A g l t.2.1 t.2.2 +
          fixedGroupAdj A g l t.2.2 t.1)) /
        ((activeTriangles (fixedGroupAdj A g l)).card : ℝ) := by rfl

/-- Total cycle inconsistency loss `(1 / k) ∑_{l=1}^k fixedGroupCycleLoss A g l` under fixed
unweighted group matrices. -/
noncomputable def fixedCycleLoss {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → Fin n → Fin k) : ℝ :=
  (∑ l : Fin k, fixedGroupCycleLoss A g l) / (k : ℝ)

/-- Definitional unfolding of `fixedCycleLoss`. -/
theorem fixedCycleLoss_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → Fin n → Fin k) :
    fixedCycleLoss A g = (∑ l : Fin k, fixedGroupCycleLoss A g l) / (k : ℝ) := by rfl

/-- `r`-dependent unweighted group-`l` adjacency matrix omitting confidence reweighting `C̃` while
retaining the `r`-dependent edge-to-group assignment `edgeGroupAssign A r`. -/
noncomputable def unweightedGroupAdj {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  fixedGroupAdj A (edgeGroupAssign A r) l

/-- Entrywise evaluation of `unweightedGroupAdj`. -/
@[simp]
theorem unweightedGroupAdj_apply {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) :
    unweightedGroupAdj A r l i j =
      if edgeGroupAssign A r i j = l then unweightedSkewAdj A i j else 0 := by rfl

/-- `r`-dependent group-`l` cycle inconsistency loss omitting confidence reweighting `C̃` while
retaining `r`-dependent `edgeGroupAssign A r`. -/
noncomputable def unweightedGroupCycleLoss {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) : ℝ :=
  fixedGroupCycleLoss A (edgeGroupAssign A r) l

/-- Definitional unfolding of `unweightedGroupCycleLoss`. -/
theorem unweightedGroupCycleLoss_def {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) :
    unweightedGroupCycleLoss A r l = fixedGroupCycleLoss A (edgeGroupAssign A r) l := by rfl

/-- Total `r`-dependent unweighted cycle inconsistency loss
`(1 / k) ∑_{l=1}^k unweightedGroupCycleLoss A r l`. -/
noncomputable def unweightedCycleLoss {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  fixedCycleLoss A (edgeGroupAssign A r)

/-- Definitional unfolding of `unweightedCycleLoss`. -/
theorem unweightedCycleLoss_def {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) :
    unweightedCycleLoss A r = fixedCycleLoss A (edgeGroupAssign A r) := by rfl

/-- Confidence-reweighted group-`l` adjacency matrix under a fixed edge-to-group assignment
`g : Fin n → Fin n → Fin k` and `r`-dependent `reweightedSkewAdj A r`. -/
noncomputable def reweightedFixedGroupAdj {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → Fin n → Fin k) (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if g i j = l then reweightedSkewAdj A r i j else 0

/-- Entrywise evaluation of `reweightedFixedGroupAdj`. -/
@[simp]
theorem reweightedFixedGroupAdj_apply {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → Fin n → Fin k) (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) (i j : Fin n) :
    reweightedFixedGroupAdj A g r l i j =
      if g i j = l then reweightedSkewAdj A r i j else 0 := by rfl

/-- Confidence-reweighted group-`l` cycle inconsistency loss under a fixed edge-to-group
assignment `g` and `r`-dependent `reweightedSkewAdj A r`. -/
noncomputable def reweightedFixedGroupCycleLoss {n k : ℕ} [NeZero k]
    (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → Fin k) (r : Matrix (Fin n) (Fin k) ℝ)
    (l : Fin k) : ℝ :=
  let A_l := reweightedFixedGroupAdj A g r l
  (∑ t ∈ activeTriangles A_l, circleDist (A_l t.1 t.2.1 + A_l t.2.1 t.2.2 + A_l t.2.2 t.1)) /
    ((activeTriangles A_l).card : ℝ)

/-- Definitional unfolding of `reweightedFixedGroupCycleLoss`. -/
theorem reweightedFixedGroupCycleLoss_def {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → Fin n → Fin k) (r : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) :
    reweightedFixedGroupCycleLoss A g r l =
      (∑ t ∈ activeTriangles (reweightedFixedGroupAdj A g r l),
        circleDist (reweightedFixedGroupAdj A g r l t.1 t.2.1 +
          reweightedFixedGroupAdj A g r l t.2.1 t.2.2 +
          reweightedFixedGroupAdj A g r l t.2.2 t.1)) /
        ((activeTriangles (reweightedFixedGroupAdj A g r l)).card : ℝ) := by rfl

/-- Total confidence-reweighted cycle inconsistency loss under a fixed edge-to-group assignment `g`
and `r`-dependent confidence reweighting `normConfidenceMatrix A r`. -/
noncomputable def reweightedFixedCycleLoss {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → Fin n → Fin k) (r : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  (∑ l : Fin k, reweightedFixedGroupCycleLoss A g r l) / (k : ℝ)

/-- Definitional unfolding of `reweightedFixedCycleLoss`. -/
theorem reweightedFixedCycleLoss_def {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → Fin n → Fin k) (r : Matrix (Fin n) (Fin k) ℝ) :
    reweightedFixedCycleLoss A g r =
      (∑ l : Fin k, reweightedFixedGroupCycleLoss A g r l) / (k : ℝ) := by rfl

/-- Strict tie-free edge-to-group assignment predicate at `r`: on every active undirected pair
`(i, j)` with `A i j ≠ 0 ∨ A j i ≠ 0`, `edgeGroupAssign A r i j` strictly minimizes the
symmetrized residual `M^{(l)}_{i,j} + M^{(l)}_{j,i}` across `l : Fin k`. -/
def IsStrictEdgeGroupAssign {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  ∀ i j : Fin n, A i j ≠ 0 ∨ A j i ≠ 0 →
    ∀ l : Fin k, l ≠ edgeGroupAssign A r i j →
      kGroupResidualMatrix A r (edgeGroupAssign A r i j) i j +
          kGroupResidualMatrix A r (edgeGroupAssign A r i j) j i <
        kGroupResidualMatrix A r l i j + kGroupResidualMatrix A r l j i

/-- Definitional unfolding of `IsStrictEdgeGroupAssign`. -/
theorem isStrictEdgeGroupAssign_def {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) :
    IsStrictEdgeGroupAssign A r ↔
      ∀ i j : Fin n, A i j ≠ 0 ∨ A j i ≠ 0 →
        ∀ l : Fin k, l ≠ edgeGroupAssign A r i j →
          kGroupResidualMatrix A r (edgeGroupAssign A r i j) i j +
              kGroupResidualMatrix A r (edgeGroupAssign A r i j) j i <
            kGroupResidualMatrix A r l i j + kGroupResidualMatrix A r l j i := by rfl

/-- Simplification equivalence for `IsStrictEdgeGroupAssign`. -/
theorem isStrictEdgeGroupAssign_iff {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    {r : Matrix (Fin n) (Fin k) ℝ} :
    IsStrictEdgeGroupAssign A r ↔
      ∀ i j : Fin n, A i j ≠ 0 ∨ A j i ≠ 0 →
        ∀ l : Fin k, l ≠ edgeGroupAssign A r i j →
          kGroupResidualMatrix A r (edgeGroupAssign A r i j) i j +
              kGroupResidualMatrix A r (edgeGroupAssign A r i j) j i <
            kGroupResidualMatrix A r l i j + kGroupResidualMatrix A r l j i := by rfl

/-- For `k = 1`, `IsStrictEdgeGroupAssign A r` holds unconditionally. -/
theorem isStrictEdgeGroupAssign_fin1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin 1) ℝ) :
    IsStrictEdgeGroupAssign A r := fun _ _ _ l hl ↦
  False.elim (hl (Subsingleton.elim l _))

/-- Permutation-invariant `k`-synchronization evaluation averaging the minimum column-permuted sum
of `angularMSE` over `Equiv.Perm (Fin k)`. -/
noncomputable def kAngularMSE {n k : ℕ} (r R : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin k) ↦
    ∑ l : Fin k, angularMSE (fun i ↦ r i (σ l)) (fun i ↦ R i l)) / (k : ℝ)

/-- Definitional unfolding of `kAngularMSE`. -/
theorem kAngularMSE_def {n k : ℕ} (r R : Matrix (Fin n) (Fin k) ℝ) :
    kAngularMSE r R =
      (Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin k) ↦
        ∑ l : Fin k, angularMSE (fun i ↦ r i (σ l)) (fun i ↦ R i l)) / (k : ℝ) := by rfl

end Papers.arxiv_2310_05842
