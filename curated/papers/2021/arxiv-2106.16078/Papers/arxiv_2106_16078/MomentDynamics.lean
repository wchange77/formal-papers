module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Optimization.Control.Controllability.Basic

/-!
# Moment Dynamics and Matrix Reshaping for Multiplicative-Noise Systems

This module formalizes the matrix vectorization and block reshaping operators, binary elimination
and duplication matrices, multiplicative-noise linear system dynamics, and first- and
second-moment dynamics (both deterministic and via Bochner integration) from Sections 1, 2, and
3.1 of Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik Johansson, and Tyler Summers,
*Identification of Linear Systems with Multiplicative Noise from Multiple Trajectory Data*,
arXiv:2106.16078v1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_16078.LowerTriIdx`, `Papers.arxiv_2106_16078.StrictPairIdx`,
  `Papers.arxiv_2106_16078.card_lowerTriIdx`, `Papers.arxiv_2106_16078.card_strictPairIdx`:
  upper-triangular column-major index types of cardinalities `n * (n + 1) / 2` and
  `n * (n - 1) / 2`.
- `Papers.arxiv_2106_16078.vect`, `Papers.arxiv_2106_16078.mat`,
  `Papers.arxiv_2106_16078.svect`, `Papers.arxiv_2106_16078.smat`,
  `Papers.arxiv_2106_16078.blockReshapeF`, `Papers.arxiv_2106_16078.blockReshapeG`:
  full and symmetric vectorization/matricization and block reshaping operators `F` and `G` with
  mutual inverse and Kronecker outer-product identities.
- `Papers.arxiv_2106_16078.P1`, `Papers.arxiv_2106_16078.Q1`, `Papers.arxiv_2106_16078.T1`,
  `Papers.arxiv_2106_16078.Dn`, `Papers.arxiv_2106_16078.P2`, `Papers.arxiv_2106_16078.Q2`,
  `Papers.arxiv_2106_16078.T2`, `Papers.arxiv_2106_16078.Dm`:
  elimination, duplication, redundancy-projection, and diagonal weighting matrices satisfying
  `P1 n * Q1 n = 1`, `(Q1 n)ᵀ * Dn n * Q1 n = 1`, and
  `T1 n * (M ⊗ₖ M) * Q1 m = (M ⊗ₖ M) * Q1 m`.
- `Papers.arxiv_2106_16078.outerMat`, `Papers.arxiv_2106_16078.systemStep`,
  `Papers.arxiv_2106_16078.rolloutTrajectory`, `Papers.arxiv_2106_16078.eigenNoiseA`,
  `Papers.arxiv_2106_16078.eigenNoiseB`,
  `Papers.arxiv_2106_16078.blockReshapeF_sum_smul_kronecker`:
  multiplicative-noise state dynamics, rollout trajectories, and eigen-noise expansion.
- `Papers.arxiv_2106_16078.tildeA`, `Papers.arxiv_2106_16078.tildeB`,
  `Papers.arxiv_2106_16078.tildeSigmaA'`, `Papers.arxiv_2106_16078.tildeSigmaB'`,
  `Papers.arxiv_2106_16078.K_BA`, `Papers.arxiv_2106_16078.K_AB`,
  `Papers.arxiv_2106_16078.firstMomentStep`, `Papers.arxiv_2106_16078.firstMomentTrajectory`,
  `Papers.arxiv_2106_16078.firstMomentTrajectory_eq_controlTrajectory`,
  `Papers.arxiv_2106_16078.fullSecondMomentStep`,
  `Papers.arxiv_2106_16078.reducedSecondMomentStep`,
  `Papers.arxiv_2106_16078.reducedSecondMomentTrajectory`,
  `Papers.arxiv_2106_16078.reducedSecondMomentStep_of_full`,
  `Papers.arxiv_2106_16078.vec_outerMat_systemStep`,
  `Papers.arxiv_2106_16078.expected_systemStep`,
  `Papers.arxiv_2106_16078.expected_vec_outerMat_systemStep`:
  reduced second-moment operators, deterministic first- and second-moment transitions, and
  Bochner-integral expectation bridges.

## Source correspondence

- Section 1 (`lines 140–177`): `LowerTriIdx`, `StrictPairIdx`, `card_lowerTriIdx`,
  `card_strictPairIdx`, `vect`, `mat`, `svect`, `smat`, `blockReshapeF`, `blockReshapeG`,
  `blockReshapeF_kronecker_self`, `blockReshapeG_vec_outer`.
- Section 2 (`lines 181–202`): `systemStep`, `rolloutTrajectory`, `eigenNoiseA`, `eigenNoiseB`,
  `blockReshapeF_sum_smul_kronecker`.
- Section 3.1 (`lines 207–260`): `P1`, `Q1`, `T1`, `Dn`, `P2`, `Q2`, `T2`, `Dm`, `tildeA`,
  `tildeB`, `tildeSigmaA'`, `tildeSigmaB'`, `K_BA`, `K_AB`, `firstMomentStep`,
  `firstMomentTrajectory`, `firstMomentTrajectory_eq_controlTrajectory`, `fullSecondMomentStep`,
  `reducedSecondMomentStep`, `reducedSecondMomentTrajectory`, `reducedSecondMomentStep_of_full`,
  `vec_outerMat_systemStep`, `expected_systemStep`, `expected_vec_outerMat_systemStep`.
-/

@[expose] public section

namespace Papers.arxiv_2106_16078

open Matrix
open scoped Kronecker

/-! ### Section 1: Vectorization, Symmetric Vectorization, Block Reshaping, and Duplication -/

/-- Upper-triangular column-major index pairs `(i, j) : Fin n × Fin n` with `i ≤ j`, representing
the `n * (n + 1) / 2` non-redundant positions of an `n × n` symmetric matrix under column-major
vectorization. -/
abbrev LowerTriIdx (n : ℕ) : Type :=
  { p : Fin n × Fin n // p.1 ≤ p.2 }

/-- Strictly upper-triangular index pairs `(i, j) : Fin n × Fin n` with `i < j`, representing the
`n * (n - 1) / 2` off-diagonal pairs parameterizing the covariance equivalence class. -/
abbrev StrictPairIdx (n : ℕ) : Type :=
  { p : Fin n × Fin n // p.1 < p.2 }

/-- Equivalence partitioning `Fin n × Fin n` into upper-triangular pairs `LowerTriIdx n` (`i ≤ j`)
and swapped strict pairs `StrictPairIdx n` (`i < j` mapped to `(j, i)`). -/
def lowerTriSumStrictEquivProd (n : ℕ) :
    LowerTriIdx n ⊕ StrictPairIdx n ≃ Fin n × Fin n where
  toFun
    | Sum.inl p => p.1
    | Sum.inr p => p.1.swap
  invFun q :=
    if h : q.1 ≤ q.2 then Sum.inl ⟨q, h⟩
    else Sum.inr ⟨q.swap, lt_of_not_ge h⟩
  left_inv x := by
    rcases x with ⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩
    · simp [h]
    · have hnot : ¬ j ≤ i := not_le_of_gt h
      simp [hnot]
  right_inv q := by
    by_cases h : q.1 ≤ q.2 <;> simp [h]

/-- Equivalence partitioning `LowerTriIdx n` (`i ≤ j`) into strict pairs `StrictPairIdx n` (`i < j`)
and diagonal indices `Fin n` (`i = j`). -/
def strictSumDiagEquivLowerTri (n : ℕ) :
    StrictPairIdx n ⊕ Fin n ≃ LowerTriIdx n where
  toFun
    | Sum.inl p => ⟨p.1, p.2.le⟩
    | Sum.inr i => ⟨(i, i), le_rfl⟩
  invFun p :=
    if h : p.1.1 < p.1.2 then Sum.inl ⟨p.1, h⟩
    else Sum.inr p.1.1
  left_inv x := by
    rcases x with ⟨⟨i, j⟩, h⟩ | i
    · simp [h]
    · simp
  right_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    by_cases h : i < j
    · simp [h]
    · have hij_eq : i = j := le_antisymm hij (not_lt.mp h)
      subst hij_eq
      simp

/-- The number of non-redundant symmetric vectorization indices `LowerTriIdx n` is
`n * (n + 1) / 2`. -/
theorem card_lowerTriIdx (n : ℕ) :
    Fintype.card (LowerTriIdx n) = n * (n + 1) / 2 := by
  have h1 : Fintype.card (LowerTriIdx n) + Fintype.card (StrictPairIdx n) = n * n := by
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_congr (lowerTriSumStrictEquivProd n)
  have h2 : Fintype.card (StrictPairIdx n) + n = Fintype.card (LowerTriIdx n) := by
    simpa [Fintype.card_sum, Fintype.card_fin] using
      Fintype.card_congr (strictSumDiagEquivLowerTri n)
  have h3 : 2 * Fintype.card (LowerTriIdx n) = n * (n + 1) := by
    calc 2 * Fintype.card (LowerTriIdx n)
        = Fintype.card (LowerTriIdx n) + (Fintype.card (StrictPairIdx n) + n) := by omega
      _ = n * n + n := by omega
      _ = n * (n + 1) := by ring
  omega

/-- The number of strictly upper-triangular index pairs `StrictPairIdx n` is `n * (n - 1) / 2`. -/
theorem card_strictPairIdx (n : ℕ) :
    Fintype.card (StrictPairIdx n) = n * (n - 1) / 2 := by
  have h1 : Fintype.card (LowerTriIdx n) + Fintype.card (StrictPairIdx n) = n * n := by
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_congr (lowerTriSumStrictEquivProd n)
  have h2 : Fintype.card (StrictPairIdx n) + n = Fintype.card (LowerTriIdx n) := by
    simpa [Fintype.card_sum, Fintype.card_fin] using
      Fintype.card_congr (strictSumDiagEquivLowerTri n)
  rcases n with _ | n
  · omega
  · have hmul : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
    have h3 : 2 * Fintype.card (StrictPairIdx (n + 1)) = (n + 1) * n := by omega
    simp only [Nat.add_sub_cancel]
    omega

/-- Full column-stacking vectorization `vect` of an `m × n` real matrix (`Matrix.vec`). -/
abbrev vect {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Fin n × Fin m → ℝ :=
  Matrix.vec M

/-- Full matricization `mat` unstacking a column vector in `Fin n × Fin m → ℝ` into an `m × n`
real matrix, inverse to `vect`. -/
abbrev mat {m n : ℕ} (v : Fin n × Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (Matrix.vecLinearEquiv ℝ (Fin m) (Fin n)).symm v

theorem mat_vect {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : mat (vect M) = M :=
  Matrix.vecLinearEquiv_symm_vec M

theorem vect_mat {m n : ℕ} (v : Fin n × Fin m → ℝ) : vect (mat v) = v := by
  rw [vect, mat, ← Matrix.coe_vecLinearEquiv (R := ℝ), LinearEquiv.apply_symm_apply]

/-- Symmetric vectorization (half-vectorization) `svect` extracting the entries `M j i` at pairs
`(i, j)` with `i ≤ j` (`Matrix.vec M (i, j)`). -/
def svect {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : LowerTriIdx n → ℝ :=
  fun p ↦ M p.1.2 p.1.1

@[simp, grind =]
theorem svect_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : LowerTriIdx n) :
    svect M p = M p.1.2 p.1.1 :=
  rfl

/-- Symmetric matricization `smat` reconstructing a symmetric `n × n` matrix from its half-vector
`v : LowerTriIdx n → ℝ`. -/
def smat {n : ℕ} (v : LowerTriIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i ↦
    if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩

@[simp, grind =]
theorem smat_apply {n : ℕ} (v : LowerTriIdx n → ℝ) (j i : Fin n) :
    smat v j i = if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩ :=
  rfl

/-- `smat v` is always a symmetric matrix. -/
theorem isSymm_smat {n : ℕ} (v : LowerTriIdx n → ℝ) : (smat v).IsSymm := by
  ext j i
  simp only [transpose_apply, smat_apply]
  by_cases hij : i ≤ j <;> by_cases hji : j ≤ i
  · have h_eq : i = j := le_antisymm hij hji
    subst h_eq
    simp
  · simp [hij, hji]
  · simp [hij, hji]
  · exfalso
    exact hji (le_of_not_ge hij)

/-- `svect` is a left inverse to `smat`. -/
@[simp, grind =]
theorem svect_smat {n : ℕ} (v : LowerTriIdx n → ℝ) : svect (smat v) = v := by
  ext ⟨⟨i, j⟩, hij⟩
  simp [svect, smat, hij]

/-- On symmetric matrices, `smat` is a left inverse to `svect`. -/
theorem smat_svect {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    smat (svect M) = M := by
  ext j i
  simp only [smat_apply, svect_apply]
  by_cases h : i ≤ j
  · simp [h]
  · simp [h, hM.apply i j]

/-- Block matrix reshaping operator `F(B, m, n, p, q)` mapping an `(m × p) × (n × q)` block matrix
(with `m × n` blocks of size `p × q`) to an `(n × m) × (q × p)` matrix whose `(j, i)`-th row is the
transposed vectorization of the `(i, j)`-th block. -/
def blockReshapeF {m n p q : ℕ}
    (M : Matrix (Fin m × Fin p) (Fin n × Fin q) ℝ) :
    Matrix (Fin n × Fin m) (Fin q × Fin p) ℝ :=
  Matrix.of fun (j, i) (l, k) ↦ M (i, k) (j, l)

/-- Inverse block matrix reshaping operator `G(B, m, n, p, q)` mapping an `(n × m) × (q × p)`
matrix back to an `(m × p) × (n × q)` block matrix. -/
def blockReshapeG {m n p q : ℕ}
    (N : Matrix (Fin n × Fin m) (Fin q × Fin p) ℝ) :
    Matrix (Fin m × Fin p) (Fin n × Fin q) ℝ :=
  Matrix.of fun (i, k) (j, l) ↦ N (j, i) (l, k)

@[simp, grind =]
theorem blockReshapeF_apply {m n p q : ℕ}
    (M : Matrix (Fin m × Fin p) (Fin n × Fin q) ℝ)
    (ji : Fin n × Fin m) (lk : Fin q × Fin p) :
    blockReshapeF M ji lk = M (ji.2, lk.2) (ji.1, lk.1) :=
  rfl

@[simp, grind =]
theorem blockReshapeG_apply {m n p q : ℕ}
    (N : Matrix (Fin n × Fin m) (Fin q × Fin p) ℝ)
    (ik : Fin m × Fin p) (jl : Fin n × Fin q) :
    blockReshapeG N ik jl = N (jl.1, ik.1) (jl.2, ik.2) :=
  rfl

@[simp, grind =]
theorem blockReshapeF_zero {m n p q : ℕ} :
    blockReshapeF (0 : Matrix (Fin m × Fin p) (Fin n × Fin q) ℝ) = 0 :=
  rfl

@[simp, grind =]
theorem blockReshapeG_zero {m n p q : ℕ} :
    blockReshapeG (0 : Matrix (Fin n × Fin m) (Fin q × Fin p) ℝ) = 0 :=
  rfl

theorem blockReshapeF_add {m n p q : ℕ}
    (A B : Matrix (Fin m × Fin p) (Fin n × Fin q) ℝ) :
    blockReshapeF (A + B) = blockReshapeF A + blockReshapeF B :=
  rfl

theorem blockReshapeF_sub {m n p q : ℕ}
    (A B : Matrix (Fin m × Fin p) (Fin n × Fin q) ℝ) :
    blockReshapeF (A - B) = blockReshapeF A - blockReshapeF B :=
  rfl

theorem blockReshapeF_smul {m n p q : ℕ} (c : ℝ)
    (A : Matrix (Fin m × Fin p) (Fin n × Fin q) ℝ) :
    blockReshapeF (c • A) = c • blockReshapeF A :=
  rfl

theorem blockReshapeF_sum {ι : Type*} {m n p q : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin m × Fin p) (Fin n × Fin q) ℝ) :
    blockReshapeF (∑ i ∈ s, f i) = ∑ i ∈ s, blockReshapeF (f i) := by
  ext ji lk
  simp [Matrix.sum_apply]

theorem blockReshapeG_add {m n p q : ℕ}
    (A B : Matrix (Fin n × Fin m) (Fin q × Fin p) ℝ) :
    blockReshapeG (A + B) = blockReshapeG A + blockReshapeG B :=
  rfl

theorem blockReshapeG_sub {m n p q : ℕ}
    (A B : Matrix (Fin n × Fin m) (Fin q × Fin p) ℝ) :
    blockReshapeG (A - B) = blockReshapeG A - blockReshapeG B :=
  rfl

theorem blockReshapeG_smul {m n p q : ℕ} (c : ℝ)
    (A : Matrix (Fin n × Fin m) (Fin q × Fin p) ℝ) :
    blockReshapeG (c • A) = c • blockReshapeG A :=
  rfl

@[simp, grind =]
theorem blockReshapeF_blockReshapeG {m n p q : ℕ}
    (N : Matrix (Fin n × Fin m) (Fin q × Fin p) ℝ) :
    blockReshapeF (blockReshapeG N) = N :=
  rfl

@[simp, grind =]
theorem blockReshapeG_blockReshapeF {m n p q : ℕ}
    (M : Matrix (Fin m × Fin p) (Fin n × Fin q) ℝ) :
    blockReshapeG (blockReshapeF M) = M :=
  rfl

/-- Reshaping `A ⊗ₖ A` via `F` yields the outer product `vec(A) vec(A)ᵀ`. -/
theorem blockReshapeF_kronecker_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    blockReshapeF (A ⊗ₖ A) = Matrix.of (fun u v ↦ Matrix.vec A u * Matrix.vec A v) :=
  rfl

/-- Reshaping the outer product `vec(A) vec(A)ᵀ` via `G` recovers `A ⊗ₖ A`. -/
theorem blockReshapeG_vec_outer {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    blockReshapeG (Matrix.of (fun u v ↦ Matrix.vec A u * Matrix.vec A v)) = A ⊗ₖ A :=
  rfl

/-- Canonical projection of any index pair `q : Fin n × Fin n` to its sorted representative in
`LowerTriIdx n`. -/
def symmPair {n : ℕ} (q : Fin n × Fin n) : LowerTriIdx n :=
  if h : q.1 ≤ q.2 then ⟨q, h⟩ else ⟨(q.2, q.1), le_of_not_ge h⟩

@[simp, grind =]
theorem symmPair_of_le {n : ℕ} {i j : Fin n} (h : i ≤ j) :
    symmPair (i, j) = ⟨(i, j), h⟩ := by
  simp [symmPair, h]

@[simp, grind =]
theorem symmPair_of_gt {n : ℕ} {i j : Fin n} (h : j < i) :
    symmPair (i, j) = ⟨(j, i), h.le⟩ := by
  have hnot : ¬ i ≤ j := not_le_of_gt h
  simp [symmPair, hnot]

@[simp, grind =]
theorem symmPair_coe {n : ℕ} (p : LowerTriIdx n) : symmPair p.1 = p := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  exact symmPair_of_le hij

@[simp, grind =]
theorem symmPair_swap {n : ℕ} (q : Fin n × Fin n) : symmPair q.swap = symmPair q := by
  rcases q with ⟨i, j⟩
  by_cases hij : i ≤ j <;> by_cases hji : j ≤ i
  · have h_eq : i = j := le_antisymm hij hji
    subst h_eq
    rfl
  · simp [symmPair, hij, hji]
  · simp [symmPair, hij, hji]
  · exfalso
    exact hji (le_of_not_ge hij)

theorem symmPair_eq_iff {n : ℕ} (q : Fin n × Fin n) (p : LowerTriIdx n) :
    symmPair q = p ↔ q = p.1 ∨ q = p.1.swap := by
  rcases q with ⟨a, b⟩
  rcases p with ⟨⟨i, j⟩, hij⟩
  by_cases hab : a ≤ b
  · rw [symmPair_of_le hab]
    constructor
    · intro h
      have h1 : (a, b) = (i, j) := Subtype.ext_iff.mp h
      cases h1
      exact Or.inl rfl
    · rintro (h | h)
      · exact Subtype.ext h
      · cases h
        have h_eq : i = j := le_antisymm hij hab
        subst h_eq
        rfl
  · have hba : b < a := lt_of_not_ge hab
    rw [symmPair_of_gt hba]
    constructor
    · intro h
      have h1 : (b, a) = (i, j) := Subtype.ext_iff.mp h
      cases h1
      exact Or.inr rfl
    · rintro (h | h)
      · cases h
        exact (hab hij).elim
      · cases h
        rfl

/-- Binary elimination matrix `P_1` of dimension `[n(n+1)/2] × n²` selecting the non-redundant
upper-triangular entries `p.1` from a column-major vectorized `n × n` matrix. -/
def P1 (n : ℕ) : Matrix (LowerTriIdx n) (Fin n × Fin n) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q then 1 else 0

@[simp, grind =]
theorem P1_apply (n : ℕ) (p : LowerTriIdx n) (q : Fin n × Fin n) :
    P1 n p q = if p.1 = q then 1 else 0 := rfl

/-- Binary duplication matrix `Q_1` of dimension `n² × [n(n+1)/2]` reconstructing the full
vectorization of a symmetric `n × n` matrix from its half-vectorization. -/
def Q1 (n : ℕ) : Matrix (Fin n × Fin n) (LowerTriIdx n) ℝ :=
  Matrix.of fun q p ↦ if symmPair q = p then 1 else 0

@[simp, grind =]
theorem Q1_apply (n : ℕ) (q : Fin n × Fin n) (p : LowerTriIdx n) :
    Q1 n q p = if symmPair q = p then 1 else 0 := rfl

/-- Redundancy-replacement matrix `T_1 = Q_1 P_1` of dimension `n² × n²` fixing the vectorization of
every symmetric `n × n` matrix. -/
def T1 (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Q1 n * P1 n

theorem T1_def (n : ℕ) : T1 n = Q1 n * P1 n := rfl

/-- Diagonal weighting matrix `D_n` of dimension `n² × n²` with diagonal entry `1` at `(i, i)` and
`1 / 2` at `(i, j)` for `i ≠ j`. -/
noncomputable def Dn (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.diagonal fun q ↦ if q.1 = q.2 then 1 else (1 / 2 : ℝ)

theorem Dn_def (n : ℕ) :
    Dn n = Matrix.diagonal fun q ↦ if q.1 = q.2 then 1 else (1 / 2 : ℝ) := rfl

/-- Input-dimension elimination matrix alias `P_2 := P_1`. -/
abbrev P2 (m : ℕ) : Matrix (LowerTriIdx m) (Fin m × Fin m) ℝ := P1 m

theorem P2_def (m : ℕ) : P2 m = P1 m := rfl

/-- Input-dimension duplication matrix alias `Q_2 := Q_1`. -/
abbrev Q2 (m : ℕ) : Matrix (Fin m × Fin m) (LowerTriIdx m) ℝ := Q1 m

theorem Q2_def (m : ℕ) : Q2 m = Q1 m := rfl

/-- Input-dimension redundancy matrix alias `T_2 := T_1`. -/
abbrev T2 (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := T1 m

theorem T2_def (m : ℕ) : T2 m = T1 m := rfl

/-- Input-dimension diagonal weighting matrix alias `D_m := D_n`. -/
noncomputable abbrev Dm (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := Dn m

theorem Dm_def (m : ℕ) : Dm m = Dn m := rfl

/-- Left multiplication by `P1 n` extracts row `p.1`. -/
@[simp, grind =]
theorem P1_mul_apply {n : ℕ} {α : Type*} (M : Matrix (Fin n × Fin n) α ℝ)
    (p : LowerTriIdx n) (a : α) :
    (P1 n * M) p a = M p.1 a := by
  simp [P1, Matrix.mul_apply]

/-- Matrix-vector multiplication by `P1 n` restricts `v : Fin n × Fin n → ℝ` to `p.1`. -/
@[simp, grind =]
theorem P1_mulVec_apply {n : ℕ} (v : Fin n × Fin n → ℝ) (p : LowerTriIdx n) :
    (P1 n *ᵥ v) p = v p.1 := by
  simp [P1, mulVec, dotProduct]

/-- `P1 n *ᵥ Matrix.vec M = svect M` for every `n × n` matrix `M`. -/
@[simp, grind =]
theorem P1_mulVec_vec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    P1 n *ᵥ Matrix.vec M = svect M := by
  ext p
  simp [svect]

/-- Matrix-vector multiplication by `Q1 n` evaluates `v` at `symmPair q`. -/
@[simp, grind =]
theorem Q1_mulVec_apply {n : ℕ} (v : LowerTriIdx n → ℝ) (q : Fin n × Fin n) :
    (Q1 n *ᵥ v) q = v (symmPair q) := by
  simp [Q1, mulVec, dotProduct]

/-- `Q1 n *ᵥ v` reconstructs the full vectorization `Matrix.vec (smat v)`. -/
@[simp, grind =]
theorem Q1_mulVec {n : ℕ} (v : LowerTriIdx n → ℝ) :
    Q1 n *ᵥ v = Matrix.vec (smat v) := by
  ext ⟨i, j⟩
  rw [Q1_mulVec_apply, ← Matrix.coe_vecLinearEquiv (R := ℝ), Matrix.vecLinearEquiv_apply,
    smat_apply]
  by_cases h : i ≤ j <;> simp [symmPair, h]

/-- For any symmetric matrix `M`, `Q1 n *ᵥ svect M = Matrix.vec M`. -/
theorem Q1_mulVec_svect {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    Q1 n *ᵥ svect M = Matrix.vec M := by
  rw [Q1_mulVec, smat_svect hM]

/-- For any symmetric matrix `M`, `T1 n *ᵥ Matrix.vec M = Matrix.vec M`. -/
theorem T1_mulVec_vec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    T1 n *ᵥ Matrix.vec M = Matrix.vec M := by
  rw [T1, ← mulVec_mulVec, P1_mulVec_vec, Q1_mulVec_svect hM]

/-- Explicit entry formula for `T1 n *ᵥ v`: at `(i, j)`, it returns `v (symmPair (i, j)).1`. -/
@[simp, grind =]
theorem T1_mulVec_apply {n : ℕ} (v : Fin n × Fin n → ℝ) (q : Fin n × Fin n) :
    (T1 n *ᵥ v) q = v (symmPair q).1 := by
  rw [T1, ← mulVec_mulVec, Q1_mulVec_apply, P1_mulVec_apply]

/-- `P_1` is a left inverse to `Q_1`: `P1 n * Q1 n = 1`. -/
@[simp, grind =]
theorem P1_mul_Q1 (n : ℕ) : P1 n * Q1 n = 1 := by
  ext p r
  rw [P1_mul_apply]
  simp [Q1, Matrix.one_apply]

/-- Right multiplication by `Q1 n` at a diagonal column index `⟨(k, k), le_rfl⟩` selects column
`(k, k)`. -/
theorem mul_Q1_diag {n : ℕ} {α : Type*} (M : Matrix α (Fin n × Fin n) ℝ) (a : α) (k : Fin n) :
    (M * Q1 n) a ⟨(k, k), le_rfl⟩ = M a (k, k) := by
  have hiff : ∀ q : Fin n × Fin n, symmPair q = ⟨(k, k), le_rfl⟩ ↔ q = (k, k) := by
    intro q
    rw [symmPair_eq_iff]
    simp
  simp [Q1, Matrix.mul_apply, hiff]

/-- Right multiplication by `Q1 n` at a strictly off-diagonal column index `⟨(k, l), hkl.le⟩`
(`k < l`) sums columns `(k, l)` and `(l, k)`. -/
theorem mul_Q1_offDiag {n : ℕ} {α : Type*} (M : Matrix α (Fin n × Fin n) ℝ)
    (a : α) {k l : Fin n} (hkl : k < l) :
    (M * Q1 n) a ⟨(k, l), hkl.le⟩ = M a (k, l) + M a (l, k) := by
  have hne : (k, l) ≠ (l, k) := by
    intro h
    exact hkl.ne (Prod.ext_iff.mp h).1
  rw [Matrix.mul_apply]
  have hsum :
      (∑ q : Fin n × Fin n, M a q * Q1 n q ⟨(k, l), hkl.le⟩) =
        ∑ q ∈ ({(k, l), (l, k)} : Finset (Fin n × Fin n)), M a q := by
    rw [← Finset.sum_subset (Finset.subset_univ {(k, l), (l, k)})]
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hsymm : symmPair q = ⟨(k, l), hkl.le⟩ := by
        rw [symmPair_eq_iff]
        simpa [Finset.mem_insert, Finset.mem_singleton] using hq
      simp [Q1, hsymm]
    · intro q _ hq
      have hsymm : symmPair q ≠ ⟨(k, l), hkl.le⟩ := by
        rw [Ne, symmPair_eq_iff]
        simpa [Finset.mem_insert, Finset.mem_singleton] using hq
      simp [Q1, hsymm]
  rw [hsum, Finset.sum_pair hne]

/-- Weighted orthogonality of the duplication matrix: `Q_1ᵀ D_n Q_1 = I`. -/
@[simp, grind =]
theorem Q1_transpose_mul_Dn_mul_Q1 (n : ℕ) : (Q1 n)ᵀ * Dn n * Q1 n = 1 := by
  ext p ⟨⟨k, l⟩, hkl⟩
  change k ≤ l at hkl
  rcases eq_or_lt_of_le hkl with rfl | hlt
  · rw [mul_Q1_diag]
    simp only [Dn, Matrix.mul_diagonal, transpose_apply, Q1, of_apply, symmPair_of_le (le_refl k),
      ↓reduceIte, mul_one, Matrix.one_apply]
    by_cases hp : ⟨(k, k), le_rfl⟩ = p
    · subst hp; simp
    · simp [hp, Ne.symm hp]
  · rw [mul_Q1_offDiag _ _ hlt]
    have hkl_ne : k ≠ l := hlt.ne
    have hlk_ne : l ≠ k := hlt.ne'
    simp only [Dn, Matrix.mul_diagonal, transpose_apply, Q1, of_apply, symmPair_of_le hlt.le,
      symmPair_of_gt hlt, hkl_ne, hlk_ne, ↓reduceIte, Matrix.one_apply]
    by_cases hp : ⟨(k, l), hlt.le⟩ = p
    · subst hp
      norm_num
    · have hp' : p ≠ ⟨(k, l), hlt.le⟩ := Ne.symm hp
      simp [hp, hp']

/-- Kronecker-duplication invariance under `T_1`: `T_1 (M ⊗ M) Q_2 = (M ⊗ M) Q_2`. -/
theorem T1_mul_kronecker_mul_Q1 {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    T1 n * (M ⊗ₖ M) * Q1 m = (M ⊗ₖ M) * Q1 m := by
  ext q p
  have hcol :
      (T1 n * (M ⊗ₖ M) * Q1 m) *ᵥ Pi.single p 1 = ((M ⊗ₖ M) * Q1 m) *ᵥ Pi.single p 1 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Q1_mulVec,
      Matrix.kronecker_mulVec_vec, T1_mulVec_vec]
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      (isSymm_smat (Pi.single p 1)).eq, Matrix.mul_assoc]
  simpa [Matrix.mulVec_single_one] using congr_fun hcol q

/-! ### Sections 2 & 3.1: Multiplicative-Noise Dynamics and Moment Dynamics -/

/-- Rank-one outer-product matrix `v wᵀ` of column vectors `v : α → ℝ` and `w : β → ℝ`. -/
def outerMat {α β : Type*} (v : α → ℝ) (w : β → ℝ) : Matrix α β ℝ :=
  Matrix.of fun i j ↦ v i * w j

@[simp, grind =]
theorem outerMat_apply {α β : Type*} (v : α → ℝ) (w : β → ℝ) (i : α) (j : β) :
    outerMat v w i j = v i * w j :=
  rfl

@[simp, grind =]
theorem transpose_outerMat {α β : Type*} (v : α → ℝ) (w : β → ℝ) :
    (outerMat v w)ᵀ = outerMat w v := by
  ext j i
  simp [outerMat, mul_comm]

theorem isSymm_outerMat_self {α : Type*} (v : α → ℝ) : (outerMat v v).IsSymm :=
  transpose_outerMat v v

theorem mul_outerMat_mul_transpose {p q r s : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) (N : Matrix (Fin r) (Fin s) ℝ)
    (v : Fin q → ℝ) (w : Fin s → ℝ) :
    M * outerMat v w * Nᵀ = outerMat (M *ᵥ v) (N *ᵥ w) := by
  ext i j
  simp only [Matrix.mul_apply, outerMat_apply, transpose_apply, mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

theorem outerMat_add_left {α β : Type*} (v₁ v₂ : α → ℝ) (w : β → ℝ) :
    outerMat (v₁ + v₂) w = outerMat v₁ w + outerMat v₂ w := by
  ext i j
  simp [outerMat, add_mul]

theorem outerMat_add_right {α β : Type*} (v : α → ℝ) (w₁ w₂ : β → ℝ) :
    outerMat v (w₁ + w₂) = outerMat v w₁ + outerMat v w₂ := by
  ext i j
  simp [outerMat, mul_add]

/-- One-step state transition of the linear system with multiplicative noise:
`x_{t+1} = (A + Abar_t) x_t + (B + Bbar_t) u_t`. -/
def systemStep {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Abar : Matrix (Fin n) (Fin n) ℝ) (Bbar : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  (A + Abar) *ᵥ x + (B + Bbar) *ᵥ u

/-- Multi-step state trajectory rollout of the multiplicative-noise system from initial state `x₀`
under noise realizations `AbarSeq`, `BbarSeq` and input sequence `uSeq`. -/
def rolloutTrajectory {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (AbarSeq : ℕ → Matrix (Fin n) (Fin n) ℝ) (BbarSeq : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (uSeq : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 =>
      systemStep A B (AbarSeq t) (BbarSeq t)
        (rolloutTrajectory A B AbarSeq BbarSeq x₀ uSeq t) (uSeq t)

@[simp, grind =]
theorem rolloutTrajectory_zero {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (AbarSeq : ℕ → Matrix (Fin n) (Fin n) ℝ) (BbarSeq : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (uSeq : ℕ → Fin m → ℝ) :
    rolloutTrajectory A B AbarSeq BbarSeq x₀ uSeq 0 = x₀ :=
  rfl

@[simp, grind =]
theorem rolloutTrajectory_succ {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (AbarSeq : ℕ → Matrix (Fin n) (Fin n) ℝ) (BbarSeq : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (uSeq : ℕ → Fin m → ℝ) (t : ℕ) :
    rolloutTrajectory A B AbarSeq BbarSeq x₀ uSeq (t + 1) =
      systemStep A B (AbarSeq t) (BbarSeq t)
        (rolloutTrajectory A B AbarSeq BbarSeq x₀ uSeq t) (uSeq t) :=
  rfl

/-- Eigen-noise expansion of the state multiplicative noise matrix `Abar_t = ∑ i, p_{i,t} A_i`. -/
def eigenNoiseA {n r : ℕ} (Ai : Fin r → Matrix (Fin n) (Fin n) ℝ) (p : Fin r → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin r, p i • Ai i

/-- Eigen-noise expansion of the input multiplicative noise matrix `Bbar_t = ∑ j, q_{j,t} B_j`. -/
def eigenNoiseB {n m s : ℕ} (Bj : Fin s → Matrix (Fin n) (Fin m) ℝ) (q : Fin s → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  ∑ j : Fin s, q j • Bj j

/-- Reshaping a weighted sum of Kronecker squares `∑ i, σ_i (A_i ⊗ A_i)` via `F` yields the
weighted sum of vectorized outer products `∑ i, σ_i vec(A_i) vec(A_i)ᵀ`. -/
theorem blockReshapeF_sum_smul_kronecker {m n r : ℕ}
    (Ai : Fin r → Matrix (Fin m) (Fin n) ℝ) (σ_sq : Fin r → ℝ) :
    blockReshapeF (∑ i : Fin r, σ_sq i • (Ai i ⊗ₖ Ai i)) =
      ∑ i : Fin r, σ_sq i • Matrix.of (fun u v ↦ Matrix.vec (Ai i) u * Matrix.vec (Ai i) v) := by
  rw [blockReshapeF_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockReshapeF_smul, blockReshapeF_kronecker_self]

/-- Reduced state-transition Kronecker matrix `tildeA = P_1 (A ⊗ A) Q_1`. -/
def tildeA {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ :=
  P1 n * (A ⊗ₖ A) * Q1 n

theorem tildeA_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    tildeA A = P1 n * (A ⊗ₖ A) * Q1 n := rfl

/-- Reduced input Kronecker matrix `tildeB = P_1 (B ⊗ B) Q_2`. -/
def tildeB {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ :=
  P1 n * (B ⊗ₖ B) * Q2 m

theorem tildeB_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    tildeB B = P1 n * (B ⊗ₖ B) * Q2 m := rfl

/-- Reduced state-noise covariance operator `tildeSigmaA' = P_1 SigmaA' Q_1`. -/
def tildeSigmaA' {n : ℕ} (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :
    Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ :=
  P1 n * SigmaA' * Q1 n

theorem tildeSigmaA'_def {n : ℕ} (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :
    tildeSigmaA' SigmaA' = P1 n * SigmaA' * Q1 n := rfl

/-- Reduced input-noise covariance operator `tildeSigmaB' = P_1 SigmaB' Q_2`. -/
def tildeSigmaB' {n m : ℕ} (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ) :
    Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ :=
  P1 n * SigmaB' * Q2 m

theorem tildeSigmaB'_def {n m : ℕ} (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ) :
    tildeSigmaB' SigmaB' = P1 n * SigmaB' * Q2 m := rfl

/-- Cross-term Kronecker matrix `K_{BA} = P_1 (B ⊗ A)`. -/
def K_BA {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (LowerTriIdx n) (Fin m × Fin n) ℝ :=
  P1 n * (B ⊗ₖ A)

theorem K_BA_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    K_BA A B = P1 n * (B ⊗ₖ A) := rfl

/-- Cross-term Kronecker matrix `K_{AB} = P_1 (A ⊗ B)`. -/
def K_AB {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (LowerTriIdx n) (Fin n × Fin m) ℝ :=
  P1 n * (A ⊗ₖ B)

theorem K_AB_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    K_AB A B = P1 n * (A ⊗ₖ B) := rfl

/-- One-step first-moment transition `μ_{t+1} = A μ_t + B ν_t`. -/
def firstMomentStep {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ : Fin n → ℝ) (ν : Fin m → ℝ) : Fin n → ℝ :=
  A *ᵥ μ + B *ᵥ ν

/-- Multi-step first-moment trajectory `μ_t` from initial mean `μ₀` under input means `ν`. -/
def firstMomentTrajectory {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => μ₀
  | t + 1 => firstMomentStep A B (firstMomentTrajectory A B μ₀ ν t) (ν t)

/-- The first-moment trajectory `firstMomentTrajectory` coincides with the deterministic LTI state
trajectory `Matrix.controlTrajectory`. -/
theorem firstMomentTrajectory_eq_controlTrajectory {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (t : ℕ) :
    firstMomentTrajectory A B μ₀ ν t = Matrix.controlTrajectory A B μ₀ ν t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [firstMomentTrajectory, firstMomentStep, ih]

/-- Full (unreduced) one-step second-moment transition
`X_{t+1} = (A ⊗ A + SigmaA') X_t + (B ⊗ B + SigmaB') U_t + (B ⊗ A) W_t + (A ⊗ B) W_t'`. -/
def fullSecondMomentStep {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (X : Fin n × Fin n → ℝ) (U : Fin m × Fin m → ℝ)
    (W : Fin m × Fin n → ℝ) (W' : Fin n × Fin m → ℝ) : Fin n × Fin n → ℝ :=
  (A ⊗ₖ A + SigmaA') *ᵥ X + (B ⊗ₖ B + SigmaB') *ᵥ U + (B ⊗ₖ A) *ᵥ W + (A ⊗ₖ B) *ᵥ W'

/-- Reduced one-step second-moment transition
`tildeX_{t+1} = (tildeA + tildeSA) tildeX_t + (tildeB + tildeSB) tildeU_t`
`+ K_{BA} W_t + K_{AB} W_t'`. -/
def reducedSecondMomentStep {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (tildeX : LowerTriIdx n → ℝ) (tildeU : LowerTriIdx m → ℝ)
    (W : Fin m × Fin n → ℝ) (W' : Fin n × Fin m → ℝ) : LowerTriIdx n → ℝ :=
  (tildeA A + tildeSA) *ᵥ tildeX + (tildeB B + tildeSB) *ᵥ tildeU +
    K_BA A B *ᵥ W + K_AB A B *ᵥ W'

/-- Multi-step reduced second-moment trajectory `tildeX_t`. -/
def reducedSecondMomentTrajectory {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (tildeX₀ : LowerTriIdx n → ℝ) (tildeU : ℕ → LowerTriIdx m → ℝ)
    (W : ℕ → Fin m × Fin n → ℝ) (W' : ℕ → Fin n × Fin m → ℝ) :
    ℕ → LowerTriIdx n → ℝ
  | 0 => tildeX₀
  | t + 1 =>
      reducedSecondMomentStep A B tildeSA tildeSB
        (reducedSecondMomentTrajectory A B tildeSA tildeSB tildeX₀ tildeU W W' t)
        (tildeU t) (W t) (W' t)

/-- Whenever `X_t = Q_1 tildeX_t` and `U_t = Q_2 tildeU_t`, left-multiplying the full second-moment
transition by `P_1` yields the reduced second-moment transition. -/
theorem reducedSecondMomentStep_of_full {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (tildeX : LowerTriIdx n → ℝ) (tildeU : LowerTriIdx m → ℝ)
    (W : Fin m × Fin n → ℝ) (W' : Fin n × Fin m → ℝ) :
    P1 n *ᵥ fullSecondMomentStep A B SigmaA' SigmaB' (Q1 n *ᵥ tildeX) (Q2 m *ᵥ tildeU) W W' =
      reducedSecondMomentStep A B (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')
        tildeX tildeU W W' := by
  simp only [fullSecondMomentStep, reducedSecondMomentStep, tildeA, tildeB, tildeSigmaA',
    tildeSigmaB', K_BA, K_AB, mulVec_add, add_mulVec, mulVec_mulVec, Matrix.add_mul,
    Matrix.mul_assoc]

/-- Pointwise Kronecker expansion of the vectorized state outer product
`vec(x_{t+1} x_{t+1}ᵀ)` under a single step of the multiplicative-noise dynamics. -/
theorem vec_outerMat_systemStep {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Abar : Matrix (Fin n) (Fin n) ℝ) (Bbar : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    Matrix.vec (outerMat (systemStep A B Abar Bbar x u) (systemStep A B Abar Bbar x u)) =
      ((A + Abar) ⊗ₖ (A + Abar)) *ᵥ Matrix.vec (outerMat x x) +
        ((B + Bbar) ⊗ₖ (B + Bbar)) *ᵥ Matrix.vec (outerMat u u) +
        ((B + Bbar) ⊗ₖ (A + Abar)) *ᵥ Matrix.vec (outerMat x u) +
        ((A + Abar) ⊗ₖ (B + Bbar)) *ᵥ Matrix.vec (outerMat u x) := by
  have hmat :
      outerMat (systemStep A B Abar Bbar x u) (systemStep A B Abar Bbar x u) =
        (A + Abar) * outerMat x x * (A + Abar)ᵀ +
          (B + Bbar) * outerMat u u * (B + Bbar)ᵀ +
          (A + Abar) * outerMat x u * (B + Bbar)ᵀ +
          (B + Bbar) * outerMat u x * (A + Abar)ᵀ := by
    simp only [systemStep, outerMat_add_left, outerMat_add_right, mul_outerMat_mul_transpose]
    abel
  rw [hmat, vec_add, vec_add, vec_add, ← kronecker_mulVec_vec, ← kronecker_mulVec_vec,
    ← kronecker_mulVec_vec, ← kronecker_mulVec_vec]

/-- Bochner-integral expectation bridge for the first-moment dynamic: if the zero-mean
multiplicative noise satisfies `∫ ω, (Abar ω *ᵥ x ω + Bbar ω *ᵥ u ω) ∂ℙ = 0`, then
`𝔼[x_{t+1}] = A 𝔼[x_t] + B 𝔼[u_t]`. -/
theorem expected_systemStep {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Abar : Ω → Matrix (Fin n) (Fin n) ℝ) (Bbar : Ω → Matrix (Fin n) (Fin m) ℝ)
    (x : Ω → Fin n → ℝ) (u : Ω → Fin m → ℝ)
    (hx : ∀ i, MeasureTheory.Integrable (fun ω ↦ x ω i) ℙ)
    (hu : ∀ j, MeasureTheory.Integrable (fun ω ↦ u ω j) ℙ)
    (hnoise_int : MeasureTheory.Integrable (fun ω ↦ Abar ω *ᵥ x ω + Bbar ω *ᵥ u ω) ℙ)
    (hnoise_zero : (∫ ω, (Abar ω *ᵥ x ω + Bbar ω *ᵥ u ω) ∂ℙ) = 0) :
    (∫ ω, systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω) ∂ℙ) =
      firstMomentStep A B (∫ ω, x ω ∂ℙ) (∫ ω, u ω ∂ℙ) := by
  have hdecomp :
      (fun ω ↦ systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω)) =
        (fun ω ↦ (A *ᵥ x ω + B *ᵥ u ω) + (Abar ω *ᵥ x ω + Bbar ω *ᵥ u ω)) := by
    funext ω
    ext i
    simp only [systemStep, add_mulVec, Pi.add_apply]
    ring
  have hAx_int : MeasureTheory.Integrable (fun ω ↦ A *ᵥ x ω) ℙ := by
    rw [MeasureTheory.integrable_pi_iff]
    intro i
    simp only [mulVec, dotProduct]
    exact MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hx j).const_mul (A i j)
  have hBu_int : MeasureTheory.Integrable (fun ω ↦ B *ᵥ u ω) ℙ := by
    rw [MeasureTheory.integrable_pi_iff]
    intro i
    simp only [mulVec, dotProduct]
    exact MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hu j).const_mul (B i j)
  have hAB_int : MeasureTheory.Integrable (fun ω ↦ A *ᵥ x ω + B *ᵥ u ω) ℙ :=
    hAx_int.add hBu_int
  rw [hdecomp, MeasureTheory.integral_add hAB_int hnoise_int, hnoise_zero, add_zero,
    MeasureTheory.integral_add hAx_int hBu_int]
  ext i
  simp only [firstMomentStep, Pi.add_apply]
  rw [MeasureTheory.eval_integral (fun i ↦ MeasureTheory.integrable_pi_iff.mp hAx_int i),
    MeasureTheory.eval_integral (fun i ↦ MeasureTheory.integrable_pi_iff.mp hBu_int i)]
  simp only [mulVec, dotProduct]
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hx j).const_mul (A i j),
    MeasureTheory.integral_finsetSum _ fun j _ ↦ (hu j).const_mul (B i j)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.eval_integral hx]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.eval_integral hu]

/-- Bochner-integral expectation bridge for the full second-moment dynamic. -/
theorem expected_vec_outerMat_systemStep {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (Abar : Ω → Matrix (Fin n) (Fin n) ℝ) (Bbar : Ω → Matrix (Fin n) (Fin m) ℝ)
    (x : Ω → Fin n → ℝ) (u : Ω → Fin m → ℝ)
    (hX : ∀ q, MeasureTheory.Integrable (fun ω ↦ Matrix.vec (outerMat (x ω) (x ω)) q) ℙ)
    (hU : ∀ q, MeasureTheory.Integrable (fun ω ↦ Matrix.vec (outerMat (u ω) (u ω)) q) ℙ)
    (hW : ∀ q, MeasureTheory.Integrable (fun ω ↦ Matrix.vec (outerMat (x ω) (u ω)) q) ℙ)
    (hW' : ∀ q, MeasureTheory.Integrable (fun ω ↦ Matrix.vec (outerMat (u ω) (x ω)) q) ℙ)
    (hres_int : MeasureTheory.Integrable (fun ω ↦
      Matrix.vec (outerMat (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω))
        (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω))) -
      fullSecondMomentStep A B SigmaA' SigmaB'
        (Matrix.vec (outerMat (x ω) (x ω))) (Matrix.vec (outerMat (u ω) (u ω)))
        (Matrix.vec (outerMat (x ω) (u ω))) (Matrix.vec (outerMat (u ω) (x ω)))) ℙ)
    (hres_zero : (∫ ω,
      (Matrix.vec (outerMat (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω))
        (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω))) -
      fullSecondMomentStep A B SigmaA' SigmaB'
        (Matrix.vec (outerMat (x ω) (x ω))) (Matrix.vec (outerMat (u ω) (u ω)))
        (Matrix.vec (outerMat (x ω) (u ω))) (Matrix.vec (outerMat (u ω) (x ω)))) ∂ℙ) = 0) :
    (∫ ω, Matrix.vec (outerMat (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω))
        (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω))) ∂ℙ) =
      fullSecondMomentStep A B SigmaA' SigmaB'
        (∫ ω, Matrix.vec (outerMat (x ω) (x ω)) ∂ℙ)
        (∫ ω, Matrix.vec (outerMat (u ω) (u ω)) ∂ℙ)
        (∫ ω, Matrix.vec (outerMat (x ω) (u ω)) ∂ℙ)
        (∫ ω, Matrix.vec (outerMat (u ω) (x ω)) ∂ℙ) := by
  have hlin_int :
      ∀ {k : Type} [Fintype k] (M : Matrix (Fin n × Fin n) k ℝ) (v : Ω → k → ℝ),
        (∀ q, MeasureTheory.Integrable (fun ω ↦ v ω q) ℙ) →
        MeasureTheory.Integrable (fun ω ↦ M *ᵥ v ω) ℙ ∧
          (∫ ω, M *ᵥ v ω ∂ℙ) = M *ᵥ (∫ ω, v ω ∂ℙ) := by
    intro k _ M v hv
    have hint : MeasureTheory.Integrable (fun ω ↦ M *ᵥ v ω) ℙ := by
      rw [MeasureTheory.integrable_pi_iff]
      intro i
      simp only [mulVec, dotProduct]
      exact MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hv j).const_mul (M i j)
    refine ⟨hint, ?_⟩
    ext i
    rw [MeasureTheory.eval_integral (fun i ↦ MeasureTheory.integrable_pi_iff.mp hint i)]
    simp only [mulVec, dotProduct]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hv j).const_mul (M i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.eval_integral hv]
  obtain ⟨h1_int, h1_eq⟩ := hlin_int (A ⊗ₖ A + SigmaA') _ hX
  obtain ⟨h2_int, h2_eq⟩ := hlin_int (B ⊗ₖ B + SigmaB') _ hU
  obtain ⟨h3_int, h3_eq⟩ := hlin_int (B ⊗ₖ A) _ hW
  obtain ⟨h4_int, h4_eq⟩ := hlin_int (A ⊗ₖ B) _ hW'
  have h12_int : MeasureTheory.Integrable (fun ω ↦
      (A ⊗ₖ A + SigmaA') *ᵥ Matrix.vec (outerMat (x ω) (x ω)) +
        (B ⊗ₖ B + SigmaB') *ᵥ Matrix.vec (outerMat (u ω) (u ω))) ℙ :=
    h1_int.add h2_int
  have h123_int : MeasureTheory.Integrable (fun ω ↦
      (A ⊗ₖ A + SigmaA') *ᵥ Matrix.vec (outerMat (x ω) (x ω)) +
        (B ⊗ₖ B + SigmaB') *ᵥ Matrix.vec (outerMat (u ω) (u ω)) +
        (B ⊗ₖ A) *ᵥ Matrix.vec (outerMat (x ω) (u ω))) ℙ :=
    h12_int.add h3_int
  have hfull_int : MeasureTheory.Integrable (fun ω ↦
      fullSecondMomentStep A B SigmaA' SigmaB'
        (Matrix.vec (outerMat (x ω) (x ω))) (Matrix.vec (outerMat (u ω) (u ω)))
        (Matrix.vec (outerMat (x ω) (u ω))) (Matrix.vec (outerMat (u ω) (x ω)))) ℙ :=
    h123_int.add h4_int
  have hdecomp :
      (fun ω ↦ Matrix.vec (outerMat (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω))
        (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω)))) =
      (fun ω ↦ fullSecondMomentStep A B SigmaA' SigmaB'
        (Matrix.vec (outerMat (x ω) (x ω))) (Matrix.vec (outerMat (u ω) (u ω)))
        (Matrix.vec (outerMat (x ω) (u ω))) (Matrix.vec (outerMat (u ω) (x ω))) +
        (Matrix.vec (outerMat (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω))
          (systemStep A B (Abar ω) (Bbar ω) (x ω) (u ω))) -
        fullSecondMomentStep A B SigmaA' SigmaB'
          (Matrix.vec (outerMat (x ω) (x ω))) (Matrix.vec (outerMat (u ω) (u ω)))
          (Matrix.vec (outerMat (x ω) (u ω))) (Matrix.vec (outerMat (u ω) (x ω))))) := by
    funext ω
    abel
  rw [hdecomp, MeasureTheory.integral_add hfull_int hres_int, hres_zero, add_zero]
  simp only [fullSecondMomentStep]
  rw [MeasureTheory.integral_add h123_int h4_int, MeasureTheory.integral_add h12_int h3_int,
    MeasureTheory.integral_add h1_int h2_int, h1_eq, h2_eq, h3_eq, h4_eq]

end Papers.arxiv_2106_16078
