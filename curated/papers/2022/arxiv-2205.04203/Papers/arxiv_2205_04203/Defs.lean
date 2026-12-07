module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine J. Pearce, Ilse C. F. Ipsen,
   Mansoor A. Haider, Arvind K. Saibaba, Ralph C. Smith, "Robust Parameter Identifiability
   Analysis via Column Subset Selection", arXiv:2205.04203, https://arxiv.org/abs/2205.04203.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.HouseholderComplement
public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Core Definitions for Parameter Identifiability via Column Subset Selection

Shared paper-level definitions for Pearce, Ipsen, Haider, Saibaba, and Smith,
*"Robust Parameter Identifiability Analysis via Column Subset Selection"* (`arXiv:2205.04203`),
stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside
`namespace Papers.«arxiv-2205.04203»`:

- Section 2 (`sec2.tex`): sensitivity-identifiability (`SensIdentifiable`) and sensitivity
  matrices (`sensitivityMatrix`).
- Section 3 (`sec3.tex`): block-partitioned `Fin`-indexed matrices, embedded block permutations,
  thin and column-pivoted QR factorizations (`IsThinQR`, `IsPivotedQR`), and column subset
  selection residuals (`cssResidual`).
- Section 4 (`sec4.tex`, Appendices A.1–A.4): singular vector pairs (`IsSingPair`), execution
  relations and traces for Algorithms 1–4 (`PcaB1`, `PcaB4`, `PcaB3`, `IsGksIOutput`, `Srrqr`),
  including both corrected `R₁₂ * P'` updates and printed paper updates for errata witnesses.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_04203

/-! ### 1. Section 2: Sensitivity-Identifiability and Sensitivity Matrices -/

section Section2

/-- Sensitivity-identifiability (Section 2.1): parameters are sensitivity-identifiable at `q*`
if the Fisher information matrix `Sᵀ * S` is invertible. -/
def SensIdentifiable {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  IsUnit (Sᵀ * S)

/-- Definitional unfolding of `SensIdentifiable`. -/
theorem sensIdentifiable_def {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) :
    SensIdentifiable S ↔ IsUnit (Sᵀ * S) := by rfl

/-- Characterization of `SensIdentifiable`. -/
@[simp, grind =] theorem sensIdentifiable_iff {n p : ℕ} {S : Matrix (Fin n) (Fin p) ℝ} :
    SensIdentifiable S ↔ IsUnit (Sᵀ * S) := by rfl

/-- Sensitivity matrix `S = (∂h_i(q) / ∂q_j)|_{q = q*}` of `n` scalar observations `h` with
respect to `p` real parameters at a nominal point `qStar` (Section 2.1). -/
noncomputable def sensitivityMatrix {n p : ℕ} (h : Fin n → (Fin p → ℝ) → ℝ)
    (qStar : Fin p → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (h i) qStar (Pi.single j 1)

/-- Definitional unfolding of `sensitivityMatrix`. -/
theorem sensitivityMatrix_def {n p : ℕ} (h : Fin n → (Fin p → ℝ) → ℝ) (qStar : Fin p → ℝ) :
    sensitivityMatrix h qStar = Matrix.of fun i j ↦ fderiv ℝ (h i) qStar (Pi.single j 1) := by
  rfl

/-- Entrywise evaluation of `sensitivityMatrix`. -/
@[simp, grind =] theorem sensitivityMatrix_apply {n p : ℕ} (h : Fin n → (Fin p → ℝ) → ℝ)
    (qStar : Fin p → ℝ) (i : Fin n) (j : Fin p) :
    sensitivityMatrix h qStar i j = fderiv ℝ (h i) qStar (Pi.single j 1) := by rfl

end Section2

/-! ### 2. Section 3: Block Partitioning, QR Factorizations, and CSS Residuals -/

section Section3

/-- Leading `k` columns of an `n × p` matrix `A` for `k ≤ p`. -/
def colBlockLeft {n p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  A.submatrix id (Fin.castLE hk)

/-- Definitional unfolding of `colBlockLeft`. -/
theorem colBlockLeft_def {n p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin n) (Fin p) ℝ) :
    colBlockLeft k hk A = A.submatrix id (Fin.castLE hk) := by rfl

/-- Entrywise evaluation of `colBlockLeft`. -/
@[simp, grind =] theorem colBlockLeft_apply {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin k) :
    colBlockLeft k hk A i j = A i (Fin.castLE hk j) := by rfl

/-- Trailing `p - k` columns of an `n × p` matrix `A` for `k ≤ p`, defined via
`Matrix.extractTrailingCols`. -/
public abbrev colBlockRight {n p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin (p - k)) ℝ :=
  Matrix.extractTrailingCols hk A

/-- Definitional unfolding of `colBlockRight`. -/
theorem colBlockRight_def {n p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin n) (Fin p) ℝ) :
    colBlockRight k hk A = Matrix.extractTrailingCols hk A := by rfl

/-- Entrywise evaluation of `colBlockRight`. -/
@[grind =] theorem colBlockRight_apply {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin (p - k)) :
    colBlockRight k hk A i j = A i ⟨k + j.1, by omega⟩ := by
  rw [colBlockRight, Matrix.extractTrailingCols_apply]

/-- Top `k` rows of a `p × m` matrix `A` for `k ≤ p`. -/
def rowBlockTop {p m : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin m) ℝ) :
    Matrix (Fin k) (Fin m) ℝ :=
  A.submatrix (Fin.castLE hk) id

/-- Definitional unfolding of `rowBlockTop`. -/
theorem rowBlockTop_def {p m : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin m) ℝ) :
    rowBlockTop k hk A = A.submatrix (Fin.castLE hk) id := by rfl

/-- Entrywise evaluation of `rowBlockTop`. -/
@[simp, grind =] theorem rowBlockTop_apply {p m : ℕ} (k : ℕ) (hk : k ≤ p)
    (A : Matrix (Fin p) (Fin m) ℝ) (i : Fin k) (j : Fin m) :
    rowBlockTop k hk A i j = A (Fin.castLE hk i) j := by rfl

/-- Bottom `p - k` rows of a `p × m` matrix `A` for `k ≤ p`. -/
def rowBlockBot {p m : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin m) ℝ) :
    Matrix (Fin (p - k)) (Fin m) ℝ :=
  A.submatrix (fun i ↦ ⟨k + i.1, by omega⟩) id

/-- Definitional unfolding of `rowBlockBot`. -/
theorem rowBlockBot_def {p m : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin m) ℝ) :
    rowBlockBot k hk A = A.submatrix (fun i ↦ ⟨k + i.1, by omega⟩) id := by rfl

/-- Entrywise evaluation of `rowBlockBot`. -/
@[simp, grind =] theorem rowBlockBot_apply {p m : ℕ} (k : ℕ) (hk : k ≤ p)
    (A : Matrix (Fin p) (Fin m) ℝ) (i : Fin (p - k)) (j : Fin m) :
    rowBlockBot k hk A i j = A ⟨k + i.1, by omega⟩ j := by rfl

/-- Leading `k × k` principal block `A₁₁` of a `p × p` matrix `A` at split `k ≤ p`. -/
def block11 {p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- Definitional unfolding of `block11`. -/
theorem block11_def {p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ) :
    block11 k hk A = A.submatrix (Fin.castLE hk) (Fin.castLE hk) := by rfl

/-- Entrywise evaluation of `block11`. -/
@[simp, grind =] theorem block11_apply {p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin k) : block11 k hk A i j = A (Fin.castLE hk i) (Fin.castLE hk j) := by rfl

/-- Top-right `k × (p - k)` block `A₁₂` of a `p × p` matrix `A` at split `k ≤ p`. -/
def block12 {p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin k) (Fin (p - k)) ℝ :=
  A.submatrix (Fin.castLE hk) (fun j ↦ ⟨k + j.1, by omega⟩)

/-- Definitional unfolding of `block12`. -/
theorem block12_def {p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ) :
    block12 k hk A = A.submatrix (Fin.castLE hk) (fun j ↦ ⟨k + j.1, by omega⟩) := by rfl

/-- Entrywise evaluation of `block12`. -/
@[simp, grind =] theorem block12_apply {p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ)
    (i : Fin k) (j : Fin (p - k)) :
    block12 k hk A i j = A (Fin.castLE hk i) ⟨k + j.1, by omega⟩ := by rfl

/-- Bottom-left `(p - k) × k` block `A₂₁` of a `p × p` matrix `A` at split `k ≤ p`. -/
def block21 {p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin (p - k)) (Fin k) ℝ :=
  A.submatrix (fun i ↦ ⟨k + i.1, by omega⟩) (Fin.castLE hk)

/-- Definitional unfolding of `block21`. -/
theorem block21_def {p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ) :
    block21 k hk A = A.submatrix (fun i ↦ ⟨k + i.1, by omega⟩) (Fin.castLE hk) := by rfl

/-- Entrywise evaluation of `block21`. -/
@[simp, grind =] theorem block21_apply {p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ)
    (i : Fin (p - k)) (j : Fin k) :
    block21 k hk A i j = A ⟨k + i.1, by omega⟩ (Fin.castLE hk j) := by rfl

/-- Trailing `(p - k) × (p - k)` principal block `A₂₂` of a `p × p` matrix `A` at split `k ≤ p`. -/
def block22 {p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin (p - k)) (Fin (p - k)) ℝ :=
  A.submatrix (fun i ↦ ⟨k + i.1, by omega⟩) (fun j ↦ ⟨k + j.1, by omega⟩)

/-- Definitional unfolding of `block22`. -/
theorem block22_def {p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ) :
    block22 k hk A =
      A.submatrix (fun i ↦ ⟨k + i.1, by omega⟩) (fun j ↦ ⟨k + j.1, by omega⟩) := by rfl

/-- Entrywise evaluation of `block22`. -/
@[simp, grind =] theorem block22_apply {p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin (p - k)) :
    block22 k hk A i j = A ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩ := by rfl

/-- Assemble a `p × p` matrix from four blocks `(A₁₁, A₁₂, A₂₁, A₂₂)` at split `k ≤ p`. -/
def fromFinBlocks {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A₁₁ : Matrix (Fin k) (Fin k) ℝ) (A₁₂ : Matrix (Fin k) (Fin (p - k)) ℝ)
    (A₂₁ : Matrix (Fin (p - k)) (Fin k) ℝ) (A₂₂ : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < k then
      if hj : j.1 < k then A₁₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else A₁₂ ⟨i.1, hi⟩ ⟨j.1 - k, by omega⟩
    else
      if hj : j.1 < k then A₂₁ ⟨i.1 - k, by omega⟩ ⟨j.1, hj⟩
      else A₂₂ ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩

/-- Definitional unfolding of `fromFinBlocks`. -/
theorem fromFinBlocks_def {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A₁₁ : Matrix (Fin k) (Fin k) ℝ) (A₁₂ : Matrix (Fin k) (Fin (p - k)) ℝ)
    (A₂₁ : Matrix (Fin (p - k)) (Fin k) ℝ) (A₂₂ : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) :
    fromFinBlocks k hk A₁₁ A₁₂ A₂₁ A₂₂ =
      Matrix.of fun i j ↦
        if hi : i.1 < k then
          if hj : j.1 < k then A₁₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else A₁₂ ⟨i.1, hi⟩ ⟨j.1 - k, by omega⟩
        else
          if hj : j.1 < k then A₂₁ ⟨i.1 - k, by omega⟩ ⟨j.1, hj⟩
          else A₂₂ ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ := by rfl

/-- Entrywise evaluation of `fromFinBlocks`. -/
@[simp, grind =] theorem fromFinBlocks_apply {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A₁₁ : Matrix (Fin k) (Fin k) ℝ) (A₁₂ : Matrix (Fin k) (Fin (p - k)) ℝ)
    (A₂₁ : Matrix (Fin (p - k)) (Fin k) ℝ) (A₂₂ : Matrix (Fin (p - k)) (Fin (p - k)) ℝ)
    (i j : Fin p) :
    fromFinBlocks k hk A₁₁ A₁₂ A₂₁ A₂₂ i j =
      if hi : i.1 < k then
        if hj : j.1 < k then A₁₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else A₁₂ ⟨i.1, hi⟩ ⟨j.1 - k, by omega⟩
      else
        if hj : j.1 < k then A₂₁ ⟨i.1 - k, by omega⟩ ⟨j.1, hj⟩
        else A₂₂ ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ := by rfl

/-- Block-diagonal join `diag(A, B)` at split `k ≤ p`. -/
def blockDiagJoin {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fromFinBlocks k hk A 0 0 B

/-- Definitional unfolding of `blockDiagJoin`. -/
theorem blockDiagJoin_def {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) :
    blockDiagJoin k hk A B = fromFinBlocks k hk A 0 0 B := by rfl

/-- Entrywise evaluation of `blockDiagJoin`. -/
@[simp, grind =] theorem blockDiagJoin_apply {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) (i j : Fin p) :
    blockDiagJoin k hk A B i j =
      if hi : i.1 < k then
        if hj : j.1 < k then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if hj : j.1 < k then 0 else B ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ := by
  simp [blockDiagJoin_def, fromFinBlocks_apply]

/-- Embed a permutation on the leading `k` indices into `Equiv.Perm (Fin p)`, fixing `≥ k`. -/
def embedPermLeft {p : ℕ} (k : ℕ) (hk : k ≤ p) (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin p) where
  toFun i := if hi : i.1 < k then Fin.castLE hk (π ⟨i.1, hi⟩) else i
  invFun i := if hi : i.1 < k then Fin.castLE hk (π⁻¹ ⟨i.1, hi⟩) else i
  left_inv i := by
    by_cases hi : i.1 < k
    · simp [hi]
    · simp [hi]
  right_inv i := by
    by_cases hi : i.1 < k
    · simp [hi]
    · simp [hi]

/-- Definitional evaluation of `embedPermLeft`. -/
@[simp, grind =] theorem embedPermLeft_apply {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (π : Equiv.Perm (Fin k)) (i : Fin p) :
    embedPermLeft k hk π i = if hi : i.1 < k then Fin.castLE hk (π ⟨i.1, hi⟩) else i := by rfl

/-- Embed a permutation on the trailing `p - k` indices into `Equiv.Perm (Fin p)`, fixing `< k`. -/
def embedPermRight {p : ℕ} (k : ℕ) (hk : k ≤ p) (π : Equiv.Perm (Fin (p - k))) :
    Equiv.Perm (Fin p) where
  toFun i := if hi : i.1 < k then i else ⟨k + (π ⟨i.1 - k, by omega⟩).1, by omega⟩
  invFun i := if hi : i.1 < k then i else ⟨k + (π⁻¹ ⟨i.1 - k, by omega⟩).1, by omega⟩
  left_inv i := by
    by_cases hi : i.1 < k
    · simp [hi]
    · ext; simp [hi]; omega
  right_inv i := by
    by_cases hi : i.1 < k
    · simp [hi]
    · ext; simp [hi]; omega

/-- Definitional evaluation of `embedPermRight`. -/
@[simp, grind =] theorem embedPermRight_apply {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (π : Equiv.Perm (Fin (p - k))) (i : Fin p) :
    embedPermRight k hk π i =
      if hi : i.1 < k then i else ⟨k + (π ⟨i.1 - k, by omega⟩).1, by omega⟩ := by rfl

/-- Thin QR factorization `S = Q * R` (Section 3.5.1, eq. `e_qr`): `Q` has orthonormal columns
and `R` is upper triangular. -/
def IsThinQR {n p : ℕ} (S Q : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ S = Q * R

/-- Definitional unfolding of `IsThinQR`. -/
theorem isThinQR_def {n p : ℕ} (S Q : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :
    IsThinQR S Q R ↔ Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ S = Q * R := by rfl

/-- Characterization of `IsThinQR`. -/
@[simp, grind =] theorem isThinQR_iff {n p : ℕ} {S Q : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} :
    IsThinQR S Q R ↔ Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ S = Q * R := by rfl

/-- Column-pivoted thin QR factorization `S * P = Q * R` (Section 3.5.2, eq. `e_pqr`), where
`P = Matrix.permMatrixHom (R := ℝ) π` maps column `j` of `S * P` to column `π j` of `S`. -/
def IsPivotedQR {n p : ℕ} (S Q : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) : Prop :=
  Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ S * Matrix.permMatrixHom (R := ℝ) π = Q * R

/-- Definitional unfolding of `IsPivotedQR`. -/
theorem isPivotedQR_def {n p : ℕ} (S Q : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) :
    IsPivotedQR S Q R π ↔
      Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧
        S * Matrix.permMatrixHom (R := ℝ) π = Q * R := by rfl

/-- Characterization of `IsPivotedQR`. -/
@[simp, grind =] theorem isPivotedQR_iff {n p : ℕ} {S Q : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} {π : Equiv.Perm (Fin p)} :
    IsPivotedQR S Q R π ↔
      Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧
        S * Matrix.permMatrixHom (R := ℝ) π = Q * R := by rfl

/-- Predicate asserting that every diagonal entry of a square real matrix `R` is nonnegative. -/
def IsNonnegDiag {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ i : Fin p, 0 ≤ R i i

/-- Definitional unfolding of `IsNonnegDiag`. -/
theorem isNonnegDiag_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) :
    IsNonnegDiag R ↔ ∀ i : Fin p, 0 ≤ R i i := by rfl

/-- Characterization of `IsNonnegDiag`. -/
@[simp, grind =] theorem isNonnegDiag_iff {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} :
    IsNonnegDiag R ↔ ∀ i : Fin p, 0 ≤ R i i := by rfl

/-- Column subset selection residual `(I - S₁ S₁†) M` projecting columns of `M` onto the orthogonal
complement of `range(S₁)` (Section 3.3, eq. `e_c2`). -/
noncomputable def cssResidual {n k m : ℕ} (S₁ : Matrix (Fin n) (Fin k) ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  ((1 : Matrix (Fin n) (Fin n) ℝ) - S₁ * S₁.pinv) * M

/-- Definitional unfolding of `cssResidual`. -/
theorem cssResidual_def {n k m : ℕ} (S₁ : Matrix (Fin n) (Fin k) ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) :
    cssResidual S₁ M = ((1 : Matrix (Fin n) (Fin n) ℝ) - S₁ * S₁.pinv) * M := by rfl

end Section3

/-! ### 3. Section 4: Singular Pairs and Column Subset Selection Algorithms 1–4 -/

section Section4

/-- A unit left/right singular vector pair `(u, v)` of `B` for the 0-indexed singular value
`B.singularValue j`: `‖u‖₂ = ‖v‖₂ = 1`, `B *ᵥ v = σ_j • u`, and `Bᵀ *ᵥ u = σ_j • v`. -/
def IsSingPair {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) (j : ℕ)
    (u : Fin m → ℝ) (v : Fin r → ℝ) : Prop :=
  ‖WithLp.toLp 2 u‖ = 1 ∧ ‖WithLp.toLp 2 v‖ = 1 ∧
    B *ᵥ v = B.singularValue j • u ∧ Bᵀ *ᵥ u = B.singularValue j • v

/-- Definitional unfolding of `IsSingPair`. -/
theorem isSingPair_def {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) (j : ℕ)
    (u : Fin m → ℝ) (v : Fin r → ℝ) :
    IsSingPair B j u v ↔
      ‖WithLp.toLp 2 u‖ = 1 ∧ ‖WithLp.toLp 2 v‖ = 1 ∧
        B *ᵥ v = B.singularValue j • u ∧ Bᵀ *ᵥ u = B.singularValue j • v := by rfl

/-- Characterization of `IsSingPair`. -/
@[simp, grind =] theorem isSingPair_iff {m r : ℕ} {B : Matrix (Fin m) (Fin r) ℝ} {j : ℕ}
    {u : Fin m → ℝ} {v : Fin r → ℝ} :
    IsSingPair B j u v ↔
      ‖WithLp.toLp 2 u‖ = 1 ∧ ‖WithLp.toLp 2 v‖ = 1 ∧
        B *ᵥ v = B.singularValue j • u ∧ Bᵀ *ᵥ u = B.singularValue j • v := by rfl

/-- Factorization triple `(π, Q, R)` carried between iterations of Algorithms 1–4. -/
@[ext]
structure QRFactors (n p : ℕ) where
  /-- Accumulated column permutation `π`. -/
  perm : Equiv.Perm (Fin p)
  /-- Orthonormal-column factor `Q : Matrix (Fin n) (Fin p) ℝ`. -/
  Q : Matrix (Fin n) (Fin p) ℝ
  /-- Upper-triangular factor `R : Matrix (Fin p) (Fin p) ℝ`. -/
  R : Matrix (Fin p) (Fin p) ℝ

/-- Single iteration of Algorithm 1 (PCA B1, `alg_PCAB1`) at active leading block size `ℓ`
(`1 ≤ ℓ ≤ p`): selects a unit singular pair `(u, v)` for `σ_{ℓ-1}(R₁₁)`, permutes a
largest-magnitude entry of `v` to coordinate `ℓ - 1`, computes thin QR `R₁₁ * P' = Q' * R'₁₁`,
and updates `(π, Q, R)` including `R₁₂ := Q'ᵀ * R₁₂`. -/
def PcaB1StepRel {n p : ℕ} (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓp : ℓ ≤ p)
    (s s' : QRFactors n p) : Prop :=
  ∃ (u v : Fin ℓ → ℝ) (π' : Equiv.Perm (Fin ℓ))
    (Q' R'₁₁ : Matrix (Fin ℓ) (Fin ℓ) ℝ),
    IsSingPair (block11 ℓ hℓp s.R) (ℓ - 1) u v ∧
    (∀ j : Fin ℓ, |v j| ≤ |v (π' ⟨ℓ - 1, by omega⟩)|) ∧
    IsThinQR (block11 ℓ hℓp s.R * Matrix.permMatrixHom (R := ℝ) π') Q' R'₁₁ ∧
    s'.perm = s.perm * embedPermLeft ℓ hℓp π' ∧
    s'.Q = s.Q * blockDiagJoin ℓ hℓp Q' 1 ∧
    s'.R = fromFinBlocks ℓ hℓp R'₁₁ (Q'ᵀ * block12 ℓ hℓp s.R) 0 (block22 ℓ hℓp s.R)

/-- Definitional unfolding of `PcaB1StepRel`. -/
theorem pcaB1StepRel_def {n p : ℕ} (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓp : ℓ ≤ p)
    (s s' : QRFactors n p) :
    PcaB1StepRel ℓ hℓ1 hℓp s s' ↔
      ∃ (u v : Fin ℓ → ℝ) (π' : Equiv.Perm (Fin ℓ)) (Q' R'₁₁ : Matrix (Fin ℓ) (Fin ℓ) ℝ),
        IsSingPair (block11 ℓ hℓp s.R) (ℓ - 1) u v ∧
        (∀ j : Fin ℓ, |v j| ≤ |v (π' ⟨ℓ - 1, by omega⟩)|) ∧
        IsThinQR (block11 ℓ hℓp s.R * Matrix.permMatrixHom (R := ℝ) π') Q' R'₁₁ ∧
        s'.perm = s.perm * embedPermLeft ℓ hℓp π' ∧
        s'.Q = s.Q * blockDiagJoin ℓ hℓp Q' 1 ∧
        s'.R = fromFinBlocks ℓ hℓp R'₁₁ (Q'ᵀ * block12 ℓ hℓp s.R) 0 (block22 ℓ hℓp s.R) := by rfl

/-- Complete execution trace of Algorithm 1 (PCA B1) for `S` and `k < p`, where step `t` acts on
leading block size `ℓ = p - t`. -/
def IsPcaB1Trace {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k < p)
    (st : Fin (p - k + 1) → QRFactors n p) : Prop :=
  (st 0).perm = 1 ∧ IsThinQR S (st 0).Q (st 0).R ∧
    ∀ t : Fin (p - k),
      PcaB1StepRel (p - t.1) (by omega) (by omega) (st t.castSucc) (st t.succ)

/-- Definitional unfolding of `IsPcaB1Trace`. -/
theorem isPcaB1Trace_def {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k < p)
    (st : Fin (p - k + 1) → QRFactors n p) :
    IsPcaB1Trace S k hk st ↔
      (st 0).perm = 1 ∧ IsThinQR S (st 0).Q (st 0).R ∧
        ∀ t : Fin (p - k),
          PcaB1StepRel (p - t.1) (by omega) (by omega) (st t.castSucc) (st t.succ) := by rfl

/-- Single iteration of Algorithm 2 (PCA B4, `alg_PCAB4`) with the corrected update `R₁₂ * P'` at
0-indexed step `t < p` (active trailing block size `p - t`). -/
def PcaB4StepRel {n p : ℕ} (t : ℕ) (ht : t < p) (s s' : QRFactors n p) : Prop :=
  ∃ (u v : Fin (p - t) → ℝ) (π' : Equiv.Perm (Fin (p - t)))
    (Q' R'₂₂ : Matrix (Fin (p - t)) (Fin (p - t)) ℝ),
    IsSingPair (block22 t ht.le s.R) 0 u v ∧
    (∀ j : Fin (p - t), |v j| ≤ |v (π' ⟨0, by omega⟩)|) ∧
    IsThinQR (block22 t ht.le s.R * Matrix.permMatrixHom (R := ℝ) π') Q' R'₂₂ ∧
    s'.perm = s.perm * embedPermRight t ht.le π' ∧
    s'.Q = s.Q * blockDiagJoin t ht.le 1 Q' ∧
    s'.R = fromFinBlocks t ht.le (block11 t ht.le s.R)
      (block12 t ht.le s.R * Matrix.permMatrixHom (R := ℝ) π') 0 R'₂₂

/-- Definitional unfolding of `PcaB4StepRel`. -/
theorem pcaB4StepRel_def {n p : ℕ} (t : ℕ) (ht : t < p) (s s' : QRFactors n p) :
    PcaB4StepRel t ht s s' ↔
      ∃ (u v : Fin (p - t) → ℝ) (π' : Equiv.Perm (Fin (p - t)))
        (Q' R'₂₂ : Matrix (Fin (p - t)) (Fin (p - t)) ℝ),
        IsSingPair (block22 t ht.le s.R) 0 u v ∧
        (∀ j : Fin (p - t), |v j| ≤ |v (π' ⟨0, by omega⟩)|) ∧
        IsThinQR (block22 t ht.le s.R * Matrix.permMatrixHom (R := ℝ) π') Q' R'₂₂ ∧
        s'.perm = s.perm * embedPermRight t ht.le π' ∧
        s'.Q = s.Q * blockDiagJoin t ht.le 1 Q' ∧
        s'.R = fromFinBlocks t ht.le (block11 t ht.le s.R)
          (block12 t ht.le s.R * Matrix.permMatrixHom (R := ℝ) π') 0 R'₂₂ := by rfl

/-- Single iteration of Algorithm 2 as literally printed in Section 4.2 (`alg_PCAB4`, line 202),
omitting `* P'` in the `R₁₂` update (retained solely for the erratum witness). -/
def PcaB4PaperStepRel {n p : ℕ} (t : ℕ) (ht : t < p) (s s' : QRFactors n p) : Prop :=
  ∃ (u v : Fin (p - t) → ℝ) (π' : Equiv.Perm (Fin (p - t)))
    (Q' R'₂₂ : Matrix (Fin (p - t)) (Fin (p - t)) ℝ),
    IsSingPair (block22 t ht.le s.R) 0 u v ∧
    (∀ j : Fin (p - t), |v j| ≤ |v (π' ⟨0, by omega⟩)|) ∧
    IsThinQR (block22 t ht.le s.R * Matrix.permMatrixHom (R := ℝ) π') Q' R'₂₂ ∧
    s'.perm = s.perm * embedPermRight t ht.le π' ∧
    s'.Q = s.Q * blockDiagJoin t ht.le 1 Q' ∧
    s'.R = fromFinBlocks t ht.le (block11 t ht.le s.R) (block12 t ht.le s.R) 0 R'₂₂

/-- Definitional unfolding of `PcaB4PaperStepRel`. -/
theorem pcaB4PaperStepRel_def {n p : ℕ} (t : ℕ) (ht : t < p) (s s' : QRFactors n p) :
    PcaB4PaperStepRel t ht s s' ↔
      ∃ (u v : Fin (p - t) → ℝ) (π' : Equiv.Perm (Fin (p - t)))
        (Q' R'₂₂ : Matrix (Fin (p - t)) (Fin (p - t)) ℝ),
        IsSingPair (block22 t ht.le s.R) 0 u v ∧
        (∀ j : Fin (p - t), |v j| ≤ |v (π' ⟨0, by omega⟩)|) ∧
        IsThinQR (block22 t ht.le s.R * Matrix.permMatrixHom (R := ℝ) π') Q' R'₂₂ ∧
        s'.perm = s.perm * embedPermRight t ht.le π' ∧
        s'.Q = s.Q * blockDiagJoin t ht.le 1 Q' ∧
        s'.R = fromFinBlocks t ht.le (block11 t ht.le s.R)
          (block12 t ht.le s.R) 0 R'₂₂ := by rfl

/-- Complete execution trace of corrected Algorithm 2 (PCA B4) for `S` and `k ≤ p`. -/
def IsPcaB4Trace {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k ≤ p)
    (st : Fin (k + 1) → QRFactors n p) : Prop :=
  (st 0).perm = 1 ∧ IsThinQR S (st 0).Q (st 0).R ∧
    ∀ t : Fin k, PcaB4StepRel t.1 (by omega) (st t.castSucc) (st t.succ)

/-- Definitional unfolding of `IsPcaB4Trace`. -/
theorem isPcaB4Trace_def {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k ≤ p)
    (st : Fin (k + 1) → QRFactors n p) :
    IsPcaB4Trace S k hk st ↔
      (st 0).perm = 1 ∧ IsThinQR S (st 0).Q (st 0).R ∧
        ∀ t : Fin k, PcaB4StepRel t.1 (by omega) (st t.castSucc) (st t.succ) := by rfl

/-- Squared column norm `∑_{r=0}^{q-1} (V j r)^2` (leverage score) of the leading `q` right
singular vectors stored as columns of `V` (Section 4.3), defined via `Matrix.leverageScore`. -/
public noncomputable abbrev leverageScoreSq {m : ℕ} (q : ℕ) (hq : q ≤ m)
    (V : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) : ℝ :=
  Matrix.leverageScore (colBlockLeft q hq V) j

/-- Definitional unfolding of `leverageScoreSq` in terms of `Matrix.leverageScore`. -/
theorem leverageScoreSq_def {m : ℕ} (q : ℕ) (hq : q ≤ m) (V : Matrix (Fin m) (Fin m) ℝ)
    (j : Fin m) :
    leverageScoreSq q hq V j = Matrix.leverageScore (colBlockLeft q hq V) j := by rfl

/-- Coordinate-sum formula `∑_{r=0}^{q-1} (V j r)^2` for `leverageScoreSq`. -/
theorem leverageScoreSq_eq_sum {m : ℕ} (q : ℕ) (hq : q ≤ m) (V : Matrix (Fin m) (Fin m) ℝ)
    (j : Fin m) :
    leverageScoreSq q hq V j = ∑ r : Fin q, (V j (Fin.castLE hq r)) ^ 2 := by
  rw [leverageScoreSq, Matrix.leverageScore_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [colBlockLeft_apply, Real.norm_eq_abs, sq_abs]

/-- Trailing squared row norm `∑_{r=q}^{m-1} (V j r)^2` (statistical leverage score `ω_j` of the
subdominant right singular vectors `V_{q+1:m}`, Section 4.3), defined via
`Matrix.leverageScore`. -/
public noncomputable abbrev trailingLeverageScoreSq {m : ℕ} (q : ℕ) (hq : q ≤ m)
    (V : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) : ℝ :=
  Matrix.leverageScore (colBlockRight q hq V) j

/-- Definitional unfolding of `trailingLeverageScoreSq` in terms of `Matrix.leverageScore`. -/
theorem trailingLeverageScoreSq_def {m : ℕ} (q : ℕ) (hq : q ≤ m)
    (V : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    trailingLeverageScoreSq q hq V j = Matrix.leverageScore (colBlockRight q hq V) j := by rfl

/-- Coordinate-sum formula `∑_{r=0}^{m-q-1} (V j (q + r))^2` for `trailingLeverageScoreSq`. -/
theorem trailingLeverageScoreSq_eq_sum {m : ℕ} (q : ℕ) (hq : q ≤ m)
    (V : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    trailingLeverageScoreSq q hq V j =
      ∑ r : Fin (m - q), (V j ⟨q + r.1, by omega⟩) ^ 2 := by
  rw [trailingLeverageScoreSq, Matrix.leverageScore_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Single iteration of iterative Algorithm 3 (PCA B3, `alg_PCAB3`) with corrected `R₁₂ * P'` at
0-indexed step `t < k ≤ p`. -/
def PcaB3StepRel {n p : ℕ} (k t : ℕ) (htk : t < k) (hkp : k ≤ p) (s s' : QRFactors n p) : Prop :=
  ∃ (D : Matrix.FullSVD (p - t) (p - t)) (π' : Equiv.Perm (Fin (p - t)))
    (Q' R'₂₂ : Matrix (Fin (p - t)) (Fin (p - t)) ℝ),
    D.IsFullSVD (block22 t (by omega) s.R) ∧
    (∀ j : Fin (p - t),
      leverageScoreSq (k - t) (by omega) D.V j ≤
        leverageScoreSq (k - t) (by omega) D.V (π' ⟨0, by omega⟩)) ∧
    IsThinQR (block22 t (by omega) s.R * Matrix.permMatrixHom (R := ℝ) π') Q' R'₂₂ ∧
    s'.perm = s.perm * embedPermRight t (by omega) π' ∧
    s'.Q = s.Q * blockDiagJoin t (by omega) 1 Q' ∧
    s'.R = fromFinBlocks t (by omega) (block11 t (by omega) s.R)
      (block12 t (by omega) s.R * Matrix.permMatrixHom (R := ℝ) π') 0 R'₂₂

/-- Definitional unfolding of `PcaB3StepRel`. -/
theorem pcaB3StepRel_def {n p : ℕ} (k t : ℕ) (htk : t < k) (hkp : k ≤ p) (s s' : QRFactors n p) :
    PcaB3StepRel k t htk hkp s s' ↔
      ∃ (D : Matrix.FullSVD (p - t) (p - t)) (π' : Equiv.Perm (Fin (p - t)))
        (Q' R'₂₂ : Matrix (Fin (p - t)) (Fin (p - t)) ℝ),
        D.IsFullSVD (block22 t (by omega) s.R) ∧
        (∀ j : Fin (p - t),
          leverageScoreSq (k - t) (by omega) D.V j ≤
            leverageScoreSq (k - t) (by omega) D.V (π' ⟨0, by omega⟩)) ∧
        IsThinQR (block22 t (by omega) s.R * Matrix.permMatrixHom (R := ℝ) π') Q' R'₂₂ ∧
        s'.perm = s.perm * embedPermRight t (by omega) π' ∧
        s'.Q = s.Q * blockDiagJoin t (by omega) 1 Q' ∧
        s'.R = fromFinBlocks t (by omega) (block11 t (by omega) s.R)
          (block12 t (by omega) s.R * Matrix.permMatrixHom (R := ℝ) π') 0 R'₂₂ := by rfl

/-- Single iteration of Algorithm 3 as literally printed in Section 4.3 (`alg_PCAB3`, line 394),
omitting `* P'` in the `R₁₂` update (for the erratum witness). -/
def PcaB3PaperStepRel {n p : ℕ} (k t : ℕ) (htk : t < k) (hkp : k ≤ p)
    (s s' : QRFactors n p) : Prop :=
  ∃ (D : Matrix.FullSVD (p - t) (p - t)) (π' : Equiv.Perm (Fin (p - t)))
    (Q' R'₂₂ : Matrix (Fin (p - t)) (Fin (p - t)) ℝ),
    D.IsFullSVD (block22 t (by omega) s.R) ∧
    (∀ j : Fin (p - t),
      leverageScoreSq (k - t) (by omega) D.V j ≤
        leverageScoreSq (k - t) (by omega) D.V (π' ⟨0, by omega⟩)) ∧
    IsThinQR (block22 t (by omega) s.R * Matrix.permMatrixHom (R := ℝ) π') Q' R'₂₂ ∧
    s'.perm = s.perm * embedPermRight t (by omega) π' ∧
    s'.Q = s.Q * blockDiagJoin t (by omega) 1 Q' ∧
    s'.R = fromFinBlocks t (by omega) (block11 t (by omega) s.R)
      (block12 t (by omega) s.R) 0 R'₂₂

/-- Definitional unfolding of `PcaB3PaperStepRel`. -/
theorem pcaB3PaperStepRel_def {n p : ℕ} (k t : ℕ) (htk : t < k) (hkp : k ≤ p)
    (s s' : QRFactors n p) :
    PcaB3PaperStepRel k t htk hkp s s' ↔
      ∃ (D : Matrix.FullSVD (p - t) (p - t)) (π' : Equiv.Perm (Fin (p - t)))
        (Q' R'₂₂ : Matrix (Fin (p - t)) (Fin (p - t)) ℝ),
        D.IsFullSVD (block22 t (by omega) s.R) ∧
        (∀ j : Fin (p - t),
          leverageScoreSq (k - t) (by omega) D.V j ≤
            leverageScoreSq (k - t) (by omega) D.V (π' ⟨0, by omega⟩)) ∧
        IsThinQR (block22 t (by omega) s.R * Matrix.permMatrixHom (R := ℝ) π') Q' R'₂₂ ∧
        s'.perm = s.perm * embedPermRight t (by omega) π' ∧
        s'.Q = s.Q * blockDiagJoin t (by omega) 1 Q' ∧
        s'.R = fromFinBlocks t (by omega) (block11 t (by omega) s.R)
          (block12 t (by omega) s.R) 0 R'₂₂ := by rfl

/-- Complete execution trace of corrected iterative Algorithm 3 (`alg_PCAB3`). -/
def IsPcaB3Trace {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k ≤ p)
    (st : Fin (k + 1) → QRFactors n p) : Prop :=
  (st 0).perm = 1 ∧ IsThinQR S (st 0).Q (st 0).R ∧
    ∀ t : Fin k, PcaB3StepRel k t.1 t.2 hk (st t.castSucc) (st t.succ)

/-- Definitional unfolding of `IsPcaB3Trace`. -/
theorem isPcaB3Trace_def {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k ≤ p)
    (st : Fin (k + 1) → QRFactors n p) :
    IsPcaB3Trace S k hk st ↔
      (st 0).perm = 1 ∧ IsThinQR S (st 0).Q (st 0).R ∧
        ∀ t : Fin k, PcaB3StepRel k t.1 t.2 hk (st t.castSucc) (st t.succ) := by rfl

/-- Two-stage GKS-I / Appendix A.3 construction (`sec_appendix3.tex`): preliminary thin QR
`S = Q₀ * R₀`, full SVD `R₀ = U_r * Σ * Vᵀ`, column permutation `π` making
`V₁₁ = block11 k hk (D.Vᵀ * P)` invertible, and re-triangularized QR `R₀ * P = Q_r * R_out`. -/
def IsGksIOutput {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k ≤ p)
    (Q₀ : Matrix (Fin n) (Fin p) ℝ) (R₀ : Matrix (Fin p) (Fin p) ℝ) (D : Matrix.FullSVD p p)
    (π : Equiv.Perm (Fin p)) (Q_r R_out : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  IsThinQR S Q₀ R₀ ∧
    D.IsFullSVD R₀ ∧
    IsThinQR (R₀ * Matrix.permMatrixHom (R := ℝ) π) Q_r R_out ∧
    IsUnit (block11 k hk (D.Vᵀ * Matrix.permMatrixHom (R := ℝ) π))

/-- Definitional unfolding of `IsGksIOutput`. -/
theorem isGksIOutput_def {n p : ℕ} (S : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k ≤ p)
    (Q₀ : Matrix (Fin n) (Fin p) ℝ) (R₀ : Matrix (Fin p) (Fin p) ℝ) (D : Matrix.FullSVD p p)
    (π : Equiv.Perm (Fin p)) (Q_r R_out : Matrix (Fin p) (Fin p) ℝ) :
    IsGksIOutput S k hk Q₀ R₀ D π Q_r R_out ↔
      IsThinQR S Q₀ R₀ ∧
        D.IsFullSVD R₀ ∧
        IsThinQR (R₀ * Matrix.permMatrixHom (R := ℝ) π) Q_r R_out ∧
        IsUnit (block11 k hk (D.Vᵀ * Matrix.permMatrixHom (R := ℝ) π)) := by rfl

/-- Characterization of `IsGksIOutput`. -/
@[simp, grind =] theorem isGksIOutput_iff {n p : ℕ} {S : Matrix (Fin n) (Fin p) ℝ} {k : ℕ}
    {hk : k ≤ p} {Q₀ : Matrix (Fin n) (Fin p) ℝ} {R₀ : Matrix (Fin p) (Fin p) ℝ}
    {D : Matrix.FullSVD p p} {π : Equiv.Perm (Fin p)} {Q_r R_out : Matrix (Fin p) (Fin p) ℝ} :
    IsGksIOutput S k hk Q₀ R₀ D π Q_r R_out ↔
      IsThinQR S Q₀ R₀ ∧
        D.IsFullSVD R₀ ∧
        IsThinQR (R₀ * Matrix.permMatrixHom (R := ℝ) π) Q_r R_out ∧
        IsUnit (block11 k hk (D.Vᵀ * Matrix.permMatrixHom (R := ℝ) π)) := by rfl

/-- Row Euclidean norm `‖e_iᵀ R₁₁⁻¹‖₂` of the `i`-th row of `R₁₁⁻¹` (Section 4.4 / Appendix A.4). -/
noncomputable def srrqrInvRowNorm {k : ℕ} (R₁₁ : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) : ℝ :=
  ‖WithLp.toLp 2 (fun j : Fin k ↦ R₁₁⁻¹ i j)‖

/-- Definitional unfolding of `srrqrInvRowNorm`. -/
theorem srrqrInvRowNorm_def {k : ℕ} (R₁₁ : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    srrqrInvRowNorm R₁₁ i = ‖WithLp.toLp 2 (fun j : Fin k ↦ R₁₁⁻¹ i j)‖ := by rfl

/-- Reciprocal row norm `ω_i(R₁₁) = 1 / ‖e_iᵀ R₁₁⁻¹‖₂` (Appendix A.4, `supp2.tex`). -/
noncomputable def srrqrRowNormInv {k : ℕ} (R₁₁ : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) : ℝ :=
  (srrqrInvRowNorm R₁₁ i)⁻¹

/-- Definitional unfolding of `srrqrRowNormInv`. -/
theorem srrqrRowNormInv_def {k : ℕ} (R₁₁ : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    srrqrRowNormInv R₁₁ i = (srrqrInvRowNorm R₁₁ i)⁻¹ := by rfl

/-- Column Euclidean norm `γ_j(R₂₂) = ‖R₂₂ e_j‖₂` (Appendix A.4, `supp2.tex`). -/
noncomputable def srrqrColNorm {m : ℕ} (R₂₂ : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) : ℝ :=
  ‖WithLp.toLp 2 (fun i : Fin m ↦ R₂₂ i j)‖

/-- Definitional unfolding of `srrqrColNorm`. -/
theorem srrqrColNorm_def {m : ℕ} (R₂₂ : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    srrqrColNorm R₂₂ j = ‖WithLp.toLp 2 (fun i : Fin m ↦ R₂₂ i j)‖ := by rfl

/-- Determinant-growth factor `ρ_{ij} = √((R₁₁⁻¹ R₁₂)_{ij}² + (γ_j(R₂₂) ‖e_iᵀ R₁₁⁻¹‖₂)²)`
of Algorithm 4 (Section 4.4, eq. `e_rhoij`, and Appendix A.4, Lemma `l_srrqr1`). -/
noncomputable def srrqrRho {p : ℕ} (k : ℕ) (hk : k ≤ p) (R : Matrix (Fin p) (Fin p) ℝ)
    (i : Fin k) (j : Fin (p - k)) : ℝ :=
  Real.sqrt (((block11 k hk R)⁻¹ * block12 k hk R) i j ^ 2 +
    (srrqrColNorm (block22 k hk R) j * srrqrInvRowNorm (block11 k hk R) i) ^ 2)

/-- Definitional unfolding of `srrqrRho`. -/
theorem srrqrRho_def {p : ℕ} (k : ℕ) (hk : k ≤ p) (R : Matrix (Fin p) (Fin p) ℝ)
    (i : Fin k) (j : Fin (p - k)) :
    srrqrRho k hk R i j =
      Real.sqrt (((block11 k hk R)⁻¹ * block12 k hk R) i j ^ 2 +
        (srrqrColNorm (block22 k hk R) j * srrqrInvRowNorm (block11 k hk R) i) ^ 2) := by rfl

/-- Single column-swap iteration of Algorithm 4 (strong rank-revealing QR, `alg_srrqr`): swaps
column `i < k` with column `k + j` whenever `ρ_{ij} > f`, re-triangularizes with nonnegative
diagonal, and updates `(π, Q, R)`. -/
def SrrqrStepRel {n p : ℕ} (k : ℕ) (hk : k ≤ p) (f : ℝ) (s s' : QRFactors n p) : Prop :=
  ∃ (i : Fin k) (j : Fin (p - k)) (Q' R' : Matrix (Fin p) (Fin p) ℝ),
    f < srrqrRho k hk s.R i j ∧
    IsThinQR (s.R * Matrix.permMatrixHom (R := ℝ)
      (Equiv.swap (Fin.castLE hk i) ⟨k + j.1, by omega⟩)) Q' R' ∧
    IsNonnegDiag R' ∧
    s'.perm = s.perm * Equiv.swap (Fin.castLE hk i) ⟨k + j.1, by omega⟩ ∧
    s'.Q = s.Q * Q' ∧
    s'.R = R'

/-- Definitional unfolding of `SrrqrStepRel`. -/
theorem srrqrStepRel_def {n p : ℕ} (k : ℕ) (hk : k ≤ p) (f : ℝ) (s s' : QRFactors n p) :
    SrrqrStepRel k hk f s s' ↔
      ∃ (i : Fin k) (j : Fin (p - k)) (Q' R' : Matrix (Fin p) (Fin p) ℝ),
        f < srrqrRho k hk s.R i j ∧
        IsThinQR (s.R * Matrix.permMatrixHom (R := ℝ)
          (Equiv.swap (Fin.castLE hk i) ⟨k + j.1, by omega⟩)) Q' R' ∧
        IsNonnegDiag R' ∧
        s'.perm = s.perm * Equiv.swap (Fin.castLE hk i) ⟨k + j.1, by omega⟩ ∧
        s'.Q = s.Q * Q' ∧
        s'.R = R' := by rfl

/-- Termination predicate of Algorithm 4 (`alg_srrqr`): `ρ_{ij} ≤ f` for all `i < k` and
`j < p - k`. -/
def IsSrrqrTerminated {p : ℕ} (k : ℕ) (hk : k ≤ p) (f : ℝ) (R : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ (i : Fin k) (j : Fin (p - k)), srrqrRho k hk R i j ≤ f

/-- Definitional unfolding of `IsSrrqrTerminated`. -/
theorem isSrrqrTerminated_def {p : ℕ} (k : ℕ) (hk : k ≤ p) (f : ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) :
    IsSrrqrTerminated k hk f R ↔
      ∀ (i : Fin k) (j : Fin (p - k)), srrqrRho k hk R i j ≤ f := by rfl

/-- Characterization of `IsSrrqrTerminated`. -/
@[simp, grind =] theorem isSrrqrTerminated_iff {p : ℕ} {k : ℕ} {hk : k ≤ p} {f : ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} :
    IsSrrqrTerminated k hk f R ↔
      ∀ (i : Fin k) (j : Fin (p - k)), srrqrRho k hk R i j ≤ f := by rfl

end Section4

end Papers.arxiv_2205_04203
