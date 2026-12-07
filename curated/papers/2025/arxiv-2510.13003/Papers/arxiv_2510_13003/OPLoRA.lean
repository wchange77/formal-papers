module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Xiong, Xiaohui Xie, "OPLoRA:
   Orthogonal Projection LoRA Prevents Catastrophic Forgetting during Parameter-Efficient
   Fine-Tuning", arXiv:2510.13003 (v2), https://arxiv.org/abs/2510.13003. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2510_13003.Projectors

/-!
# Orthogonal Projection LoRA (OPLoRA) and Singular Triple Preservation

Formalizes the LoRA update model, one-sided left-projected LoRA (Proposition 1), counterexamples
showing why one-sided projection does not preserve singular triples, top-$k$ SVD partitioning,
double-sided Orthogonal Projection LoRA $\Delta W = P_L B A P_R$ (Proposition 2), exact
vanishing of the subspace interference metric $\rho_k$, and sequential low-rank evaluation from
Section 3 (*Methodology*) and the Supplementary Material (*Computational Efficiency*) of
Yifeng Xiong and Xiaohui Xie, *OPLoRA: Orthogonal Projection LoRA Prevents Catastrophic
Forgetting during Parameter-Efficient Fine-Tuning* (`arXiv:2510.13003v2`).

## Main declarations

- `Papers.«arxiv-2510.13003».loraUpdate`, `Papers.«arxiv-2510.13003».loraForward_eq`,
  `Papers.«arxiv-2510.13003».loraUpdate_zero_left`: standard LoRA update $\frac{\alpha}{r} B A$,
  forward pass, and zero-initialization preservation.
- `Papers.«arxiv-2510.13003».leftProjectedUpdate`,
  `Papers.«arxiv-2510.13003».leftProjectedUpdate_mulVec_orth`,
  `Papers.«arxiv-2510.13003».leftProjectedUpdate_dotProduct_col`,
  `Papers.«arxiv-2510.13003».subspaceAlignment_leftProjectedUpdate`: one-sided left projection
  $\Delta W = P B A$ and Proposition 1 ($U_k^\top (P B A x) = 0$ and $\rho_k = 0$).
- `Papers.«arxiv-2510.13003».one_sided_left_singular_vector_counterexample`,
  `Papers.«arxiv-2510.13003».one_sided_projection_not_preserving_singular_triple`: explicit
  $\mathrm{Fin}\ 2$ witnesses demonstrating non-preservation under one-sided projection and
  resolving the left/right vector index slip in the prose following Proposition 1.
- `Papers.«arxiv-2510.13003».topLeftSingularMatrix`,
  `Papers.«arxiv-2510.13003».topRightSingularMatrix`,
  `Papers.«arxiv-2510.13003».topSingularValues`,
  `Papers.«arxiv-2510.13003».eq_top_add_rem_of_isOrderedThinSVD`: top-$k$ and orthogonal remainder
  partition $W_0 = U_k \Sigma_k V_k^\top + U_\perp \Sigma_\perp V_\perp^\top$.
- `Papers.«arxiv-2510.13003».oploraUpdate`,
  `Papers.«arxiv-2510.13003».oploraUpdate_mul_right`,
  `Papers.«arxiv-2510.13003».oploraUpdate_transpose_mul_left`,
  `Papers.«arxiv-2510.13003».oplora_preserves_right_singular_vector`,
  `Papers.«arxiv-2510.13003».oplora_preserves_left_singular_vector`,
  `Papers.«arxiv-2510.13003».oplora_preserves_projected_core`,
  `Papers.«arxiv-2510.13003».oplora_preserves_singular_triples_iff`,
  `Papers.«arxiv-2510.13003».oplora_preserves_top_singular_triples_of_isOrderedThinSVD`,
  `Papers.«arxiv-2510.13003».subspaceAlignment_oploraUpdate`,
  `Papers.«arxiv-2510.13003».oploraUpdate_mulVec_factored`: double-sided OPLoRA update
  $\Delta W = P_L B A P_R$, Proposition 2, vanishing interference $\rho_k = 0$, and sequential
  low-rank evaluation.

## Source correspondence

- `arXiv:2510.13003v2`, Section 3 (*Methodology*, Eqs. (1), (6)–(19)) and
  Supplementary Section (*Computational Efficiency*):
  - Section 3.1, Eq. (1): `loraUpdate`, `loraForward_eq`, `loraUpdate_zero_left`.
  - Section 3.3, Proposition 1, Eqs. (6)–(7): `leftProjectedUpdate`,
    `leftProjectedUpdate_transpose_mul`, `leftProjectedUpdate_mulVec_orth`,
    `leftProjectedUpdate_dotProduct_col`, `leftProjectedUpdate_dotProduct_range`,
    `subspaceAlignment_leftProjectedUpdate`.
  - Section 3.3, Non-preservation remark, Eq. (8):
    `one_sided_left_singular_vector_counterexample`,
    `one_sided_projection_not_preserving_singular_triple` (see `README.md` Formalization Notes).
  - Section 3.3, Proposition 2, Eqs. (9)–(18):
    `topLeftSingularMatrix`, `topRightSingularMatrix`, `topSingularValues`,
    `eq_top_add_rem_of_isOrderedThinSVD`, `oploraUpdate`, `oploraUpdate_mul_right`,
    `oploraUpdate_transpose_mul_left`, `oplora_preserves_right_singular_vector`,
    `oplora_preserves_left_singular_vector`, `oplora_preserves_projected_core`,
    `oplora_preserves_singular_triples_iff`,
    `oplora_preserves_top_singular_triples_of_isOrderedThinSVD`.
  - Section 3.3, Our Method, Eq. (19) & Supplementary Section (*Computational Efficiency*):
    `subspaceAlignment_oploraUpdate`, `oploraUpdate_mulVec_factored`.
-/

@[expose] public section

namespace Papers.arxiv_2510_13003

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Standard LoRA Update and Forward Pass -/

section LoRA

/-- Standard Low-Rank Adaptation (LoRA) weight update $\Delta W = \frac{\alpha}{r} B A$. -/
noncomputable def loraUpdate {m n ρ : Type*} [Fintype ρ]
    (α : ℝ) (r : ℕ) (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) : Matrix m n ℝ :=
  (α / (r : ℝ)) • (B * A)

/-- Definitional expansion of `loraUpdate`. -/
theorem loraUpdate_def {m n ρ : Type*} [Fintype ρ]
    (α : ℝ) (r : ℕ) (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) :
    loraUpdate α r B A = (α / (r : ℝ)) • (B * A) := rfl

/-- LoRA forward pass $h = (W_0 + \Delta W) x = W_0 x + \frac{\alpha}{r} (B A x)$. -/
theorem loraForward_eq {m n ρ : Type*} [Fintype n] [Fintype ρ]
    (W₀ : Matrix m n ℝ) (α : ℝ) (r : ℕ)
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) (x : n → ℝ) :
    (W₀ + loraUpdate α r B A) *ᵥ x = W₀ *ᵥ x + (α / (r : ℝ)) • ((B * A) *ᵥ x) := by
  rw [Matrix.add_mulVec, loraUpdate_def, Matrix.smul_mulVec]

/-- Zero initialization $B = 0$ yields $\Delta W = 0$, preserving the pre-trained map $W_0$. -/
@[simp]
theorem loraUpdate_zero_left {m n ρ : Type*} [Fintype ρ]
    (α : ℝ) (r : ℕ) (A : Matrix ρ n ℝ) :
    loraUpdate α r (0 : Matrix m ρ ℝ) A = 0 := by
  simp [loraUpdate_def]

end LoRA

/-! ### 2. One-Sided Left-Projected LoRA (Proposition 1) -/

section OneSidedProjection

/-- One-sided left-projected LoRA update $\Delta W = P B A = (I - U_k U_k^\top) B A$. -/
def leftProjectedUpdate {m n ρ κ : Type*} [Fintype m] [DecidableEq m] [Fintype ρ] [Fintype κ]
    (U_k : Matrix m κ ℝ) (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) : Matrix m n ℝ :=
  orthComplementProjector U_k * B * A

/-- Definitional expansion of `leftProjectedUpdate`. -/
theorem leftProjectedUpdate_def {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype ρ] [Fintype κ]
    (U_k : Matrix m κ ℝ) (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) :
    leftProjectedUpdate U_k B A = orthComplementProjector U_k * B * A := rfl

/-- Scaled one-sided left-projected LoRA update $\frac{\alpha}{r} (I - U_k U_k^\top) B A$. -/
noncomputable def leftProjectedLoRAUpdate {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype ρ] [Fintype κ]
    (α : ℝ) (r : ℕ) (U_k : Matrix m κ ℝ) (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) :
    Matrix m n ℝ :=
  (α / (r : ℝ)) • leftProjectedUpdate U_k B A

/-- Matrix-level orthogonality $U_k^\top (P B A) = 0$ when $U_k$ has orthonormal columns. -/
theorem leftProjectedUpdate_transpose_mul {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype ρ] [Fintype κ] [DecidableEq κ] {U_k : Matrix m κ ℝ} (hU : U_k.IsOrthonormalCols)
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) :
    U_kᵀ * leftProjectedUpdate U_k B A = 0 := by
  calc
    U_kᵀ * leftProjectedUpdate U_k B A
        = (U_kᵀ * orthComplementProjector U_k) * (B * A) := by
            simp only [leftProjectedUpdate_def, Matrix.mul_assoc]
    _ = 0 := by
          rw [transpose_mul_orthComplementProjector hU, Matrix.zero_mul]

/-- **Proposition 1 (`arXiv:2510.13003v2`, Section 3.3, Eq. (7))**:
For $U_k$ with orthonormal columns and $P = I - U_k U_k^\top$, every one-sided projected update
$\Delta W = P B A$ satisfies $U_k^\top (P B A x) = 0$ for every input vector $x$. -/
theorem leftProjectedUpdate_mulVec_orth {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    {U_k : Matrix m κ ℝ} (hU : U_k.IsOrthonormalCols)
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) (x : n → ℝ) :
    U_kᵀ *ᵥ (leftProjectedUpdate U_k B A *ᵥ x) = 0 := by
  rw [Matrix.mulVec_mulVec, leftProjectedUpdate_transpose_mul hU, Matrix.zero_mulVec]

/-- Scaled Proposition 1: $U_k^\top \left(\frac{\alpha}{r} P B A x\right) = 0$ for all $x$. -/
theorem leftProjectedLoRAUpdate_mulVec_orth {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    (α : ℝ) (r : ℕ) {U_k : Matrix m κ ℝ} (hU : U_k.IsOrthonormalCols)
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) (x : n → ℝ) :
    U_kᵀ *ᵥ (leftProjectedLoRAUpdate α r U_k B A *ᵥ x) = 0 := by
  rw [leftProjectedLoRAUpdate, Matrix.smul_mulVec, Matrix.mulVec_smul,
    leftProjectedUpdate_mulVec_orth hU, smul_zero]

/-- Output $\Delta W x = P B A x$ is orthogonal to every top-$k$ left singular vector $u_j$. -/
theorem leftProjectedUpdate_dotProduct_col {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    {U_k : Matrix m κ ℝ} (hU : U_k.IsOrthonormalCols)
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) (x : n → ℝ) (j : κ) :
    dotProduct (fun i ↦ U_k i j) (leftProjectedUpdate U_k B A *ᵥ x) = 0 := by
  have h := congrFun (leftProjectedUpdate_mulVec_orth hU B A x) j
  simpa [Matrix.mulVec, dotProduct] using h

/-- Output $\Delta W x = P B A x$ is orthogonal to the entire column span $\mathrm{span}\{U_k\}$. -/
theorem leftProjectedUpdate_dotProduct_range {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    {U_k : Matrix m κ ℝ} (hU : U_k.IsOrthonormalCols)
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) (x : n → ℝ) (c : κ → ℝ) :
    dotProduct (U_k *ᵥ c) (leftProjectedUpdate U_k B A *ᵥ x) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    leftProjectedUpdate_transpose_mul hU, Matrix.vecMul_zero, zero_dotProduct]

/-- Projection of $P B A$ onto the top-$k$ column subspace vanishes: $Q_k (P B A) = 0$. -/
theorem colProjector_mul_leftProjectedUpdate {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype ρ] [Fintype κ] [DecidableEq κ]
    {U_k : Matrix m κ ℝ} (hU : U_k.IsOrthonormalCols)
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) :
    colProjector U_k * leftProjectedUpdate U_k B A = 0 := by
  calc
    colProjector U_k * leftProjectedUpdate U_k B A
        = U_k * (U_kᵀ * leftProjectedUpdate U_k B A) := by
            simp only [colProjector_def, Matrix.mul_assoc]
    _ = 0 := by
          rw [leftProjectedUpdate_transpose_mul hU, Matrix.mul_zero]

/-- Subspace alignment vanishes identically for one-sided projected updates:
$\rho_k(U_k, P B A) = 0$. -/
theorem subspaceAlignment_leftProjectedUpdate {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    {U_k : Matrix m κ ℝ} (hU : U_k.IsOrthonormalCols)
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) :
    subspaceAlignment U_k (leftProjectedUpdate U_k B A) = 0 := by
  rw [subspaceAlignment_def, colProjector_mul_leftProjectedUpdate hU]
  simp

end OneSidedProjection

/-! ### 3. Non-Preservation Counterexamples for One-Sided Projection -/

section OneSidedCounterexamples

/-- **Counterexample for the left-singular-vector slip (`arXiv:2510.13003v2`, Section 3.3, Eq.
(8))**:
For $W_0 = \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix}$ with top singular triple
$(u_1, \sigma_1, v_1) = (e_1, 2, e_2)$, we have $W_0 v_1 = \sigma_1 u_1$ and
$W_0^\top u_1 = \sigma_1 v_1$, whereas $W_0 u_1 = e_2 \neq 2 e_2 = \sigma_1 v_1$. -/
theorem one_sided_left_singular_vector_counterexample :
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then 1 else 0
    let u₁ : Fin 2 → ℝ := ![1, 0]
    let v₁ : Fin 2 → ℝ := ![0, 1]
    let σ₁ : ℝ := 2
    W₀ *ᵥ v₁ = σ₁ • u₁ ∧ W₀ᵀ *ᵥ u₁ = σ₁ • v₁ ∧ W₀ *ᵥ u₁ ≠ σ₁ • v₁ := by
  intro W₀ u₁ v₁ σ₁
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [W₀, u₁, v₁, σ₁, Matrix.mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [W₀, u₁, v₁, σ₁, Matrix.mulVec, dotProduct]
  · intro h
    have h1 := congrFun h 1
    simp [W₀, u₁, v₁, σ₁, Matrix.mulVec, dotProduct] at h1

/-- **Counterexample to singular triple preservation under one-sided left projection
(`arXiv:2510.13003v2`, Section 3.3, Eq. (8))**:
For $W_0 = \mathrm{diag}(2, 1)$ with top singular triple $(e_1, 2, e_1)$ and one-sided projected
update $\Delta W = (I - e_1 e_1^\top) B A$ with $B = (0, 3)^\top$ and $A = (1, 0)$, the updated
matrix $W' = W_0 + \Delta W = \begin{pmatrix} 2 & 0 \\ 3 & 1 \end{pmatrix}$ satisfies
$W' e_1 = (2, 3)^\top \neq 2 e_1$, so the top singular triple is not preserved. -/
theorem one_sided_projection_not_preserving_singular_triple :
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ (![1, 0] : Fin 2 → ℝ) i
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ (![0, 3] : Fin 2 → ℝ) i
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ (![1, 0] : Fin 2 → ℝ) j
    let u₁ : Fin 2 → ℝ := ![1, 0]
    let v₁ : Fin 2 → ℝ := ![1, 0]
    let σ₁ : ℝ := 2
    let W' : Matrix (Fin 2) (Fin 2) ℝ := W₀ + leftProjectedUpdate U₁ B A
    U₁.IsOrthonormalCols ∧
      W₀ *ᵥ v₁ = σ₁ • u₁ ∧ W₀ᵀ *ᵥ u₁ = σ₁ • v₁ ∧ W' *ᵥ v₁ ≠ σ₁ • u₁ := by
  intro W₀ U₁ B A u₁ v₁ σ₁ W'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i
    fin_cases j
    simp [U₁, Matrix.mul_apply, Function.swap]
  · ext i
    fin_cases i <;> simp [W₀, u₁, v₁, σ₁, Matrix.mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [W₀, u₁, v₁, σ₁, Matrix.mulVec, dotProduct]
  · intro h
    have h1 := congrFun h 1
    simp [W', W₀, leftProjectedUpdate_def, orthComplementProjector_def,
      U₁, B, A, u₁, v₁, σ₁, Matrix.mulVec, Matrix.mul_apply, dotProduct, Function.swap] at h1

end OneSidedCounterexamples

/-! ### 4. Top-k SVD Partition and Double-Sided OPLoRA (Proposition 2) -/

section TopKSVDPartition

variable {m n : ℕ}

/-- Leading $k$ left singular vectors $U_k \in \mathbb{R}^{m \times k}$ extracted from a thin
SVD of an $m \times n$ matrix ($k \le \min(m, n)$). -/
def topLeftSingularMatrix (D : Matrix.CompactSVD m n (min m n)) {k : ℕ} (hk : k ≤ min m n) :
    Matrix (Fin m) (Fin k) ℝ :=
  D.U.submatrix id (Fin.castLE hk)

/-- Leading $k$ right singular vectors $V_k \in \mathbb{R}^{n \times k}$ extracted from a thin
SVD of an $m \times n$ matrix ($k \le \min(m, n)$). -/
def topRightSingularMatrix (D : Matrix.CompactSVD m n (min m n)) {k : ℕ} (hk : k ≤ min m n) :
    Matrix (Fin n) (Fin k) ℝ :=
  D.V.submatrix id (Fin.castLE hk)

/-- Leading $k$ singular values $\sigma_1, \dots, \sigma_k$ extracted from a thin SVD. -/
def topSingularValues (D : Matrix.CompactSVD m n (min m n)) {k : ℕ} (hk : k ≤ min m n) :
    Fin k → ℝ :=
  fun i ↦ D.s (Fin.castLE hk i)

/-- Remaining $\min(m, n) - k$ left singular vectors $U_\perp$ from a thin SVD. -/
def remLeftSingularMatrix (D : Matrix.CompactSVD m n (min m n)) (k : ℕ) :
    Matrix (Fin m) (Fin (min m n - k)) ℝ :=
  D.U.submatrix id (fun i : Fin (min m n - k) ↦ ⟨k + i.1, by omega⟩)

/-- Remaining $\min(m, n) - k$ right singular vectors $V_\perp$ from a thin SVD. -/
def remRightSingularMatrix (D : Matrix.CompactSVD m n (min m n)) (k : ℕ) :
    Matrix (Fin n) (Fin (min m n - k)) ℝ :=
  D.V.submatrix id (fun i : Fin (min m n - k) ↦ ⟨k + i.1, by omega⟩)

/-- Remaining $\min(m, n) - k$ singular values $\Sigma_\perp$ from a thin SVD. -/
def remSingularValues (D : Matrix.CompactSVD m n (min m n)) (k : ℕ) :
    Fin (min m n - k) → ℝ :=
  fun i ↦ D.s ⟨k + i.1, by omega⟩

/-- Leading $k$ left singular vectors have orthonormal columns ($U_k^\top U_k = I_k$). -/
theorem isOrthonormalCols_topLeftSingularMatrix {D : Matrix.CompactSVD m n (min m n)}
    {W₀ : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD W₀)
    {k : ℕ} (hk : k ≤ min m n) :
    (topLeftSingularMatrix D hk).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  have hdot := hD.1.dotProduct_col_U (Fin.castLE hk i) (Fin.castLE hk j)
  simpa [topLeftSingularMatrix, Matrix.mul_apply, dotProduct, Matrix.one_apply,
    Fin.ext_iff] using hdot

/-- Leading $k$ right singular vectors have orthonormal columns ($V_k^\top V_k = I_k$). -/
theorem isOrthonormalCols_topRightSingularMatrix {D : Matrix.CompactSVD m n (min m n)}
    {W₀ : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD W₀)
    {k : ℕ} (hk : k ≤ min m n) :
    (topRightSingularMatrix D hk).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  have hdot := hD.1.dotProduct_col_V (Fin.castLE hk i) (Fin.castLE hk j)
  simpa [topRightSingularMatrix, Matrix.mul_apply, dotProduct, Matrix.one_apply,
    Fin.ext_iff] using hdot

/-- Mutual orthogonality $U_k^\top U_\perp = 0$ between top-$k$ and remainder left singular
vectors. -/
theorem transpose_topLeftSingularMatrix_mul_rem {D : Matrix.CompactSVD m n (min m n)}
    {W₀ : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD W₀)
    {k : ℕ} (hk : k ≤ min m n) :
    (topLeftSingularMatrix D hk)ᵀ * remLeftSingularMatrix D k = 0 := by
  ext i j
  have hne : (Fin.castLE hk i : Fin (min m n)) ≠ ⟨k + j.1, by omega⟩ := by
    intro heq
    have : i.1 = k + j.1 := congrArg Fin.val heq
    omega
  have hdot := hD.1.dotProduct_col_U (Fin.castLE hk i) ⟨k + j.1, by omega⟩
  simpa [topLeftSingularMatrix, remLeftSingularMatrix, Matrix.mul_apply, dotProduct, hne] using hdot

/-- Mutual orthogonality $V_k^\top V_\perp = 0$ between top-$k$ and remainder right singular
vectors. -/
theorem transpose_topRightSingularMatrix_mul_rem {D : Matrix.CompactSVD m n (min m n)}
    {W₀ : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD W₀)
    {k : ℕ} (hk : k ≤ min m n) :
    (topRightSingularMatrix D hk)ᵀ * remRightSingularMatrix D k = 0 := by
  ext i j
  have hne : (Fin.castLE hk i : Fin (min m n)) ≠ ⟨k + j.1, by omega⟩ := by
    intro heq
    have : i.1 = k + j.1 := congrArg Fin.val heq
    omega
  have hdot := hD.1.dotProduct_col_V (Fin.castLE hk i) ⟨k + j.1, by omega⟩
  simpa [topRightSingularMatrix, remRightSingularMatrix, Matrix.mul_apply, dotProduct, hne]
    using hdot

/-- Partitioned SVD expansion (`arXiv:2510.13003v2`, Section 3.3, Eq. (9)):
$W_0 = U_k \Sigma_k V_k^\top + U_\perp \Sigma_\perp V_\perp^\top$. -/
theorem eq_top_add_rem_of_isOrderedThinSVD {D : Matrix.CompactSVD m n (min m n)}
    {W₀ : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD W₀)
    {k : ℕ} (hk : k ≤ min m n) :
    W₀ =
      topLeftSingularMatrix D hk * Matrix.diagonal (topSingularValues D hk) *
        (topRightSingularMatrix D hk)ᵀ +
      remLeftSingularMatrix D k * Matrix.diagonal (remSingularValues D k) *
        (remRightSingularMatrix D k)ᵀ := by
  ext a b
  have hW : W₀ a b = ∑ idx : Fin (min m n), D.U a idx * D.s idx * D.V b idx := by
    rw [hD.1.2.2.2, D.eval_apply]
  rw [hW, Matrix.add_apply]
  have htop :
      (topLeftSingularMatrix D hk * Matrix.diagonal (topSingularValues D hk) *
        (topRightSingularMatrix D hk)ᵀ) a b =
      ∑ i : Fin k, D.U a (Fin.castLE hk i) * D.s (Fin.castLE hk i) * D.V b (Fin.castLE hk i) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal]
    rfl
  have hrem :
      (remLeftSingularMatrix D k * Matrix.diagonal (remSingularValues D k) *
        (remRightSingularMatrix D k)ᵀ) a b =
      ∑ i : Fin (min m n - k),
        D.U a ⟨k + i.1, by omega⟩ * D.s ⟨k + i.1, by omega⟩ * D.V b ⟨k + i.1, by omega⟩ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal]
    rfl
  rw [htop, hrem]
  let e : Fin k ⊕ Fin (min m n - k) ≃ Fin (min m n) :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  have hsplit := Fintype.sum_equiv e
    (fun s : Fin k ⊕ Fin (min m n - k) ↦ D.U a (e s) * D.s (e s) * D.V b (e s))
    (fun idx : Fin (min m n) ↦ D.U a idx * D.s idx * D.V b idx)
    (fun _ ↦ rfl)
  rw [← hsplit, Fintype.sum_sum_type]
  congr 1

/-- Top-$k$ right singular vector action $W_0 v_i = \sigma_i u_i$. -/
theorem mulVec_col_topRightSingularMatrix {D : Matrix.CompactSVD m n (min m n)}
    {W₀ : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD W₀)
    {k : ℕ} (hk : k ≤ min m n) (i : Fin k) :
    W₀ *ᵥ (fun j ↦ topRightSingularMatrix D hk j i) =
      topSingularValues D hk i • (fun j ↦ topLeftSingularMatrix D hk j i) :=
  hD.1.mulVec_col_V (Fin.castLE hk i)

/-- Top-$k$ left singular vector action $W_0^\top u_i = \sigma_i v_i$. -/
theorem transpose_mulVec_col_topLeftSingularMatrix {D : Matrix.CompactSVD m n (min m n)}
    {W₀ : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD W₀)
    {k : ℕ} (hk : k ≤ min m n) (i : Fin k) :
    W₀ᵀ *ᵥ (fun j ↦ topLeftSingularMatrix D hk j i) =
      topSingularValues D hk i • (fun j ↦ topRightSingularMatrix D hk j i) :=
  hD.1.transpose_mulVec_col_U (Fin.castLE hk i)

end TopKSVDPartition

section OPLoRA

/-- Double-sided Orthogonal Projection LoRA (OPLoRA) update
$\Delta W = P_L B A P_R = (I - U_k U_k^\top) B A (I - V_k V_k^\top)$. -/
def oploraUpdate {m n ρ κ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype ρ] [Fintype κ]
    (U_k : Matrix m κ ℝ) (V_k : Matrix n κ ℝ)
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) : Matrix m n ℝ :=
  orthComplementProjector U_k * B * A * orthComplementProjector V_k

/-- Definitional expansion of `oploraUpdate`. -/
theorem oploraUpdate_def {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ρ] [Fintype κ]
    (U_k : Matrix m κ ℝ) (V_k : Matrix n κ ℝ)
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) :
    oploraUpdate U_k V_k B A =
      orthComplementProjector U_k * B * A * orthComplementProjector V_k := rfl

/-- Scaled OPLoRA update $\frac{\alpha}{r} P_L B A P_R$. -/
noncomputable def oploraScaledUpdate {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ρ] [Fintype κ]
    (α : ℝ) (r : ℕ) (U_k : Matrix m κ ℝ) (V_k : Matrix n κ ℝ)
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) : Matrix m n ℝ :=
  (α / (r : ℝ)) • oploraUpdate U_k V_k B A

/-- Right annihilation $\Delta W V_k = P_L B A (P_R V_k) = 0$ (`arXiv:2510.13003v2`, Section
3.3, Eq. (14)). -/
theorem oploraUpdate_mul_right {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    (U_k : Matrix m κ ℝ) {V_k : Matrix n κ ℝ}
    (hV : V_k.IsOrthonormalCols) (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) :
    oploraUpdate U_k V_k B A * V_k = 0 := by
  calc
    oploraUpdate U_k V_k B A * V_k
        = (orthComplementProjector U_k * B * A) * (orthComplementProjector V_k * V_k) := by
            simp only [oploraUpdate_def, Matrix.mul_assoc]
    _ = 0 := by
          rw [orthComplementProjector_mul_self hV, Matrix.mul_zero]

/-- Left transpose annihilation $\Delta W^\top U_k = P_R A^\top B^\top (P_L U_k) = 0$
(`arXiv:2510.13003v2`, Section 3.3, Eq. (15)). -/
theorem oploraUpdate_transpose_mul_left {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    {U_k : Matrix m κ ℝ} (hU : U_k.IsOrthonormalCols)
    (V_k : Matrix n κ ℝ) (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) :
    (oploraUpdate U_k V_k B A)ᵀ * U_k = 0 := by
  calc
    (oploraUpdate U_k V_k B A)ᵀ * U_k
        = (orthComplementProjector V_k * Aᵀ * Bᵀ) * (orthComplementProjector U_k * U_k) := by
            simp only [oploraUpdate_def, Matrix.transpose_mul, orthComplementProjector_transpose,
              Matrix.mul_assoc]
    _ = 0 := by
          rw [orthComplementProjector_mul_self hU, Matrix.mul_zero]

/-- Column-wise right annihilation $\Delta W v_i = 0$ for each top-$k$ right singular vector
$v_i$. -/
theorem oploraUpdate_mulVec_col_right {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    (U_k : Matrix m κ ℝ) {V_k : Matrix n κ ℝ}
    (hV : V_k.IsOrthonormalCols) (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) (i : κ) :
    oploraUpdate U_k V_k B A *ᵥ (fun j ↦ V_k j i) = 0 := by
  ext a
  have h := congrFun (congrFun (oploraUpdate_mul_right U_k hV B A) a) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- Column-wise left transpose annihilation $\Delta W^\top u_i = 0$ for each top-$k$ left
singular vector $u_i$. -/
theorem oploraUpdate_transpose_mulVec_col_left {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    {U_k : Matrix m κ ℝ} (hU : U_k.IsOrthonormalCols)
    (V_k : Matrix n κ ℝ) (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) (i : κ) :
    (oploraUpdate U_k V_k B A)ᵀ *ᵥ (fun j ↦ U_k j i) = 0 := by
  ext a
  have h := congrFun (congrFun (oploraUpdate_transpose_mul_left hU V_k B A) a) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- **Proposition 2, Part 1 (`arXiv:2510.13003v2`, Section 3.3, Eqs. (11) & (16))**:
Under double-sided OPLoRA $\Delta W = P_L B A P_R$, $W' v_i = (W_0 + \Delta W) v_i = \sigma_i u_i$
for every $i \in \kappa$. -/
theorem oplora_preserves_right_singular_vector {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    {W₀ : Matrix m n ℝ} {U_k : Matrix m κ ℝ} {V_k : Matrix n κ ℝ} {σ : κ → ℝ}
    (hV : V_k.IsOrthonormalCols)
    (hsing : ∀ i, W₀ *ᵥ (fun j ↦ V_k j i) = σ i • (fun j ↦ U_k j i))
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) (i : κ) :
    (W₀ + oploraUpdate U_k V_k B A) *ᵥ (fun j ↦ V_k j i) = σ i • (fun j ↦ U_k j i) := by
  rw [Matrix.add_mulVec, oploraUpdate_mulVec_col_right U_k hV B A i, add_zero, hsing i]

/-- **Proposition 2, Part 2 (`arXiv:2510.13003v2`, Section 3.3, Eqs. (11) & (17))**:
Under double-sided OPLoRA $\Delta W = P_L B A P_R$, $(W')^\top u_i = \sigma_i v_i$ for every
$i \in \kappa$. -/
theorem oplora_preserves_left_singular_vector {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    {W₀ : Matrix m n ℝ} {U_k : Matrix m κ ℝ} {V_k : Matrix n κ ℝ} {σ : κ → ℝ}
    (hU : U_k.IsOrthonormalCols)
    (hsingT : ∀ i, W₀ᵀ *ᵥ (fun j ↦ U_k j i) = σ i • (fun j ↦ V_k j i))
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) (i : κ) :
    (W₀ + oploraUpdate U_k V_k B A)ᵀ *ᵥ (fun j ↦ U_k j i) = σ i • (fun j ↦ V_k j i) := by
  rw [Matrix.transpose_add, Matrix.add_mulVec,
    oploraUpdate_transpose_mulVec_col_left hU V_k B A i, add_zero, hsingT i]

/-- **Proposition 2, Part 3 (`arXiv:2510.13003v2`, Section 3.3, Eqs. (12) & (18))**:
Projected singular value block is invariant: $U_k^\top (W_0 + \Delta W) V_k = U_k^\top W_0 V_k$. -/
theorem oplora_preserves_projected_core {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    (W₀ : Matrix m n ℝ) (U_k : Matrix m κ ℝ) {V_k : Matrix n κ ℝ}
    (hV : V_k.IsOrthonormalCols) (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) :
    U_kᵀ * (W₀ + oploraUpdate U_k V_k B A) * V_k = U_kᵀ * W₀ * V_k := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc U_kᵀ (oploraUpdate U_k V_k B A) V_k,
    oploraUpdate_mul_right U_k hV B A, Matrix.mul_zero, add_zero]

/-- **Proposition 2, Matrix Equivalence (`arXiv:2510.13003v2`, Section 3.3, Eqs. (11)–(12))**:
When $W_0$ has top-$k$ singular triples $(U_k, \Sigma_k, V_k)$ ($W_0 V_k = U_k \Sigma_k$ and
$W_0^\top U_k = V_k \Sigma_k$), for $W' = W_0 + P_L B A P_R$ the matrix singular triple
equations $W' V_k = U_k \Sigma_k \wedge (W')^\top U_k = V_k \Sigma_k$ and the projected core
equation $U_k^\top W' V_k = \Sigma_k$ are equivalent (and both hold). -/
theorem oplora_preserves_singular_triples_iff {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    {W₀ : Matrix m n ℝ} {U_k : Matrix m κ ℝ} {V_k : Matrix n κ ℝ} {σ : κ → ℝ}
    (hU : U_k.IsOrthonormalCols) (hV : V_k.IsOrthonormalCols)
    (hWV : W₀ * V_k = U_k * Matrix.diagonal σ)
    (hWTU : W₀ᵀ * U_k = V_k * Matrix.diagonal σ)
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) :
    let W' := W₀ + oploraUpdate U_k V_k B A
    (W' * V_k = U_k * Matrix.diagonal σ ∧ W'ᵀ * U_k = V_k * Matrix.diagonal σ) ↔
      U_kᵀ * W' * V_k = Matrix.diagonal σ := by
  intro W'
  have hgramU : U_kᵀ * U_k = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have h1 : W' * V_k = U_k * Matrix.diagonal σ := by
    rw [Matrix.add_mul, oploraUpdate_mul_right U_k hV B A, add_zero, hWV]
  have h2 : W'ᵀ * U_k = V_k * Matrix.diagonal σ := by
    rw [Matrix.transpose_add, Matrix.add_mul,
      oploraUpdate_transpose_mul_left hU V_k B A, add_zero, hWTU]
  have h3 : U_kᵀ * W' * V_k = Matrix.diagonal σ := by
    rw [oplora_preserves_projected_core W₀ U_k hV B A, Matrix.mul_assoc, hWV, ← Matrix.mul_assoc,
      hgramU, Matrix.one_mul]
  exact ⟨fun _ ↦ h3, fun _ ↦ ⟨h1, h2⟩⟩

/-- **Complete Proposition 2 on an Ordered Thin SVD (`arXiv:2510.13003v2`, Section 3.3,
Proposition 2)**:
For any matrix $W_0 \in \mathbb{R}^{m \times n}$ with ordered thin SVD $D$, any $k \le \min(m, n)$,
and any low-rank factors $B \in \mathbb{R}^{m \times r}$, $A \in \mathbb{R}^{r \times n}$,
setting $W' = W_0 + P_L B A P_R$ preserves every top-$k$ singular triple
$(u_i, \sigma_i, v_i)$ as well as $U_k^\top W' V_k = \Sigma_k$. -/
theorem oplora_preserves_top_singular_triples_of_isOrderedThinSVD {m n r : ℕ}
    {W₀ : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.CompactSVD m n (min m n)}
    (hD : D.IsOrderedThinSVD W₀) {k : ℕ} (hk : k ≤ min m n)
    (B : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ) :
    let U_k := topLeftSingularMatrix D hk
    let V_k := topRightSingularMatrix D hk
    let σ := topSingularValues D hk
    let W' := W₀ + oploraUpdate U_k V_k B A
    (∀ i : Fin k, W' *ᵥ (fun j ↦ V_k j i) = σ i • (fun j ↦ U_k j i)) ∧
      (∀ i : Fin k, W'ᵀ *ᵥ (fun j ↦ U_k j i) = σ i • (fun j ↦ V_k j i)) ∧
      U_kᵀ * W' * V_k = Matrix.diagonal σ := by
  intro U_k V_k σ W'
  have hU := isOrthonormalCols_topLeftSingularMatrix hD hk
  have hV := isOrthonormalCols_topRightSingularMatrix hD hk
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact oplora_preserves_right_singular_vector hV
      (mulVec_col_topRightSingularMatrix hD hk) B A i
  · intro i
    exact oplora_preserves_left_singular_vector hU
      (transpose_mulVec_col_topLeftSingularMatrix hD hk) B A i
  · rw [oplora_preserves_projected_core W₀ U_k hV B A]
    have hWV : W₀ * V_k = U_k * Matrix.diagonal σ := by
      ext a i
      have hcol := congrFun (mulVec_col_topRightSingularMatrix hD hk i) a
      simpa [U_k, V_k, σ, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
        mul_comm] using hcol
    rw [Matrix.mul_assoc, hWV, ← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hU,
      Matrix.one_mul]

/-- Exact zero subspace interference (`arXiv:2510.13003v2`, Section 3.3, Eq. (19)):
$\rho_k(U_k, P_L B A P_R) = 0$. -/
theorem subspaceAlignment_oploraUpdate {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ρ] [Fintype κ] [DecidableEq κ]
    {U_k : Matrix m κ ℝ} (hU : U_k.IsOrthonormalCols)
    (V_k : Matrix n κ ℝ) (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) :
    subspaceAlignment U_k (oploraUpdate U_k V_k B A) = 0 := by
  have heq : oploraUpdate U_k V_k B A =
      leftProjectedUpdate U_k B (A * orthComplementProjector V_k) := by
    simp only [oploraUpdate_def, leftProjectedUpdate_def, Matrix.mul_assoc]
  rw [heq, subspaceAlignment_leftProjectedUpdate hU]

/-- Sequential low-rank forward evaluation (`arXiv:2510.13003v2`, Supplementary Section
*Computational Efficiency*): $(P_L B A P_R) x$ is evaluated without forming $m \times m$ or
$n \times n$ dense projectors via
$x_1 = x - V_k (V_k^\top x)$, $y = B (A x_1)$, and $(P_L B A P_R) x = y - U_k (U_k^\top y)$. -/
theorem oploraUpdate_mulVec_factored {m n ρ κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ρ] [Fintype κ]
    (U_k : Matrix m κ ℝ) (V_k : Matrix n κ ℝ)
    (B : Matrix m ρ ℝ) (A : Matrix ρ n ℝ) (x : n → ℝ) :
    let x₁ := x - V_k *ᵥ (V_kᵀ *ᵥ x)
    let y := B *ᵥ (A *ᵥ x₁)
    oploraUpdate U_k V_k B A *ᵥ x = y - U_k *ᵥ (U_kᵀ *ᵥ y) := by
  intro x₁ y
  have hx₁ : orthComplementProjector V_k *ᵥ x = x₁ := by
    rw [orthComplementProjector_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec]
  have hy : orthComplementProjector U_k *ᵥ (B *ᵥ ((A * orthComplementProjector V_k) *ᵥ x)) =
      y - U_k *ᵥ (U_kᵀ *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec x A (orthComplementProjector V_k), hx₁]
    change orthComplementProjector U_k *ᵥ y = y - U_k *ᵥ (U_kᵀ *ᵥ y)
    rw [orthComplementProjector_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec]
  simpa only [oploraUpdate_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using hy

end OPLoRA

end Papers.arxiv_2510_13003
