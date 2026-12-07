module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Haas-Heger and Jur van den Berg,
   "Square Root Gauss-Newton iLQR", arXiv:2609.21053 (v1), https://arxiv.org/abs/2609.21053v1.
   Original paper copyright (c) 2026 Maximilian Haas-Heger and Jur van den Berg, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2609_21053.BlockCholeskyQR
public import PaperLib.Analysis.Matrix.PosSemidefProjection

/-!
# General-Cost Square-Root iLQR and Riccati Equivalence

Formalization of Appendix A (`\label{sec:general}`, lines 498–527, Eqs. `(37)`–`(41)` and
`\label{eq:hessiancholesky}`) of Maximilian Haas-Heger and Jur van den Berg,
*Square Root Gauss-Newton iLQR* (`arXiv:2609.21053v1`), extending the square-root backward pass to
arbitrary twice-differentiable stage costs whose Hessian may be indefinite:

1. **Spectral positive-semidefinite cost-Hessian square root**: given a symmetric cost Hessian
   `H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ` with `hH : H.IsSymm`, `generalCostPsdFactor hH`
   forms $\sqrt{\max\{\Lambda, 0\}}\, P^T$ from its orthogonal eigendecomposition
   $H = P \Lambda P^T$. Its Gram matrix `(generalCostPsdFactor hH)ᵀ * generalCostPsdFactor hH`
   equals the spectral positive part of `H`, the unique nearest positive-semidefinite matrix to
   `H` in Frobenius norm (and equals `H` itself whenever `H.PosSemidef`).
2. **Stacked action-value Hessian matrix `M̃_t` and Q-less Cholesky extraction**: stacking
   `generalCostPsdFactor hH` above `UxxNext * horizFinBlocks B A` defines
   `generalCostStackedHessian`, whose Gram matrix reproduces the projected action-value Hessian
   blocks `generalCostQuu`, `generalCostQux`, and `generalCostQxx`. Applying `qlessUpperFactor`
   extracts $\tilde{U}$ with $\tilde{U}_{00} = \sqrt{Q_{\mathbf{uu}}}$, feedback gain
   $K_t = \tilde{U}_{00}^{-1} \tilde{U}_{01} = Q_{\mathbf{uu}}^{-1} Q_{\mathbf{ux}}$, and
   updated cost-to-go Hessian factor $\tilde{U}_{11}$ satisfying
   $\tilde{U}_{11}^T \tilde{U}_{11} = S_{\mathbf{xx}, t}$.
3. **Separated gradient and scalar propagation and full Riccati equivalence**: defining
   $\mathbf{q}_{\mathbf{u}}, \mathbf{q}_{\mathbf{x}}, q$ and propagating
   $\tilde{\mathbf{q}}_{\mathbf{u}} = \tilde{U}_{00}^{-T}\mathbf{q}_{\mathbf{u}}$,
   $\mathbf{k}_t = \tilde{U}_{00}^{-1}\tilde{\mathbf{q}}_{\mathbf{u}}$,
   $\mathbf{s}_{\mathbf{x}, t} = \mathbf{q}_{\mathbf{x}} -
   \tilde{U}_{01}^T \tilde{\mathbf{q}}_{\mathbf{u}}$,
   and $s_t = q - \tilde{\mathbf{q}}_{\mathbf{u}}^T \tilde{\mathbf{q}}_{\mathbf{u}}$ agrees
   identically with the full $(n + 1) \times (n + 1)$ augmented Riccati Schur-complement update.
4. **Non-degenerate indefinite cost-Hessian witness**: a concrete `Fin (1 + 1)` step with
   indefinite Hessian `diag(1, -2)` verifying PSD projection, Cholesky extraction, and exact
   Riccati equivalence.

## Main declarations

- `generalCostPsdFactor`, `generalCostPsdFactor_def`, `generalCostPsdFactor_apply`,
  `transpose_generalCostPsdFactor_mul_self`,
  `transpose_generalCostPsdFactor_mul_self_of_posSemidef`,
  `generalCost_frobenius_norm_sub_posSemidefPart_le`,
  `generalCost_frobenius_norm_sub_posSemidefPart_eq_iff`.
- `horizFinBlocks`, `horizFinBlocks_def`, `transpose_horizFinBlocks`, `mul_horizFinBlocks`,
  `transpose_horizFinBlocks_mul_mul_self`, `generalCostStackedHessian`,
  `generalCostStackedHessian_def`, `generalCostQuu`, `generalCostQux`, `generalCostQxx`,
  `transpose_generalCostStackedHessian_mul_self`,
  `transpose_generalCostStackedHessian_mul_self_fromFinBlocks`,
  `generalCost_qlessUpperFactor_block_schur`.
- `generalCostQu`, `generalCostQx`, `generalCostQVal`, `generalCostQTildeU`,
  `generalCostFeedforward`, `generalCostSx`, `generalCostSVal`, `augmentedCostToGo`,
  `standardAugmentedRiccatiStep`, `generalCost_sqrt_eq_riccati`,
  `generalCost_backwardStep_eq_riccati`.
- `exists_indefinite_generalCost_step_witness`.

## Source correspondence

In `source.tex` (`arXiv:2609.21053v1`), Appendix A
(`\label{sec:general}`, lines 498–527):
- Eqs. `(37)`–`(38)` (lines 500–508): `generalCostPsdFactor`,
  `transpose_generalCostPsdFactor_mul_self`,
  `transpose_generalCostPsdFactor_mul_self_of_posSemidef`,
  `generalCost_frobenius_norm_sub_posSemidefPart_le`,
  `generalCost_frobenius_norm_sub_posSemidefPart_eq_iff`, `horizFinBlocks`,
  `generalCostStackedHessian`, `transpose_generalCostStackedHessian_mul_self`,
  `transpose_generalCostStackedHessian_mul_self_fromFinBlocks`.
- Eq. `(39)` / `\label{eq:hessiancholesky}` (lines 510–514): `generalCostQuu`,
  `generalCostQux`, `generalCostQxx`, `generalCost_qlessUpperFactor_block_schur`.
- Eqs. `(40)`–`(41)` (lines 515–523): `generalCostQu`, `generalCostQx`, `generalCostQVal`,
  `generalCostQTildeU`, `generalCostFeedforward`, `generalCostSx`, `generalCostSVal`,
  `augmentedCostToGo`, `standardAugmentedRiccatiStep`, `generalCost_sqrt_eq_riccati`,
  `generalCost_backwardStep_eq_riccati`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_21053

open Matrix

/-! ### 1. Spectral Positive-Semidefinite Cost-Hessian Square Root -/

section CostHessianSquareRoot

/-- Spectral square-root factor $\sqrt{\max\{\Lambda, 0\}}\, P^T$ of a real symmetric cost
Hessian `H = P * diagonal hH'.eigenvalues * Pᵀ` of dimension `(m + n) × (m + n)`. -/
def generalCostPsdFactor {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  let hH' : H.IsHermitian := (conjTranspose_eq_transpose_of_trivial H).trans hH
  diagonal (fun i ↦ Real.sqrt (max (hH'.eigenvalues i) 0)) *
    (star (hH'.eigenvectorUnitary : Matrix (Fin (m + n)) (Fin (m + n)) ℝ))

/-- Definitional expansion of `generalCostPsdFactor`. -/
theorem generalCostPsdFactor_def {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm) :
    generalCostPsdFactor hH =
      let hH' : H.IsHermitian := (conjTranspose_eq_transpose_of_trivial H).trans hH
      diagonal (fun i ↦ Real.sqrt (max (hH'.eigenvalues i) 0)) *
        (star (hH'.eigenvectorUnitary : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) := by
  rw [generalCostPsdFactor]

/-- Entrywise evaluation of `generalCostPsdFactor`. -/
@[simp, grind =]
theorem generalCostPsdFactor_apply {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm) (i j : Fin (m + n)) :
    generalCostPsdFactor hH i j =
      let hH' : H.IsHermitian := (conjTranspose_eq_transpose_of_trivial H).trans hH
      Real.sqrt (max (hH'.eigenvalues i) 0) *
        (star (hH'.eigenvectorUnitary : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) i j := by
  simp [generalCostPsdFactor]

/-- **Gram identity for the spectral PSD cost factor**:
`(generalCostPsdFactor hH)ᵀ * generalCostPsdFactor hH` equals the spectral positive-semidefinite
part of `H`. -/
@[simp, grind =]
theorem transpose_generalCostPsdFactor_mul_self {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm) :
    (generalCostPsdFactor hH)ᵀ * generalCostPsdFactor hH =
      IsHermitian.posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH) := by
  let hH' : H.IsHermitian := (conjTranspose_eq_transpose_of_trivial H).trans hH
  let P : Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
    (hH'.eigenvectorUnitary : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
  let d : Fin (m + n) → ℝ := fun i ↦ Real.sqrt (max (hH'.eigenvalues i) 0)
  have hstarP : star P = Pᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hfac : generalCostPsdFactor hH = diagonal d * Pᵀ := by
    rw [generalCostPsdFactor_def]; dsimp only; rw [← hstarP]
  have hdiag_sq : diagonal d * diagonal d = diagonal (fun i ↦ max (hH'.eigenvalues i) 0) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (le_max_right _ _)
  rw [hfac, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal d), hdiag_sq, ← Matrix.mul_assoc P]
  change P * diagonal (fun i ↦ max (hH'.eigenvalues i) 0) * Pᵀ = hH'.posSemidefPart
  rw [hH'.posSemidefPart_eq_conjStarAlgAut, Unitary.conjStarAlgAut_apply]
  change P * diagonal (fun i ↦ max (hH'.eigenvalues i) 0) * Pᵀ = P * _ * star P
  rw [hstarP]
  rfl

/-- When `H` is already positive semidefinite,
`(generalCostPsdFactor hH)ᵀ * generalCostPsdFactor hH` recovers `H` exactly. -/
theorem transpose_generalCostPsdFactor_mul_self_of_posSemidef {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm) (hHpsd : H.PosSemidef) :
    (generalCostPsdFactor hH)ᵀ * generalCostPsdFactor hH = H := by
  rw [transpose_generalCostPsdFactor_mul_self]
  exact IsHermitian.posSemidefPart_eq_self_of_posSemidef hHpsd

section FrobeniusOptimality

open scoped Matrix.Norms.Frobenius

/-- **Higham best PSD approximation for the cost Hessian**: among all positive-semidefinite
matrices `B`, `(generalCostPsdFactor hH)ᵀ * generalCostPsdFactor hH` minimizes the Frobenius
distance `‖H - B‖`. -/
theorem generalCost_frobenius_norm_sub_posSemidefPart_le {m n : ℕ}
    {H B : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm) (hB : B.PosSemidef) :
    ‖H - (generalCostPsdFactor hH)ᵀ * generalCostPsdFactor hH‖ ≤ ‖H - B‖ := by
  rw [transpose_generalCostPsdFactor_mul_self]
  exact IsHermitian.frobenius_norm_sub_posSemidefPart_le
    ((conjTranspose_eq_transpose_of_trivial H).trans hH) hB

/-- **Uniqueness of the nearest PSD cost Hessian**: a positive-semidefinite matrix `B` achieves
the minimal Frobenius distance to `H` if and only if
`B = (generalCostPsdFactor hH)ᵀ * generalCostPsdFactor hH`. -/
theorem generalCost_frobenius_norm_sub_posSemidefPart_eq_iff {m n : ℕ}
    {H B : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm) (hB : B.PosSemidef) :
    ‖H - B‖ = ‖H - (generalCostPsdFactor hH)ᵀ * generalCostPsdFactor hH‖ ↔
      B = (generalCostPsdFactor hH)ᵀ * generalCostPsdFactor hH := by
  rw [transpose_generalCostPsdFactor_mul_self]
  exact IsHermitian.frobenius_norm_sub_posSemidefPart_eq_iff
    ((conjTranspose_eq_transpose_of_trivial H).trans hH) hB

end FrobeniusOptimality

end CostHessianSquareRoot

/-! ### 2. Stacked Action-Value Hessian `M̃_t` and Q-Less Cholesky Extraction -/

section StackedHessianAndCholesky

/-- Horizontal concatenation `[B  A] : Matrix (Fin n) (Fin (m + p)) ℝ` of two matrices with `n`
rows, preserving column order via `Fin.addCases`. -/
def horizFinBlocks {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin (m + p)) ℝ :=
  Matrix.of fun i c ↦ Fin.addCases (fun j ↦ B i j) (fun l ↦ A i l) c

/-- Definitional expansion of `horizFinBlocks`. -/
theorem horizFinBlocks_def {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin p) ℝ) :
    horizFinBlocks B A = Matrix.of fun i c ↦ Fin.addCases (fun j ↦ B i j) (fun l ↦ A i l) c := by
  rw [horizFinBlocks]

@[simp, grind =]
theorem horizFinBlocks_apply_castAdd {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin m) :
    horizFinBlocks B A i (Fin.castAdd p j) = B i j := by
  simp [horizFinBlocks]

@[simp, grind =]
theorem horizFinBlocks_apply_natAdd {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (l : Fin p) :
    horizFinBlocks B A i (Fin.natAdd m l) = A i l := by
  simp [horizFinBlocks]

/-- Transposing `[B  A]` stacks `Bᵀ` above `Aᵀ`. -/
@[simp, grind =]
theorem transpose_horizFinBlocks {n m p : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin p) ℝ) :
    (horizFinBlocks B A)ᵀ = stackFinRows Bᵀ Aᵀ := by
  ext c i
  refine Fin.addCases (fun j ↦ ?_) (fun l ↦ ?_) c <;> simp

/-- Left-multiplying `[B  A]` multiplies both column blocks. -/
@[simp, grind =]
theorem mul_horizFinBlocks {r n m p : ℕ} (M : Matrix (Fin r) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin p) ℝ) :
    M * horizFinBlocks B A = horizFinBlocks (M * B) (M * A) := by
  ext i c
  refine Fin.addCases (fun j ↦ ?_) (fun l ↦ ?_) c <;> simp [Matrix.mul_apply]

/-- Block quadratic form `[B  A]ᵀ * S * [B  A]` expanded into `fromFinBlocks`. -/
theorem transpose_horizFinBlocks_mul_mul_self {n m p : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin p) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    (horizFinBlocks B A)ᵀ * S * horizFinBlocks B A =
      fromFinBlocks (Bᵀ * S * B) (Bᵀ * S * A) (Aᵀ * S * B) (Aᵀ * S * A) := by
  ext r c
  refine Fin.addCases (fun j₁ ↦ ?_) (fun l₁ ↦ ?_) r <;>
    refine Fin.addCases (fun j₂ ↦ ?_) (fun l₂ ↦ ?_) c <;>
    simp [Matrix.mul_apply, Finset.sum_mul]

/-- Stacked square-root matrix `M̃_t` for general-cost iLQR, stacking `generalCostPsdFactor hH`
above `UxxNext * horizFinBlocks B A`. -/
def generalCostStackedHessian {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (UxxNext : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin ((m + n) + n)) (Fin (m + n)) ℝ :=
  stackFinRows (generalCostPsdFactor hH) (UxxNext * horizFinBlocks B A)

/-- Definitional expansion of `generalCostStackedHessian`. -/
theorem generalCostStackedHessian_def {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (UxxNext : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    generalCostStackedHessian hH UxxNext B A =
      stackFinRows (generalCostPsdFactor hH) (UxxNext * horizFinBlocks B A) := by
  rw [generalCostStackedHessian]

@[simp, grind =]
theorem generalCostStackedHessian_apply_castAdd {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (UxxNext : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin (m + n)) (j : Fin (m + n)) :
    generalCostStackedHessian hH UxxNext B A (Fin.castAdd n i) j =
      generalCostPsdFactor hH i j := by
  simp [generalCostStackedHessian]

@[simp, grind =]
theorem generalCostStackedHessian_apply_natAdd {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (UxxNext : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (j : Fin (m + n)) :
    generalCostStackedHessian hH UxxNext B A (Fin.natAdd (m + n) i) j =
      (UxxNext * horizFinBlocks B A) i j := by
  simp [generalCostStackedHessian]

/-- Control-control action-value Hessian block `Q_{uu} = H⁺_{uu} + Bᵀ S_{xx, t+1} B`. -/
def generalCostQuu {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (SxxNext : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  finBlock₀₀ (IsHermitian.posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH)) +
    Bᵀ * SxxNext * B

/-- Definitional expansion of `generalCostQuu`. -/
theorem generalCostQuu_def {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (SxxNext : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    generalCostQuu hH SxxNext B =
      finBlock₀₀ (IsHermitian.posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH)) +
        Bᵀ * SxxNext * B := by
  rw [generalCostQuu]

@[simp, grind =]
theorem generalCostQuu_apply {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (SxxNext : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (i j : Fin m) :
    generalCostQuu hH SxxNext B i j =
      (finBlock₀₀
          (IsHermitian.posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH)) +
        Bᵀ * SxxNext * B) i j := by
  rw [generalCostQuu_def]

/-- Control-state action-value Hessian block `Q_{ux} = H⁺_{ux} + Bᵀ S_{xx, t+1} A`. -/
def generalCostQux {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (SxxNext : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  finBlock₀₁ (IsHermitian.posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH)) +
    Bᵀ * SxxNext * A

/-- Definitional expansion of `generalCostQux`. -/
theorem generalCostQux_def {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (SxxNext : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    generalCostQux hH SxxNext B A =
      finBlock₀₁ (IsHermitian.posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH)) +
        Bᵀ * SxxNext * A := by
  rw [generalCostQux]

@[simp, grind =]
theorem generalCostQux_apply {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (SxxNext : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    generalCostQux hH SxxNext B A i j =
      (finBlock₀₁
          (IsHermitian.posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH)) +
        Bᵀ * SxxNext * A) i j := by
  rw [generalCostQux_def]

/-- State-state action-value Hessian block `Q_{xx} = H⁺_{xx} + Aᵀ S_{xx, t+1} A`. -/
def generalCostQxx {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (SxxNext : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  finBlock₁₁ (IsHermitian.posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH)) +
    Aᵀ * SxxNext * A

/-- Definitional expansion of `generalCostQxx`. -/
theorem generalCostQxx_def {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (SxxNext : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    generalCostQxx hH SxxNext A =
      finBlock₁₁ (IsHermitian.posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH)) +
        Aᵀ * SxxNext * A := by
  rw [generalCostQxx]

@[simp, grind =]
theorem generalCostQxx_apply {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (SxxNext : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    generalCostQxx hH SxxNext A i j =
      (finBlock₁₁
          (IsHermitian.posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH)) +
        Aᵀ * SxxNext * A) i j := by
  rw [generalCostQxx_def]

/-- **Gram identity for `generalCostStackedHessian`**:
`M̃_tᵀ * M̃_t` equals the spectral positive-semidefinite part of `H` plus
`[B  A]ᵀ * (UxxNextᵀ * UxxNext) * [B  A]`. -/
theorem transpose_generalCostStackedHessian_mul_self {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (UxxNext : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (generalCostStackedHessian hH UxxNext B A)ᵀ *
      generalCostStackedHessian hH UxxNext B A =
      IsHermitian.posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH) +
        (horizFinBlocks B A)ᵀ * (UxxNextᵀ * UxxNext) * horizFinBlocks B A := by
  rw [generalCostStackedHessian_def, transpose_stackFinRows_mul_self,
    transpose_generalCostPsdFactor_mul_self]
  congr 1
  simp only [transpose_mul, Matrix.mul_assoc]

/-- **Block-matrix Gram identity for `generalCostStackedHessian`**:
`M̃_tᵀ * M̃_t = fromFinBlocks Quu Qux Quxᵀ Qxx`. -/
theorem transpose_generalCostStackedHessian_mul_self_fromFinBlocks {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (UxxNext : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (generalCostStackedHessian hH UxxNext B A)ᵀ *
      generalCostStackedHessian hH UxxNext B A =
      fromFinBlocks
        (generalCostQuu hH (UxxNextᵀ * UxxNext) B)
        (generalCostQux hH (UxxNextᵀ * UxxNext) B A)
        (generalCostQux hH (UxxNextᵀ * UxxNext) B A)ᵀ
        (generalCostQxx hH (UxxNextᵀ * UxxNext) A) := by
  let hH' : H.IsHermitian := (conjTranspose_eq_transpose_of_trivial H).trans hH
  rw [transpose_generalCostStackedHessian_mul_self, transpose_horizFinBlocks_mul_mul_self]
  have h10 : finBlock₁₀ hH'.posSemidefPart = (finBlock₀₁ hH'.posSemidefPart)ᵀ := by
    ext i j
    have hsym : hH'.posSemidefPart (Fin.natAdd m i) (Fin.castAdd n j) =
        hH'.posSemidefPart (Fin.castAdd n j) (Fin.natAdd m i) := by
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_apply] using
        (congrFun (congrFun hH'.isHermitian_posSemidefPart.eq (Fin.natAdd m i))
          (Fin.castAdd n j)).symm
    simpa using hsym
  have hS10 : Aᵀ * (UxxNextᵀ * UxxNext) * B = (Bᵀ * (UxxNextᵀ * UxxNext) * A)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  conv_lhs => rw [← fromFinBlocks_finBlocks hH'.posSemidefPart]
  rw [fromFinBlocks_add, h10, hS10, ← transpose_add, generalCostQuu_def, generalCostQux_def,
    generalCostQxx_def]

/-- **Q-less Cholesky extraction from `generalCostStackedHessian`**: when
`Quu = generalCostQuu hH (UxxNextᵀ * UxxNext) B` is positive definite, `Ũ = qlessUpperFactor M̃_t`
recovers `finBlock₀₀ Ũ = PosDef.upperCholesky hQuu`, the state-feedback gain
`(finBlock₀₀ Ũ)⁻¹ * finBlock₀₁ Ũ = Quu⁻¹ * Qux`, and a nonnegative-diagonal upper-triangular
square-root factor `finBlock₁₁ Ũ` of the Riccati Schur complement `Qxx - Quxᵀ * Quu⁻¹ * Qux`. -/
theorem generalCost_qlessUpperFactor_block_schur {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (UxxNext : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hQuu : (generalCostQuu hH (UxxNextᵀ * UxxNext) B).PosDef) :
    let U := qlessUpperFactor (generalCostStackedHessian hH UxxNext B A)
    let Quu := generalCostQuu hH (UxxNextᵀ * UxxNext) B
    let Qux := generalCostQux hH (UxxNextᵀ * UxxNext) B A
    let Qxx := generalCostQxx hH (UxxNextᵀ * UxxNext) A
    finBlock₁₀ U = 0 ∧
      finBlock₀₀ U = PosDef.upperCholesky hQuu ∧
      IsPosDiagUpperTriangular (finBlock₀₀ U) ∧
      IsUnit (finBlock₀₀ U) ∧
      finBlock₀₁ U = PosDef.upperCholesky hQuu * (Quu⁻¹ * Qux) ∧
      (finBlock₀₀ U)⁻¹ * finBlock₀₁ U = Quu⁻¹ * Qux ∧
      IsNonnegDiagUpperTriangular (finBlock₁₁ U) ∧
      (finBlock₁₁ U)ᵀ * finBlock₁₁ U = Qxx - Quxᵀ * Quu⁻¹ * Qux :=
  qlessUpperFactor_block_schur hQuu
    (transpose_generalCostStackedHessian_mul_self_fromFinBlocks hH UxxNext B A)

end StackedHessianAndCholesky

/-! ### 3. Separated Gradient & Scalar Propagation and Riccati Equivalence -/

section GradientScalarPropagationAndEquivalence

/-- Action-value control gradient `q_u = Bᵀ s_{x, t+1} + c_u`. -/
def generalCostQu {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (sxNext : Fin n → ℝ) (cu : Fin m → ℝ) : Fin m → ℝ :=
  Bᵀ *ᵥ sxNext + cu

/-- Definitional expansion of `generalCostQu`. -/
theorem generalCostQu_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (sxNext : Fin n → ℝ) (cu : Fin m → ℝ) :
    generalCostQu B sxNext cu = Bᵀ *ᵥ sxNext + cu := by
  rw [generalCostQu]

@[simp, grind =]
theorem generalCostQu_apply {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (sxNext : Fin n → ℝ) (cu : Fin m → ℝ) (i : Fin m) :
    generalCostQu B sxNext cu i = (Bᵀ *ᵥ sxNext + cu) i := by
  rw [generalCostQu_def]

/-- Action-value state gradient `q_x = Aᵀ s_{x, t+1} + c_x`. -/
def generalCostQx {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (sxNext : Fin n → ℝ) (cx : Fin n → ℝ) : Fin n → ℝ :=
  Aᵀ *ᵥ sxNext + cx

/-- Definitional expansion of `generalCostQx`. -/
theorem generalCostQx_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (sxNext : Fin n → ℝ) (cx : Fin n → ℝ) :
    generalCostQx A sxNext cx = Aᵀ *ᵥ sxNext + cx := by
  rw [generalCostQx]

@[simp, grind =]
theorem generalCostQx_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (sxNext : Fin n → ℝ) (cx : Fin n → ℝ) (i : Fin n) :
    generalCostQx A sxNext cx i = (Aᵀ *ᵥ sxNext + cx) i := by
  rw [generalCostQx_def]

/-- Action-value constant term `q = s_{t+1} + c`. -/
def generalCostQVal (sNext cVal : ℝ) : ℝ :=
  sNext + cVal

/-- Definitional expansion of `generalCostQVal`. -/
theorem generalCostQVal_def (sNext cVal : ℝ) :
    generalCostQVal sNext cVal = sNext + cVal := by
  rw [generalCostQVal]

/-- Transformed control gradient `q̃_u = Ũ₀₀⁻ᵀ q_u`. -/
def generalCostQTildeU {m : ℕ} (U₀₀ : Matrix (Fin m) (Fin m) ℝ) (qu : Fin m → ℝ) : Fin m → ℝ :=
  (U₀₀ᵀ)⁻¹ *ᵥ qu

/-- Definitional expansion of `generalCostQTildeU`. -/
theorem generalCostQTildeU_def {m : ℕ} (U₀₀ : Matrix (Fin m) (Fin m) ℝ) (qu : Fin m → ℝ) :
    generalCostQTildeU U₀₀ qu = (U₀₀ᵀ)⁻¹ *ᵥ qu := by
  rw [generalCostQTildeU]

@[simp, grind =]
theorem generalCostQTildeU_apply {m : ℕ} (U₀₀ : Matrix (Fin m) (Fin m) ℝ)
    (qu : Fin m → ℝ) (i : Fin m) :
    generalCostQTildeU U₀₀ qu i = ((U₀₀ᵀ)⁻¹ *ᵥ qu) i := by
  rw [generalCostQTildeU_def]

/-- Feedforward term `k_t = Ũ₀₀⁻¹ q̃_u = Ũ₀₀⁻¹ (Ũ₀₀⁻ᵀ q_u)`. -/
def generalCostFeedforward {m : ℕ} (U₀₀ : Matrix (Fin m) (Fin m) ℝ) (qu : Fin m → ℝ) : Fin m → ℝ :=
  U₀₀⁻¹ *ᵥ generalCostQTildeU U₀₀ qu

/-- Definitional expansion of `generalCostFeedforward`. -/
theorem generalCostFeedforward_def {m : ℕ} (U₀₀ : Matrix (Fin m) (Fin m) ℝ) (qu : Fin m → ℝ) :
    generalCostFeedforward U₀₀ qu = U₀₀⁻¹ *ᵥ generalCostQTildeU U₀₀ qu := by
  rw [generalCostFeedforward]

@[simp, grind =]
theorem generalCostFeedforward_apply {m : ℕ} (U₀₀ : Matrix (Fin m) (Fin m) ℝ)
    (qu : Fin m → ℝ) (i : Fin m) :
    generalCostFeedforward U₀₀ qu i = (U₀₀⁻¹ *ᵥ generalCostQTildeU U₀₀ qu) i := by
  rw [generalCostFeedforward_def]

/-- Updated cost-to-go gradient `s_{x, t} = q_x - Ũ₀₁ᵀ q̃_u`. -/
def generalCostSx {m n : ℕ} (U₀₀ : Matrix (Fin m) (Fin m) ℝ) (U₀₁ : Matrix (Fin m) (Fin n) ℝ)
    (qx : Fin n → ℝ) (qu : Fin m → ℝ) : Fin n → ℝ :=
  qx - U₀₁ᵀ *ᵥ generalCostQTildeU U₀₀ qu

/-- Definitional expansion of `generalCostSx`. -/
theorem generalCostSx_def {m n : ℕ} (U₀₀ : Matrix (Fin m) (Fin m) ℝ)
    (U₀₁ : Matrix (Fin m) (Fin n) ℝ) (qx : Fin n → ℝ) (qu : Fin m → ℝ) :
    generalCostSx U₀₀ U₀₁ qx qu = qx - U₀₁ᵀ *ᵥ generalCostQTildeU U₀₀ qu := by
  rw [generalCostSx]

@[simp, grind =]
theorem generalCostSx_apply {m n : ℕ} (U₀₀ : Matrix (Fin m) (Fin m) ℝ)
    (U₀₁ : Matrix (Fin m) (Fin n) ℝ) (qx : Fin n → ℝ) (qu : Fin m → ℝ) (i : Fin n) :
    generalCostSx U₀₀ U₀₁ qx qu i = (qx - U₀₁ᵀ *ᵥ generalCostQTildeU U₀₀ qu) i := by
  rw [generalCostSx_def]

/-- Updated cost-to-go scalar term `s_t = q - q̃_uᵀ q̃_u`. -/
def generalCostSVal {m : ℕ} (U₀₀ : Matrix (Fin m) (Fin m) ℝ) (qVal : ℝ) (qu : Fin m → ℝ) : ℝ :=
  qVal - dotProduct (generalCostQTildeU U₀₀ qu) (generalCostQTildeU U₀₀ qu)

/-- Definitional expansion of `generalCostSVal`. -/
theorem generalCostSVal_def {m : ℕ} (U₀₀ : Matrix (Fin m) (Fin m) ℝ) (qVal : ℝ) (qu : Fin m → ℝ) :
    generalCostSVal U₀₀ qVal qu =
      qVal - dotProduct (generalCostQTildeU U₀₀ qu) (generalCostQTildeU U₀₀ qu) := by
  rw [generalCostSVal]

/-- Assemble an `(n + 1) × (n + 1)` augmented quadratic cost-to-go or action-value block
`fromFinBlocks Sxx sx sxᵀ sVal`. -/
def augmentedCostToGo {n : ℕ} (Sxx : Matrix (Fin n) (Fin n) ℝ)
    (sx : Fin n → ℝ) (sVal : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fromFinBlocks Sxx (replicateCol (Fin 1) sx)
    (replicateRow (Fin 1) sx) (Matrix.of fun _ _ ↦ sVal)

/-- Definitional expansion of `augmentedCostToGo`. -/
theorem augmentedCostToGo_def {n : ℕ} (Sxx : Matrix (Fin n) (Fin n) ℝ)
    (sx : Fin n → ℝ) (sVal : ℝ) :
    augmentedCostToGo Sxx sx sVal =
      fromFinBlocks Sxx (replicateCol (Fin 1) sx)
        (replicateRow (Fin 1) sx) (Matrix.of fun _ _ ↦ sVal) := by
  rw [augmentedCostToGo]

@[simp, grind =]
theorem augmentedCostToGo_apply {n : ℕ} (Sxx : Matrix (Fin n) (Fin n) ℝ)
    (sx : Fin n → ℝ) (sVal : ℝ) (i j : Fin (n + 1)) :
    augmentedCostToGo Sxx sx sVal i j =
      fromFinBlocks Sxx (replicateCol (Fin 1) sx)
        (replicateRow (Fin 1) sx) (Matrix.of fun _ _ ↦ sVal) i j := by
  rw [augmentedCostToGo_def]

/-- Standard `(n + 1) × (n + 1)` augmented Riccati Schur-complement update
`[[Qxx, qx], [qxᵀ, qVal]] - [Kt, kt]ᵀ Quu [Kt, kt]` with `Kt = Quu⁻¹ Qux` and `kt = Quu⁻¹ q_u`. -/
def standardAugmentedRiccatiStep {m n : ℕ}
    (Quu : Matrix (Fin m) (Fin m) ℝ) (Qux : Matrix (Fin m) (Fin n) ℝ)
    (Qxx : Matrix (Fin n) (Fin n) ℝ)
    (qu : Fin m → ℝ) (qx : Fin n → ℝ) (qVal : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let L := horizFinBlocks (Quu⁻¹ * Qux) (replicateCol (Fin 1) (Quu⁻¹ *ᵥ qu))
  augmentedCostToGo Qxx qx qVal - Lᵀ * Quu * L

/-- Definitional expansion of `standardAugmentedRiccatiStep`. -/
theorem standardAugmentedRiccatiStep_def {m n : ℕ}
    (Quu : Matrix (Fin m) (Fin m) ℝ) (Qux : Matrix (Fin m) (Fin n) ℝ)
    (Qxx : Matrix (Fin n) (Fin n) ℝ)
    (qu : Fin m → ℝ) (qx : Fin n → ℝ) (qVal : ℝ) :
    standardAugmentedRiccatiStep Quu Qux Qxx qu qx qVal =
      let L := horizFinBlocks (Quu⁻¹ * Qux) (replicateCol (Fin 1) (Quu⁻¹ *ᵥ qu))
      augmentedCostToGo Qxx qx qVal - Lᵀ * Quu * L := by
  rw [standardAugmentedRiccatiStep]

@[simp, grind =]
theorem standardAugmentedRiccatiStep_apply {m n : ℕ}
    (Quu : Matrix (Fin m) (Fin m) ℝ) (Qux : Matrix (Fin m) (Fin n) ℝ)
    (Qxx : Matrix (Fin n) (Fin n) ℝ)
    (qu : Fin m → ℝ) (qx : Fin n → ℝ) (qVal : ℝ) (i j : Fin (n + 1)) :
    standardAugmentedRiccatiStep Quu Qux Qxx qu qx qVal i j =
      (augmentedCostToGo Qxx qx qVal -
        (horizFinBlocks (Quu⁻¹ * Qux) (replicateCol (Fin 1) (Quu⁻¹ *ᵥ qu)))ᵀ *
          Quu * horizFinBlocks (Quu⁻¹ * Qux) (replicateCol (Fin 1) (Quu⁻¹ *ᵥ qu))) i j := by
  rw [standardAugmentedRiccatiStep_def]

/-- **General-Cost Square-Root Equivalence Theorem**: given a positive-definite control Hessian
`Quu` and factor blocks `U₀₀`, `U₀₁`, `U₁₁` satisfying `U₀₀ᵀ * U₀₀ = Quu`,
`U₀₀⁻¹ * U₀₁ = Quu⁻¹ * Qux`, and `U₁₁ᵀ * U₁₁ = Qxx - Quxᵀ * Quu⁻¹ * Qux`, the square-root
separated updates recover the exact Riccati feedforward gain, cost-to-go gradient, cost-to-go
scalar, and full `(n + 1) × (n + 1)` augmented Riccati matrix `standardAugmentedRiccatiStep`. -/
theorem generalCost_sqrt_eq_riccati {m n : ℕ}
    {Quu : Matrix (Fin m) (Fin m) ℝ} {Qux : Matrix (Fin m) (Fin n) ℝ}
    {Qxx : Matrix (Fin n) (Fin n) ℝ}
    {U₀₀ : Matrix (Fin m) (Fin m) ℝ} {U₀₁ : Matrix (Fin m) (Fin n) ℝ}
    {U₁₁ : Matrix (Fin n) (Fin n) ℝ}
    (hQuu : Quu.PosDef)
    (h00 : U₀₀ᵀ * U₀₀ = Quu)
    (h01 : U₀₀⁻¹ * U₀₁ = Quu⁻¹ * Qux)
    (h11 : U₁₁ᵀ * U₁₁ = Qxx - Quxᵀ * Quu⁻¹ * Qux)
    (qu : Fin m → ℝ) (qx : Fin n → ℝ) (qVal : ℝ) :
    generalCostFeedforward U₀₀ qu = Quu⁻¹ *ᵥ qu ∧
      generalCostSx U₀₀ U₀₁ qx qu = qx - Quxᵀ *ᵥ (Quu⁻¹ *ᵥ qu) ∧
      generalCostSVal U₀₀ qVal qu = qVal - dotProduct qu (Quu⁻¹ *ᵥ qu) ∧
      augmentedCostToGo (U₁₁ᵀ * U₁₁)
          (generalCostSx U₀₀ U₀₁ qx qu) (generalCostSVal U₀₀ qVal qu) =
        standardAugmentedRiccatiStep Quu Qux Qxx qu qx qVal := by
  have hU₀₀_unit : IsUnit U₀₀ := PosDef.isUnit_of_transpose_mul_self_eq hQuu h00
  have hU₀₀_det : IsUnit U₀₀.det := U₀₀.isUnit_iff_isUnit_det.mp hU₀₀_unit
  have hU₀₀T_det : IsUnit U₀₀ᵀ.det := by rwa [det_transpose]
  have hQuu_det : IsUnit Quu.det := Quu.isUnit_iff_isUnit_det.mp hQuu.isUnit
  have hQuu_symm : Quuᵀ = Quu := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hQuu.isHermitian.eq
  have hQuu_inv_symm : (Quu⁻¹)ᵀ = Quu⁻¹ := by
    rw [transpose_nonsing_inv, hQuu_symm]
  have hinv_prod : U₀₀⁻¹ * (U₀₀ᵀ)⁻¹ = Quu⁻¹ := by
    have hmul : Quu * (U₀₀⁻¹ * (U₀₀ᵀ)⁻¹) = 1 := by
      calc Quu * (U₀₀⁻¹ * (U₀₀ᵀ)⁻¹)
          = U₀₀ᵀ * (U₀₀ * U₀₀⁻¹) * (U₀₀ᵀ)⁻¹ := by
            rw [← h00]; simp only [Matrix.mul_assoc]
        _ = U₀₀ᵀ * (U₀₀ᵀ)⁻¹ := by rw [mul_nonsing_inv U₀₀ hU₀₀_det, Matrix.mul_one]
        _ = 1 := mul_nonsing_inv U₀₀ᵀ hU₀₀T_det
    calc U₀₀⁻¹ * (U₀₀ᵀ)⁻¹ = (Quu⁻¹ * Quu) * (U₀₀⁻¹ * (U₀₀ᵀ)⁻¹) := by
          rw [nonsing_inv_mul Quu hQuu_det, Matrix.one_mul]
      _ = Quu⁻¹ * (Quu * (U₀₀⁻¹ * (U₀₀ᵀ)⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = Quu⁻¹ := by rw [hmul, Matrix.mul_one]
  have hkt : generalCostFeedforward U₀₀ qu = Quu⁻¹ *ᵥ qu := by
    rw [generalCostFeedforward_def, generalCostQTildeU_def, mulVec_mulVec, hinv_prod]
  have hU₀₁ : U₀₁ = U₀₀ * (Quu⁻¹ * Qux) := by
    rw [← h01, ← Matrix.mul_assoc, mul_nonsing_inv U₀₀ hU₀₀_det, Matrix.one_mul]
  have hU₀₁T_inv : U₀₁ᵀ * (U₀₀ᵀ)⁻¹ = Quxᵀ * Quu⁻¹ := by
    calc U₀₁ᵀ * (U₀₀ᵀ)⁻¹
        = Quxᵀ * (Quu⁻¹)ᵀ * (U₀₀ᵀ * (U₀₀ᵀ)⁻¹) := by
          rw [hU₀₁]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = Quxᵀ * Quu⁻¹ := by
          rw [hQuu_inv_symm, mul_nonsing_inv U₀₀ᵀ hU₀₀T_det, Matrix.mul_one]
  have hsx : generalCostSx U₀₀ U₀₁ qx qu = qx - Quxᵀ *ᵥ (Quu⁻¹ *ᵥ qu) := by
    rw [generalCostSx_def, generalCostQTildeU_def, mulVec_mulVec, hU₀₁T_inv, mulVec_mulVec]
  have hsVal : generalCostSVal U₀₀ qVal qu = qVal - dotProduct qu (Quu⁻¹ *ᵥ qu) := by
    rw [generalCostSVal_def, generalCostQTildeU_def]
    have hdot : dotProduct ((U₀₀ᵀ)⁻¹ *ᵥ qu) ((U₀₀ᵀ)⁻¹ *ᵥ qu) =
        dotProduct qu (Quu⁻¹ *ᵥ qu) := by
      calc dotProduct ((U₀₀ᵀ)⁻¹ *ᵥ qu) ((U₀₀ᵀ)⁻¹ *ᵥ qu)
          = dotProduct (((U₀₀ᵀ)⁻¹ *ᵥ qu) ᵥ* (U₀₀ᵀ)⁻¹) qu := dotProduct_mulVec _ _ _
        _ = dotProduct (((U₀₀ᵀ)⁻¹)ᵀ *ᵥ ((U₀₀ᵀ)⁻¹ *ᵥ qu)) qu := by rw [mulVec_transpose]
        _ = dotProduct ((U₀₀⁻¹ * (U₀₀ᵀ)⁻¹) *ᵥ qu) qu := by
            rw [transpose_nonsing_inv, transpose_transpose, mulVec_mulVec]
        _ = dotProduct qu (Quu⁻¹ *ᵥ qu) := by rw [hinv_prod, dotProduct_comm]
    rw [hdot]
  have haug :
      augmentedCostToGo (U₁₁ᵀ * U₁₁)
          (generalCostSx U₀₀ U₀₁ qx qu) (generalCostSVal U₀₀ qVal qu) =
        standardAugmentedRiccatiStep Quu Qux Qxx qu qx qVal := by
    rw [h11, hsx, hsVal, standardAugmentedRiccatiStep_def]
    dsimp only
    rw [transpose_horizFinBlocks_mul_mul_self, augmentedCostToGo_def, augmentedCostToGo_def,
      fromFinBlocks_sub]
    have hL00 : (Quu⁻¹ * Qux)ᵀ * Quu * (Quu⁻¹ * Qux) = Quxᵀ * Quu⁻¹ * Qux := by
      calc (Quu⁻¹ * Qux)ᵀ * Quu * (Quu⁻¹ * Qux)
          = Quxᵀ * (Quu⁻¹)ᵀ * (Quu * Quu⁻¹) * Qux := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = Quxᵀ * Quu⁻¹ * Qux := by
            rw [hQuu_inv_symm, mul_nonsing_inv Quu hQuu_det, Matrix.mul_one]
    have hL01 : (Quu⁻¹ * Qux)ᵀ * Quu * replicateCol (Fin 1) (Quu⁻¹ *ᵥ qu) =
        replicateCol (Fin 1) (Quxᵀ *ᵥ (Quu⁻¹ *ᵥ qu)) := by
      have hmul : (Quu⁻¹ * Qux)ᵀ * Quu = Quxᵀ := by
        calc (Quu⁻¹ * Qux)ᵀ * Quu
            = Quxᵀ * ((Quu⁻¹)ᵀ * Quu) := by simp only [transpose_mul, Matrix.mul_assoc]
          _ = Quxᵀ := by rw [hQuu_inv_symm, nonsing_inv_mul Quu hQuu_det, Matrix.mul_one]
      rw [hmul]
      ext i _
      simp only [Matrix.mul_apply, replicateCol_apply, mulVec, dotProduct]
    have hL10 : (replicateCol (Fin 1) (Quu⁻¹ *ᵥ qu))ᵀ * Quu * (Quu⁻¹ * Qux) =
        replicateRow (Fin 1) (Quxᵀ *ᵥ (Quu⁻¹ *ᵥ qu)) := by
      have hmul : Quu * (Quu⁻¹ * Qux) = Qux := by
        rw [← Matrix.mul_assoc, mul_nonsing_inv Quu hQuu_det, Matrix.one_mul]
      rw [Matrix.mul_assoc, hmul]
      ext _ j
      simp only [Matrix.mul_apply, transpose_apply, replicateCol_apply, replicateRow_apply,
        mulVec, dotProduct, mul_comm]
    have hL11 : (replicateCol (Fin 1) (Quu⁻¹ *ᵥ qu))ᵀ * Quu *
        replicateCol (Fin 1) (Quu⁻¹ *ᵥ qu) =
        Matrix.of fun _ _ ↦ dotProduct qu (Quu⁻¹ *ᵥ qu) := by
      have hmul : Quu * replicateCol (Fin 1) (Quu⁻¹ *ᵥ qu) = replicateCol (Fin 1) qu := by
        ext i _
        have hi : (Quu *ᵥ (Quu⁻¹ *ᵥ qu)) i = qu i := by
          rw [mulVec_mulVec, mul_nonsing_inv Quu hQuu_det, one_mulVec]
        simpa [Matrix.mul_apply, mulVec, dotProduct] using hi
      rw [Matrix.mul_assoc, hmul]
      ext _ _
      simp [Matrix.mul_apply, dotProduct, mul_comm]
    have hcol_sub : replicateCol (Fin 1) qx - replicateCol (Fin 1) (Quxᵀ *ᵥ (Quu⁻¹ *ᵥ qu)) =
        replicateCol (Fin 1) (qx - Quxᵀ *ᵥ (Quu⁻¹ *ᵥ qu)) := by
      ext i _; simp
    have hrow_sub : replicateRow (Fin 1) qx - replicateRow (Fin 1) (Quxᵀ *ᵥ (Quu⁻¹ *ᵥ qu)) =
        replicateRow (Fin 1) (qx - Quxᵀ *ᵥ (Quu⁻¹ *ᵥ qu)) := by
      ext _ j; simp
    have hval_sub : (Matrix.of fun (_ _ : Fin 1) ↦ qVal) -
        (Matrix.of fun (_ _ : Fin 1) ↦ dotProduct qu (Quu⁻¹ *ᵥ qu)) =
        Matrix.of fun _ _ ↦ qVal - dotProduct qu (Quu⁻¹ *ᵥ qu) := by
      ext _ _; simp
    rw [hL00, hL01, hL10, hL11, hcol_sub, hrow_sub, hval_sub]
  exact ⟨hkt, hsx, hsVal, haug⟩

/-- **End-to-end one-step general-cost square-root backward pass**: starting from a symmetric cost
Hessian `H` (`hH : H.IsSymm`), cost gradient `(cu, cx)`, scalar `cVal`, next-step square-root
factor `UxxNext`, gradient `sxNext`, scalar `sNext`, and linearized dynamics `(B, A)`, the
Q-less upper-triangular factor `Ũ = qlessUpperFactor (generalCostStackedHessian hH UxxNext B A)`
simultaneously extracts `Kt = Ũ₀₀⁻¹ Ũ₀₁`, `kt = Ũ₀₀⁻¹ (Ũ₀₀⁻ᵀ q_u)`, and `Ũ₁₁` such that the
reassembled `(n + 1) × (n + 1)` cost-to-go matrix equals `standardAugmentedRiccatiStep`. -/
theorem generalCost_backwardStep_eq_riccati {m n : ℕ}
    {H : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hH : H.IsSymm)
    (UxxNext : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (cu : Fin m → ℝ) (cx : Fin n → ℝ) (cVal : ℝ)
    (sxNext : Fin n → ℝ) (sNext : ℝ)
    (hQuu : (generalCostQuu hH (UxxNextᵀ * UxxNext) B).PosDef) :
    let U := qlessUpperFactor (generalCostStackedHessian hH UxxNext B A)
    let SxxNext := UxxNextᵀ * UxxNext
    let Quu := generalCostQuu hH SxxNext B
    let Qux := generalCostQux hH SxxNext B A
    let Qxx := generalCostQxx hH SxxNext A
    let qu := generalCostQu B sxNext cu
    let qx := generalCostQx A sxNext cx
    let qVal := generalCostQVal sNext cVal
    (finBlock₀₀ U)⁻¹ * finBlock₀₁ U = Quu⁻¹ * Qux ∧
      generalCostFeedforward (finBlock₀₀ U) qu = Quu⁻¹ *ᵥ qu ∧
      IsNonnegDiagUpperTriangular (finBlock₁₁ U) ∧
      (finBlock₁₁ U)ᵀ * finBlock₁₁ U = Qxx - Quxᵀ * Quu⁻¹ * Qux ∧
      augmentedCostToGo ((finBlock₁₁ U)ᵀ * finBlock₁₁ U)
          (generalCostSx (finBlock₀₀ U) (finBlock₀₁ U) qx qu)
          (generalCostSVal (finBlock₀₀ U) qVal qu) =
        standardAugmentedRiccatiStep Quu Qux Qxx qu qx qVal := by
  dsimp only
  have hschur := generalCost_qlessUpperFactor_block_schur hH UxxNext B A hQuu
  dsimp only at hschur
  generalize qlessUpperFactor (generalCostStackedHessian hH UxxNext B A) = U at hschur ⊢
  obtain ⟨-, h00_eq, -, -, -, hgain, h11_nn, h11_gram⟩ := hschur
  have h00_gram : (finBlock₀₀ U)ᵀ * finBlock₀₀ U =
      generalCostQuu hH (UxxNextᵀ * UxxNext) B := by
    rw [h00_eq, PosDef.transpose_upperCholesky_mul_self hQuu]
  obtain ⟨hkt, -, -, haug⟩ :=
    generalCost_sqrt_eq_riccati hQuu h00_gram hgain h11_gram
      (generalCostQu B sxNext cu) (generalCostQx A sxNext cx) (generalCostQVal sNext cVal)
  exact ⟨hgain, hkt, h11_nn, h11_gram, haug⟩

end GradientScalarPropagationAndEquivalence

/-! ### 4. Non-Degenerate Indefinite Cost-Hessian `Fin (1 + 1)` Witness -/

section IndefiniteCostWitness

/-- Concrete non-degenerate `Fin (1 + 1)` witness with an **indefinite** symmetric cost Hessian
`H = diag(1, -2)` (`¬ H.PosSemidef`): its PSD projection is `diag(1, 0)` (positive semidefinite),
under unit dynamics `A = B = 1` and `UxxNext = 1` the action-value control Hessian `Quu = 2` is
positive definite, and the general-cost square-root backward step produces gains `Kt = 1 / 2`,
`kt = 1`, updated factor `Ũ₁₁ = √(1 / 2)`, and exact agreement with
`standardAugmentedRiccatiStep`. -/
theorem exists_indefinite_generalCost_step_witness :
    ∃ (H : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) (hH : H.IsSymm),
      ¬ H.PosSemidef ∧
      (IsHermitian.posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH)).PosSemidef ∧
      (generalCostQuu hH (1 : Matrix (Fin 1) (Fin 1) ℝ) 1).PosDef ∧
        let U := qlessUpperFactor (generalCostStackedHessian hH 1 1 1)
        let Quu := generalCostQuu hH (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        let Qux := generalCostQux hH (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1
        let Qxx := generalCostQxx hH (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        let qu := generalCostQu (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
        let qx := generalCostQx (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) (fun _ ↦ 2)
        let qVal := generalCostQVal 3 4
        (finBlock₀₀ U)⁻¹ * finBlock₀₁ U = Quu⁻¹ * Qux ∧
          generalCostFeedforward (finBlock₀₀ U) qu = Quu⁻¹ *ᵥ qu ∧
          (finBlock₁₁ U)ᵀ * finBlock₁₁ U = Qxx - Quxᵀ * Quu⁻¹ * Qux ∧
          augmentedCostToGo ((finBlock₁₁ U)ᵀ * finBlock₁₁ U)
              (generalCostSx (finBlock₀₀ U) (finBlock₀₁ U) qx qu)
              (generalCostSVal (finBlock₀₀ U) qVal qu) =
            standardAugmentedRiccatiStep Quu Qux Qxx qu qx qVal := by
  let d : Fin (1 + 1) → ℝ := ![1, -2]
  let H : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ := diagonal d
  have hH : H.IsSymm := diagonal_transpose d
  have hnot_psd : ¬ H.PosSemidef := by
    intro hpsd
    have h11 : 0 ≤ H 1 1 := hpsd.diag_nonneg
    simp [H, d] at h11
    norm_num at h11
  have hproj : IsHermitian.posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH) =
      diagonal (fun i : Fin (1 + 1) ↦ max (d i) 0) :=
    IsHermitian.posSemidefPart_diagonal d ((conjTranspose_eq_transpose_of_trivial H).trans hH)
  have hQuu_eq : generalCostQuu hH (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 = (2 : ℝ) • 1 := by
    rw [generalCostQuu_def, hproj]
    ext i j
    fin_cases i; fin_cases j
    simp [d]
    norm_num
  have hQuu : (generalCostQuu hH (1 : Matrix (Fin 1) (Fin 1) ℝ) 1).PosDef := by
    rw [hQuu_eq, ← diagonal_one, ← diagonal_smul]
    exact posDef_diagonal_iff.mpr fun _ : Fin 1 ↦ by norm_num
  have h1_gram : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 = 1 := by simp
  have hstep := generalCost_backwardStep_eq_riccati hH (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1
    (fun _ ↦ 1) (fun _ ↦ 2) 4 (fun _ ↦ 1) 3 (h1_gram.symm ▸ hQuu)
  dsimp only at hstep
  refine ⟨H, hH, hnot_psd,
    IsHermitian.posSemidef_posSemidefPart ((conjTranspose_eq_transpose_of_trivial H).trans hH),
    hQuu, ?_⟩
  dsimp only
  generalize qlessUpperFactor (generalCostStackedHessian hH 1 1 1) = U at hstep ⊢
  rw [h1_gram] at hstep
  obtain ⟨hgain, hkt, -, h11_gram, haug⟩ := hstep
  exact ⟨hgain, hkt, h11_gram, haug⟩

end IndefiniteCostWitness

end Papers.arxiv_2609_21053
