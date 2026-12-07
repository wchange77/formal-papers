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

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2310_05842.Defs

/-!
# GNNSync Architecture, Projected Gradient, and SVD/ANE Definitions (`arXiv:2310.05842v1`)

This module defines the neural-network architectural operators (DIMPA row/target normalizations,
hop aggregations, ReLU/sigmoid activations, initial-angle readouts), complex angular embedding
matrices, projected gradient updates, and planar rotation SVD/ANE evaluation metrics from Section 5
and Appendices A.2, C.4, and D.1 of Yixuan He, Gesine Reinert, David Wipf, and Mihai Cucuringu,
*Robust Angular Synchronization via Directed Graph Neural Networks* (`arXiv:2310.05842v1`),
under standard Lean axioms:

1. **DIMPA directed graph embeddings and initial-angle readouts (Sections 5.1–5.2, Appendix A.2)**:
   `dimpaRowNorm`, `dimpaTargetNorm`, `reluMatrix`, `sigmoidMatrix`, `dimpaHopOperator`,
   `dimpaEmbed2Hop`, `initialAnglesDimpa`, and `initialAnglesSlice`.
2. **Angular Hermitian embeddings and projected gradient updates (Section 5.3, Algorithm 1)**:
   `angularHermitianMatrix`, `groupAngularHermitianMatrix`, `complexAngleModTwoPi`,
   `projectedGradStep`, and `projectedGradSteps`.
3. **Planar rotation SVD chordal MSE and coordinate recovery ANE (Appendices C.4 and D.1)**:
   `rot2D`, `alignmentMatrix`, `chordalMSEFromSVD`, and `averageNormalizedError`.

## Main declarations

- `Papers.arxiv_2310_05842.dimpaRowNorm`, `Papers.arxiv_2310_05842.dimpaTargetNorm`,
  `Papers.arxiv_2310_05842.dimpaEmbed2Hop`, `Papers.arxiv_2310_05842.initialAnglesDimpa`,
  `Papers.arxiv_2310_05842.initialAnglesSlice`.
- `Papers.arxiv_2310_05842.angularHermitianMatrix`,
  `Papers.arxiv_2310_05842.projectedGradStep`, `Papers.arxiv_2310_05842.projectedGradSteps`.
- `Papers.arxiv_2310_05842.rot2D`, `Papers.arxiv_2310_05842.alignmentMatrix`,
  `Papers.arxiv_2310_05842.chordalMSEFromSVD`, `Papers.arxiv_2310_05842.averageNormalizedError`.

## Source correspondence

Anchored to `ICLR2024.tex` (`arXiv:2310.05842v1`) and
`projected_algorithm.tex`:

- Sections 5.1–5.2 and Appendix A.2 (Eqs. (7), (8), (12), and (13),
  `ICLR2024.tex:309-327, 507-577`): `dimpaRowNorm`, `dimpaRowNorm_apply`, `dimpaTargetNorm`,
  `dimpaTargetNorm_def`, `reluMatrix`, `reluMatrix_def`, `reluMatrix_apply`, `sigmoidMatrix`,
  `sigmoidMatrix_def`, `sigmoidMatrix_apply`, `dimpaHopOperator`, `dimpaHopOperator_def`,
  `dimpaEmbed2Hop`, `dimpaEmbed2Hop_def`, `initialAnglesDimpa`, `initialAnglesDimpa_def`,
  `initialAnglesDimpa_apply`, `initialAnglesSlice`, `initialAnglesSlice_apply`.
- Section 5.3 and Algorithm 1 (`ICLR2024.tex:161, 329-337`,
  `projected_algorithm.tex:12-25`): `angularHermitianMatrix`, `angularHermitianMatrix_apply`,
  `angularHermitianMatrix_of_eq_zero`, `angularHermitianMatrix_of_ne_zero`,
  `groupAngularHermitianMatrix`, `groupAngularHermitianMatrix_def`, `complexAngleModTwoPi`,
  `complexAngleModTwoPi_def`, `projectedGradStep`, `projectedGradStep_apply`, `projectedGradSteps`,
  `projectedGradSteps_zero`, `projectedGradSteps_succ`.
- Appendices C.4 and D.1 (`ICLR2024.tex:759-777`):
  `rot2D`, `rot2D_def`, `rot2D_zero_zero`, `rot2D_zero_one`,
  `rot2D_one_zero`, `rot2D_one_one`, `alignmentMatrix`, `alignmentMatrix_def`,
  `chordalMSEFromSVD`, `chordalMSEFromSVD_def`, `averageNormalizedError`,
  `averageNormalizedError_def`.
-/

public section

namespace Papers.arxiv_2310_05842

open scoped BigOperators Matrix Matrix.Norms.Frobenius

/-! ### 1. DIMPA Embeddings and Initial-Angle Readouts (Sections 5.1–5.2, Appendix A.2) -/

/-- DIMPA self-loop-augmented source row normalization dividing each row of `A + τ I_n` by its row
sum. -/
noncomputable def dimpaRowNorm {n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let aTilde : Matrix (Fin n) (Fin n) ℝ := A + τ • (1 : Matrix (Fin n) (Fin n) ℝ)
  Matrix.of fun i j ↦ aTilde i j / ∑ u : Fin n, aTilde i u

/-- Entrywise evaluation of `dimpaRowNorm`. -/
@[simp]
theorem dimpaRowNorm_apply {n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    dimpaRowNorm τ A i j =
      (A + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j /
        ∑ u : Fin n, (A + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) i u := by rfl

/-- DIMPA target row-normalized adjacency matrix computed from the transpose `Aᵀ`. -/
noncomputable def dimpaTargetNorm {n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  dimpaRowNorm τ Aᵀ

/-- Definitional unfolding of `dimpaTargetNorm`. -/
theorem dimpaTargetNorm_def {n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    dimpaTargetNorm τ A = dimpaRowNorm τ Aᵀ := by rfl

/-- Elementwise ReLU activation `max(x, 0)` on matrices. -/
def reluMatrix {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℝ :=
  M.map fun x ↦ max x 0

/-- Definitional unfolding of `reluMatrix`. -/
theorem reluMatrix_def {m n : Type*} (M : Matrix m n ℝ) :
    reluMatrix M = M.map fun x ↦ max x 0 := by rfl

/-- Entrywise evaluation of `reluMatrix`. -/
@[simp]
theorem reluMatrix_apply {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    reluMatrix M i j = max (M i j) 0 := by rfl

/-- Elementwise logistic sigmoid activation `Real.sigmoid` on matrices. -/
noncomputable def sigmoidMatrix {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℝ :=
  M.map Real.sigmoid

/-- Definitional unfolding of `sigmoidMatrix`. -/
theorem sigmoidMatrix_def {m n : Type*} (M : Matrix m n ℝ) :
    sigmoidMatrix M = M.map Real.sigmoid := by rfl

/-- Entrywise evaluation of `sigmoidMatrix`. -/
@[simp]
theorem sigmoidMatrix_apply {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    sigmoidMatrix M i j = Real.sigmoid (M i j) := by rfl

/-- General `h`-hop DIMPA aggregation polynomial `∑_{m=0}^h ω_m A_norm^m`. -/
def dimpaHopOperator {n : ℕ} (h : ℕ) (ω : Fin (h + 1) → ℝ) (A_norm : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ m : Fin (h + 1), ω m • A_norm ^ (m : ℕ)

/-- Definitional unfolding of `dimpaHopOperator`. -/
theorem dimpaHopOperator_def {n : ℕ} (h : ℕ) (ω : Fin (h + 1) → ℝ)
    (A_norm : Matrix (Fin n) (Fin n) ℝ) :
    dimpaHopOperator h ω A_norm = ∑ m : Fin (h + 1), ω m • A_norm ^ (m : ℕ) := by rfl

/-- Concrete 2-hop, 2-layer bias-free ReLU MLP DIMPA branch embedding
`Z = (I_n + a₁ A_norm + a₂ A_norm²) ReLU(X W₀) W₁`. -/
def dimpaEmbed2Hop {n dIn d : ℕ} (a₁ a₂ : ℝ) (A_norm : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin dIn) ℝ) (W₀ : Matrix (Fin dIn) (Fin d) ℝ)
    (W₁ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  (1 + a₁ • A_norm + a₂ • A_norm ^ 2) * reluMatrix (X * W₀) * W₁

/-- Definitional unfolding of `dimpaEmbed2Hop`. -/
theorem dimpaEmbed2Hop_def {n dIn d : ℕ} (a₁ a₂ : ℝ) (A_norm : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin dIn) ℝ) (W₀ : Matrix (Fin dIn) (Fin d) ℝ)
    (W₁ : Matrix (Fin d) (Fin d) ℝ) :
    dimpaEmbed2Hop a₁ a₂ A_norm X W₀ W₁ =
      (1 + a₁ • A_norm + a₂ • A_norm ^ 2) * reluMatrix (X * W₀) * W₁ := by rfl

/-- Initial angle estimates `2π sigmoid(Z_s a_s + Z_t a_t + 1 bᵀ)` produced from source and target
DIMPA embeddings. -/
noncomputable def initialAnglesDimpa {n d k : ℕ} (Z_s Z_t : Matrix (Fin n) (Fin d) ℝ)
    (a_s a_t : Matrix (Fin d) (Fin k) ℝ) (b : Fin k → ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  (2 * Real.pi) • sigmoidMatrix (Z_s * a_s + Z_t * a_t + Matrix.replicateRow (Fin n) b)

/-- Definitional unfolding of `initialAnglesDimpa`. -/
theorem initialAnglesDimpa_def {n d k : ℕ} (Z_s Z_t : Matrix (Fin n) (Fin d) ℝ)
    (a_s a_t : Matrix (Fin d) (Fin k) ℝ) (b : Fin k → ℝ) :
    initialAnglesDimpa Z_s Z_t a_s a_t b =
      (2 * Real.pi) • sigmoidMatrix (Z_s * a_s + Z_t * a_t + Matrix.replicateRow (Fin n) b) := by
  rfl

/-- Entrywise evaluation of `initialAnglesDimpa`. -/
@[simp]
theorem initialAnglesDimpa_apply {n d k : ℕ} (Z_s Z_t : Matrix (Fin n) (Fin d) ℝ)
    (a_s a_t : Matrix (Fin d) (Fin k) ℝ) (b : Fin k → ℝ) (i : Fin n) (l : Fin k) :
    initialAnglesDimpa Z_s Z_t a_s a_t b i l =
      2 * Real.pi * Real.sigmoid ((Z_s * a_s) i l + (Z_t * a_t) i l + b l) := by
  simp [initialAnglesDimpa, add_assoc]

/-- Block-sliced initial-angle readout computing groupwise inner products across `k` disjoint
`dGrp`-dimensional column blocks of `Z`. -/
noncomputable def initialAnglesSlice {n k dGrp : ℕ} (Z : Matrix (Fin n) (Fin (k * dGrp)) ℝ)
    (a : Fin k → Fin dGrp → ℝ) (b : Fin k → ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i l ↦
    2 * Real.pi * Real.sigmoid ((∑ u : Fin dGrp, Z i (finProdFinEquiv (l, u)) * a l u) + b l)

/-- Entrywise evaluation of `initialAnglesSlice`. -/
@[simp]
theorem initialAnglesSlice_apply {n k dGrp : ℕ} (Z : Matrix (Fin n) (Fin (k * dGrp)) ℝ)
    (a : Fin k → Fin dGrp → ℝ) (b : Fin k → ℝ) (i : Fin n) (l : Fin k) :
    initialAnglesSlice Z a b i l =
      2 * Real.pi *
        Real.sigmoid ((∑ u : Fin dGrp, Z i (finProdFinEquiv (l, u)) * a l u) + b l) := by
  rfl

/-! ### 2. Angular Embeddings and Projected Gradient Updates (Section 5.3) -/

/-- Complex angular embedding matrix `H_{i,j} = exp(i A_{i,j}) · 1(A_{i,j} ≠ 0)`. -/
noncomputable def angularHermitianMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    have _ := Classical.dec (A i j = 0)
    if A i j = 0 then 0 else Complex.exp (Complex.I * (A i j : ℂ))

/-- Entrywise formula for `angularHermitianMatrix`. -/
theorem angularHermitianMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    angularHermitianMatrix A i j =
      (have _ := Classical.dec (A i j = 0)
       if A i j = 0 then 0 else Complex.exp (Complex.I * (A i j : ℂ))) := by rfl

/-- At inactive entries `A i j = 0`, `angularHermitianMatrix A i j` vanishes. -/
@[simp]
theorem angularHermitianMatrix_of_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (h : A i j = 0) :
    angularHermitianMatrix A i j = 0 := by
  simp [angularHermitianMatrix_apply, h]

/-- At active entries `A i j ≠ 0`, `angularHermitianMatrix A i j` equals `exp(i A_{i,j})`. -/
theorem angularHermitianMatrix_of_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (h : A i j ≠ 0) :
    angularHermitianMatrix A i j = Complex.exp (Complex.I * (A i j : ℂ)) := by
  simp [angularHermitianMatrix_apply, h]

/-- Per-group complex angular embedding matrix `H^{(l)}` built from edges assigned to group `l`
by `edgeGroupAssign A r₀`. -/
noncomputable def groupAngularHermitianMatrix {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r₀ : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) : Matrix (Fin n) (Fin n) ℂ :=
  angularHermitianMatrix (Matrix.of fun i j ↦ if edgeGroupAssign A r₀ i j = l then A i j else 0)

/-- Definitional unfolding of `groupAngularHermitianMatrix`. -/
theorem groupAngularHermitianMatrix_def {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r₀ : Matrix (Fin n) (Fin k) ℝ) (l : Fin k) :
    groupAngularHermitianMatrix A r₀ l =
      angularHermitianMatrix
        (Matrix.of fun i j ↦ if edgeGroupAssign A r₀ i j = l then A i j else 0) := by rfl

/-- Complex phase extraction in `[0, 2π)` via `Complex.arg z mod 2π`. -/
noncomputable def complexAngleModTwoPi (z : ℂ) : ℝ :=
  modTwoPi (Complex.arg z)

/-- Definitional unfolding of `complexAngleModTwoPi`. -/
theorem complexAngleModTwoPi_def (z : ℂ) : complexAngleModTwoPi z = modTwoPi (Complex.arg z) := by
  rfl

/-- Single projected gradient update `ỹ ← exp(i y); ỹ ← α ỹ + H ỹ; y ← angle(ỹ)` on `Fin n → ℝ`.
-/
noncomputable def projectedGradStep {n : ℕ} (α : ℝ) (H : Matrix (Fin n) (Fin n) ℂ)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  let yTilde : Fin n → ℂ := fun i ↦ Complex.exp (Complex.I * (y i : ℂ))
  let yNext : Fin n → ℂ := fun i ↦ (α : ℂ) * yTilde i + ∑ j : Fin n, H i j * yTilde j
  fun i ↦ complexAngleModTwoPi (yNext i)

/-- Entrywise evaluation of `projectedGradStep`. -/
@[simp]
theorem projectedGradStep_apply {n : ℕ} (α : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℝ)
    (i : Fin n) :
    projectedGradStep α H y i =
      complexAngleModTwoPi
        ((α : ℂ) * Complex.exp (Complex.I * (y i : ℂ)) +
          ∑ j : Fin n, H i j * Complex.exp (Complex.I * (y j : ℂ))) := by rfl

private noncomputable def iterateProjectedGradAux {n : ℕ} :
    (Γ : ℕ) → (Fin Γ → ℝ) → Matrix (Fin n) (Fin n) ℂ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _, _, y => y
  | Γ + 1, αs, H, y =>
      iterateProjectedGradAux Γ (fun γ ↦ αs γ.succ) H (projectedGradStep (αs 0) H y)

/-- `Γ`-step columnwise projected gradient updates with step-size schedule `αs : Fin Γ → ℝ`. -/
noncomputable def projectedGradSteps {n k Γ : ℕ} (αs : Fin Γ → ℝ) (H : Matrix (Fin n) (Fin n) ℂ)
    (r₀ : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i l ↦ iterateProjectedGradAux Γ αs H (fun u ↦ r₀ u l) i

/-- Zero projected gradient steps return the initial angle matrix `r₀` unchanged. -/
@[simp]
theorem projectedGradSteps_zero {n k : ℕ} (αs : Fin 0 → ℝ) (H : Matrix (Fin n) (Fin n) ℂ)
    (r₀ : Matrix (Fin n) (Fin k) ℝ) :
    projectedGradSteps αs H r₀ = r₀ := by
  ext i l
  rfl

/-- Unfolding one step of `projectedGradSteps` on `Γ + 1` iterations. -/
theorem projectedGradSteps_succ {n k Γ : ℕ} (αs : Fin (Γ + 1) → ℝ) (H : Matrix (Fin n) (Fin n) ℂ)
    (r₀ : Matrix (Fin n) (Fin k) ℝ) :
    projectedGradSteps αs H r₀ =
      projectedGradSteps (fun γ ↦ αs γ.succ) H
        (Matrix.of fun i l ↦ projectedGradStep (αs 0) H (fun u ↦ r₀ u l) i) := by
  ext i l
  rfl

/-! ### 3. Planar Rotation SVD Chordal MSE and Coordinate Recovery ANE (Appendices C.4 & D.1) -/

/-- Planar `2 × 2` rotation matrix `[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
noncomputable def rot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-- Definitional unfolding of `rot2D`. -/
theorem rot2D_def (θ : ℝ) :
    rot2D θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by rfl

/-- `(0, 0)` entry of `rot2D θ`. -/
@[simp]
theorem rot2D_zero_zero (θ : ℝ) : rot2D θ 0 0 = Real.cos θ := by rfl

/-- `(0, 1)` entry of `rot2D θ`. -/
@[simp]
theorem rot2D_zero_one (θ : ℝ) : rot2D θ 0 1 = -Real.sin θ := by rfl

/-- `(1, 0)` entry of `rot2D θ`. -/
@[simp]
theorem rot2D_one_zero (θ : ℝ) : rot2D θ 1 0 = Real.sin θ := by rfl

/-- `(1, 1)` entry of `rot2D θ`. -/
@[simp]
theorem rot2D_one_one (θ : ℝ) : rot2D θ 1 1 = Real.cos θ := by rfl

/-- Empirical relative rotation alignment matrix `Q = (1 / n) ∑_{i=1}^n rot2D(R_i)ᵀ rot2D(r_i)`. -/
noncomputable def alignmentMatrix {n : ℕ} (r R : Fin n → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (n : ℝ)) • ∑ i : Fin n, (rot2D (R i))ᵀ * rot2D (r i)

/-- Definitional unfolding of `alignmentMatrix`. -/
theorem alignmentMatrix_def {n : ℕ} (r R : Fin n → ℝ) :
    alignmentMatrix r R = (1 / (n : ℝ)) • ∑ i : Fin n, (rot2D (R i))ᵀ * rot2D (r i) := by rfl

/-- Chordal rotation MSE `4 - 2 (σ_1(Q) + σ_2(Q))` computed from the singular values of
`alignmentMatrix r R`. -/
noncomputable def chordalMSEFromSVD {n : ℕ} (r R : Fin n → ℝ) : ℝ :=
  let sv := (Matrix.toEuclideanLin (alignmentMatrix r R)).singularValues
  4 - 2 * (sv 0 + sv 1)

/-- Definitional unfolding of `chordalMSEFromSVD`. -/
theorem chordalMSEFromSVD_def {n : ℕ} (r R : Fin n → ℝ) :
    chordalMSEFromSVD r R =
      4 - 2 * ((Matrix.toEuclideanLin (alignmentMatrix r R)).singularValues 0 +
        (Matrix.toEuclideanLin (alignmentMatrix r R)).singularValues 1) := by rfl

/-- Average Normalized Error (ANE) comparing predicted 2D coordinates against true 2D coordinates
relative to the empirical center of mass `(x₀, y₀)` of the true coordinates. -/
noncomputable def averageNormalizedError {n : ℕ} (coords predCoords : Fin n → Fin 2 → ℝ) : ℝ :=
  let x₀ : ℝ := (∑ i : Fin n, coords i 0) / (n : ℝ)
  let y₀ : ℝ := (∑ i : Fin n, coords i 1) / (n : ℝ)
  Real.sqrt
      (∑ i : Fin n, ((coords i 0 - predCoords i 0) ^ 2 + (coords i 1 - predCoords i 1) ^ 2)) /
    Real.sqrt (∑ i : Fin n, ((coords i 0 - x₀) ^ 2 + (coords i 1 - y₀) ^ 2))

/-- Definitional unfolding of `averageNormalizedError`. -/
theorem averageNormalizedError_def {n : ℕ} (coords predCoords : Fin n → Fin 2 → ℝ) :
    averageNormalizedError coords predCoords =
      Real.sqrt
          (∑ i : Fin n, ((coords i 0 - predCoords i 0) ^ 2 + (coords i 1 - predCoords i 1) ^ 2)) /
        Real.sqrt
          (∑ i : Fin n,
            ((coords i 0 - (∑ j : Fin n, coords j 0) / (n : ℝ)) ^ 2 +
              (coords i 1 - (∑ j : Fin n, coords j 1) / (n : ℝ)) ^ 2)) := by rfl

end Papers.arxiv_2310_05842
