module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurbek Tastan, Stefanos Laskaridis, Martin
   Takac, Karthik Nandakumar, Samuel Horvath, "LoFT: Low-Rank Adaptation That Behaves Like Full
   Fine-Tuning", arXiv:2505.21289 (v1), https://arxiv.org/abs/2505.21289. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21289.ProjectionAndGradient

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# LoFT-Muon and Low-Rank Newton–Schulz5 Orthogonalization

Formalizes Appendix D.1 (*LoFT-Muon*, Algorithms 2–5) of *"LoFT: Low-Rank Adaptation That
Behaves Like Full Fine-Tuning"* (`arXiv:2505.21289v1`) under standard Lean axioms:

1. **Low-rank Frobenius norm trace identity**: proves
   `Matrix.matrixFrobNorm (U * Vᵀ) ^ 2 = ((Uᵀ * U) * (Vᵀ * V)).trace` and deduces
   `Matrix.matrixFrobNorm (U * Vᵀ) = Real.sqrt (((Uᵀ * U) * (Vᵀ * V)).trace)`.
2. **Dense `NewtonSchulz5` (Algorithm 3)**: defines `newtonSchulzPolyStep`, `newtonSchulzIter`,
   and `newtonSchulz5` (including the `Fintype.card n < Fintype.card m` transpose branch), proves
   transpose equivariance of the quintic odd-polynomial iteration, and deduces
   `newtonSchulz5_eq_iter` and `newtonSchulz5_transpose` unconditionally.
3. **Low-rank `NewtonSchulz5_LowRank` (Algorithm 4)**: defines `newtonSchulzCoreStep`,
   `newtonSchulzCoreIter`, and `newtonSchulz5LowRank` (including the factor-swap branch when
   `Fintype.card n < Fintype.card m`), proves the exact low-rank invariant
   `U * newtonSchulzCoreIter a b c (Uᵀ * U) (Vᵀ * V) k Xc * Vᵀ =`
   `newtonSchulzIter a b c k (U * Xc * Vᵀ)`, and establishes `newtonSchulz5LowRank_mul_transpose`
   and `mul_newtonSchulz5LowRank_transpose` unconditionally.
4. **LoFT-Muon calibration and momentum recurrence (Algorithm 5)**: defines `muonCalib`,
   `loftMuonMom`, and sequential projections `seqProjRight` / `seqProjCol`, derives the exact
   closed-form projected momentum expansion, lifts `newtonSchulz5LowRank` to `loftMuonMom`, and
   proves full-row-rank recovery of unprojected Muon momentum.
5. **Full `MuonState` (Algorithm 2) and `LoFTMuonState` (Algorithm 5)**: formalizes single-step
   and rollout dynamics (including explicit gradient-oracle and Frobenius-gradient feedback modes),
   exact single-step weight reconstruction, and full-row-rank trajectory recovery of Muon.
6. **Concrete witnesses**: verifies `newtonSchulz5LowRank_mul_transpose` on nontrivial rectangular
   `Fin 3 × Fin 2` and `Fin 2 × Fin 3` matrices and exhibits a `Fin 2 × Fin 2` full-rank step
   witness for LoFT-Muon recovering Muon.

## Main declarations

- `Papers.«arxiv-2505.21289».frobenius_norm_sq_mul_transpose`,
  `Papers.«arxiv-2505.21289».frobenius_norm_mul_transpose_eq_sqrt_trace`.
- `Papers.«arxiv-2505.21289».newtonSchulzPolyStep`,
  `Papers.«arxiv-2505.21289».newtonSchulzIter`, `Papers.«arxiv-2505.21289».newtonSchulz5`,
  `Papers.«arxiv-2505.21289».newtonSchulzPolyStep_transpose`,
  `Papers.«arxiv-2505.21289».newtonSchulzIter_transpose`,
  `Papers.«arxiv-2505.21289».newtonSchulz5_eq_iter`,
  `Papers.«arxiv-2505.21289».newtonSchulz5_transpose`.
- `Papers.«arxiv-2505.21289».newtonSchulzCoreStep`,
  `Papers.«arxiv-2505.21289».newtonSchulzCoreIter`,
  `Papers.«arxiv-2505.21289».newtonSchulz5LowRank`,
  `Papers.«arxiv-2505.21289».mul_newtonSchulzCoreStep_mul_transpose`,
  `Papers.«arxiv-2505.21289».mul_newtonSchulzCoreIter_mul_transpose`,
  `Papers.«arxiv-2505.21289».newtonSchulz5LowRank_mul_transpose`,
  `Papers.«arxiv-2505.21289».mul_newtonSchulz5LowRank_transpose`.
- `Papers.«arxiv-2505.21289».muonCalib`, `Papers.«arxiv-2505.21289».loftMuonMom`,
  `Papers.«arxiv-2505.21289».seqProjRight`, `Papers.«arxiv-2505.21289».seqProjCol`,
  `Papers.«arxiv-2505.21289».loftMuonMom_mul_transpose`,
  `Papers.«arxiv-2505.21289».newtonSchulz5LowRank_loftMuonMom`,
  `Papers.«arxiv-2505.21289».loftMuonMom_mul_transpose_eq_of_vecMul_injective`.
- `Papers.«arxiv-2505.21289».MuonState`, `Papers.«arxiv-2505.21289».muonStep`,
  `Papers.«arxiv-2505.21289».muonRollout`, `Papers.«arxiv-2505.21289».muonFeedback`,
  `Papers.«arxiv-2505.21289».LoFTMuonState`, `Papers.«arxiv-2505.21289».loftMuonStep`,
  `Papers.«arxiv-2505.21289».loftMuonRollout`, `Papers.«arxiv-2505.21289».loftMuonFeedback`,
  `Papers.«arxiv-2505.21289».loftMuonRollout_eq_muonRollout_of_vecMul_injective`,
  `Papers.«arxiv-2505.21289».loftMuonFeedback_eq_muonFeedback_of_vecMul_injective`.
- `Papers.«arxiv-2505.21289».newtonSchulz5LowRank_fin_three_two_witness`,
  `Papers.«arxiv-2505.21289».newtonSchulz5LowRank_fin_two_three_witness`,
  `Papers.«arxiv-2505.21289».loftMuon_recovers_muon_fin_two_witness`.

## Source correspondence

Corresponds to `iclr2026_conference.tex`, Appendix D.1
(`\label{sec:muon}`):
- `\label{alg:muon}` (Algorithm 2): `MuonState`, `muonStep`, `muonRollout`, `muonFeedback`.
- `\label{alg:NS5}` (Algorithm 3): `newtonSchulzPolyStep`, `newtonSchulzIter`, `newtonSchulz5`,
  `newtonSchulz5_eq_iter`.
- `\label{alg:NS5LR}` (Algorithm 4): `frobenius_norm_mul_transpose_eq_sqrt_trace`,
  `newtonSchulzCoreStep`, `newtonSchulzCoreIter`, `newtonSchulz5LowRank`,
  `newtonSchulz5LowRank_mul_transpose`.
- `\label{alg:loft_muon}` (Algorithm 5): `muonCalib`, `loftMuonMom`, `LoFTMuonState`,
  `loftMuonStep`, `loftMuonRollout`, `loftMuonFeedback`,
  `loftMuonRollout_eq_muonRollout_of_vecMul_injective`.
-/

@[expose] public section

namespace Papers.arxiv_2505_21289

open scoped Matrix

/-! ### 1. Low-rank Frobenius norm trace identity -/

section FrobeniusTrace

private lemma conjTranspose_eq_transpose_real {m n : Type*} (A : Matrix m n ℝ) : Aᴴ = Aᵀ := by
  ext i j; rfl

/-- Transposing a real matrix preserves its Frobenius norm. -/
theorem matrixFrobNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    Matrix.matrixFrobNorm Aᵀ = Matrix.matrixFrobNorm A := by
  rw [← conjTranspose_eq_transpose_real, Matrix.matrixFrobNorm_conjTranspose]

/-- Low-rank squared Frobenius norm trace identity:
`matrixFrobNorm (U * Vᵀ) ^ 2 = ((Uᵀ * U) * (Vᵀ * V)).trace`. -/
theorem frobenius_norm_sq_mul_transpose {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    Matrix.matrixFrobNorm (U * Vᵀ) ^ 2 = ((Uᵀ * U) * (Vᵀ * V)).trace := by
  rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, RCLike.re_to_real,
    conjTranspose_eq_transpose_real, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc ((V * Uᵀ) * (U * Vᵀ)).trace
      = ((V * (Uᵀ * U)) * Vᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (Vᵀ * (V * (Uᵀ * U))).trace := Matrix.trace_mul_comm _ _
    _ = ((Vᵀ * V) * (Uᵀ * U)).trace := by rw [Matrix.mul_assoc]
    _ = ((Uᵀ * U) * (Vᵀ * V)).trace := Matrix.trace_mul_comm _ _

/-- Nonnegativity of the cross-Gram trace `((Uᵀ * U) * (Vᵀ * V)).trace`. -/
theorem trace_transpose_mul_self_mul_nonneg {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    0 ≤ ((Uᵀ * U) * (Vᵀ * V)).trace := by
  rw [← frobenius_norm_sq_mul_transpose]
  exact sq_nonneg _

/-- Low-rank Frobenius norm trace identity from Algorithm 4:
`matrixFrobNorm (U * Vᵀ) = Real.sqrt (((Uᵀ * U) * (Vᵀ * V)).trace)`. -/
theorem frobenius_norm_mul_transpose_eq_sqrt_trace {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    Matrix.matrixFrobNorm (U * Vᵀ) = Real.sqrt (((Uᵀ * U) * (Vᵀ * V)).trace) := by
  rw [← frobenius_norm_sq_mul_transpose, Real.sqrt_sq (Matrix.matrixFrobNorm_nonneg _)]

end FrobeniusTrace

/-! ### 2. Dense `NewtonSchulz5` (Algorithm 3) -/

section DenseNewtonSchulz5

/-- Default quintic polynomial coefficient `a = 3.4445` in Algorithms 3 and 4. -/
noncomputable def nsDefaultA : ℝ := 34445 / 10000

/-- Default quintic polynomial coefficient `b = -4.7750` in Algorithms 3 and 4. -/
noncomputable def nsDefaultB : ℝ := -4775 / 1000

/-- Default quintic polynomial coefficient `c = 2.0315` in Algorithms 3 and 4. -/
noncomputable def nsDefaultC : ℝ := 20315 / 10000

/-- Default Frobenius stabilization constant `eps = 10⁻⁷` in Algorithms 3 and 4. -/
noncomputable def nsDefaultEps : ℝ := 1 / 10000000

/-- Single odd-quintic Newton–Schulz step from Algorithm 3:
`a • X + (b • (X * Xᵀ) + c • ((X * Xᵀ) * (X * Xᵀ))) * X`. -/
def newtonSchulzPolyStep {m n : Type*} [Fintype m] [Fintype n]
    (a b c : ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  a • X + (b • (X * Xᵀ) + c • ((X * Xᵀ) * (X * Xᵀ))) * X

/-- Definitional expansion of `newtonSchulzPolyStep`. -/
theorem newtonSchulzPolyStep_def {m n : Type*} [Fintype m] [Fintype n]
    (a b c : ℝ) (X : Matrix m n ℝ) :
    newtonSchulzPolyStep a b c X =
      a • X + (b • (X * Xᵀ) + c • ((X * Xᵀ) * (X * Xᵀ))) * X := rfl

/-- `k`-step iteration of `newtonSchulzPolyStep a b c`. -/
def newtonSchulzIter {m n : Type*} [Fintype m] [Fintype n]
    (a b c : ℝ) : ℕ → Matrix m n ℝ → Matrix m n ℝ
  | 0, X => X
  | k + 1, X => newtonSchulzIter a b c k (newtonSchulzPolyStep a b c X)

/-- Base case of `newtonSchulzIter`. -/
@[simp, grind =] theorem newtonSchulzIter_zero {m n : Type*} [Fintype m] [Fintype n]
    (a b c : ℝ) (X : Matrix m n ℝ) :
    newtonSchulzIter a b c 0 X = X := rfl

/-- Recursive step of `newtonSchulzIter`. -/
@[simp, grind =] theorem newtonSchulzIter_succ {m n : Type*} [Fintype m] [Fintype n]
    (a b c : ℝ) (k : ℕ) (X : Matrix m n ℝ) :
    newtonSchulzIter a b c (k + 1) X =
      newtonSchulzIter a b c k (newtonSchulzPolyStep a b c X) := rfl

/-- Expresses `newtonSchulzIter` via `Function.iterate`. -/
theorem newtonSchulzIter_eq_iterate {m n : Type*} [Fintype m] [Fintype n]
    (a b c : ℝ) (k : ℕ) (X : Matrix m n ℝ) :
    newtonSchulzIter a b c k X = (newtonSchulzPolyStep a b c)^[k] X := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih => rw [newtonSchulzIter_succ, ih, Function.iterate_succ_apply]

/-- Outer-step recurrence for `newtonSchulzIter`. -/
theorem newtonSchulzIter_succ_right {m n : Type*} [Fintype m] [Fintype n]
    (a b c : ℝ) (k : ℕ) (X : Matrix m n ℝ) :
    newtonSchulzIter a b c (k + 1) X =
      newtonSchulzPolyStep a b c (newtonSchulzIter a b c k X) := by
  rw [newtonSchulzIter_eq_iterate, Function.iterate_succ_apply', ← newtonSchulzIter_eq_iterate]

/-- **Transpose equivariance of `newtonSchulzPolyStep`**:
`(newtonSchulzPolyStep a b c Xᵀ)ᵀ = newtonSchulzPolyStep a b c X`. -/
theorem newtonSchulzPolyStep_transpose {m n : Type*} [Fintype m] [Fintype n]
    (a b c : ℝ) (X : Matrix m n ℝ) :
    (newtonSchulzPolyStep a b c Xᵀ)ᵀ = newtonSchulzPolyStep a b c X := by
  simp only [newtonSchulzPolyStep_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_assoc]

/-- **Transpose equivariance of `newtonSchulzIter`**:
`(newtonSchulzIter a b c k Xᵀ)ᵀ = newtonSchulzIter a b c k X`. -/
theorem newtonSchulzIter_transpose {m n : Type*} [Fintype m] [Fintype n]
    (a b c : ℝ) (k : ℕ) (X : Matrix m n ℝ) :
    (newtonSchulzIter a b c k Xᵀ)ᵀ = newtonSchulzIter a b c k X := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
      have hstep : newtonSchulzPolyStep a b c Xᵀ = (newtonSchulzPolyStep a b c X)ᵀ := by
        simpa only [Matrix.transpose_transpose] using
          congrArg Matrix.transpose (newtonSchulzPolyStep_transpose a b c X)
      rw [newtonSchulzIter_succ, newtonSchulzIter_succ, hstep, ih]

/-- Dense **Algorithm 3 (`NewtonSchulz5`)**: normalizes `G` by `(‖G‖_F + eps)⁻¹`, transposes when
`Fintype.card n < Fintype.card m` (`m > n`), applies `nSteps` quintic Newton–Schulz iterations,
and transposes back if transposed. -/
noncomputable def newtonSchulz5 {m n : Type*} [Fintype m] [Fintype n]
    (a b c eps : ℝ) (nSteps : ℕ) (G : Matrix m n ℝ) : Matrix m n ℝ :=
  let X0 : Matrix m n ℝ := (Matrix.matrixFrobNorm G + eps)⁻¹ • G
  if Fintype.card n < Fintype.card m then
    (newtonSchulzIter a b c nSteps X0ᵀ)ᵀ
  else
    newtonSchulzIter a b c nSteps X0

/-- Definitional expansion of `newtonSchulz5`. -/
theorem newtonSchulz5_def {m n : Type*} [Fintype m] [Fintype n]
    (a b c eps : ℝ) (nSteps : ℕ) (G : Matrix m n ℝ) :
    newtonSchulz5 a b c eps nSteps G =
      if Fintype.card n < Fintype.card m then
        (newtonSchulzIter a b c nSteps ((Matrix.matrixFrobNorm G + eps)⁻¹ • G)ᵀ)ᵀ
      else
        newtonSchulzIter a b c nSteps ((Matrix.matrixFrobNorm G + eps)⁻¹ • G) := rfl

/-- The `m > n` transpose optimization in `newtonSchulz5` is mathematically exact:
`newtonSchulz5` unconditionally equals `newtonSchulzIter` applied directly to the normalized
matrix. -/
theorem newtonSchulz5_eq_iter {m n : Type*} [Fintype m] [Fintype n]
    (a b c eps : ℝ) (nSteps : ℕ) (G : Matrix m n ℝ) :
    newtonSchulz5 a b c eps nSteps G =
      newtonSchulzIter a b c nSteps ((Matrix.matrixFrobNorm G + eps)⁻¹ • G) := by
  rw [newtonSchulz5_def]
  split_ifs
  · exact newtonSchulzIter_transpose a b c nSteps _
  · rfl

/-- Transpose equivariance of `newtonSchulz5`. -/
theorem newtonSchulz5_transpose {m n : Type*} [Fintype m] [Fintype n]
    (a b c eps : ℝ) (nSteps : ℕ) (G : Matrix m n ℝ) :
    (newtonSchulz5 a b c eps nSteps G)ᵀ = newtonSchulz5 a b c eps nSteps Gᵀ := by
  rw [newtonSchulz5_eq_iter, newtonSchulz5_eq_iter, matrixFrobNorm_transpose,
    ← Matrix.transpose_smul]
  simpa only [Matrix.transpose_transpose] using
    newtonSchulzIter_transpose a b c nSteps (((Matrix.matrixFrobNorm G + eps)⁻¹ • G)ᵀ)

end DenseNewtonSchulz5

/-! ### 3. Low-rank `NewtonSchulz5_LowRank` (Algorithm 4) -/

section LowRankNewtonSchulz5

/-- Single `r × r` core iteration of Algorithm 4 (`NewtonSchulz5_LowRank`), operating on Gram
matrices `UtU = Uᵀ * U` and `VtV = Vᵀ * V`. -/
def newtonSchulzCoreStep {r : Type*} [Fintype r]
    (a b c : ℝ) (UtU VtV Xc : Matrix r r ℝ) : Matrix r r ℝ :=
  let S := Xc * VtV * Xcᵀ
  let A := S * UtU
  let B := b • A + c • (A * A)
  a • Xc + B * Xc

/-- Definitional expansion of `newtonSchulzCoreStep`. -/
theorem newtonSchulzCoreStep_def {r : Type*} [Fintype r]
    (a b c : ℝ) (UtU VtV Xc : Matrix r r ℝ) :
    newtonSchulzCoreStep a b c UtU VtV Xc =
      let S := Xc * VtV * Xcᵀ
      let A := S * UtU
      let B := b • A + c • (A * A)
      a • Xc + B * Xc := rfl

/-- `k`-step iteration of `newtonSchulzCoreStep`. -/
def newtonSchulzCoreIter {r : Type*} [Fintype r]
    (a b c : ℝ) (UtU VtV : Matrix r r ℝ) : ℕ → Matrix r r ℝ → Matrix r r ℝ
  | 0, Xc => Xc
  | k + 1, Xc => newtonSchulzCoreIter a b c UtU VtV k (newtonSchulzCoreStep a b c UtU VtV Xc)

/-- Base case of `newtonSchulzCoreIter`. -/
@[simp, grind =] theorem newtonSchulzCoreIter_zero {r : Type*} [Fintype r]
    (a b c : ℝ) (UtU VtV Xc : Matrix r r ℝ) :
    newtonSchulzCoreIter a b c UtU VtV 0 Xc = Xc := rfl

/-- Recursive step of `newtonSchulzCoreIter`. -/
@[simp, grind =] theorem newtonSchulzCoreIter_succ {r : Type*} [Fintype r]
    (a b c : ℝ) (UtU VtV : Matrix r r ℝ) (k : ℕ) (Xc : Matrix r r ℝ) :
    newtonSchulzCoreIter a b c UtU VtV (k + 1) Xc =
      newtonSchulzCoreIter a b c UtU VtV k (newtonSchulzCoreStep a b c UtU VtV Xc) := rfl

/-- **Fundamental low-rank invariant (one step)**: multiplying `newtonSchulzCoreStep` on the
left by `U` and on the right by `Vᵀ` equals `newtonSchulzPolyStep` on `U * Xc * Vᵀ`. -/
theorem mul_newtonSchulzCoreStep_mul_transpose {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (a b c : ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) (Xc : Matrix r r ℝ) :
    U * newtonSchulzCoreStep a b c (Uᵀ * U) (Vᵀ * V) Xc * Vᵀ =
      newtonSchulzPolyStep a b c (U * Xc * Vᵀ) := by
  let S : Matrix r r ℝ := Xc * (Vᵀ * V) * Xcᵀ
  let A : Matrix r r ℝ := S * (Uᵀ * U)
  have hXXt : (U * Xc * Vᵀ) * (U * Xc * Vᵀ)ᵀ = U * S * Uᵀ := by
    simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h1 : ((U * Xc * Vᵀ) * (U * Xc * Vᵀ)ᵀ) * (U * Xc * Vᵀ) = U * (A * Xc) * Vᵀ := by
    rw [hXXt]
    simp only [A, Matrix.mul_assoc]
  have h2 : (((U * Xc * Vᵀ) * (U * Xc * Vᵀ)ᵀ) * ((U * Xc * Vᵀ) * (U * Xc * Vᵀ)ᵀ)) *
      (U * Xc * Vᵀ) = U * ((A * A) * Xc) * Vᵀ := by
    rw [hXXt]
    simp only [A, Matrix.mul_assoc]
  rw [newtonSchulzPolyStep_def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, h1, h2,
    newtonSchulzCoreStep_def]
  change U * (a • Xc + (b • A + c • (A * A)) * Xc) * Vᵀ =
    a • (U * Xc * Vᵀ) + (b • (U * (A * Xc) * Vᵀ) + c • (U * ((A * A) * Xc) * Vᵀ))
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- **Fundamental low-rank invariant (`k` steps)**:
`U * newtonSchulzCoreIter a b c (Uᵀ * U) (Vᵀ * V) k Xc * Vᵀ =`
`newtonSchulzIter a b c k (U * Xc * Vᵀ)`. -/
theorem mul_newtonSchulzCoreIter_mul_transpose {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (a b c : ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) (k : ℕ)
    (Xc : Matrix r r ℝ) :
    U * newtonSchulzCoreIter a b c (Uᵀ * U) (Vᵀ * V) k Xc * Vᵀ =
      newtonSchulzIter a b c k (U * Xc * Vᵀ) := by
  induction k generalizing Xc with
  | zero => simp
  | succ k ih =>
      rw [newtonSchulzCoreIter_succ, newtonSchulzIter_succ, ih,
        mul_newtonSchulzCoreStep_mul_transpose]

/-- Low-rank **Algorithm 4 (`NewtonSchulz5_LowRank`)**: computes the partial polar factor
`X_U : Matrix m r ℝ` of `U * Vᵀ` in `O((m + n) r² + r³)` per step using only `r × r` Gram matrices
and core iterates, swapping `(U, V)` when `Fintype.card n < Fintype.card m` (`m > n`). -/
noncomputable def newtonSchulz5LowRank {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (a b c eps : ℝ) (nSteps : ℕ)
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) : Matrix m r ℝ :=
  if Fintype.card n < Fintype.card m then
    let UtU := Vᵀ * V
    let VtV := Uᵀ * U
    let frob := Real.sqrt ((UtU * VtV).trace)
    let X0 : Matrix r r ℝ := (frob + eps)⁻¹ • (1 : Matrix r r ℝ)
    let Xc := newtonSchulzCoreIter a b c UtU VtV nSteps X0
    U * Xcᵀ
  else
    let UtU := Uᵀ * U
    let VtV := Vᵀ * V
    let frob := Real.sqrt ((UtU * VtV).trace)
    let X0 : Matrix r r ℝ := (frob + eps)⁻¹ • (1 : Matrix r r ℝ)
    let Xc := newtonSchulzCoreIter a b c UtU VtV nSteps X0
    U * Xc

/-- Definitional expansion of `newtonSchulz5LowRank`. -/
theorem newtonSchulz5LowRank_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (a b c eps : ℝ) (nSteps : ℕ)
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    newtonSchulz5LowRank a b c eps nSteps U V =
      if Fintype.card n < Fintype.card m then
        let X0 : Matrix r r ℝ :=
          (Real.sqrt (((Vᵀ * V) * (Uᵀ * U)).trace) + eps)⁻¹ • (1 : Matrix r r ℝ)
        U * (newtonSchulzCoreIter a b c (Vᵀ * V) (Uᵀ * U) nSteps X0)ᵀ
      else
        let X0 : Matrix r r ℝ :=
          (Real.sqrt (((Uᵀ * U) * (Vᵀ * V)).trace) + eps)⁻¹ • (1 : Matrix r r ℝ)
        U * newtonSchulzCoreIter a b c (Uᵀ * U) (Vᵀ * V) nSteps X0 := rfl

/-- **Full equivalence between `NewtonSchulz5_LowRank` (Algorithm 4) and `NewtonSchulz5`
(Algorithm 3)**: reconstructing `newtonSchulz5LowRank a b c eps nSteps U V * Vᵀ` equals
`newtonSchulz5 a b c eps nSteps (U * Vᵀ)` unconditionally for all `a, b, c, eps, nSteps, U, V`. -/
theorem newtonSchulz5LowRank_mul_transpose {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (a b c eps : ℝ) (nSteps : ℕ)
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    newtonSchulz5LowRank a b c eps nSteps U V * Vᵀ =
      newtonSchulz5 a b c eps nSteps (U * Vᵀ) := by
  rw [newtonSchulz5LowRank_def, newtonSchulz5_eq_iter]
  have hfrob : Real.sqrt (((Uᵀ * U) * (Vᵀ * V)).trace) = Matrix.matrixFrobNorm (U * Vᵀ) :=
    (frobenius_norm_mul_transpose_eq_sqrt_trace U V).symm
  have hfrobSwap : Real.sqrt (((Vᵀ * V) * (Uᵀ * U)).trace) = Matrix.matrixFrobNorm (U * Vᵀ) := by
    rw [Matrix.trace_mul_comm (Vᵀ * V) (Uᵀ * U), hfrob]
  split_ifs
  · dsimp only
    rw [hfrobSwap]
    let s : ℝ := (Matrix.matrixFrobNorm (U * Vᵀ) + eps)⁻¹
    have hT : (U * (newtonSchulzCoreIter a b c (Vᵀ * V) (Uᵀ * U) nSteps (s • 1))ᵀ) * Vᵀ =
        (V * newtonSchulzCoreIter a b c (Vᵀ * V) (Uᵀ * U) nSteps (s • 1) * Uᵀ)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have harg : V * (s • (1 : Matrix r r ℝ)) * Uᵀ = (s • (U * Vᵀ))ᵀ := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_smul,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hT, mul_newtonSchulzCoreIter_mul_transpose, harg, newtonSchulzIter_transpose]
  · dsimp only
    rw [hfrob, mul_newtonSchulzCoreIter_mul_transpose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- Dual right-factor reconstruction for `NewtonSchulz5_LowRank`:
`U * (newtonSchulz5LowRank a b c eps nSteps V U)ᵀ = newtonSchulz5 a b c eps nSteps (U * Vᵀ)`. -/
theorem mul_newtonSchulz5LowRank_transpose {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (a b c eps : ℝ) (nSteps : ℕ)
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    U * (newtonSchulz5LowRank a b c eps nSteps V U)ᵀ =
      newtonSchulz5 a b c eps nSteps (U * Vᵀ) := by
  have h := congrArg Matrix.transpose (newtonSchulz5LowRank_mul_transpose a b c eps nSteps V U)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, newtonSchulz5_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose] at h
  exact h

end LowRankNewtonSchulz5

/-! ### 4. Calibration Matrix and LoFT-Muon Momentum Recurrence (Algorithm 5) -/

section LoFTMuonMomentum

/-- Momentum calibration matrix `C_k^V = (V_{k-1}ᵀ * V_k) * (V_kᵀ * V_k).pinv` from Algorithm 5,
extended unconditionally via the Moore–Penrose pseudoinverse. -/
noncomputable def muonCalib {n r : Type*} [Fintype n] [Fintype r]
    (Vprev Vcurr : Matrix n r ℝ) : Matrix r r ℝ :=
  (Vprevᵀ * Vcurr) * (Vcurrᵀ * Vcurr).pinv

/-- Definitional expansion of `muonCalib`. -/
theorem muonCalib_def {n r : Type*} [Fintype n] [Fintype r]
    (Vprev Vcurr : Matrix n r ℝ) :
    muonCalib Vprev Vcurr = (Vprevᵀ * Vcurr) * (Vcurrᵀ * Vcurr).pinv := rfl

/-- When `Vcurr` has full column rank, `muonCalib` simplifies to
`(Vprevᵀ * Vcurr) * (Vcurrᵀ * Vcurr)⁻¹`. -/
theorem muonCalib_eq_inv_of_mulVec_injective {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Vprev : Matrix n r ℝ) {Vcurr : Matrix n r ℝ} (hV : Function.Injective Vcurr.mulVec) :
    muonCalib Vprev Vcurr = (Vprevᵀ * Vcurr) * (Vcurrᵀ * Vcurr)⁻¹ := by
  rw [muonCalib_def, Matrix.IsUnit.pinv_eq_inv (isUnit_transpose_mul_self_of_mulVec_injective hV)]

/-- Fundamental calibration identity: `muonCalib Vprev Vcurr * Vcurrᵀ = Vprevᵀ * projCol Vcurr`. -/
theorem muonCalib_mul_transpose {n r : Type*} [Fintype n] [Fintype r]
    (Vprev Vcurr : Matrix n r ℝ) :
    muonCalib Vprev Vcurr * Vcurrᵀ = Vprevᵀ * projCol Vcurr := by
  simp only [muonCalib_def, projCol_def, Matrix.mul_assoc]

/-- Self-calibration identity: `muonCalib V V * Vᵀ = Vᵀ`. -/
theorem muonCalib_self_mul_transpose {n r : Type*} [Fintype n] [Fintype r] (V : Matrix n r ℝ) :
    muonCalib V V * Vᵀ = Vᵀ := by
  rw [muonCalib_mul_transpose, mul_projCol_self]

private lemma mul_muonCalib_transpose {m n r : Type*} [Fintype m] [Fintype r]
    (U Uprev : Matrix m r ℝ) (M : Matrix n r ℝ) :
    U * (M * muonCalib Uprev U)ᵀ = projCol U * (Uprev * Mᵀ) := by
  rw [Matrix.transpose_mul, muonCalib_def, Matrix.transpose_mul]
  have hBH : (Uᵀ * U).IsHermitian := by
    change (Uᵀ * U)ᴴ = Uᵀ * U
    rw [conjTranspose_eq_transpose_real, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hpinvT : (Uᵀ * U).pinvᵀ = (Uᵀ * U).pinv := by
    rw [← conjTranspose_eq_transpose_real, ← Matrix.pinv_conjTranspose, hBH.eq]
  rw [hpinvT, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [projCol_def, Matrix.mul_assoc]

/-- Unnormalized LoFT-Muon first-moment recurrence from Algorithm 5:
`m_0 = 0`,
`m_{k+1} = μ • (m_k * muonCalib (V k) (V (k + 1))) + scaledGradU (g (k + 1)) (V (k + 1))`. -/
noncomputable def loftMuonMom {m n r : Type*} [Fintype n] [Fintype r]
    (μ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) : ℕ → Matrix m r ℝ
  | 0 => 0
  | k + 1 =>
      μ • (loftMuonMom μ V g k * muonCalib (V k) (V (k + 1))) +
        scaledGradU (g (k + 1)) (V (k + 1))

/-- Initial momentum is zero. -/
@[simp, grind =] theorem loftMuonMom_zero {m n r : Type*} [Fintype n] [Fintype r]
    (μ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) :
    loftMuonMom μ V g 0 = 0 := rfl

/-- Step recurrence for `loftMuonMom`. -/
@[simp, grind =] theorem loftMuonMom_succ {m n r : Type*} [Fintype n] [Fintype r]
    (μ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    loftMuonMom μ V g (k + 1) =
      μ • (loftMuonMom μ V g k * muonCalib (V k) (V (k + 1))) +
        scaledGradU (g (k + 1)) (V (k + 1)) := rfl

/-- Sequentially projected gradient `g_i * ∏_{j=i}^k P_{V_j}` (for `i ≤ k`) without requiring
`[DecidableEq n]`. -/
noncomputable def seqProjRight {m n r : Type*} [Fintype n] [Fintype r]
    (g : ℕ → Matrix m n ℝ) (V : ℕ → Matrix n r ℝ) (i : ℕ) : ℕ → Matrix m n ℝ
  | 0 => g 0 * projCol (V 0)
  | k + 1 =>
      if i ≤ k then seqProjRight g V i k * projCol (V (k + 1))
      else g (k + 1) * projCol (V (k + 1))

/-- Evaluation of `seqProjRight` at step `k + 1` when `i ≤ k`. -/
theorem seqProjRight_succ_of_le {m n r : Type*} [Fintype n] [Fintype r]
    (g : ℕ → Matrix m n ℝ) (V : ℕ → Matrix n r ℝ) {i k : ℕ} (hik : i ≤ k) :
    seqProjRight g V i (k + 1) = seqProjRight g V i k * projCol (V (k + 1)) := by
  simp [seqProjRight, hik]

/-- Diagonal evaluation `seqProjRight g V (k + 1) (k + 1) = g (k + 1) * projCol (V (k + 1))`. -/
@[simp] theorem seqProjRight_succ_self {m n r : Type*} [Fintype n] [Fintype r]
    (g : ℕ → Matrix m n ℝ) (V : ℕ → Matrix n r ℝ) (k : ℕ) :
    seqProjRight g V (k + 1) (k + 1) = g (k + 1) * projCol (V (k + 1)) := by
  simp [seqProjRight]

/-- Sequential orthogonal projector product `∏_{j=i}^k projCol (V j)`. -/
noncomputable def seqProjCol {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (V : ℕ → Matrix n r ℝ) (i : ℕ) : ℕ → Matrix n n ℝ
  | 0 => if i = 0 then projCol (V 0) else 1
  | k + 1 =>
      if i ≤ k then seqProjCol V i k * projCol (V (k + 1))
      else if i = k + 1 then projCol (V (k + 1)) else 1

/-- Bridges `seqProjRight g V i k` to `g i * seqProjCol V i k` for `i ≤ k`. -/
theorem seqProjRight_eq_mul_seqProjCol {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (g : ℕ → Matrix m n ℝ) (V : ℕ → Matrix n r ℝ) {i k : ℕ} (hik : i ≤ k) :
    seqProjRight g V i k = g i * seqProjCol V i k := by
  induction k with
  | zero =>
      have hi : i = 0 := Nat.le_zero.mp hik
      subst hi; simp [seqProjRight, seqProjCol]
  | succ k ih =>
      rcases Nat.lt_or_eq_of_le hik with hlt | rfl
      · have hle : i ≤ k := Nat.lt_succ_iff.mp hlt
        rw [seqProjRight_succ_of_le g V hle, ih hle]
        simp [seqProjCol, hle, Matrix.mul_assoc]
      · simp [seqProjRight, seqProjCol]

/-- Single-step reconstruction of `loftMuonMom`:
`loftMuonMom μ V g (k + 1) * (V (k + 1))ᵀ =`
`μ • ((loftMuonMom μ V g k * (V k)ᵀ) * projCol (V (k + 1))) + g (k + 1) * projCol (V (k + 1))`. -/
theorem loftMuonMom_succ_mul_transpose {m n r : Type*} [Fintype n] [Fintype r]
    (μ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    loftMuonMom μ V g (k + 1) * (V (k + 1))ᵀ =
      μ • ((loftMuonMom μ V g k * (V k)ᵀ) * projCol (V (k + 1))) +
        g (k + 1) * projCol (V (k + 1)) := by
  rw [loftMuonMom_succ, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc,
    muonCalib_mul_transpose, ← Matrix.mul_assoc, scaledGradU_mul_transpose]

private lemma sum_mul_right {ι m n k : Type*} [Fintype n] (s : Finset ι)
    (f : ι → Matrix m n ℝ) (B : Matrix n k ℝ) :
    (∑ i ∈ s, f i) * B = ∑ i ∈ s, f i * B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Matrix.add_mul, ih, Finset.sum_insert ha]

/-- **Closed-form sequentially projected momentum identity** for LoFT-Muon:
`loftMuonMom μ V g k * (V k)ᵀ = ∑ i ∈ Finset.Icc 1 k, μ ^ (k - i) • seqProjRight g V i k`. -/
theorem loftMuonMom_mul_transpose {m n r : Type*} [Fintype n] [Fintype r]
    (μ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    loftMuonMom μ V g k * (V k)ᵀ =
      ∑ i ∈ Finset.Icc 1 k, μ ^ (k - i) • seqProjRight g V i k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [loftMuonMom_succ_mul_transpose, ih, sum_mul_right, Finset.smul_sum]
      conv_rhs => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
      rw [Nat.sub_self, pow_zero, one_smul, seqProjRight_succ_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
      rw [seqProjRight_succ_of_le g V hik, Matrix.smul_mul, smul_smul,
        ← pow_succ', Nat.succ_sub hik]

/-- Explicit `seqProjCol` form of `loftMuonMom_mul_transpose`. -/
theorem loftMuonMom_mul_transpose_eq_sum_mul_seqProjCol {m n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] (μ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    loftMuonMom μ V g k * (V k)ᵀ =
      ∑ i ∈ Finset.Icc 1 k, μ ^ (k - i) • (g i * seqProjCol V i k) := by
  rw [loftMuonMom_mul_transpose]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [seqProjRight_eq_mul_seqProjCol g V (Finset.mem_Icc.mp hi).2]

/-- **Low-rank Newton–Schulz5 on LoFT-Muon momentum**:
`newtonSchulz5LowRank a b c eps nSteps (loftMuonMom μ V g k) (V k) * (V k)ᵀ` equals
`newtonSchulz5 a b c eps nSteps (loftMuonMom μ V g k * (V k)ᵀ)`. -/
theorem newtonSchulz5LowRank_loftMuonMom {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (a b c eps μ : ℝ) (nSteps : ℕ)
    (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    newtonSchulz5LowRank a b c eps nSteps (loftMuonMom μ V g k) (V k) * (V k)ᵀ =
      newtonSchulz5 a b c eps nSteps (loftMuonMom μ V g k * (V k)ᵀ) :=
  newtonSchulz5LowRank_mul_transpose a b c eps nSteps (loftMuonMom μ V g k) (V k)

/-- **Full-row-rank recovery of Muon's momentum**: if `V j` has full row rank for all
`1 ≤ j ≤ k`, then `loftMuonMom μ V g k * (V k)ᵀ = ∑ i ∈ Finset.Icc 1 k, μ ^ (k - i) • g i`. -/
theorem loftMuonMom_mul_transpose_eq_of_vecMul_injective {m n r : Type*} [Fintype n] [Fintype r]
    (μ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ)
    (hV : ∀ j, 1 ≤ j → j ≤ k → Function.Injective (V j).vecMul) :
    loftMuonMom μ V g k * (V k)ᵀ =
      ∑ i ∈ Finset.Icc 1 k, μ ^ (k - i) • g i := by
  classical
  rw [loftMuonMom_mul_transpose]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  have hseq : ∀ t, i ≤ t → t ≤ k → seqProjRight g V i t = g i := by
    intro t hit htk
    induction t with
    | zero => omega
    | succ t ih =>
        rcases Nat.lt_or_eq_of_le hit with hlt | rfl
        · have hle : i ≤ t := Nat.lt_succ_iff.mp hlt
          rw [seqProjRight_succ_of_le g V hle, ih hle (Nat.le_of_succ_le htk),
            projCol_eq_one_of_vecMul_injective (hV (t + 1) (by omega) htk), Matrix.mul_one]
        · rw [seqProjRight_succ_self,
            projCol_eq_one_of_vecMul_injective (hV (t + 1) hi1 htk), Matrix.mul_one]
  rw [hseq k hik le_rfl]

end LoFTMuonMomentum

/-! ### 5. Full `MuonState` (Algorithm 2) and `LoFTMuonState` (Algorithm 5) -/

section OptimizerStates

/-- State of the full-matrix Muon optimizer (Algorithm 2): parameter matrix `W` and momentum
buffer `mMom`. -/
@[ext]
structure MuonState (m n : Type*) where
  /-- Current parameter matrix `W_k`. -/
  W : Matrix m n ℝ
  /-- Current first-order momentum matrix `m_k`. -/
  mMom : Matrix m n ℝ

/-- Initial Muon state at weight matrix `W₀` with zero momentum (`m_0 = 0`). -/
def MuonState.init {m n : Type*} (W₀ : Matrix m n ℝ) : MuonState m n where
  W := W₀
  mMom := 0

/-- Single step of Muon (Algorithm 2) given full gradient `gW`. -/
noncomputable def muonStep {m n : Type*} [Fintype m] [Fintype n]
    (a b c eps μ η : ℝ) (nSteps : ℕ) (st : MuonState m n) (gW : Matrix m n ℝ) :
    MuonState m n where
  W := st.W - η • newtonSchulz5 a b c eps nSteps (μ • st.mMom + gW)
  mMom := μ • st.mMom + gW

/-- `k`-step rollout of Muon (Algorithm 2) along a gradient sequence `g : ℕ → Matrix m n ℝ`. -/
noncomputable def muonRollout {m n : Type*} [Fintype m] [Fintype n]
    (a b c eps μ : ℝ) (η : ℕ → ℝ) (nSteps : ℕ)
    (W₀ : Matrix m n ℝ) (g : ℕ → Matrix m n ℝ) : ℕ → MuonState m n
  | 0 => MuonState.init W₀
  | k + 1 =>
      muonStep a b c eps μ (η (k + 1)) nSteps
        (muonRollout a b c eps μ η nSteps W₀ g k) (g (k + 1))

/-- Base case of `muonRollout`. -/
@[simp] theorem muonRollout_zero {m n : Type*} [Fintype m] [Fintype n]
    (a b c eps μ : ℝ) (η : ℕ → ℝ) (nSteps : ℕ)
    (W₀ : Matrix m n ℝ) (g : ℕ → Matrix m n ℝ) :
    muonRollout a b c eps μ η nSteps W₀ g 0 = MuonState.init W₀ := rfl

/-- Step case of `muonRollout`. -/
@[simp] theorem muonRollout_succ {m n : Type*} [Fintype m] [Fintype n]
    (a b c eps μ : ℝ) (η : ℕ → ℝ) (nSteps : ℕ)
    (W₀ : Matrix m n ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    muonRollout a b c eps μ η nSteps W₀ g (k + 1) =
      muonStep a b c eps μ (η (k + 1)) nSteps
        (muonRollout a b c eps μ η nSteps W₀ g k) (g (k + 1)) := rfl

/-- Closed-form momentum of `muonRollout` at step `k`. -/
theorem muonRollout_mMom_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (a b c eps μ : ℝ) (η : ℕ → ℝ) (nSteps : ℕ)
    (W₀ : Matrix m n ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    (muonRollout a b c eps μ η nSteps W₀ g k).mMom =
      ∑ i ∈ Finset.Icc 1 k, μ ^ (k - i) • g i := by
  induction k with
  | zero => simp [MuonState.init]
  | succ k ih =>
      rw [muonRollout_succ, muonStep, ih, Finset.smul_sum]
      conv_rhs => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
      rw [Nat.sub_self, pow_zero, one_smul]
      refine congrArg (· + g (k + 1)) (Finset.sum_congr rfl fun i hi ↦ ?_)
      have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
      rw [smul_smul, ← pow_succ', Nat.succ_sub hik]

/-- State of the LoFT-Muon optimizer (Algorithm 5): current factors `(U, V)`, previous factors
`(Uprev, Vprev)` for momentum calibration, calibrated moments `(mU, mV)`, and the alternating
update flag `updateU`. -/
@[ext]
structure LoFTMuonState (m n r : Type*) where
  /-- Current left factor `U_k`. -/
  U : Matrix m r ℝ
  /-- Current right factor `V_k`. -/
  V : Matrix n r ℝ
  /-- Previous left factor `U_{k-1}` used to compute `C_k^U`. -/
  Uprev : Matrix m r ℝ
  /-- Previous right factor `V_{k-1}` used to compute `C_k^V`. -/
  Vprev : Matrix n r ℝ
  /-- Left-factor first-order momentum `m^U`. -/
  mU : Matrix m r ℝ
  /-- Right-factor first-order momentum `m^V`. -/
  mV : Matrix n r ℝ
  /-- Alternating update flag (`true` updates `U`, `false` updates `V`, matching Algorithm 5). -/
  updateU : Bool

/-- Initial LoFT-Muon state from `(U₀, V₀)` with zero moments and `updateU = false`. -/
def LoFTMuonState.init {m n r : Type*} (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) :
    LoFTMuonState m n r where
  U := U₀
  V := V₀
  Uprev := U₀
  Vprev := V₀
  mU := 0
  mV := 0
  updateU := false

/-- Single step of LoFT-Muon (Algorithm 5) with weight decay `lam`, learning rate `η` (for
`(1 - lam * η)`), and update multiplier `scaleUpdate`: setting `scaleUpdate = 1` matches the
literal pseudocode `U_{k+1} = (1 - λ η_k) U_k - ΔU` of Algorithm 5, while `scaleUpdate = η`
matches the `η_k`-scaled step convention of Algorithm 2 (`Muon`). -/
noncomputable def loftMuonStep {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (a b c eps μ lam η scaleUpdate : ℝ) (nSteps : ℕ)
    (st : LoFTMuonState m n r) (gW : Matrix m n ℝ) : LoFTMuonState m n r :=
  let mU' := μ • (st.mU * muonCalib st.Vprev st.V) + scaledGradU gW st.V
  let mV' := μ • (st.mV * muonCalib st.Uprev st.U) + scaledGradV gW st.U
  let U' :=
    if st.updateU then
      (1 - lam * η) • st.U - scaleUpdate • newtonSchulz5LowRank a b c eps nSteps mU' st.V
    else st.U
  let V' :=
    if st.updateU then st.V
    else (1 - lam * η) • st.V - scaleUpdate • newtonSchulz5LowRank a b c eps nSteps mV' st.U
  { U := U'
    V := V'
    Uprev := st.U
    Vprev := st.V
    mU := mU'
    mV := mV'
    updateU := !st.updateU }

/-- Exact single-step full-weight reconstruction for `loftMuonStep`: in both alternating branches,
the updated full weight `W₀ + U' * V'ᵀ` applies weight decay `(1 - lam * η)` to `U * Vᵀ` and
subtracts `scaleUpdate` times `newtonSchulz5` applied to the reconstructed calibrated momentum. -/
theorem loftMuonStep_reconstruct_weight {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (a b c eps μ lam η scaleUpdate : ℝ) (nSteps : ℕ)
    (W₀ : Matrix m n ℝ) (st : LoFTMuonState m n r) (gW : Matrix m n ℝ) :
    let st' := loftMuonStep a b c eps μ lam η scaleUpdate nSteps st gW
    W₀ + st'.U * st'.Vᵀ =
      if st.updateU then
        W₀ + (1 - lam * η) • (st.U * st.Vᵀ) -
          scaleUpdate • newtonSchulz5 a b c eps nSteps (st'.mU * st.Vᵀ)
      else
        W₀ + (1 - lam * η) • (st.U * st.Vᵀ) -
          scaleUpdate • newtonSchulz5 a b c eps nSteps (st.U * st'.mVᵀ) := by
  intro st'
  dsimp only [st', loftMuonStep]
  split_ifs
  · rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, newtonSchulz5LowRank_mul_transpose]
    abel
  · rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_newtonSchulz5LowRank_transpose]
    abel

/-- **Single-step full-row-rank recovery of Muon's momentum and orthogonalized update direction**:
if `st.V` (when `st.updateU = true`) or `st.U` (when `st.updateU = false`) has full row rank,
then the active LoFT-Muon branch reconstructs the exact unprojected momentum update
`μ • mPrev + gW` and the exact `newtonSchulz5` orthogonalized direction. -/
theorem loftMuonStep_reconstruct_of_vecMul_injective {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq r] (a b c eps μ lam η scaleUpdate : ℝ) (nSteps : ℕ)
    (W₀ : Matrix m n ℝ) (st : LoFTMuonState m n r) (gW : Matrix m n ℝ)
    (hV : st.updateU = true → Function.Injective st.V.vecMul)
    (hU : st.updateU = false → Function.Injective st.U.vecMul) :
    let st' := loftMuonStep a b c eps μ lam η scaleUpdate nSteps st gW
    if st.updateU then
      st'.mU * st.Vᵀ = μ • (st.mU * st.Vprevᵀ) + gW ∧
      W₀ + st'.U * st'.Vᵀ =
        W₀ + (1 - lam * η) • (st.U * st.Vᵀ) -
          scaleUpdate • newtonSchulz5 a b c eps nSteps (μ • (st.mU * st.Vprevᵀ) + gW)
    else
      st.U * st'.mVᵀ = μ • (st.Uprev * st.mVᵀ) + gW ∧
      W₀ + st'.U * st'.Vᵀ =
        W₀ + (1 - lam * η) • (st.U * st.Vᵀ) -
          scaleUpdate • newtonSchulz5 a b c eps nSteps (μ • (st.Uprev * st.mVᵀ) + gW) := by
  classical
  intro st'
  have hrec := loftMuonStep_reconstruct_weight a b c eps μ lam η scaleUpdate nSteps W₀ st gW
  dsimp only at hrec
  by_cases h : st.updateU = true
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)] at hrec ⊢
    have hm : st'.mU * st.Vᵀ = μ • (st.mU * st.Vprevᵀ) + gW := by
      dsimp only [st']
      rw [loftMuonStep, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc,
        muonCalib_mul_transpose, ← Matrix.mul_assoc, scaledGradU_mul_transpose,
        projCol_eq_one_of_vecMul_injective (hV h), Matrix.mul_one, Matrix.mul_one]
    exact ⟨hm, hm ▸ hrec⟩
  · have hf : st.updateU = false := Bool.eq_false_iff.mpr h
    rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)] at hrec ⊢
    have hm : st.U * st'.mVᵀ = μ • (st.Uprev * st.mVᵀ) + gW := by
      dsimp only [st']
      rw [loftMuonStep, Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add,
        Matrix.mul_smul, mul_muonCalib_transpose, mul_scaledGradV_transpose,
        projCol_eq_one_of_vecMul_injective (hU hf), Matrix.one_mul, Matrix.one_mul]
    exact ⟨hm, hm ▸ hrec⟩

/-- `k`-step rollout of LoFT-Muon (Algorithm 5) along a gradient sequence `g : ℕ → Matrix m n ℝ`.
-/
noncomputable def loftMuonRollout {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (a b c eps μ lam : ℝ) (η scaleUpdate : ℕ → ℝ) (nSteps : ℕ)
    (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) : ℕ → LoFTMuonState m n r
  | 0 => LoFTMuonState.init U₀ V₀
  | k + 1 =>
      loftMuonStep a b c eps μ lam (η (k + 1)) (scaleUpdate (k + 1)) nSteps
        (loftMuonRollout a b c eps μ lam η scaleUpdate nSteps U₀ V₀ g k) (g (k + 1))

/-- Base case of `loftMuonRollout`. -/
@[simp] theorem loftMuonRollout_zero {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (a b c eps μ lam : ℝ) (η scaleUpdate : ℕ → ℝ) (nSteps : ℕ)
    (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) :
    loftMuonRollout a b c eps μ lam η scaleUpdate nSteps U₀ V₀ g 0 =
      LoFTMuonState.init U₀ V₀ := rfl

/-- Step case of `loftMuonRollout`. -/
@[simp] theorem loftMuonRollout_succ {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (a b c eps μ lam : ℝ) (η scaleUpdate : ℕ → ℝ) (nSteps : ℕ)
    (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    loftMuonRollout a b c eps μ lam η scaleUpdate nSteps U₀ V₀ g (k + 1) =
      loftMuonStep a b c eps μ lam (η (k + 1)) (scaleUpdate (k + 1)) nSteps
        (loftMuonRollout a b c eps μ lam η scaleUpdate nSteps U₀ V₀ g k) (g (k + 1)) := rfl

/-- Identifies `(loftMuonRollout ... k).mU` with `loftMuonMom` along the sequence
`j ↦ (loftMuonRollout ... j).Vprev`. -/
theorem loftMuonRollout_mU_eq_loftMuonMom {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (a b c eps μ lam : ℝ) (η scaleUpdate : ℕ → ℝ) (nSteps : ℕ)
    (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    (loftMuonRollout a b c eps μ lam η scaleUpdate nSteps U₀ V₀ g k).mU =
      loftMuonMom μ
        (fun j ↦ (loftMuonRollout a b c eps μ lam η scaleUpdate nSteps U₀ V₀ g j).Vprev)
        g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [loftMuonRollout_succ, loftMuonMom_succ, ← ih]
      rfl

/-- **Full-row-rank equivalence between `LoFT-Muon` (Algorithm 5) and `Muon` (Algorithm 2)**:
when weight decay `lam = 0`, `scaleUpdate = η`, and every visited factor `(st j).U, (st j).V`
(`j < k`) has full row rank, LoFT-Muon reproduces Muon's exact momentum on both factors and the
exact Muon parameter trajectory `W₀ + (st k).U * (st k).Vᵀ = (muonRollout ... k).W`. -/
theorem loftMuonRollout_eq_muonRollout_of_vecMul_injective {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (a b c eps μ : ℝ) (η scaleUpdate : ℕ → ℝ) (nSteps : ℕ)
    (W₀ : Matrix m n ℝ) (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ)
    (g : ℕ → Matrix m n ℝ) (k : ℕ)
    (hScale : ∀ j, j ≤ k → scaleUpdate j = η j)
    (hRank : ∀ j, j < k →
      Function.Injective
        (loftMuonRollout a b c eps μ 0 η scaleUpdate nSteps U₀ V₀ g j).U.vecMul ∧
      Function.Injective
        (loftMuonRollout a b c eps μ 0 η scaleUpdate nSteps U₀ V₀ g j).V.vecMul) :
    let st := loftMuonRollout a b c eps μ 0 η scaleUpdate nSteps U₀ V₀ g k
    let mst := muonRollout a b c eps μ η nSteps (W₀ + U₀ * V₀ᵀ) g k
    st.mU * st.Vprevᵀ = mst.mMom ∧
      st.Uprev * st.mVᵀ = mst.mMom ∧
      W₀ + st.U * st.Vᵀ = mst.W := by
  classical
  induction k with
  | zero =>
      simp [LoFTMuonState.init, MuonState.init]
  | succ k ih =>
      have ihk := ih (fun j hj ↦ hScale j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hRank j (Nat.lt_succ_of_lt hj))
      rcases ihk with ⟨hmU, hmV, hW⟩
      have hUk : Function.Injective
          (loftMuonRollout a b c eps μ 0 η scaleUpdate nSteps U₀ V₀ g k).U.vecMul :=
        (hRank k (Nat.lt_succ_self k)).1
      have hVk : Function.Injective
          (loftMuonRollout a b c eps μ 0 η scaleUpdate nSteps U₀ V₀ g k).V.vecMul :=
        (hRank k (Nat.lt_succ_self k)).2
      let stk := loftMuonRollout a b c eps μ 0 η scaleUpdate nSteps U₀ V₀ g k
      let mstk := muonRollout a b c eps μ η nSteps (W₀ + U₀ * V₀ᵀ) g k
      have hstep := loftMuonStep_reconstruct_of_vecMul_injective
        a b c eps μ 0 (η (k + 1)) (scaleUpdate (k + 1)) nSteps W₀ stk (g (k + 1))
        (fun _ ↦ hVk) (fun _ ↦ hUk)
      dsimp only at hstep
      have hsc : scaleUpdate (k + 1) = η (k + 1) := hScale (k + 1) le_rfl
      have hmU' : (loftMuonStep a b c eps μ 0 (η (k + 1)) (scaleUpdate (k + 1)) nSteps
            stk (g (k + 1))).mU * stk.Vᵀ = μ • mstk.mMom + g (k + 1) := by
        rw [loftMuonStep, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc,
          muonCalib_mul_transpose, ← Matrix.mul_assoc, scaledGradU_mul_transpose,
          projCol_eq_one_of_vecMul_injective hVk, Matrix.mul_one, Matrix.mul_one]
        change μ • (stk.mU * stk.Vprevᵀ) + g (k + 1) = μ • mstk.mMom + g (k + 1)
        rw [hmU]
      have hmV' : stk.U * (loftMuonStep a b c eps μ 0 (η (k + 1)) (scaleUpdate (k + 1)) nSteps
            stk (g (k + 1))).mVᵀ = μ • mstk.mMom + g (k + 1) := by
        rw [loftMuonStep, Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add,
          Matrix.mul_smul, mul_muonCalib_transpose, mul_scaledGradV_transpose,
          projCol_eq_one_of_vecMul_injective hUk, Matrix.one_mul, Matrix.one_mul]
        change μ • (stk.Uprev * stk.mVᵀ) + g (k + 1) = μ • mstk.mMom + g (k + 1)
        rw [hmV]
      refine ⟨hmU', hmV', ?_⟩
      change W₀ + (loftMuonStep a b c eps μ 0 (η (k + 1)) (scaleUpdate (k + 1)) nSteps
          stk (g (k + 1))).U *
        (loftMuonStep a b c eps μ 0 (η (k + 1)) (scaleUpdate (k + 1)) nSteps
          stk (g (k + 1))).Vᵀ =
        mstk.W - η (k + 1) • newtonSchulz5 a b c eps nSteps (μ • mstk.mMom + g (k + 1))
      rw [hsc]
      by_cases hu : stk.updateU = true
      · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hu)] at hstep
        have hW' := hstep.2
        rw [zero_mul, sub_zero, one_smul, hsc, hmU, hW] at hW'
        exact hW'
      · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hu hp)] at hstep
        have hW' := hstep.2
        rw [zero_mul, sub_zero, one_smul, hsc, hmV, hW] at hW'
        exact hW'

section Feedback

open scoped Matrix.Norms.Frobenius

/-- Closed-loop `k`-step Muon rollout driven by Frobenius gradients `gradient f st.W`. -/
noncomputable def muonFeedback {m n : Type*} [Fintype m] [Fintype n]
    (a b c eps μ : ℝ) (η : ℕ → ℝ) (nSteps : ℕ)
    (f : Matrix m n ℝ → ℝ) (W₀ : Matrix m n ℝ) : ℕ → MuonState m n
  | 0 => MuonState.init W₀
  | k + 1 =>
      let st := muonFeedback a b c eps μ η nSteps f W₀ k
      muonStep a b c eps μ (η (k + 1)) nSteps st (gradient f st.W)

/-- Closed-loop `k`-step LoFT-Muon rollout driven by Frobenius gradients
`gradient f (W₀ + st.U * st.Vᵀ)`. -/
noncomputable def loftMuonFeedback {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (a b c eps μ lam : ℝ) (η scaleUpdate : ℕ → ℝ) (nSteps : ℕ)
    (f : Matrix m n ℝ → ℝ) (W₀ : Matrix m n ℝ)
    (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) : ℕ → LoFTMuonState m n r
  | 0 => LoFTMuonState.init U₀ V₀
  | k + 1 =>
      let st := loftMuonFeedback a b c eps μ lam η scaleUpdate nSteps f W₀ U₀ V₀ k
      loftMuonStep a b c eps μ lam (η (k + 1)) (scaleUpdate (k + 1)) nSteps
        st (gradient f (W₀ + st.U * st.Vᵀ))

/-- **Closed-loop full-row-rank equivalence between `LoFT-Muon` and `Muon` on a differentiable
loss `f`**: under `lam = 0`, `scaleUpdate = η`, and full row rank along the trajectory, the
closed-loop gradient evaluations `gradient f (W₀ + U_k * V_kᵀ)` and `gradient f W_k` agree and
both trajectories coincide for all `k`. -/
theorem loftMuonFeedback_eq_muonFeedback_of_vecMul_injective {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (a b c eps μ : ℝ) (η scaleUpdate : ℕ → ℝ) (nSteps : ℕ)
    (f : Matrix m n ℝ → ℝ) (W₀ : Matrix m n ℝ)
    (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) (k : ℕ)
    (hScale : ∀ j, j ≤ k → scaleUpdate j = η j)
    (hRank : ∀ j, j < k →
      Function.Injective
        (loftMuonFeedback a b c eps μ 0 η scaleUpdate nSteps f W₀ U₀ V₀ j).U.vecMul ∧
      Function.Injective
        (loftMuonFeedback a b c eps μ 0 η scaleUpdate nSteps f W₀ U₀ V₀ j).V.vecMul) :
    let st := loftMuonFeedback a b c eps μ 0 η scaleUpdate nSteps f W₀ U₀ V₀ k
    let mst := muonFeedback a b c eps μ η nSteps f (W₀ + U₀ * V₀ᵀ) k
    st.mU * st.Vprevᵀ = mst.mMom ∧
      st.Uprev * st.mVᵀ = mst.mMom ∧
      W₀ + st.U * st.Vᵀ = mst.W := by
  let g : ℕ → Matrix m n ℝ := fun j ↦
    match j with
    | 0 => 0
    | j' + 1 =>
        let stj := loftMuonFeedback a b c eps μ 0 η scaleUpdate nSteps f W₀ U₀ V₀ j'
        gradient f (W₀ + stj.U * stj.Vᵀ)
  have hL : ∀ t,
      loftMuonFeedback a b c eps μ 0 η scaleUpdate nSteps f W₀ U₀ V₀ t =
        loftMuonRollout a b c eps μ 0 η scaleUpdate nSteps U₀ V₀ g t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [loftMuonFeedback, loftMuonRollout_succ, ← ih]; rfl
  have hM : ∀ t, t ≤ k →
      muonFeedback a b c eps μ η nSteps f (W₀ + U₀ * V₀ᵀ) t =
        muonRollout a b c eps μ η nSteps (W₀ + U₀ * V₀ᵀ) g t := by
    intro t htk
    induction t with
    | zero => rfl
    | succ t ih =>
        have hRec := loftMuonRollout_eq_muonRollout_of_vecMul_injective a b c eps μ η scaleUpdate
          nSteps W₀ U₀ V₀ g t (fun j hj ↦ hScale j (le_trans hj (Nat.le_of_succ_le htk)))
          (fun j hj ↦ by
            simpa only [← hL j] using hRank j (lt_of_lt_of_le hj (Nat.le_of_succ_le htk)))
        have hgrad : gradient f (muonRollout a b c eps μ η nSteps (W₀ + U₀ * V₀ᵀ) g t).W =
            g (t + 1) := by
          rw [← hRec.2.2, ← hL t]
        rw [muonFeedback, muonRollout_succ, ih (Nat.le_of_succ_le htk), hgrad]
  rw [hL k, hM k le_rfl]
  exact loftMuonRollout_eq_muonRollout_of_vecMul_injective a b c eps μ η scaleUpdate nSteps
    W₀ U₀ V₀ g k hScale fun j hj ↦ by simpa only [← hL j] using hRank j hj

end Feedback

end OptimizerStates

/-! ### 6. Concrete rectangular and full-rank witnesses -/

section Witnesses

private lemma sqrt_nine_eq_three : Real.sqrt 9 = 3 := by
  have h : (9 : ℝ) = 3 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- Concrete `Fin 3 × Fin 2` (`m > n`, swap branch) witness verifying
`newtonSchulz5LowRank_mul_transpose` for `nSteps = 1` with the paper's coefficients, exact trace
norm `matrixFrobNorm (U * Vᵀ) = 3`, and nontriviality `newtonSchulz5LowRank ... ≠ 0`. -/
theorem newtonSchulz5LowRank_fin_three_two_witness :
    let U : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 2; 0, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
    Matrix.matrixFrobNorm (U * Vᵀ) = 3 ∧
      newtonSchulz5LowRank nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 1 U V * Vᵀ =
        newtonSchulz5 nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 1 (U * Vᵀ) ∧
      newtonSchulz5LowRank nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 1 U V ≠ 0 := by
  intro U V
  have hVtV : Uᵀ * U = !![1, 0; 0, 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hUtU : Vᵀ * V = !![4, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htr : ((Uᵀ * U) * (Vᵀ * V)).trace = 9 := by
    rw [hVtV, hUtU]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  have htrSwap : ((Vᵀ * V) * (Uᵀ * U)).trace = 9 := by
    rw [Matrix.trace_mul_comm, htr]
  have hfrob : Matrix.matrixFrobNorm (U * Vᵀ) = 3 := by
    rw [frobenius_norm_mul_transpose_eq_sqrt_trace, htr, sqrt_nine_eq_three]
  have hne : newtonSchulz5LowRank nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 1 U V ≠ 0 := by
    intro hzero
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) hzero
    have hcard : Fintype.card (Fin 2) < Fintype.card (Fin 3) := by decide
    rw [newtonSchulz5LowRank_def, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcard),
      htrSwap, sqrt_nine_eq_three] at h00
    simp only [newtonSchulzCoreIter_succ, newtonSchulzCoreIter_zero, newtonSchulzCoreStep_def,
      hUtU, hVtV, nsDefaultA, nsDefaultB, nsDefaultC, nsDefaultEps, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Fin.sum_univ_two, U, Matrix.zero_apply] at h00
    norm_num at h00
  exact ⟨hfrob,
    newtonSchulz5LowRank_mul_transpose nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 1 U V, hne⟩

/-- Concrete `Fin 2 × Fin 3` (`m ≤ n`, no-swap branch) witness verifying
`newtonSchulz5LowRank_mul_transpose` for `nSteps = 1` with the paper's coefficients, exact trace
norm `matrixFrobNorm (U * Vᵀ) = 3`, and nontriviality `newtonSchulz5LowRank ... ≠ 0`. -/
theorem newtonSchulz5LowRank_fin_two_three_witness :
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
    let V : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 2; 0, 1]
    Matrix.matrixFrobNorm (U * Vᵀ) = 3 ∧
      newtonSchulz5LowRank nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 1 U V * Vᵀ =
        newtonSchulz5 nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 1 (U * Vᵀ) ∧
      newtonSchulz5LowRank nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 1 U V ≠ 0 := by
  intro U V
  have hUtU : Uᵀ * U = !![4, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hVtV : Vᵀ * V = !![1, 0; 0, 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have htr : ((Uᵀ * U) * (Vᵀ * V)).trace = 9 := by
    rw [hUtU, hVtV]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hfrob : Matrix.matrixFrobNorm (U * Vᵀ) = 3 := by
    rw [frobenius_norm_mul_transpose_eq_sqrt_trace, htr, sqrt_nine_eq_three]
  have hne : newtonSchulz5LowRank nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 1 U V ≠ 0 := by
    intro hzero
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hzero
    have hcard : ¬ Fintype.card (Fin 3) < Fintype.card (Fin 2) := by decide
    rw [newtonSchulz5LowRank_def, ite_eq_right_iff.mpr fun hp ↦ False.elim (hcard hp),
      htr, sqrt_nine_eq_three] at h00
    simp only [newtonSchulzCoreIter_succ, newtonSchulzCoreIter_zero, newtonSchulzCoreStep_def,
      hUtU, hVtV, nsDefaultA, nsDefaultB, nsDefaultC, nsDefaultEps, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Fin.sum_univ_two, U, Matrix.zero_apply] at h00
    norm_num at h00
  exact ⟨hfrob,
    newtonSchulz5LowRank_mul_transpose nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 1 U V, hne⟩

/-- Concrete `Fin 2 × Fin 2` full-rank step witness confirming non-vacuity and nontrivial weight
motion of `loftMuonRollout_eq_muonRollout_of_vecMul_injective`. -/
theorem loftMuon_recovers_muon_fin_two_witness :
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let g : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 0; 0, 0]
    let η : ℕ → ℝ := fun _ ↦ 1
    let st := loftMuonRollout nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 0 0 η η 1 U₀ V₀ g 1
    let mst := muonRollout nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 0 η 1 (U₀ * V₀ᵀ) g 1
    st.mU * st.Vprevᵀ = mst.mMom ∧
      st.Uprev * st.mVᵀ = mst.mMom ∧
      st.U * st.Vᵀ = mst.W ∧
      st.U * st.Vᵀ ≠ U₀ * V₀ᵀ := by
  intro U₀ V₀ g η st mst
  have hrec := loftMuonRollout_eq_muonRollout_of_vecMul_injective
    nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 0 η η 1 0 U₀ V₀ g 1
    (fun _ _ ↦ rfl) (fun j hj ↦ by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      refine ⟨?_, ?_⟩ <;>
        · intro v w hvw
          simpa [LoFTMuonState.init, U₀, V₀] using hvw)
  simp only [zero_add] at hrec
  have hne : st.U * st.Vᵀ ≠ U₀ * V₀ᵀ := by
    rw [hrec.2.2]
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    have hcard : ¬ Fintype.card (Fin 2) < Fintype.card (Fin 2) := by decide
    have hfrob : Matrix.matrixFrobNorm (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      simp [Matrix.matrixFrobNorm_def, Fin.sum_univ_two]
    rw [muonRollout_succ, muonRollout_zero, muonStep, MuonState.init, newtonSchulz5_def,
      ite_eq_right_iff.mpr fun hp ↦ False.elim (hcard hp)] at h00
    simp only [zero_smul, zero_add, g, hfrob, newtonSchulzIter_succ, newtonSchulzIter_zero,
      newtonSchulzPolyStep_def, η, nsDefaultA, nsDefaultB, nsDefaultC, nsDefaultEps,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, U₀, V₀, Matrix.mul_one,
      Matrix.transpose_one, Matrix.one_apply] at h00
    norm_num at h00
  exact ⟨hrec.1, hrec.2.1, hrec.2.2, hne⟩

end Witnesses

end Papers.arxiv_2505_21289
