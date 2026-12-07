module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Paweł Maczuga,
   Askold Vilkha, Carlos Uriarte, Maciej Paszyński, "Collocation-based Robust Variational
   Physics-Informed Neural Networks (CRVPINN)", arXiv:2401.02300 (v1),
   https://arxiv.org/abs/2401.02300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02300.Grid
public import Papers.arxiv_2401_02300.DiscreteCalculus
public import Papers.arxiv_2401_02300.StokesFormulation
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic

/-!
# Block Matrix Decompositions for the Discrete Stokes Formulation

This module formalizes Section 3.6.1 (`main.tex:1126–1316` and `1366–1370`) of
*Collocation-based Robust Variational Physics-Informed Neural Networks (CRVPINN)*
(`arXiv:2401.02300v1`) under standard Lean axioms:

1. **Fundamental scalar building blocks** (`main.tex:1153–1160`): mass block `massBlock` (`M`),
   forward/backward stiffness blocks `stiffXPosBlock` (`K^x_+`), `stiffYPosBlock` (`K^y_+`),
   `stiffPosBlock` (`K_+`), `stiffXNegBlock` (`K^x_-`), `stiffYNegBlock` (`K^y_-`),
   `stiffNegBlock` (`K_-`), cross-derivative blocks `crossPosBlock` (`S_+`) and `crossNegBlock`
   (`S_-`), advection/coupling blocks `advXPosBlock` (`A^x_+`), `advYPosBlock` (`A^y_+`),
   `advXNegBlock` (`A^x_-`), `advYNegBlock` (`A^y_-`), equivalence `stiffPosBlock_eq_stiffNegBlock`,
   and bilinear contraction identities.
2. **Coordinate and Gram matrix representations on `StokesTilde N`**: coordinate map
   `stokesCoords` (`stokesCoords_eq_stokesTildeToFunEquiv`), 3-block vector splitting
   `stokesCoords_eq_vec3`, matrices `stokesL2Gram` (`M`, with `stokesL2Gram_eq_smul_one` and
   `stokesL2Gram_inv`), `stokesGraphGram` (`G`), `stokesBilinMatrix` (`B`) with convention
   `B_{i, j} = form (e_j) (e_i)` so `v_coord ⬝ᵥ B *ᵥ u_coord = form u v`, Euclidean embeddings
   bridging to `Matrix.gram`, symmetry, and positive definiteness for `1 ≤ N`.
3. **Explicit `fromBlocks3` decomposition of `G`** (`main.tex:1126–1316`): component bilinear
   forms `gSigma`, `gVel`, `gPress`, `gSigmaVel`, `gSigmaPress`, block matrices `stokesGSigma`,
   `stokesGVel`, `stokesGPress` (sharply `K_+ + M` for `K + M` at `main.tex:1162`),
   `stokesGSigmaVel`, `stokesGSigmaPress`, and `stokesGraphGram_eq_fromBlocks3`.
-/

namespace Papers.arxiv_2401_02300

open scoped BigOperators InnerProductSpace Matrix

public section

/-! ### Helper Bilinear Contraction Lemmas -/

private lemma l2Inner_sum_left {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → Dh N) (v : Dh N) :
    l2Inner N (∑ i ∈ s, f i) v = ∑ i ∈ s, l2Inner N (f i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, l2Inner_add_left, Finset.sum_insert ha, ih]

private lemma l2Inner_sum_right {ι : Type*} (N : ℕ) (u : Dh N) (s : Finset ι) (g : ι → Dh N) :
    l2Inner N u (∑ j ∈ s, g j) = ∑ j ∈ s, l2Inner N u (g j) := by
  simp_rw [l2Inner_comm N u, l2Inner_sum_left]

private lemma dotProduct_mulVec_of_bilin {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (B : E → F → ℝ)
    (hsumL : ∀ (s : Finset κ) (f : κ → E) (y : F),
      B (∑ j ∈ s, f j) y = ∑ j ∈ s, B (f j) y)
    (hsmulL : ∀ (c : ℝ) (x : E) (y : F), B (c • x) y = c * B x y)
    (hsumR : ∀ (x : E) (s : Finset ι) (g : ι → F),
      B x (∑ i ∈ s, g i) = ∑ i ∈ s, B x (g i))
    (hsmulR : ∀ (c : ℝ) (x : E) (y : F), B x (c • y) = c * B x y)
    (φ : ι → F) (ψ : κ → E) (u : κ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (Matrix.of (fun i j ↦ B (ψ j) (φ i)) *ᵥ u) =
      B (∑ j : κ, u j • ψ j) (∑ i : ι, v i • φ i) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  rw [hsumR]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsmulR, hsumL, Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmulL]
  ring

private lemma dotProduct_mulVec_l2Inner_linearMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : ℕ) (S T : Dh N →ₗ[ℝ] Dh N) (φ : ι → Dh N) (ψ : κ → Dh N)
    (u : κ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (Matrix.of (fun i j ↦ l2Inner N (T (ψ j)) (S (φ i))) *ᵥ u) =
      l2Inner N (T (∑ j : κ, u j • ψ j)) (S (∑ i : ι, v i • φ i)) :=
  dotProduct_mulVec_of_bilin (fun x y ↦ l2Inner N (T x) (S y))
    (fun s f y ↦ by rw [map_sum, l2Inner_sum_left])
    (fun c x y ↦ by rw [map_smul, l2Inner_smul_left])
    (fun x s g ↦ by rw [map_sum, l2Inner_sum_right])
    (fun c x y ↦ by rw [map_smul, l2Inner_smul_right])
    φ ψ u v

/-! ### 1. Fundamental Scalar Building-Block Matrices -/

section BuildingBlocks

variable {ι κ : Type*}

/-- Scalar mass block `M_{i, j} = (ψ j, φ i)_h` (`main.tex:1155`). -/
noncomputable def massBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ l2Inner N (ψ j) (φ i)

theorem massBlock_def (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    massBlock N φ ψ = Matrix.of fun i j ↦ l2Inner N (ψ j) (φ i) := by rfl

@[simp]
theorem massBlock_apply (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    massBlock N φ ψ i j = l2Inner N (ψ j) (φ i) := by
  rw [massBlock_def, Matrix.of_apply]

/-- Forward `x`-stiffness block `(K^x_+)_{i, j} = (∇_{x+} ψ_j, ∇_{x+} φ_i)_h`
(`main.tex:1157`). -/
noncomputable def stiffXPosBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ l2Inner N (nablaXPos N (ψ j)) (nablaXPos N (φ i))

theorem stiffXPosBlock_def (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    stiffXPosBlock N φ ψ =
      Matrix.of fun i j ↦ l2Inner N (nablaXPos N (ψ j)) (nablaXPos N (φ i)) := by rfl

@[simp]
theorem stiffXPosBlock_apply (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    stiffXPosBlock N φ ψ i j = l2Inner N (nablaXPos N (ψ j)) (nablaXPos N (φ i)) := by
  rw [stiffXPosBlock_def, Matrix.of_apply]

/-- Forward `y`-stiffness block `(K^y_+)_{i, j} = (∇_{y+} ψ_j, ∇_{y+} φ_i)_h`
(`main.tex:1157`). -/
noncomputable def stiffYPosBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ l2Inner N (nablaYPos N (ψ j)) (nablaYPos N (φ i))

theorem stiffYPosBlock_def (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    stiffYPosBlock N φ ψ =
      Matrix.of fun i j ↦ l2Inner N (nablaYPos N (ψ j)) (nablaYPos N (φ i)) := by rfl

@[simp]
theorem stiffYPosBlock_apply (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    stiffYPosBlock N φ ψ i j = l2Inner N (nablaYPos N (ψ j)) (nablaYPos N (φ i)) := by
  rw [stiffYPosBlock_def, Matrix.of_apply]

/-- Forward stiffness block `K_+ = K^x_+ + K^y_+` (`main.tex:1155`). -/
noncomputable def stiffPosBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) : Matrix ι κ ℝ :=
  stiffXPosBlock N φ ψ + stiffYPosBlock N φ ψ

theorem stiffPosBlock_def (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    stiffPosBlock N φ ψ = stiffXPosBlock N φ ψ + stiffYPosBlock N φ ψ := by rfl

@[simp]
theorem stiffPosBlock_apply (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    stiffPosBlock N φ ψ i j = stiffXPosBlock N φ ψ i j + stiffYPosBlock N φ ψ i j := by
  rw [stiffPosBlock_def, Matrix.add_apply]

theorem stiffPosBlock_apply_eq_gradInner (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    stiffPosBlock N φ ψ i j = gradInner N (ψ j) (φ i) := by
  rw [stiffPosBlock_apply, stiffXPosBlock_apply, stiffYPosBlock_apply, gradInner_def]

/-- Forward cross-derivative block `(S_+)_{i, j} = (∇_{x+} ψ_j, ∇_{y+} φ_i)_h`
(`main.tex:1155`). -/
noncomputable def crossPosBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ l2Inner N (nablaXPos N (ψ j)) (nablaYPos N (φ i))

theorem crossPosBlock_def (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    crossPosBlock N φ ψ =
      Matrix.of fun i j ↦ l2Inner N (nablaXPos N (ψ j)) (nablaYPos N (φ i)) := by rfl

@[simp]
theorem crossPosBlock_apply (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    crossPosBlock N φ ψ i j = l2Inner N (nablaXPos N (ψ j)) (nablaYPos N (φ i)) := by
  rw [crossPosBlock_def, Matrix.of_apply]

/-- Backward `x`-stiffness block `(K^x_-)_{i, j} = (∇_{x-} ψ_j, ∇_{x-} φ_i)_h`
(`main.tex:1157`). -/
noncomputable def stiffXNegBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ l2Inner N (nablaXNeg N (ψ j)) (nablaXNeg N (φ i))

theorem stiffXNegBlock_def (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    stiffXNegBlock N φ ψ =
      Matrix.of fun i j ↦ l2Inner N (nablaXNeg N (ψ j)) (nablaXNeg N (φ i)) := by rfl

@[simp]
theorem stiffXNegBlock_apply (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    stiffXNegBlock N φ ψ i j = l2Inner N (nablaXNeg N (ψ j)) (nablaXNeg N (φ i)) := by
  rw [stiffXNegBlock_def, Matrix.of_apply]

/-- Backward `y`-stiffness block `(K^y_-)_{i, j} = (∇_{y-} ψ_j, ∇_{y-} φ_i)_h`
(`main.tex:1157`). -/
noncomputable def stiffYNegBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ l2Inner N (nablaYNeg N (ψ j)) (nablaYNeg N (φ i))

theorem stiffYNegBlock_def (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    stiffYNegBlock N φ ψ =
      Matrix.of fun i j ↦ l2Inner N (nablaYNeg N (ψ j)) (nablaYNeg N (φ i)) := by rfl

@[simp]
theorem stiffYNegBlock_apply (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    stiffYNegBlock N φ ψ i j = l2Inner N (nablaYNeg N (ψ j)) (nablaYNeg N (φ i)) := by
  rw [stiffYNegBlock_def, Matrix.of_apply]

/-- Backward stiffness block `K_- = K^x_- + K^y_-` (`main.tex:1155`). -/
noncomputable def stiffNegBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) : Matrix ι κ ℝ :=
  stiffXNegBlock N φ ψ + stiffYNegBlock N φ ψ

theorem stiffNegBlock_def (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    stiffNegBlock N φ ψ = stiffXNegBlock N φ ψ + stiffYNegBlock N φ ψ := by rfl

@[simp]
theorem stiffNegBlock_apply (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    stiffNegBlock N φ ψ i j = stiffXNegBlock N φ ψ i j + stiffYNegBlock N φ ψ i j := by
  rw [stiffNegBlock_def, Matrix.add_apply]

/-- Backward cross-derivative block `(S_-)_{i, j} = (∇_{x-} ψ_j, ∇_{y-} φ_i)_h`
(`main.tex:1155`). -/
noncomputable def crossNegBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ l2Inner N (nablaXNeg N (ψ j)) (nablaYNeg N (φ i))

theorem crossNegBlock_def (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    crossNegBlock N φ ψ =
      Matrix.of fun i j ↦ l2Inner N (nablaXNeg N (ψ j)) (nablaYNeg N (φ i)) := by rfl

@[simp]
theorem crossNegBlock_apply (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    crossNegBlock N φ ψ i j = l2Inner N (nablaXNeg N (ψ j)) (nablaYNeg N (φ i)) := by
  rw [crossNegBlock_def, Matrix.of_apply]

/-- Forward `x`-advection block `(A^x_+)_{i, j} = (∇_{x+} ψ_j, φ_i)_h` (`main.tex:1158`). -/
noncomputable def advXPosBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ l2Inner N (nablaXPos N (ψ j)) (φ i)

theorem advXPosBlock_def (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    advXPosBlock N φ ψ = Matrix.of fun i j ↦ l2Inner N (nablaXPos N (ψ j)) (φ i) := by rfl

@[simp]
theorem advXPosBlock_apply (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    advXPosBlock N φ ψ i j = l2Inner N (nablaXPos N (ψ j)) (φ i) := by
  rw [advXPosBlock_def, Matrix.of_apply]

/-- Forward `y`-advection block `(A^y_+)_{i, j} = (∇_{y+} ψ_j, φ_i)_h` (`main.tex:1158`). -/
noncomputable def advYPosBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ l2Inner N (nablaYPos N (ψ j)) (φ i)

theorem advYPosBlock_def (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    advYPosBlock N φ ψ = Matrix.of fun i j ↦ l2Inner N (nablaYPos N (ψ j)) (φ i) := by rfl

@[simp]
theorem advYPosBlock_apply (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    advYPosBlock N φ ψ i j = l2Inner N (nablaYPos N (ψ j)) (φ i) := by
  rw [advYPosBlock_def, Matrix.of_apply]

/-- Backward `x`-advection block `(A^x_-)_{i, j} = (∇_{x-} ψ_j, φ_i)_h` (`main.tex:1158`). -/
noncomputable def advXNegBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ l2Inner N (nablaXNeg N (ψ j)) (φ i)

theorem advXNegBlock_def (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    advXNegBlock N φ ψ = Matrix.of fun i j ↦ l2Inner N (nablaXNeg N (ψ j)) (φ i) := by rfl

@[simp]
theorem advXNegBlock_apply (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    advXNegBlock N φ ψ i j = l2Inner N (nablaXNeg N (ψ j)) (φ i) := by
  rw [advXNegBlock_def, Matrix.of_apply]

/-- Backward `y`-advection block `(A^y_-)_{i, j} = (∇_{y-} ψ_j, φ_i)_h` (`main.tex:1158`). -/
noncomputable def advYNegBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ l2Inner N (nablaYNeg N (ψ j)) (φ i)

theorem advYNegBlock_def (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    advYNegBlock N φ ψ = Matrix.of fun i j ↦ l2Inner N (nablaYNeg N (ψ j)) (φ i) := by rfl

@[simp]
theorem advYNegBlock_apply (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) (i : ι) (j : κ) :
    advYNegBlock N φ ψ i j = l2Inner N (nablaYNeg N (ψ j)) (φ i) := by
  rw [advYNegBlock_def, Matrix.of_apply]

theorem massBlock_transpose (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    (massBlock N φ ψ)ᵀ = massBlock N ψ φ := by
  ext i j
  simp [l2Inner_comm]

theorem stiffXPosBlock_transpose (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    (stiffXPosBlock N φ ψ)ᵀ = stiffXPosBlock N ψ φ := by
  ext i j
  simp [l2Inner_comm]

theorem stiffYPosBlock_transpose (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    (stiffYPosBlock N φ ψ)ᵀ = stiffYPosBlock N ψ φ := by
  ext i j
  simp [l2Inner_comm]

theorem stiffPosBlock_transpose (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    (stiffPosBlock N φ ψ)ᵀ = stiffPosBlock N ψ φ := by
  ext i j
  simp [l2Inner_comm]

theorem stiffXNegBlock_transpose (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    (stiffXNegBlock N φ ψ)ᵀ = stiffXNegBlock N ψ φ := by
  ext i j
  simp [l2Inner_comm]

theorem stiffYNegBlock_transpose (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    (stiffYNegBlock N φ ψ)ᵀ = stiffYNegBlock N ψ φ := by
  ext i j
  simp [l2Inner_comm]

theorem stiffNegBlock_transpose (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    (stiffNegBlock N φ ψ)ᵀ = stiffNegBlock N ψ φ := by
  ext i j
  simp [l2Inner_comm]

theorem stiffXPosBlock_eq_stiffXNegBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    stiffXPosBlock N φ ψ = stiffXNegBlock N φ ψ := by
  ext i j
  simp [l2Inner_nablaXPos_eq_nablaXNeg]

theorem stiffYPosBlock_eq_stiffYNegBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    stiffYPosBlock N φ ψ = stiffYNegBlock N φ ψ := by
  ext i j
  simp [l2Inner_nablaYPos_eq_nablaYNeg]

/-- Equivalence of forward and backward stiffness blocks `K_+ = K_-` (via `gradInner_eq_neg`). -/
theorem stiffPosBlock_eq_stiffNegBlock (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N) :
    stiffPosBlock N φ ψ = stiffNegBlock N φ ψ := by
  ext i j
  rw [stiffPosBlock_apply_eq_gradInner, gradInner_eq_neg, stiffNegBlock_apply,
    stiffXNegBlock_apply, stiffYNegBlock_apply]

section BlockContraction

variable [Fintype ι] [Fintype κ]

theorem massBlock_dotProduct_mulVec (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N)
    (u : κ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (massBlock N φ ψ *ᵥ u) = l2Inner N (∑ j : κ, u j • ψ j) (∑ i : ι, v i • φ i) := by
  rw [massBlock_def]
  exact dotProduct_mulVec_l2Inner_linearMap N LinearMap.id LinearMap.id φ ψ u v

theorem stiffXPosBlock_dotProduct_mulVec (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N)
    (u : κ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (stiffXPosBlock N φ ψ *ᵥ u) =
      l2Inner N (nablaXPos N (∑ j : κ, u j • ψ j)) (nablaXPos N (∑ i : ι, v i • φ i)) := by
  rw [stiffXPosBlock_def]
  exact dotProduct_mulVec_l2Inner_linearMap N (nablaXPos N) (nablaXPos N) φ ψ u v

theorem stiffYPosBlock_dotProduct_mulVec (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N)
    (u : κ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (stiffYPosBlock N φ ψ *ᵥ u) =
      l2Inner N (nablaYPos N (∑ j : κ, u j • ψ j)) (nablaYPos N (∑ i : ι, v i • φ i)) := by
  rw [stiffYPosBlock_def]
  exact dotProduct_mulVec_l2Inner_linearMap N (nablaYPos N) (nablaYPos N) φ ψ u v

theorem stiffPosBlock_dotProduct_mulVec (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N)
    (u : κ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (stiffPosBlock N φ ψ *ᵥ u) =
      gradInner N (∑ j : κ, u j • ψ j) (∑ i : ι, v i • φ i) := by
  rw [stiffPosBlock_def, Matrix.add_mulVec, dotProduct_add,
    stiffXPosBlock_dotProduct_mulVec, stiffYPosBlock_dotProduct_mulVec, gradInner_def]

theorem crossPosBlock_dotProduct_mulVec (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N)
    (u : κ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (crossPosBlock N φ ψ *ᵥ u) =
      l2Inner N (nablaXPos N (∑ j : κ, u j • ψ j)) (nablaYPos N (∑ i : ι, v i • φ i)) := by
  rw [crossPosBlock_def]
  exact dotProduct_mulVec_l2Inner_linearMap N (nablaYPos N) (nablaXPos N) φ ψ u v

theorem stiffXNegBlock_dotProduct_mulVec (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N)
    (u : κ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (stiffXNegBlock N φ ψ *ᵥ u) =
      l2Inner N (nablaXNeg N (∑ j : κ, u j • ψ j)) (nablaXNeg N (∑ i : ι, v i • φ i)) := by
  rw [stiffXNegBlock_def]
  exact dotProduct_mulVec_l2Inner_linearMap N (nablaXNeg N) (nablaXNeg N) φ ψ u v

theorem stiffYNegBlock_dotProduct_mulVec (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N)
    (u : κ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (stiffYNegBlock N φ ψ *ᵥ u) =
      l2Inner N (nablaYNeg N (∑ j : κ, u j • ψ j)) (nablaYNeg N (∑ i : ι, v i • φ i)) := by
  rw [stiffYNegBlock_def]
  exact dotProduct_mulVec_l2Inner_linearMap N (nablaYNeg N) (nablaYNeg N) φ ψ u v

theorem stiffNegBlock_dotProduct_mulVec (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N)
    (u : κ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (stiffNegBlock N φ ψ *ᵥ u) =
      gradInner N (∑ j : κ, u j • ψ j) (∑ i : ι, v i • φ i) := by
  rw [← stiffPosBlock_eq_stiffNegBlock, stiffPosBlock_dotProduct_mulVec]

theorem crossNegBlock_dotProduct_mulVec (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N)
    (u : κ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (crossNegBlock N φ ψ *ᵥ u) =
      l2Inner N (nablaXNeg N (∑ j : κ, u j • ψ j)) (nablaYNeg N (∑ i : ι, v i • φ i)) := by
  rw [crossNegBlock_def]
  exact dotProduct_mulVec_l2Inner_linearMap N (nablaYNeg N) (nablaXNeg N) φ ψ u v

theorem advXNegBlock_dotProduct_mulVec (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N)
    (u : κ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (advXNegBlock N φ ψ *ᵥ u) =
      l2Inner N (nablaXNeg N (∑ j : κ, u j • ψ j)) (∑ i : ι, v i • φ i) := by
  rw [advXNegBlock_def]
  exact dotProduct_mulVec_l2Inner_linearMap N LinearMap.id (nablaXNeg N) φ ψ u v

theorem advYNegBlock_dotProduct_mulVec (N : ℕ) (φ : ι → Dh N) (ψ : κ → Dh N)
    (u : κ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (advYNegBlock N φ ψ *ᵥ u) =
      l2Inner N (nablaYNeg N (∑ j : κ, u j • ψ j)) (∑ i : ι, v i • φ i) := by
  rw [advYNegBlock_def]
  exact dotProduct_mulVec_l2Inner_linearMap N LinearMap.id (nablaYNeg N) φ ψ u v

end BlockContraction

end BuildingBlocks

/-! ### 2. Coordinate-Vector and Matrix Representations on `StokesTilde N` -/

/-- Stress component index type `(σ₁₁, σ₁₂), (σ₂₁, σ₂₂)`. -/
abbrev StokesSigmaIdx (N : ℕ) : Type :=
  (Sigma1Idx N ⊕ Sigma2Idx N) ⊕ (Sigma1Idx N ⊕ Sigma2Idx N)

/-- Velocity component index type `(u₁, u₂)`. -/
abbrev StokesVelIdx (N : ℕ) : Type :=
  InteriorPt N ⊕ InteriorPt N

/-- Coordinate linear equivalence `StokesTilde N ≃ₗ[ℝ] (StokesTildeIdx N → ℝ)` with respect to
`stokesTildeBasis N`. -/
noncomputable def stokesCoords (N : ℕ) : StokesTilde N ≃ₗ[ℝ] (StokesTildeIdx N → ℝ) :=
  (stokesTildeBasis N).equivFun

theorem stokesCoords_def (N : ℕ) :
    stokesCoords N = (stokesTildeBasis N).equivFun := by rfl

theorem stokesCoords_eq_stokesTildeToFunEquiv (N : ℕ) :
    stokesCoords N = stokesTildeToFunEquiv N := by
  rw [stokesCoords_def, stokesTildeBasis_equivFun_eq]

@[simp]
theorem stokesCoords_apply (N : ℕ) (u : StokesTilde N) (i : StokesTildeIdx N) :
    stokesCoords N u i = stokesTildeToFunEquiv N u i := by
  exact congrFun (congrArg (fun e ↦ e u) (stokesCoords_eq_stokesTildeToFunEquiv N)) i

theorem stokesCoords_s11 (N : ℕ) (u : StokesTilde N) (q : Sigma1Idx N) :
    stokesCoords N u (Sum.inl (Sum.inl (Sum.inl (Sum.inl q)))) =
      u.s11 (sigma1ToGrid N q) := by
  simp

theorem stokesCoords_s12 (N : ℕ) (u : StokesTilde N) (q : Sigma2Idx N) :
    stokesCoords N u (Sum.inl (Sum.inl (Sum.inl (Sum.inr q)))) =
      u.s12 (sigma2ToGrid N q) := by
  simp

theorem stokesCoords_s21 (N : ℕ) (u : StokesTilde N) (q : Sigma1Idx N) :
    stokesCoords N u (Sum.inl (Sum.inl (Sum.inr (Sum.inl q)))) =
      u.s21 (sigma1ToGrid N q) := by
  simp

theorem stokesCoords_s22 (N : ℕ) (u : StokesTilde N) (q : Sigma2Idx N) :
    stokesCoords N u (Sum.inl (Sum.inl (Sum.inr (Sum.inr q)))) =
      u.s22 (sigma2ToGrid N q) := by
  simp

theorem stokesCoords_u1 (N : ℕ) (u : StokesTilde N) (q : InteriorPt N) :
    stokesCoords N u (Sum.inl (Sum.inr (Sum.inl q))) = u.u1 (interiorToGrid N q) := by
  simp

theorem stokesCoords_u2 (N : ℕ) (u : StokesTilde N) (q : InteriorPt N) :
    stokesCoords N u (Sum.inl (Sum.inr (Sum.inr q))) = u.u2 (interiorToGrid N q) := by
  simp

theorem stokesCoords_p (N : ℕ) (u : StokesTilde N) (q : DpTildeIdx N) :
    stokesCoords N u (Sum.inr q) = u.p q.1 := by
  simp

theorem stokesCoords_basis_self (N : ℕ) (i : StokesTildeIdx N) :
    stokesCoords N (stokesTildeBasis N i) i = 1 := by
  classical
  rw [stokesCoords_def, Module.Basis.equivFun_self]
  simp

theorem stokesCoords_basis_ne (N : ℕ) {i j : StokesTildeIdx N} (h : i ≠ j) :
    stokesCoords N (stokesTildeBasis N i) j = 0 := by
  classical
  rw [stokesCoords_def, Module.Basis.equivFun_self]
  simp [h]

theorem sum_stokesCoords_smul_basis (N : ℕ) (u : StokesTilde N) :
    ∑ i : StokesTildeIdx N, stokesCoords N u i • stokesTildeBasis N i = u := by
  rw [stokesCoords_def]
  exact (stokesTildeBasis N).sum_equivFun u

/-- Stress block of the coordinate vector of `u : StokesTilde N`. -/
noncomputable def stokesSigmaCoords (N : ℕ) (u : StokesTilde N) : StokesSigmaIdx N → ℝ :=
  fun i ↦ stokesCoords N u (Sum.inl (Sum.inl i))

theorem stokesSigmaCoords_def (N : ℕ) (u : StokesTilde N) :
    stokesSigmaCoords N u = fun i ↦ stokesCoords N u (Sum.inl (Sum.inl i)) := by rfl

@[simp]
theorem stokesSigmaCoords_apply (N : ℕ) (u : StokesTilde N) (i : StokesSigmaIdx N) :
    stokesSigmaCoords N u i = stokesCoords N u (Sum.inl (Sum.inl i)) := by rfl

/-- Velocity block of the coordinate vector of `u : StokesTilde N`. -/
noncomputable def stokesVelCoords (N : ℕ) (u : StokesTilde N) : StokesVelIdx N → ℝ :=
  fun i ↦ stokesCoords N u (Sum.inl (Sum.inr i))

theorem stokesVelCoords_def (N : ℕ) (u : StokesTilde N) :
    stokesVelCoords N u = fun i ↦ stokesCoords N u (Sum.inl (Sum.inr i)) := by rfl

@[simp]
theorem stokesVelCoords_apply (N : ℕ) (u : StokesTilde N) (i : StokesVelIdx N) :
    stokesVelCoords N u i = stokesCoords N u (Sum.inl (Sum.inr i)) := by rfl

/-- Pressure block of the coordinate vector of `u : StokesTilde N`. -/
noncomputable def stokesPressCoords (N : ℕ) (u : StokesTilde N) : DpTildeIdx N → ℝ :=
  fun i ↦ stokesCoords N u (Sum.inr i)

theorem stokesPressCoords_def (N : ℕ) (u : StokesTilde N) :
    stokesPressCoords N u = fun i ↦ stokesCoords N u (Sum.inr i) := by rfl

@[simp]
theorem stokesPressCoords_apply (N : ℕ) (u : StokesTilde N) (i : DpTildeIdx N) :
    stokesPressCoords N u i = stokesCoords N u (Sum.inr i) := by rfl

theorem stokesCoords_eq_vec3 (N : ℕ) (u : StokesTilde N) :
    stokesCoords N u =
      Matrix.vec3 (stokesSigmaCoords N u) (stokesVelCoords N u) (stokesPressCoords N u) := by
  ext ((i | j) | k) <;> simp

/-- `L^2_h` Gram matrix `M` on `StokesTilde N` (`main.tex:1366`). -/
noncomputable def stokesL2Gram (N : ℕ) :
    Matrix (StokesTildeIdx N) (StokesTildeIdx N) ℝ :=
  Matrix.of fun i j ↦ stokesL2Inner N (stokesTildeBasis N j) (stokesTildeBasis N i)

theorem stokesL2Gram_def (N : ℕ) :
    stokesL2Gram N =
      Matrix.of fun i j ↦ stokesL2Inner N (stokesTildeBasis N j) (stokesTildeBasis N i) := by
  rfl

@[simp]
theorem stokesL2Gram_apply (N : ℕ) (i j : StokesTildeIdx N) :
    stokesL2Gram N i j = stokesL2Inner N (stokesTildeBasis N j) (stokesTildeBasis N i) := by
  rw [stokesL2Gram_def, Matrix.of_apply]

/-- Graph inner-product Gram matrix `G` on `StokesTilde N` (`main.tex:1129, 1366`). -/
noncomputable def stokesGraphGram (N : ℕ) :
    Matrix (StokesTildeIdx N) (StokesTildeIdx N) ℝ :=
  Matrix.of fun i j ↦ stokesGraphInner N (stokesTildeBasis N j) (stokesTildeBasis N i)

theorem stokesGraphGram_def (N : ℕ) :
    stokesGraphGram N =
      Matrix.of fun i j ↦ stokesGraphInner N (stokesTildeBasis N j) (stokesTildeBasis N i) := by
  rfl

@[simp]
theorem stokesGraphGram_apply (N : ℕ) (i j : StokesTildeIdx N) :
    stokesGraphGram N i j =
      stokesGraphInner N (stokesTildeBasis N j) (stokesTildeBasis N i) := by
  rw [stokesGraphGram_def, Matrix.of_apply]

/-- Bilinear form matrix `B` for `stokesBilin N` on `StokesTilde N` (`main.tex:1368`). -/
noncomputable def stokesBilinMatrix (N : ℕ) :
    Matrix (StokesTildeIdx N) (StokesTildeIdx N) ℝ :=
  Matrix.of fun i j ↦ stokesBilin N (stokesTildeBasis N j) (stokesTildeBasis N i)

theorem stokesBilinMatrix_def (N : ℕ) :
    stokesBilinMatrix N =
      Matrix.of fun i j ↦ stokesBilin N (stokesTildeBasis N j) (stokesTildeBasis N i) := by
  rfl

@[simp]
theorem stokesBilinMatrix_apply (N : ℕ) (i j : StokesTildeIdx N) :
    stokesBilinMatrix N i j = stokesBilin N (stokesTildeBasis N j) (stokesTildeBasis N i) := by
  rw [stokesBilinMatrix_def, Matrix.of_apply]

private lemma stokesL2Inner_smul_left (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesL2Inner N (c • u) v = c * stokesL2Inner N u v := by
  rw [stokesL2Inner_def, map_smul, stokesRawL2Inner_smul_left, stokesL2Inner_def]

private lemma stokesL2Inner_smul_right (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesL2Inner N u (c • v) = c * stokesL2Inner N u v := by
  rw [stokesL2Inner_def, map_smul, stokesRawL2Inner_smul_right, stokesL2Inner_def]

private lemma stokesGraphInner_smul_left (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesGraphInner N (c • u) v = c * stokesGraphInner N u v := by
  rw [stokesGraphInner_def, stokesL2Inner_smul_left, map_smul, map_smul,
    stokesRawL2Inner_smul_left, stokesGraphInner_def]
  ring

private lemma stokesGraphInner_smul_right (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesGraphInner N u (c • v) = c * stokesGraphInner N u v := by
  rw [stokesGraphInner_comm, stokesGraphInner_smul_left, stokesGraphInner_comm]

private lemma stokesBilin_sum_left {ι : Type*} (N : ℕ) (s : Finset ι)
    (f : ι → StokesTilde N) (v : StokesTilde N) :
    stokesBilin N (∑ i ∈ s, f i) v = ∑ i ∈ s, stokesBilin N (f i) v := by
  simp only [stokesBilin_def, map_sum, stokesRawL2Inner_sum_left]

private lemma stokesBilin_sum_right {ι : Type*} (N : ℕ) (u : StokesTilde N)
    (s : Finset ι) (g : ι → StokesTilde N) :
    stokesBilin N u (∑ j ∈ s, g j) = ∑ j ∈ s, stokesBilin N u (g j) := by
  simp only [stokesBilin_def, map_sum, stokesRawL2Inner_sum_right]

private lemma stokesBilin_smul_left (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesBilin N (c • u) v = c * stokesBilin N u v := by
  rw [stokesBilin_def, map_smul, map_smul, stokesRawL2Inner_smul_left, stokesBilin_def]

private lemma stokesBilin_smul_right (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesBilin N u (c • v) = c * stokesBilin N u v := by
  rw [stokesBilin_def, map_smul, stokesRawL2Inner_smul_right, stokesBilin_def]

theorem stokesL2Inner_eq_dotProduct (N : ℕ) (u v : StokesTilde N) :
    stokesCoords N v ⬝ᵥ (stokesL2Gram N *ᵥ stokesCoords N u) = stokesL2Inner N u v := by
  rw [stokesL2Gram_def]
  rw [dotProduct_mulVec_of_bilin (stokesL2Inner N) (stokesL2Inner_sum_left N)
    (stokesL2Inner_smul_left N) (stokesL2Inner_sum_right N) (stokesL2Inner_smul_right N)]
  rw [sum_stokesCoords_smul_basis, sum_stokesCoords_smul_basis]

theorem stokesGraphInner_eq_dotProduct (N : ℕ) (u v : StokesTilde N) :
    stokesCoords N v ⬝ᵥ (stokesGraphGram N *ᵥ stokesCoords N u) = stokesGraphInner N u v := by
  rw [stokesGraphGram_def]
  rw [dotProduct_mulVec_of_bilin (stokesGraphInner N) (stokesGraphInner_sum_left N)
    (stokesGraphInner_smul_left N) (stokesGraphInner_sum_right N) (stokesGraphInner_smul_right N)]
  rw [sum_stokesCoords_smul_basis, sum_stokesCoords_smul_basis]

theorem stokesBilin_eq_dotProduct (N : ℕ) (u v : StokesTilde N) :
    stokesCoords N v ⬝ᵥ (stokesBilinMatrix N *ᵥ stokesCoords N u) = stokesBilin N u v := by
  rw [stokesBilinMatrix_def]
  rw [dotProduct_mulVec_of_bilin (stokesBilin N) (stokesBilin_sum_left N)
    (stokesBilin_smul_left N) (stokesBilin_sum_right N) (stokesBilin_smul_right N)]
  rw [sum_stokesCoords_smul_basis, sum_stokesCoords_smul_basis]

private noncomputable def rawComp (N : ℕ) (u : StokesRaw N) (k : Fin 7) : Dh N :=
  if k = 0 then u.s11
  else if k = 1 then u.s12
  else if k = 2 then u.s21
  else if k = 3 then u.s22
  else if k = 4 then u.u1
  else if k = 5 then u.u2
  else u.p

private lemma rawComp_add (N : ℕ) (u v : StokesRaw N) (k : Fin 7) :
    rawComp N (u + v) k = rawComp N u k + rawComp N v k := by
  fin_cases k <;> simp [rawComp]

private lemma rawComp_smul (N : ℕ) (c : ℝ) (u : StokesRaw N) (k : Fin 7) :
    rawComp N (c • u) k = c • rawComp N u k := by
  fin_cases k <;> simp [rawComp]

/-- Isometric `L^2_h` embedding of `StokesRaw N` into `EuclideanSpace ℝ (GridPt N × Fin 7)`. -/
noncomputable def rawToEuclidean (N : ℕ) :
    StokesRaw N →ₗ[ℝ] EuclideanSpace ℝ (GridPt N × Fin 7) where
  toFun u := WithLp.toLp 2 fun pk ↦ stepSize N * rawComp N u pk.2 pk.1
  map_add' u v := by
    ext pk
    simp only [PiLp.add_apply, rawComp_add, NumericalAnalysis.DiscreteL2Space.add_apply]
    ring
  map_smul' c u := by
    ext pk
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, rawComp_smul,
      NumericalAnalysis.DiscreteL2Space.smul_apply]
    ring

theorem inner_rawToEuclidean (N : ℕ) (u v : StokesRaw N) :
    ⟪rawToEuclidean N u, rawToEuclidean N v⟫_ℝ = stokesRawL2Inner N u v := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have hswap :
      ∑ x : GridPt N, ∑ k : Fin 7, ⟪rawToEuclidean N u (x, k), rawToEuclidean N v (x, k)⟫_ℝ =
        ∑ k : Fin 7, ∑ x : GridPt N, ⟪rawToEuclidean N u (x, k), rawToEuclidean N v (x, k)⟫_ℝ :=
    Finset.sum_comm
  rw [hswap, Fin.sum_univ_seven]
  have hterm : ∀ k : Fin 7,
      ∑ x : GridPt N, ⟪rawToEuclidean N u (x, k), rawToEuclidean N v (x, k)⟫_ℝ =
        l2Inner N (rawComp N u k) (rawComp N v k) := by
    intro k
    rw [l2Inner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [rawToEuclidean, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hterm]
  simp only [rawComp, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  rw [stokesRawL2Inner_def]

/-- Isometric graph-norm embedding of `StokesTilde N` into
`EuclideanSpace ℝ ((GridPt N × Fin 7) ⊕ (GridPt N × Fin 7))`. -/
noncomputable def graphToEuclidean (N : ℕ) :
    StokesTilde N →ₗ[ℝ] EuclideanSpace ℝ ((GridPt N × Fin 7) ⊕ (GridPt N × Fin 7)) where
  toFun u := WithLp.toLp 2 (Sum.elim (rawToEuclidean N u.toRaw)
    (rawToEuclidean N (stokesAdjointOp N u.toRaw)))
  map_add' u v := by
    ext (pk | pk) <;> simp [map_add]
  map_smul' c u := by
    ext (pk | pk) <;> simp [map_smul]

theorem inner_graphToEuclidean (N : ℕ) (u v : StokesTilde N) :
    ⟪graphToEuclidean N u, graphToEuclidean N v⟫_ℝ = stokesGraphInner N u v := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  have h1 :
      ∑ x : GridPt N × Fin 7,
          ⟪graphToEuclidean N u (Sum.inl x), graphToEuclidean N v (Sum.inl x)⟫_ℝ =
        ⟪rawToEuclidean N u.toRaw, rawToEuclidean N v.toRaw⟫_ℝ := by
    rw [PiLp.inner_apply]
    rfl
  have h2 :
      ∑ x : GridPt N × Fin 7,
          ⟪graphToEuclidean N u (Sum.inr x), graphToEuclidean N v (Sum.inr x)⟫_ℝ =
        ⟪rawToEuclidean N (stokesAdjointOp N u.toRaw),
          rawToEuclidean N (stokesAdjointOp N v.toRaw)⟫_ℝ := by
    rw [PiLp.inner_apply]
    rfl
  rw [h1, h2, inner_rawToEuclidean, inner_rawToEuclidean, stokesGraphInner_def, stokesL2Inner_def]

theorem stokesL2Gram_eq_gram (N : ℕ) :
    stokesL2Gram N =
      Matrix.gram ℝ (fun i : StokesTildeIdx N ↦ rawToEuclidean N (stokesTildeBasis N i).toRaw) := by
  ext i j
  rw [stokesL2Gram_apply, Matrix.gram_apply, inner_rawToEuclidean, stokesL2Inner_def,
    stokesRawL2Inner_comm]

theorem stokesGraphGram_eq_gram (N : ℕ) :
    stokesGraphGram N =
      Matrix.gram ℝ (fun i : StokesTildeIdx N ↦ graphToEuclidean N (stokesTildeBasis N i)) := by
  ext i j
  rw [stokesGraphGram_apply, Matrix.gram_apply, inner_graphToEuclidean, stokesGraphInner_comm]

theorem stokesL2Gram_isSymm (N : ℕ) : (stokesL2Gram N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, stokesL2Gram_apply, stokesL2Inner_comm]

theorem stokesGraphGram_isSymm (N : ℕ) : (stokesGraphGram N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, stokesGraphGram_apply, stokesGraphInner_comm]

theorem stokesL2Gram_posDef (N : ℕ) (hN : 1 ≤ N) : (stokesL2Gram N).PosDef := by
  have : NeZero N := ⟨by omega⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (stokesL2Gram_isSymm N)) fun x hx ↦ ?_
  let u : StokesTilde N := (stokesCoords N).symm x
  have hux : stokesCoords N u = x := (stokesCoords N).apply_symm_apply x
  have hu0 : u ≠ 0 := fun hu ↦ hx (by rw [← hux, hu, map_zero])
  have hraw0 : u.toRaw ≠ 0 := fun hr ↦
    hu0 (StokesTilde.toRaw_injective (hr.trans (map_zero _).symm))
  have hnn : 0 ≤ stokesL2Inner N u u := by
    rw [stokesL2Inner_def]
    exact stokesRawL2Inner_self_nonneg N u.toRaw
  have hne : stokesL2Inner N u u ≠ 0 := by
    rw [stokesL2Inner_def, ne_eq, stokesRawL2Inner_self_eq_zero_iff]
    exact hraw0
  have hpos : 0 < stokesL2Inner N u u := lt_of_le_of_ne hnn hne.symm
  rw [star_trivial, ← hux, stokesL2Inner_eq_dotProduct]
  exact hpos

theorem stokesGraphGram_posDef (N : ℕ) (hN : 1 ≤ N) : (stokesGraphGram N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (stokesGraphGram_isSymm N)) fun x hx ↦ ?_
  let u : StokesTilde N := (stokesCoords N).symm x
  have hux : stokesCoords N u = x := (stokesCoords N).apply_symm_apply x
  have hL2 : 0 < x ⬝ᵥ (stokesL2Gram N *ᵥ x) := by
    simpa only [star_trivial] using (stokesL2Gram_posDef N hN).dotProduct_mulVec_pos hx
  have hL2u : 0 < stokesL2Inner N u u := by
    simpa only [← hux, stokesL2Inner_eq_dotProduct] using hL2
  have hG : 0 < stokesGraphInner N u u :=
    lt_of_lt_of_le hL2u (stokesL2Inner_le_stokesGraphInner N u)
  rw [star_trivial, ← hux, stokesGraphInner_eq_dotProduct]
  exact hG

private lemma stokesL2Gram_ne_s11 (N : ℕ) {i : StokesTildeIdx N} {q : Sigma1Idx N}
    (hij : i ≠ Sum.inl (Sum.inl (Sum.inl (Sum.inl q)))) :
    stokesL2Gram N i (Sum.inl (Sum.inl (Sum.inl (Sum.inl q)))) = 0 := by
  rw [stokesL2Gram_apply, stokesL2Inner_def, stokesTildeBasis_s11]
  rcases i with (((p | p) | (p | p)) | (p | p)) | p
  · have hpq : q ≠ p := fun h ↦ hij (by rw [h])
    simp [stokesRawL2Inner_def, l2Inner_sigma1Delta, hpq]
  all_goals simp [stokesRawL2Inner_def]

private lemma stokesL2Gram_ne_s12 (N : ℕ) {i : StokesTildeIdx N} {q : Sigma2Idx N}
    (hij : i ≠ Sum.inl (Sum.inl (Sum.inl (Sum.inr q)))) :
    stokesL2Gram N i (Sum.inl (Sum.inl (Sum.inl (Sum.inr q)))) = 0 := by
  rw [stokesL2Gram_apply, stokesL2Inner_def, stokesTildeBasis_s12]
  rcases i with (((p | p) | (p | p)) | (p | p)) | p
  · simp [stokesRawL2Inner_def]
  · have hpq : q ≠ p := fun h ↦ hij (by rw [h])
    simp [stokesRawL2Inner_def, l2Inner_sigma2Delta, hpq]
  all_goals simp [stokesRawL2Inner_def]

private lemma stokesL2Gram_ne_s21 (N : ℕ) {i : StokesTildeIdx N} {q : Sigma1Idx N}
    (hij : i ≠ Sum.inl (Sum.inl (Sum.inr (Sum.inl q)))) :
    stokesL2Gram N i (Sum.inl (Sum.inl (Sum.inr (Sum.inl q)))) = 0 := by
  rw [stokesL2Gram_apply, stokesL2Inner_def, stokesTildeBasis_s21]
  rcases i with (((p | p) | (p | p)) | (p | p)) | p
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · have hpq : q ≠ p := fun h ↦ hij (by rw [h])
    simp [stokesRawL2Inner_def, l2Inner_sigma1Delta, hpq]
  all_goals simp [stokesRawL2Inner_def]

private lemma stokesL2Gram_ne_s22 (N : ℕ) {i : StokesTildeIdx N} {q : Sigma2Idx N}
    (hij : i ≠ Sum.inl (Sum.inl (Sum.inr (Sum.inr q)))) :
    stokesL2Gram N i (Sum.inl (Sum.inl (Sum.inr (Sum.inr q)))) = 0 := by
  rw [stokesL2Gram_apply, stokesL2Inner_def, stokesTildeBasis_s22]
  rcases i with (((p | p) | (p | p)) | (p | p)) | p
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · have hpq : q ≠ p := fun h ↦ hij (by rw [h])
    simp [stokesRawL2Inner_def, l2Inner_sigma2Delta, hpq]
  all_goals simp [stokesRawL2Inner_def]

private lemma stokesL2Gram_ne_u1 (N : ℕ) {i : StokesTildeIdx N} {q : InteriorPt N}
    (hij : i ≠ Sum.inl (Sum.inr (Sum.inl q))) :
    stokesL2Gram N i (Sum.inl (Sum.inr (Sum.inl q))) = 0 := by
  rw [stokesL2Gram_apply, stokesL2Inner_def, stokesTildeBasis_u1]
  rcases i with (((p | p) | (p | p)) | (p | p)) | p
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · have hpq : q ≠ p := fun h ↦ hij (by rw [h])
    simp [stokesRawL2Inner_def, l2Inner_d0hDelta, hpq]
  all_goals simp [stokesRawL2Inner_def]

private lemma stokesL2Gram_ne_u2 (N : ℕ) {i : StokesTildeIdx N} {q : InteriorPt N}
    (hij : i ≠ Sum.inl (Sum.inr (Sum.inr q))) :
    stokesL2Gram N i (Sum.inl (Sum.inr (Sum.inr q))) = 0 := by
  rw [stokesL2Gram_apply, stokesL2Inner_def, stokesTildeBasis_u2]
  rcases i with (((p | p) | (p | p)) | (p | p)) | p
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · have hpq : q ≠ p := fun h ↦ hij (by rw [h])
    simp [stokesRawL2Inner_def, l2Inner_d0hDelta, hpq]
  · simp [stokesRawL2Inner_def]

private lemma stokesL2Gram_ne_p (N : ℕ) {i : StokesTildeIdx N} {q : DpTildeIdx N}
    (hij : i ≠ Sum.inr q) :
    stokesL2Gram N i (Sum.inr q) = 0 := by
  rw [stokesL2Gram_apply, stokesL2Inner_def, stokesTildeBasis_p]
  rcases i with (((p | p) | (p | p)) | (p | p)) | p
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · simp [stokesRawL2Inner_def]
  · have hpq : q ≠ p := fun h ↦ hij (by rw [h])
    simp [stokesRawL2Inner_def, l2Inner_dpTildeDelta, hpq]

theorem stokesL2Gram_apply_self (N : ℕ) (i : StokesTildeIdx N) :
    stokesL2Gram N i i = stepSize N ^ 2 := by
  rw [stokesL2Gram_apply, stokesL2Inner_def]
  rcases i with (((q | q) | (q | q)) | (q | q)) | q <;>
    simp [stokesRawL2Inner_def, l2Inner_sigma1Delta, l2Inner_sigma2Delta, l2Inner_d0hDelta,
      l2Inner_dpTildeDelta]

theorem stokesL2Gram_apply_ne (N : ℕ) {i j : StokesTildeIdx N} (hij : i ≠ j) :
    stokesL2Gram N i j = 0 := by
  rcases j with (((q | q) | (q | q)) | (q | q)) | q
  · exact stokesL2Gram_ne_s11 N hij
  · exact stokesL2Gram_ne_s12 N hij
  · exact stokesL2Gram_ne_s21 N hij
  · exact stokesL2Gram_ne_s22 N hij
  · exact stokesL2Gram_ne_u1 N hij
  · exact stokesL2Gram_ne_u2 N hij
  · exact stokesL2Gram_ne_p N hij

/-- Closed-form diagonal formula `M = h^2 I` for `stokesL2Gram N` (`main.tex:1366`). -/
theorem stokesL2Gram_eq_smul_one (N : ℕ) [DecidableEq (StokesTildeIdx N)] :
    stokesL2Gram N =
      (stepSize N ^ 2) • (1 : Matrix (StokesTildeIdx N) (StokesTildeIdx N) ℝ) := by
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [stokesL2Gram_apply_self]
    simp
  · rw [stokesL2Gram_apply_ne N hij]
    simp [hij]

/-- Closed-form inverse `M⁻¹ = N^2 I` for `1 ≤ N` (`main.tex:1366`). -/
theorem stokesL2Gram_inv (N : ℕ) (hN : 1 ≤ N) [DecidableEq (StokesTildeIdx N)] :
    (stokesL2Gram N)⁻¹ =
      ((N : ℝ) ^ 2) • (1 : Matrix (StokesTildeIdx N) (StokesTildeIdx N) ℝ) := by
  have : NeZero N := ⟨by omega⟩
  refine Matrix.inv_eq_right_inv ?_
  rw [stokesL2Gram_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have hmul : stepSize N ^ 2 * (N : ℝ) ^ 2 = 1 := by
    rw [← mul_pow, stepSize_mul_cast, one_pow]
  rw [hmul, one_smul]

/-! ### 3. Component Bilinear Forms and `fromBlocks3` Decomposition of `G` -/

/-- Stress component graph bilinear form `g_σ(σ, τ)` (`main.tex:1140`). -/
noncomputable def gSigma (N : ℕ) (σ τ : (Dh N × Dh N) × (Dh N × Dh N)) : ℝ :=
  l2Inner N (nablaXPos N σ.1.1 + nablaYPos N σ.1.2) (nablaXPos N τ.1.1 + nablaYPos N τ.1.2) +
    l2Inner N (nablaXPos N σ.2.1 + nablaYPos N σ.2.2) (nablaXPos N τ.2.1 + nablaYPos N τ.2.2) +
    2 * (l2Inner N σ.1.1 τ.1.1 + l2Inner N σ.1.2 τ.1.2 +
      l2Inner N σ.2.1 τ.2.1 + l2Inner N σ.2.2 τ.2.2)

theorem gSigma_def (N : ℕ) (σ τ : (Dh N × Dh N) × (Dh N × Dh N)) :
    gSigma N σ τ =
      l2Inner N (nablaXPos N σ.1.1 + nablaYPos N σ.1.2) (nablaXPos N τ.1.1 + nablaYPos N τ.1.2) +
        l2Inner N (nablaXPos N σ.2.1 + nablaYPos N σ.2.2)
          (nablaXPos N τ.2.1 + nablaYPos N τ.2.2) +
        2 * (l2Inner N σ.1.1 τ.1.1 + l2Inner N σ.1.2 τ.1.2 +
          l2Inner N σ.2.1 τ.2.1 + l2Inner N σ.2.2 τ.2.2) := by rfl

/-- Velocity component graph bilinear form `g_U(U, V)` (`main.tex:1141`). -/
noncomputable def gVel (N : ℕ) (u v : Dh N × Dh N) : ℝ :=
  l2Inner N (nablaXNeg N u.1 + nablaYNeg N u.2) (nablaXNeg N v.1 + nablaYNeg N v.2) +
    l2Inner N (nablaXNeg N u.1) (nablaXNeg N v.1) +
    l2Inner N (nablaYNeg N u.1) (nablaYNeg N v.1) +
    l2Inner N (nablaXNeg N u.2) (nablaXNeg N v.2) +
    l2Inner N (nablaYNeg N u.2) (nablaYNeg N v.2) +
    l2Inner N u.1 v.1 + l2Inner N u.2 v.2

theorem gVel_def (N : ℕ) (u v : Dh N × Dh N) :
    gVel N u v =
      l2Inner N (nablaXNeg N u.1 + nablaYNeg N u.2) (nablaXNeg N v.1 + nablaYNeg N v.2) +
        l2Inner N (nablaXNeg N u.1) (nablaXNeg N v.1) +
        l2Inner N (nablaYNeg N u.1) (nablaYNeg N v.1) +
        l2Inner N (nablaXNeg N u.2) (nablaXNeg N v.2) +
        l2Inner N (nablaYNeg N u.2) (nablaYNeg N v.2) +
        l2Inner N u.1 v.1 + l2Inner N u.2 v.2 := by rfl

/-- Pressure component graph bilinear form `g_p(p, q)` (`main.tex:1142`). -/
noncomputable def gPress (N : ℕ) (p q : Dh N) : ℝ :=
  l2Inner N (nablaXPos N p) (nablaXPos N q) +
    l2Inner N (nablaYPos N p) (nablaYPos N q) + l2Inner N p q

theorem gPress_def (N : ℕ) (p q : Dh N) :
    gPress N p q =
      l2Inner N (nablaXPos N p) (nablaXPos N q) +
        l2Inner N (nablaYPos N p) (nablaYPos N q) + l2Inner N p q := by rfl

/-- Stress-velocity coupling bilinear form `g_{σ U}(U, τ)` (`main.tex:1143`). -/
noncomputable def gSigmaVel (N : ℕ) (u : Dh N × Dh N) (τ : (Dh N × Dh N) × (Dh N × Dh N)) : ℝ :=
  l2Inner N (nablaXNeg N u.1) τ.1.1 + l2Inner N (nablaYNeg N u.1) τ.1.2 +
    l2Inner N (nablaXNeg N u.2) τ.2.1 + l2Inner N (nablaYNeg N u.2) τ.2.2

theorem gSigmaVel_def (N : ℕ) (u : Dh N × Dh N) (τ : (Dh N × Dh N) × (Dh N × Dh N)) :
    gSigmaVel N u τ =
      l2Inner N (nablaXNeg N u.1) τ.1.1 + l2Inner N (nablaYNeg N u.1) τ.1.2 +
        l2Inner N (nablaXNeg N u.2) τ.2.1 + l2Inner N (nablaYNeg N u.2) τ.2.2 := by rfl

/-- Stress-pressure coupling bilinear form `g_{σ p}(p, τ)` (`main.tex:1144`). -/
noncomputable def gSigmaPress (N : ℕ) (p : Dh N) (τ : (Dh N × Dh N) × (Dh N × Dh N)) : ℝ :=
  -l2Inner N (nablaXPos N p) (nablaXPos N τ.1.1 + nablaYPos N τ.1.2) -
    l2Inner N (nablaYPos N p) (nablaXPos N τ.2.1 + nablaYPos N τ.2.2)

theorem gSigmaPress_def (N : ℕ) (p : Dh N) (τ : (Dh N × Dh N) × (Dh N × Dh N)) :
    gSigmaPress N p τ =
      -l2Inner N (nablaXPos N p) (nablaXPos N τ.1.1 + nablaYPos N τ.1.2) -
        l2Inner N (nablaYPos N p) (nablaXPos N τ.2.1 + nablaYPos N τ.2.2) := by rfl

private lemma gSigma_comm (N : ℕ) (σ τ : (Dh N × Dh N) × (Dh N × Dh N)) :
    gSigma N σ τ = gSigma N τ σ := by
  simp only [gSigma_def, l2Inner_comm]

private lemma gVel_comm (N : ℕ) (u v : Dh N × Dh N) :
    gVel N u v = gVel N v u := by
  simp only [gVel_def, l2Inner_comm]

private lemma gPress_comm (N : ℕ) (p q : Dh N) :
    gPress N p q = gPress N q p := by
  simp only [gPress_def, l2Inner_comm]

private noncomputable def rawGSigma (N : ℕ) (u : StokesRaw N) : (Dh N × Dh N) × (Dh N × Dh N) :=
  ((u.s11, u.s12), (u.s21, u.s22))

private noncomputable def rawGVel (N : ℕ) (u : StokesRaw N) : Dh N × Dh N :=
  (u.u1, u.u2)

private lemma stokesGraphInner_eq_gComponents_raw (N : ℕ) (u v : StokesTilde N) :
    stokesGraphInner N u v =
      gSigma N (rawGSigma N u.toRaw) (rawGSigma N v.toRaw) +
        gVel N (rawGVel N u.toRaw) (rawGVel N v.toRaw) +
        gPress N u.toRaw.p v.toRaw.p +
        gSigmaVel N (rawGVel N u.toRaw) (rawGSigma N v.toRaw) +
        gSigmaVel N (rawGVel N v.toRaw) (rawGSigma N u.toRaw) +
        gSigmaPress N u.toRaw.p (rawGSigma N v.toRaw) +
        gSigmaPress N v.toRaw.p (rawGSigma N u.toRaw) := by
  rw [stokesGraphInner_eq_expanded]
  simp only [gSigma_def, gVel_def, gPress_def, gSigmaVel_def, gSigmaPress_def, rawGSigma, rawGVel,
    StokesTilde.toRaw_s11, StokesTilde.toRaw_s12, StokesTilde.toRaw_s21, StokesTilde.toRaw_s22,
    StokesTilde.toRaw_u1, StokesTilde.toRaw_u2, StokesTilde.toRaw_p]
  simp only [l2Inner_comm N (nablaXPos N u.s11 + nablaYPos N u.s12) (nablaXPos N v.p),
    l2Inner_comm N (nablaXPos N u.s21 + nablaYPos N u.s22) (nablaYPos N v.p),
    l2Inner_comm N u.s11 (nablaXNeg N v.u1.toDh), l2Inner_comm N u.s12 (nablaYNeg N v.u1.toDh),
    l2Inner_comm N u.s21 (nablaXNeg N v.u2.toDh), l2Inner_comm N u.s22 (nablaYNeg N v.u2.toDh)]
  ring

theorem stokesGraphInner_eq_gComponents (N : ℕ) (u v : StokesTilde N) :
    stokesGraphInner N u v =
      gSigma N ((u.s11, u.s12), (u.s21, u.s22)) ((v.s11, v.s12), (v.s21, v.s22)) +
        gVel N (u.u1.toDh, u.u2.toDh) (v.u1.toDh, v.u2.toDh) +
        gPress N u.p v.p +
        gSigmaVel N (u.u1.toDh, u.u2.toDh) ((v.s11, v.s12), (v.s21, v.s22)) +
        gSigmaVel N (v.u1.toDh, v.u2.toDh) ((u.s11, u.s12), (u.s21, u.s22)) +
        gSigmaPress N u.p ((v.s11, v.s12), (v.s21, v.s22)) +
        gSigmaPress N v.p ((u.s11, u.s12), (u.s21, u.s22)) := by
  simpa only [rawGSigma, rawGVel, StokesTilde.toRaw_s11, StokesTilde.toRaw_s12,
    StokesTilde.toRaw_s21, StokesTilde.toRaw_s22, StokesTilde.toRaw_u1, StokesTilde.toRaw_u2,
    StokesTilde.toRaw_p] using stokesGraphInner_eq_gComponents_raw N u v

/-- Stress basis map `StokesSigmaIdx N → (Dh N × Dh N) × (Dh N × Dh N)`. -/
noncomputable def sigmaBasis (N : ℕ) : StokesSigmaIdx N → (Dh N × Dh N) × (Dh N × Dh N)
  | Sum.inl (Sum.inl q) => ((sigma1Delta N q, 0), (0, 0))
  | Sum.inl (Sum.inr q) => ((0, sigma2Delta N q), (0, 0))
  | Sum.inr (Sum.inl q) => ((0, 0), (sigma1Delta N q, 0))
  | Sum.inr (Sum.inr q) => ((0, 0), (0, sigma2Delta N q))

theorem sigmaBasis_def (N : ℕ) (i : StokesSigmaIdx N) :
    sigmaBasis N i = match i with
      | Sum.inl (Sum.inl q) => ((sigma1Delta N q, 0), (0, 0))
      | Sum.inl (Sum.inr q) => ((0, sigma2Delta N q), (0, 0))
      | Sum.inr (Sum.inl q) => ((0, 0), (sigma1Delta N q, 0))
      | Sum.inr (Sum.inr q) => ((0, 0), (0, sigma2Delta N q)) := by
  rcases i with (q | q) | (q | q) <;> rfl

@[simp]
theorem sigmaBasis_inl_inl (N : ℕ) (q : Sigma1Idx N) :
    sigmaBasis N (Sum.inl (Sum.inl q)) = ((sigma1Delta N q, 0), (0, 0)) := by
  rw [sigmaBasis_def]

@[simp]
theorem sigmaBasis_inl_inr (N : ℕ) (q : Sigma2Idx N) :
    sigmaBasis N (Sum.inl (Sum.inr q)) = ((0, sigma2Delta N q), (0, 0)) := by
  rw [sigmaBasis_def]

@[simp]
theorem sigmaBasis_inr_inl (N : ℕ) (q : Sigma1Idx N) :
    sigmaBasis N (Sum.inr (Sum.inl q)) = ((0, 0), (sigma1Delta N q, 0)) := by
  rw [sigmaBasis_def]

@[simp]
theorem sigmaBasis_inr_inr (N : ℕ) (q : Sigma2Idx N) :
    sigmaBasis N (Sum.inr (Sum.inr q)) = ((0, 0), (0, sigma2Delta N q)) := by
  rw [sigmaBasis_def]

/-- Velocity basis map `StokesVelIdx N → Dh N × Dh N`. -/
noncomputable def velBasis (N : ℕ) : StokesVelIdx N → Dh N × Dh N
  | Sum.inl q => (d0hDelta N q, 0)
  | Sum.inr q => (0, d0hDelta N q)

theorem velBasis_def (N : ℕ) (i : StokesVelIdx N) :
    velBasis N i = match i with
      | Sum.inl q => (d0hDelta N q, 0)
      | Sum.inr q => (0, d0hDelta N q) := by
  rcases i with q | q <;> rfl

@[simp]
theorem velBasis_inl (N : ℕ) (q : InteriorPt N) :
    velBasis N (Sum.inl q) = (d0hDelta N q, 0) := by
  rw [velBasis_def]

@[simp]
theorem velBasis_inr (N : ℕ) (q : InteriorPt N) :
    velBasis N (Sum.inr q) = (0, d0hDelta N q) := by
  rw [velBasis_def]

/-- Stress diagonal block `G_σ` of `stokesGraphGram N` (`main.tex:1129, 1226–1237`). -/
noncomputable def stokesGSigma (N : ℕ) :
    Matrix (StokesSigmaIdx N) (StokesSigmaIdx N) ℝ :=
  Matrix.of fun i j ↦ gSigma N (sigmaBasis N j) (sigmaBasis N i)

theorem stokesGSigma_def (N : ℕ) :
    stokesGSigma N = Matrix.of fun i j ↦ gSigma N (sigmaBasis N j) (sigmaBasis N i) := by rfl

@[simp]
theorem stokesGSigma_apply (N : ℕ) (i j : StokesSigmaIdx N) :
    stokesGSigma N i j = gSigma N (sigmaBasis N j) (sigmaBasis N i) := by
  rw [stokesGSigma_def, Matrix.of_apply]

/-- Velocity diagonal block `G_U` of `stokesGraphGram N` (`main.tex:1131, 1262–1270`). -/
noncomputable def stokesGVel (N : ℕ) :
    Matrix (StokesVelIdx N) (StokesVelIdx N) ℝ :=
  Matrix.of fun i j ↦ gVel N (velBasis N j) (velBasis N i)

theorem stokesGVel_def (N : ℕ) :
    stokesGVel N = Matrix.of fun i j ↦ gVel N (velBasis N j) (velBasis N i) := by rfl

@[simp]
theorem stokesGVel_apply (N : ℕ) (i j : StokesVelIdx N) :
    stokesGVel N i j = gVel N (velBasis N j) (velBasis N i) := by
  rw [stokesGVel_def, Matrix.of_apply]

/-- Pressure diagonal block `G_p` of `stokesGraphGram N` (`main.tex:1132, 1162`). -/
noncomputable def stokesGPress (N : ℕ) :
    Matrix (DpTildeIdx N) (DpTildeIdx N) ℝ :=
  Matrix.of fun i j ↦ gPress N (dpTildeDelta N j) (dpTildeDelta N i)

theorem stokesGPress_def (N : ℕ) :
    stokesGPress N = Matrix.of fun i j ↦ gPress N (dpTildeDelta N j) (dpTildeDelta N i) := by rfl

@[simp]
theorem stokesGPress_apply (N : ℕ) (i j : DpTildeIdx N) :
    stokesGPress N i j = gPress N (dpTildeDelta N j) (dpTildeDelta N i) := by
  rw [stokesGPress_def, Matrix.of_apply]

/-- Stress-velocity off-diagonal block `G_{σ U}` (`main.tex:1130, 1289–1295`). -/
noncomputable def stokesGSigmaVel (N : ℕ) :
    Matrix (StokesSigmaIdx N) (StokesVelIdx N) ℝ :=
  Matrix.of fun i j ↦ gSigmaVel N (velBasis N j) (sigmaBasis N i)

theorem stokesGSigmaVel_def (N : ℕ) :
    stokesGSigmaVel N = Matrix.of fun i j ↦ gSigmaVel N (velBasis N j) (sigmaBasis N i) := by
  rfl

@[simp]
theorem stokesGSigmaVel_apply (N : ℕ) (i : StokesSigmaIdx N) (j : StokesVelIdx N) :
    stokesGSigmaVel N i j = gSigmaVel N (velBasis N j) (sigmaBasis N i) := by
  rw [stokesGSigmaVel_def, Matrix.of_apply]

/-- Stress-pressure off-diagonal block `G_{σ p}` (`main.tex:1130, 1312–1315`). -/
noncomputable def stokesGSigmaPress (N : ℕ) :
    Matrix (StokesSigmaIdx N) (DpTildeIdx N) ℝ :=
  Matrix.of fun i j ↦ gSigmaPress N (dpTildeDelta N j) (sigmaBasis N i)

theorem stokesGSigmaPress_def (N : ℕ) :
    stokesGSigmaPress N =
      Matrix.of fun i j ↦ gSigmaPress N (dpTildeDelta N j) (sigmaBasis N i) := by rfl

@[simp]
theorem stokesGSigmaPress_apply (N : ℕ) (i : StokesSigmaIdx N) (j : DpTildeIdx N) :
    stokesGSigmaPress N i j = gSigmaPress N (dpTildeDelta N j) (sigmaBasis N i) := by
  rw [stokesGSigmaPress_def, Matrix.of_apply]

/-- Sharp block identity `G_p = K_+ + M` (`main.tex:1162` writes `K + M`). -/
theorem stokesGPress_eq (N : ℕ) :
    stokesGPress N =
      stiffPosBlock N (dpTildeDelta N) (dpTildeDelta N) +
        massBlock N (dpTildeDelta N) (dpTildeDelta N) := by
  ext i j
  rw [stokesGPress_apply, gPress_def, Matrix.add_apply, stiffPosBlock_apply,
    stiffXPosBlock_apply, stiffYPosBlock_apply, massBlock_apply]

theorem stokesGPress_eq_neg (N : ℕ) :
    stokesGPress N =
      stiffNegBlock N (dpTildeDelta N) (dpTildeDelta N) +
        massBlock N (dpTildeDelta N) (dpTildeDelta N) := by
  rw [stokesGPress_eq, stiffPosBlock_eq_stiffNegBlock]

/-- Block decomposition of `G_σ` (`main.tex:1226–1237`). -/
theorem stokesGSigma_eq (N : ℕ) :
    let Kx := stiffXPosBlock N (sigma1Delta N) (sigma1Delta N)
    let Ky := stiffYPosBlock N (sigma2Delta N) (sigma2Delta N)
    let S := crossPosBlock N (sigma2Delta N) (sigma1Delta N)
    let M1 := massBlock N (sigma1Delta N) (sigma1Delta N)
    let M2 := massBlock N (sigma2Delta N) (sigma2Delta N)
    let Kblock := Matrix.fromBlocks Kx Sᵀ S Ky
    let Mblock := Matrix.fromBlocks M1 0 0 M2
    stokesGSigma N =
      Matrix.fromBlocks Kblock 0 0 Kblock + (2 : ℝ) • Matrix.fromBlocks Mblock 0 0 Mblock := by
  dsimp only
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
    simp [gSigma_def, l2Inner_comm]

/-- Block decomposition of `G_U` (`main.tex:1262–1270`). -/
theorem stokesGVel_eq (N : ℕ) :
    let Kx := stiffXNegBlock N (d0hDelta N) (d0hDelta N)
    let Ky := stiffYNegBlock N (d0hDelta N) (d0hDelta N)
    let S := crossNegBlock N (d0hDelta N) (d0hDelta N)
    let M := massBlock N (d0hDelta N) (d0hDelta N)
    stokesGVel N =
      Matrix.fromBlocks ((2 : ℝ) • Kx + Ky) Sᵀ S (Kx + (2 : ℝ) • Ky) +
        Matrix.fromBlocks M 0 0 M := by
  dsimp only
  ext (i | i) (j | j) <;>
    simp [gVel_def, l2Inner_comm] <;> ring

/-- Block decomposition of `G_{σ U}` (`main.tex:1289–1295`). -/
theorem stokesGSigmaVel_eq (N : ℕ) :
    let colBlock := Matrix.fromRows
      (advXNegBlock N (sigma1Delta N) (d0hDelta N))
      (advYNegBlock N (sigma2Delta N) (d0hDelta N))
    stokesGSigmaVel N = Matrix.fromBlocks colBlock 0 0 colBlock := by
  dsimp only
  ext ((i | i) | (i | i)) (j | j) <;>
    simp [gSigmaVel_def]

/-- Block decomposition of `G_{σ p}` (`main.tex:1312–1315`). -/
theorem stokesGSigmaPress_eq (N : ℕ) :
    stokesGSigmaPress N =
      -Matrix.fromRows
        (Matrix.fromRows
          (stiffXPosBlock N (sigma1Delta N) (dpTildeDelta N))
          (crossPosBlock N (sigma2Delta N) (dpTildeDelta N)))
        (Matrix.fromRows
          (crossPosBlock N (dpTildeDelta N) (sigma1Delta N))ᵀ
          (stiffYPosBlock N (sigma2Delta N) (dpTildeDelta N))) := by
  ext ((i | i) | (i | i)) j <;>
    simp [gSigmaPress_def, l2Inner_comm]

private lemma rawGSigma_basis_inl_inl (N : ℕ) (i : StokesSigmaIdx N) :
    rawGSigma N (stokesTildeBasis N (Sum.inl (Sum.inl i))).toRaw = sigmaBasis N i ∧
      rawGVel N (stokesTildeBasis N (Sum.inl (Sum.inl i))).toRaw = 0 ∧
      (stokesTildeBasis N (Sum.inl (Sum.inl i))).toRaw.p = 0 := by
  rcases i with (q | q) | (q | q) <;>
    simp [rawGSigma, rawGVel, sigmaBasis_def, Prod.zero_eq_mk]

private lemma rawGVel_basis_inl_inr (N : ℕ) (i : StokesVelIdx N) :
    rawGSigma N (stokesTildeBasis N (Sum.inl (Sum.inr i))).toRaw = 0 ∧
      rawGVel N (stokesTildeBasis N (Sum.inl (Sum.inr i))).toRaw = velBasis N i ∧
      (stokesTildeBasis N (Sum.inl (Sum.inr i))).toRaw.p = 0 := by
  rcases i with q | q <;>
    simp [rawGSigma, rawGVel, velBasis_def, Prod.zero_eq_mk]

private lemma rawPress_basis_inr (N : ℕ) (i : DpTildeIdx N) :
    rawGSigma N (stokesTildeBasis N (Sum.inr i)).toRaw = 0 ∧
      rawGVel N (stokesTildeBasis N (Sum.inr i)).toRaw = 0 ∧
      (stokesTildeBasis N (Sum.inr i)).toRaw.p = dpTildeDelta N i := by
  simp [rawGSigma, rawGVel, Prod.zero_eq_mk]

private lemma gSigma_zero_left (N : ℕ) (τ : (Dh N × Dh N) × (Dh N × Dh N)) :
    gSigma N 0 τ = 0 := by
  simp [gSigma_def]

private lemma gSigma_zero_right (N : ℕ) (σ : (Dh N × Dh N) × (Dh N × Dh N)) :
    gSigma N σ 0 = 0 := by
  simp [gSigma_def]

private lemma gVel_zero_left (N : ℕ) (v : Dh N × Dh N) : gVel N 0 v = 0 := by
  simp [gVel_def]

private lemma gVel_zero_right (N : ℕ) (u : Dh N × Dh N) : gVel N u 0 = 0 := by
  simp [gVel_def]

private lemma gPress_zero_left (N : ℕ) (q : Dh N) : gPress N 0 q = 0 := by
  simp [gPress_def]

private lemma gPress_zero_right (N : ℕ) (p : Dh N) : gPress N p 0 = 0 := by
  simp [gPress_def]

private lemma gSigmaVel_zero_left (N : ℕ) (τ : (Dh N × Dh N) × (Dh N × Dh N)) :
    gSigmaVel N 0 τ = 0 := by
  simp [gSigmaVel_def]

private lemma gSigmaVel_zero_right (N : ℕ) (u : Dh N × Dh N) :
    gSigmaVel N u 0 = 0 := by
  simp [gSigmaVel_def]

private lemma gSigmaPress_zero_left (N : ℕ) (τ : (Dh N × Dh N) × (Dh N × Dh N)) :
    gSigmaPress N 0 τ = 0 := by
  simp [gSigmaPress_def]

private lemma gSigmaPress_zero_right (N : ℕ) (p : Dh N) :
    gSigmaPress N p 0 = 0 := by
  simp [gSigmaPress_def]

/-- 3×3 block decomposition of the graph Gram matrix `G` (`main.tex:1129–1133`). -/
theorem stokesGraphGram_eq_fromBlocks3 (N : ℕ) :
    stokesGraphGram N =
      Matrix.fromBlocks3
        (stokesGSigma N) (stokesGSigmaVel N) (stokesGSigmaPress N)
        (stokesGSigmaVel N)ᵀ (stokesGVel N) 0
        (stokesGSigmaPress N)ᵀ 0 (stokesGPress N) := by
  ext ((i | i) | i) ((j | j) | j)
  · obtain ⟨his, hiv, hip⟩ := rawGSigma_basis_inl_inl N i
    obtain ⟨hjs, hjv, hjp⟩ := rawGSigma_basis_inl_inl N j
    simp only [stokesGraphGram_apply, stokesGraphInner_eq_gComponents_raw,
      his, hiv, hip, hjs, hjv, hjp, Matrix.fromBlocks3_apply₁₁, stokesGSigma_apply,
      gVel_zero_left, gPress_zero_left, gSigmaVel_zero_left, gSigmaPress_zero_left, add_zero]
  · obtain ⟨his, hiv, hip⟩ := rawGSigma_basis_inl_inl N i
    obtain ⟨hjs, hjv, hjp⟩ := rawGVel_basis_inl_inr N j
    simp only [stokesGraphGram_apply, stokesGraphInner_eq_gComponents_raw,
      his, hiv, hip, hjs, hjv, hjp, Matrix.fromBlocks3_apply₁₂, stokesGSigmaVel_apply,
      gSigma_zero_left, gVel_zero_right, gPress_zero_left, gSigmaVel_zero_left,
      gSigmaPress_zero_left, add_zero, zero_add]
  · obtain ⟨his, hiv, hip⟩ := rawGSigma_basis_inl_inl N i
    obtain ⟨hjs, hjv, hjp⟩ := rawPress_basis_inr N j
    simp only [stokesGraphGram_apply, stokesGraphInner_eq_gComponents_raw,
      his, hiv, hip, hjs, hjv, hjp, Matrix.fromBlocks3_apply₁₃, stokesGSigmaPress_apply,
      gSigma_zero_left, gVel_zero_left, gPress_zero_right, gSigmaVel_zero_left,
      gSigmaPress_zero_left, add_zero, zero_add]
  · obtain ⟨his, hiv, hip⟩ := rawGVel_basis_inl_inr N i
    obtain ⟨hjs, hjv, hjp⟩ := rawGSigma_basis_inl_inl N j
    simp only [stokesGraphGram_apply, stokesGraphInner_eq_gComponents_raw,
      his, hiv, hip, hjs, hjv, hjp, Matrix.fromBlocks3_apply₂₁, Matrix.transpose_apply,
      stokesGSigmaVel_apply, gSigma_zero_right, gVel_zero_left, gPress_zero_left,
      gSigmaVel_zero_left, gSigmaPress_zero_left, add_zero, zero_add]
  · obtain ⟨his, hiv, hip⟩ := rawGVel_basis_inl_inr N i
    obtain ⟨hjs, hjv, hjp⟩ := rawGVel_basis_inl_inr N j
    simp only [stokesGraphGram_apply, stokesGraphInner_eq_gComponents_raw,
      his, hiv, hip, hjs, hjv, hjp, Matrix.fromBlocks3_apply₂₂, stokesGVel_apply,
      gSigma_zero_left, gPress_zero_left, gSigmaVel_zero_right, gSigmaPress_zero_left,
      add_zero, zero_add]
  · obtain ⟨his, hiv, hip⟩ := rawGVel_basis_inl_inr N i
    obtain ⟨hjs, hjv, hjp⟩ := rawPress_basis_inr N j
    simp only [stokesGraphGram_apply, stokesGraphInner_eq_gComponents_raw,
      his, hiv, hip, hjs, hjv, hjp, Matrix.fromBlocks3_apply₂₃, Matrix.zero_apply,
      gSigma_zero_left, gVel_zero_left, gPress_zero_right,
      gSigmaVel_zero_right, gSigmaPress_zero_right, add_zero]
  · obtain ⟨his, hiv, hip⟩ := rawPress_basis_inr N i
    obtain ⟨hjs, hjv, hjp⟩ := rawGSigma_basis_inl_inl N j
    simp only [stokesGraphGram_apply, stokesGraphInner_eq_gComponents_raw,
      his, hiv, hip, hjs, hjv, hjp, Matrix.fromBlocks3_apply₃₁, Matrix.transpose_apply,
      stokesGSigmaPress_apply, gSigma_zero_right, gVel_zero_left, gPress_zero_left,
      gSigmaVel_zero_left, gSigmaPress_zero_left, add_zero, zero_add]
  · obtain ⟨his, hiv, hip⟩ := rawPress_basis_inr N i
    obtain ⟨hjs, hjv, hjp⟩ := rawGVel_basis_inl_inr N j
    simp only [stokesGraphGram_apply, stokesGraphInner_eq_gComponents_raw,
      his, hiv, hip, hjs, hjv, hjp, Matrix.fromBlocks3_apply₃₂, Matrix.zero_apply,
      gSigma_zero_left, gVel_zero_right, gPress_zero_left, gSigmaVel_zero_right,
      gSigmaPress_zero_right, add_zero]
  · obtain ⟨his, hiv, hip⟩ := rawPress_basis_inr N i
    obtain ⟨hjs, hjv, hjp⟩ := rawPress_basis_inr N j
    simp only [stokesGraphGram_apply, stokesGraphInner_eq_gComponents_raw,
      his, hiv, hip, hjs, hjv, hjp, Matrix.fromBlocks3_apply₃₃, stokesGPress_apply,
      gSigma_zero_left, gVel_zero_left, gSigmaVel_zero_left, gSigmaPress_zero_right,
      add_zero, zero_add]

theorem stokesGSigma_isSymm (N : ℕ) : (stokesGSigma N).IsSymm := by
  ext i j
  simp [gSigma_comm]

theorem stokesGVel_isSymm (N : ℕ) : (stokesGVel N).IsSymm := by
  ext i j
  simp [gVel_comm]

theorem stokesGPress_isSymm (N : ℕ) : (stokesGPress N).IsSymm := by
  ext i j
  simp [gPress_comm]

theorem stokesGSigma_posDef (N : ℕ) (hN : 1 ≤ N) : (stokesGSigma N).PosDef := by
  have hsub : stokesGSigma N =
      (stokesGraphGram N).submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) := by
    rw [stokesGraphGram_eq_fromBlocks3]
    ext i j
    simp [Matrix.fromBlocks3_apply₁₁]
  rw [hsub]
  exact (stokesGraphGram_posDef N hN).submatrix (Sum.inl_injective.comp Sum.inl_injective)

theorem stokesGVel_posDef (N : ℕ) (hN : 1 ≤ N) : (stokesGVel N).PosDef := by
  have hsub : stokesGVel N =
      (stokesGraphGram N).submatrix (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr) := by
    rw [stokesGraphGram_eq_fromBlocks3]
    ext i j
    simp [Matrix.fromBlocks3_apply₂₂]
  rw [hsub]
  exact (stokesGraphGram_posDef N hN).submatrix (Sum.inl_injective.comp Sum.inr_injective)

theorem stokesGPress_posDef (N : ℕ) (hN : 1 ≤ N) : (stokesGPress N).PosDef := by
  have hsub : stokesGPress N = (stokesGraphGram N).submatrix Sum.inr Sum.inr := by
    rw [stokesGraphGram_eq_fromBlocks3]
    ext i j
    simp [Matrix.fromBlocks3_apply₃₃]
  rw [hsub]
  exact (stokesGraphGram_posDef N hN).submatrix Sum.inr_injective

theorem stokesGraphGram_mulVec_vec3 (N : ℕ) (u : StokesTilde N) :
    stokesGraphGram N *ᵥ stokesCoords N u =
      Matrix.vec3
        (stokesGSigma N *ᵥ stokesSigmaCoords N u +
          stokesGSigmaVel N *ᵥ stokesVelCoords N u +
          stokesGSigmaPress N *ᵥ stokesPressCoords N u)
        ((stokesGSigmaVel N)ᵀ *ᵥ stokesSigmaCoords N u +
          stokesGVel N *ᵥ stokesVelCoords N u)
        ((stokesGSigmaPress N)ᵀ *ᵥ stokesSigmaCoords N u +
          stokesGPress N *ᵥ stokesPressCoords N u) := by
  rw [stokesGraphGram_eq_fromBlocks3, stokesCoords_eq_vec3, Matrix.fromBlocks3_mulVec_vec3]
  simp only [Matrix.zero_mulVec, add_zero]

theorem stokesGraphInner_eq_block_dotProduct (N : ℕ) (u v : StokesTilde N) :
    stokesGraphInner N u v =
      stokesSigmaCoords N v ⬝ᵥ
          (stokesGSigma N *ᵥ stokesSigmaCoords N u +
            stokesGSigmaVel N *ᵥ stokesVelCoords N u +
            stokesGSigmaPress N *ᵥ stokesPressCoords N u) +
        stokesVelCoords N v ⬝ᵥ
          ((stokesGSigmaVel N)ᵀ *ᵥ stokesSigmaCoords N u +
            stokesGVel N *ᵥ stokesVelCoords N u) +
        stokesPressCoords N v ⬝ᵥ
          ((stokesGSigmaPress N)ᵀ *ᵥ stokesSigmaCoords N u +
            stokesGPress N *ᵥ stokesPressCoords N u) := by
  rw [← stokesGraphInner_eq_dotProduct, stokesGraphGram_mulVec_vec3]
  conv_lhs => rw [stokesCoords_eq_vec3]
  rw [Matrix.dotProduct_vec3]

end

end Papers.arxiv_2401_02300
