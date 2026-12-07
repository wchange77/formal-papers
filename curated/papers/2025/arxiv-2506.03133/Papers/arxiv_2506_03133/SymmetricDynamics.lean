module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Lion, Liang Zhang, Bingcong Li, Niao
   He, "PoLAR: Polar-Decomposed Low-Rank Adapter Representation", arXiv:2506.03133 (v1),
   https://arxiv.org/abs/2506.03133v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03133.Defs
public import Papers.arxiv_2506_03133.MatrixFacts

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetric RGD Dynamics, Alignment Ascent, and Misalignment Monotonicity for PoLAR

Formalization of Appendix C.1–C.2.3 (`alg.rgd-sym`, `eq.apdx.ub-GG-sym`, `eq.phiphi-sym`,
`eq.apdx.discrete-psl-goal-sym`, `eq.apdx.discrete-psl-goal-var-sym`,
`lemma.alignment-ascent-sym`, `lemma.residual-sym`) of Kai Lion, Liang Zhang, Bingcong Li, and
Niao He, *PoLAR: Polar-Decomposed Low-Rank Adapter Representation* (`arXiv:2506.03133v1`), inside
`namespace Papers.arxiv_2506_03133` under standard Lean axioms.

## Source correspondence

* `appendix/proofs-symmetric-mf.tex:37-51`: `transpose_mul_symG_eq_zero`,
  `symG_mem_stiefelTangentSubspace`,
  `polarRetractStep_mem_stiefelMatrixSet`, `symRGDIter_mem_stiefel`, `objGrad_sym_eq_symG`,
  `symG_eq_stiefelCanonicalGrad`.
* `appendix/proofs-symmetric-mf.tex:67-93`:
  `symPhi`, `symPsi`, `symTheta_one_eq_phi_mul_diagonal_mul_phi`, `transpose_mul_symG_eq`,
  `symG_transpose_mul_symG_eq`, `one_sub_symPhi_mul_transpose_mem_Icc`,
  `symG_transpose_mul_symG_singularValue_zero_le`, `symPhi_step_eq`,
  `symPhi_step_mul_transpose_eq`.
* `appendix/proofs-symmetric-mf.tex:109-144, 180-183`:
  `symPhi_trace_step_div_ge`, `symPhi_trace_step_sub_ge`, `symPhi_trace_mono_step`.
* `appendix/proofs-symmetric-mf.tex:149-169`:
  `symPsi_step_eq`, `symPsi_step_mul_transpose_le`, `symPhi_singularValue_sq_mono_step_of_compl`,
  `symPhi_singularValue_sq_mono_step`, `symPhi_iter_singularValue_sq_mono`,
  `symPhi_iter_singularValue_sq_ge_init`.

## Formalization Notes

Minor typographic slips in `appendix/proofs-symmetric-mf.tex` noted during formalization:
* Line 110 omits the implicit learning-rate nonnegativity `0 ≤ η` (required alongside `η < 1`).
* Line 168 writes `\bfOmega_t` instead of `\bfPsi_t`; with the repaired reverse-order sine–cosine
  identity `singularValue_sq_add_compl_rev_eq_one`, `σ_{r_B - 1}(Φ_t)^2` is monotone
  nondecreasing for all `1 ≤ r_B` (including `r_B ≤ r` and `2 * r_B ≤ m`).
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2506_03133

/-! ### 1. Private Loewner, Spectral, and Retraction Algebra Helpers -/

private lemma cfc_sqrt_posDef_props {r : Type*} [Fintype r] [DecidableEq r]
    {M : Matrix r r ℝ} (hM : M.PosDef) :
    ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ ∧ (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ ∧
      (CFC.sqrt M)⁻¹ * M * (CFC.sqrt M)⁻¹ = 1 := by
  have hS_symm : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq]
  have hS_det : IsUnit (CFC.sqrt M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hM.isStrictlyPositive.isUnit_cfcSqrt M)
  have h1 : (CFC.sqrt M)⁻¹ * M = CFC.sqrt M := by
    conv_lhs => rhs; rw [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
  refine ⟨by rw [Matrix.transpose_nonsing_inv, hS_symm], ?_,
    by rw [h1, Matrix.mul_nonsing_inv _ hS_det]⟩
  rw [← Matrix.mul_one ((CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹),
    ← Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit),
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (CFC.sqrt M)⁻¹ M, h1,
    Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]

private lemma mul_le_mul_transpose_of_le {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) {P Q : Matrix n n ℝ} (hPQ : P ≤ Q) : M * P * Mᵀ ≤ M * Q * Mᵀ := by
  rw [Matrix.le_iff]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub,
    Matrix.sub_mul] using (Matrix.le_iff.mp hPQ).mul_mul_conjTranspose_same M

private lemma trace_le_of_le {n : Type*} [Fintype n] {P Q : Matrix n n ℝ} (hPQ : P ≤ Q) :
    P.trace ≤ Q.trace :=
  Finset.sum_le_sum fun i _ ↦ sub_nonneg.mp ((Matrix.le_iff.mp hPQ).diag_nonneg (i := i))

private lemma smul_one_le_smul_one {n : Type*} [DecidableEq n] {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix n n ℝ) ≤ b • (1 : Matrix n n ℝ) := by
  rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hab)

private lemma spectralNorm_diagonal_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (h0 : ∀ i, 0 ≤ σ i) (h1 : ∀ i, σ i ≤ 1) :
    Matrix.spectralNorm (Matrix.diagonal σ) ≤ 1 := by
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ‖((Matrix.diagonal σ).toEuclideanLin x).ofLp i‖ ^ 2 ≤ ‖x.ofLp i‖ ^ 2
  rw [show ((Matrix.diagonal σ).toEuclideanLin x).ofLp i = σ i * x.ofLp i from
      Matrix.mulVec_diagonal σ x.ofLp i, norm_mul, Real.norm_of_nonneg (h0 i), mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (h0 i) (h1 i))

private lemma transpose_mul_self_le_one_of_spectralNorm_le_one {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} (hA : Matrix.spectralNorm A ≤ 1) :
    Aᵀ * A ≤ 1 := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub (posSemidef_transpose_mul_self A).isHermitian, fun x ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have hdot : x ⬝ᵥ (Aᵀ * A) *ᵥ x = ‖A.toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl
  have hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  linarith [pow_le_pow_left₀ (norm_nonneg _) ((Matrix.norm_toEuclideanLin_le_spectralNorm A
    (WithLp.toLp 2 x)).trans (mul_le_of_le_one_left (norm_nonneg _) hA)) 2]

private lemma posSemidef_le_singularValue_zero_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) : H ≤ (H.singularValue 0) • (1 : Matrix n n ℝ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.smul_one_eq_diagonal]
             exact (Matrix.isHermitian_diagonal _).sub hH.isHermitian, fun x ↦ ?_⟩
  rw [star_trivial]; by_cases hne : Nonempty n
  · have hq := hH.isHermitian.dotProduct_le_maxEigenvalue_mul x
    rw [← hH.l2_opNorm_eq_maxEigenvalue, ← Matrix.spectralNorm_eq_l2OpNorm,
      ← Matrix.singularValue_zero_eq_spectralNorm] at hq
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]; linarith
  · have : IsEmpty n := not_nonempty_iff.mp hne; simp [Subsingleton.elim x 0]

private lemma singularValue_zero_le_of_posSemidef_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) (hle : H ≤ 1) : H.singularValue 0 ≤ 1 := by
  by_cases hne : Nonempty n
  · rw [Matrix.singularValue_zero_eq_spectralNorm, Matrix.spectralNorm_eq_l2OpNorm,
      hH.l2_opNorm_eq_maxEigenvalue, Matrix.IsHermitian.maxEigenvalue_def]
    exact (eigenvalues₀_le_of_loewner_le hH.isHermitian
      (Matrix.isHermitian_one (n := n) (α := ℝ)) hle ⟨0, Fintype.card_pos⟩).trans_eq <| by
      rw [← Matrix.IsHermitian.maxEigenvalue_def, Matrix.IsHermitian.maxEigenvalue_one]
  · have : IsEmpty n := not_nonempty_iff.mp hne
    rw [Subsingleton.elim H 0, Matrix.singularValue_zero]; exact zero_le_one

/-! ### 2. Stiefel Preservation and Gradient Relation (`alg.rgd-sym`, `eq.rgrad-x-sym`) -/

/-- At any `X ∈ stiefelMatrixSet m r`, `Xᵀ * symG B X = 0`. -/
theorem transpose_mul_symG_eq_zero {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] (B : Matrix m m ℝ) {X : Matrix m r ℝ}
    (hX : X ∈ stiefelMatrixSet m r) : Xᵀ * symG B X = 0 := by
  rw [symG_def]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Xᵀ ((1 : Matrix m m ℝ) - X * Xᵀ),
    show Xᵀ * ((1 : Matrix m m ℝ) - X * Xᵀ) = 0 by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hX), Matrix.one_mul, sub_self],
    Matrix.zero_mul, neg_zero]

/-- For `X ∈ stiefelMatrixSet m r`, `symG B X` lies in the Stiefel tangent subspace at `X`. -/
theorem symG_mem_stiefelTangentSubspace {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] (B : Matrix m m ℝ) {X : Matrix m r ℝ}
    (hX : X ∈ stiefelMatrixSet m r) : symG B X ∈ Matrix.stiefelTangentSubspace X := by
  have h0 := transpose_mul_symG_eq_zero B hX
  rw [Matrix.mem_stiefelTangentSubspace_iff, h0, add_zero]
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose h0

/-- Polar retraction preserves `Matrix.stiefelMatrixSet m r` along Stiefel tangent vectors. -/
theorem polarRetractStep_mem_stiefelMatrixSet {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] (η : ℝ) {X D : Matrix m r ℝ} (hX : X ∈ stiefelMatrixSet m r)
    (hD : D ∈ Matrix.stiefelTangentSubspace X) :
    polarRetractStep η X D ∈ stiefelMatrixSet m r := by
  have hXtX : Xᵀ * X = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hX)
  have htan : Dᵀ * X + Xᵀ * D = 0 := Matrix.mem_stiefelTangentSubspace_iff.mp hD
  let M : Matrix r r ℝ := (1 : Matrix r r ℝ) + (η ^ 2) • (Dᵀ * D)
  obtain ⟨hinv_symm, -, hconj⟩ := cfc_sqrt_posDef_props
    (Matrix.PosDef.one.add_posSemidef ((posSemidef_transpose_mul_self D).smul (sq_nonneg η)))
  have hgram : (X - η • D)ᵀ * (X - η • D) = M := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, hXtX, ← sq, show 1 - η • (Xᵀ * D) - (η • (Dᵀ * X) - (η ^ 2) • (Dᵀ * D)) =
        1 - η • (Dᵀ * X + Xᵀ * D) + (η ^ 2) • (Dᵀ * D) by rw [smul_add]; abel,
      htan, smul_zero, sub_zero]
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff, polarRetractStep_def]
  change ((X - η • D) * (CFC.sqrt M)⁻¹)ᵀ * ((X - η • D) * (CFC.sqrt M)⁻¹) = 1
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (X - η • D)ᵀ (X - η • D), hgram, hinv_symm, ← Matrix.mul_assoc, hconj]

/-- Every iterate `(symRGDIter B η γ s₀ t).X` of Algorithm 3 (`alg.rgd-sym`) remains in
`stiefelMatrixSet m r` whenever `s₀.X ∈ stiefelMatrixSet m r`. -/
theorem symRGDIter_mem_stiefel {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m]
    [DecidableEq r] (B : Matrix m m ℝ) (η γ : ℝ) {s₀ : SymRGDState m r}
    (hs₀ : s₀.X ∈ stiefelMatrixSet m r) (t : ℕ) :
    (symRGDIter B η γ s₀ t).X ∈ stiefelMatrixSet m r := by
  induction t with
  | zero => simpa only [symRGDIter_zero] using hs₀
  | succ t ih =>
    rw [symRGDIter_succ, symRGDStep_def]
    exact polarRetractStep_mem_stiefelMatrixSet η ih (symG_mem_stiefelTangentSubspace B ih)

/-- At `X ∈ stiefelMatrixSet m r` with `Θ = Xᵀ * B * X`, `(X * Θ * Xᵀ - B) * X * Θ` (half the
fixed-`Θ` Euclidean gradient of `symPolarObj B X Θ` for symmetric `B`, `Θ`) equals `symG B X`
and its orthogonal projection onto `(range X)ᗮ`. -/
theorem objGrad_sym_eq_symG {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    (B : Matrix m m ℝ) {X : Matrix m r ℝ} (hX : X ∈ stiefelMatrixSet m r) :
    let Θ := Xᵀ * B * X
    (X * Θ * Xᵀ - B) * X * Θ = -((1 - X * Xᵀ) * B * X * Θ) ∧
      (X * Θ * Xᵀ - B) * X * Θ = symG B X ∧
      ((1 : Matrix m m ℝ) - X * Xᵀ) * ((X * Θ * Xᵀ - B) * X * Θ) = symG B X := by
  have hXtX : Xᵀ * X = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hX)
  intro Θ
  have h1 : (X * Θ * Xᵀ - B) * X * Θ = -((1 - X * Xᵀ) * B * X * Θ) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (X * Θ) Xᵀ X, hXtX, Matrix.mul_one]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Θ]; abel
  have h2 : (X * Θ * Xᵀ - B) * X * Θ = symG B X := by
    rw [h1, symG_def]; simp only [Matrix.neg_mul, Matrix.mul_assoc, Θ]
  refine ⟨h1, h2, by rw [h2, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc X Xᵀ (symG B X),
    transpose_mul_symG_eq_zero B hX, Matrix.mul_zero, sub_zero]⟩

/-- For symmetric `B` and `X ∈ stiefelMatrixSet m r`, `symG B X` equals
`Matrix.stiefelCanonicalGrad X (-B * X * Θ)` and `Matrix.stiefelCanonicalGrad X
((X * Θ * Xᵀ - B) * X * Θ)` where `Θ = Xᵀ * B * X`. -/
theorem symG_eq_stiefelCanonicalGrad {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m]
    [DecidableEq r] {B : Matrix m m ℝ} (hB : B.IsSymm) {X : Matrix m r ℝ}
    (hX : X ∈ stiefelMatrixSet m r) :
    let Θ := Xᵀ * B * X
    Matrix.stiefelCanonicalGrad X (-B * X * Θ) = symG B X ∧
      Matrix.stiefelCanonicalGrad X ((X * Θ * Xᵀ - B) * X * Θ) = symG B X := by
  intro Θ; refine ⟨?_, ?_⟩
  · rw [Matrix.stiefelCanonicalGrad_def, symG_def]
    simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul, hB.eq,
      Matrix.mul_neg, sub_neg_eq_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Θ]; abel
  · rw [show (X * Θ * Xᵀ - B) * X * Θ = symG B X from (objGrad_sym_eq_symG B hX).2.1,
      Matrix.stiefelCanonicalGrad_def, Matrix.mul_assoc X (symG B X)ᵀ X,
      show (symG B X)ᵀ * X = 0 by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
          congrArg Matrix.transpose (transpose_mul_symG_eq_zero B hX),
      Matrix.mul_zero, sub_zero]

/-! ### 3. Symmetric Alignment Maps and Dynamics (`eq.apdx.ub-GG-sym`, `eq.phiphi-sym`) -/

/-- Alignment matrix `symPhi U s = Uᵀ * s.X` (`proofs-symmetric-mf.tex:68`). -/
def symPhi {m rB r : Type*} [Fintype m] (U : Matrix m rB ℝ) (s : SymRGDState m r) :
    Matrix rB r ℝ := Uᵀ * s.X

theorem symPhi_def {m rB r : Type*} [Fintype m] (U : Matrix m rB ℝ) (s : SymRGDState m r) :
    symPhi U s = Uᵀ * s.X := by rfl

@[simp]
theorem symPhi_apply {m rB r : Type*} [Fintype m] (U : Matrix m rB ℝ) (s : SymRGDState m r)
    (i : rB) (j : r) : symPhi U s i j = ∑ k : m, U k i * s.X k j := by
  simp only [symPhi_def, Matrix.mul_apply, Matrix.transpose_apply]

/-- Residual alignment matrix `symPsi Uperp s = Uperpᵀ * s.X` (`lemma.residual-sym`). -/
def symPsi {m sB r : Type*} [Fintype m] (Uperp : Matrix m sB ℝ) (s : SymRGDState m r) :
    Matrix sB r ℝ := Uperpᵀ * s.X

theorem symPsi_def {m sB r : Type*} [Fintype m] (Uperp : Matrix m sB ℝ) (s : SymRGDState m r) :
    symPsi Uperp s = Uperpᵀ * s.X := by rfl

@[simp]
theorem symPsi_apply {m sB r : Type*} [Fintype m] (Uperp : Matrix m sB ℝ) (s : SymRGDState m r)
    (i : sB) (j : r) : symPsi Uperp s i j = ∑ k : m, Uperp k i * s.X k j := by
  simp only [symPsi_def, Matrix.mul_apply, Matrix.transpose_apply]

/-- For `B = U * diagonal σ * Uᵀ` and `γ = 1`, `symTheta B 1 s = Φᵀ * diagonal σ * Φ`. -/
theorem symTheta_one_eq_phi_mul_diagonal_mul_phi {m rB r : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ}
    (hB : B = U * Matrix.diagonal σ * Uᵀ) (s : SymRGDState (Fin m) (Fin r)) :
    symTheta B 1 s = (symPhi U s)ᵀ * Matrix.diagonal σ * symPhi U s := by
  rw [symTheta_one, hB, symPhi_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

private lemma isSymm_symTheta_one {m rB r : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ}
    (hB : B = U * Matrix.diagonal σ * Uᵀ) (s : SymRGDState (Fin m) (Fin r)) :
    (symTheta B 1 s).IsSymm := by
  rw [Matrix.IsSymm, symTheta_one_eq_phi_mul_diagonal_mul_phi hB s, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma transpose_mul_complProj_mul {m rB r : ℕ} {U : Matrix (Fin m) (Fin rB) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) (s : SymRGDState (Fin m) (Fin r)) :
    Uᵀ * ((1 : Matrix (Fin m) (Fin m) ℝ) - s.X * s.Xᵀ) * U = 1 - symPhi U s * (symPhi U s)ᵀ := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hU), symPhi_def, Matrix.transpose_mul,
    Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]

/-- Left projection `Uᵀ * symG B s.X = -((1 - Φ * Φᵀ) * Σ * Φ * Θ_t)` for `B = U * Σ * Uᵀ`. -/
theorem transpose_mul_symG_eq {m rB r : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) (s : SymRGDState (Fin m) (Fin r)) :
    let Φ := symPhi U s; let Θ := symTheta B 1 s
    Uᵀ * symG B s.X = -((1 - Φ * Φᵀ) * Matrix.diagonal σ * Φ * Θ) := by
  intro Φ Θ; dsimp only [Φ, Θ]; rw [symG_def, symTheta_one]
  simp only [Matrix.neg_mul, Matrix.mul_neg]
  rw [show Uᵀ * ((1 - s.X * s.Xᵀ) * B * s.X * s.Xᵀ * B * s.X) =
      (Uᵀ * (1 - s.X * s.Xᵀ) * B * s.X) * (s.Xᵀ * B * s.X) by simp only [Matrix.mul_assoc],
    (show Uᵀ * (1 - s.X * s.Xᵀ) * B * s.X =
      (Uᵀ * (1 - s.X * s.Xᵀ) * U) * Matrix.diagonal σ * symPhi U s by
      rw [hB, symPhi_def]; simp only [Matrix.mul_assoc]),
    transpose_mul_complProj_mul hU s]

/-- Gram identity `G_tᵀ * G_t = Θ_t * Φ_tᵀ * Σ * (1 - Φ_t * Φ_tᵀ) * Σ * Φ_t * Θ_t`
(`proofs-symmetric-mf.tex:73`). -/
theorem symG_transpose_mul_symG_eq {m rB r : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) {s : SymRGDState (Fin m) (Fin r)}
    (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    let Φ := symPhi U s; let Θ := symTheta B 1 s
    (symG B s.X)ᵀ * symG B s.X =
      Θ * Φᵀ * Matrix.diagonal σ * (1 - Φ * Φᵀ) * Matrix.diagonal σ * Φ * Θ := by
  have hXtX : s.Xᵀ * s.X = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hs)
  intro Φ Θ; dsimp only [Φ, Θ]
  have hB_symm : Bᵀ = B := by
    rw [hB, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, ← Matrix.mul_assoc]
  have hP_idem : ((1 : Matrix (Fin m) (Fin m) ℝ) - s.X * s.Xᵀ) * (1 - s.X * s.Xᵀ) =
      1 - s.X * s.Xᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc s.X,
      ← Matrix.mul_assoc s.Xᵀ, hXtX, Matrix.one_mul, sub_sub, add_sub_cancel]
  rw [show symG B s.X = -((1 : Matrix (Fin m) (Fin m) ℝ) - s.X * s.Xᵀ) * B * s.X *
      symTheta B 1 s by rw [symG_def, symTheta_one]; simp only [Matrix.neg_mul, Matrix.mul_assoc]]
  simp only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_transpose, hB_symm, (isSymm_symTheta_one hB s).eq,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  rw [show symTheta B 1 s * (s.Xᵀ * (B * (1 - s.X * s.Xᵀ))) *
      ((1 - s.X * s.Xᵀ) * B * s.X * symTheta B 1 s) = symTheta B 1 s * (s.Xᵀ * B *
      ((1 - s.X * s.Xᵀ) * (1 - s.X * s.Xᵀ)) * B * s.X) * symTheta B 1 s by
        simp only [Matrix.mul_assoc], hP_idem,
    show s.Xᵀ * B * (1 - s.X * s.Xᵀ) * B * s.X = (symPhi U s)ᵀ * Matrix.diagonal σ *
        (1 - symPhi U s * (symPhi U s)ᵀ) * Matrix.diagonal σ * symPhi U s by
      rw [← transpose_mul_complProj_mul hU s, hB, symPhi_def, Matrix.transpose_mul,
        Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]]
  simp only [Matrix.mul_assoc]

/-- Spectral and Loewner bounds on `Φ = symPhi U s` and `1 - Φ * Φᵀ`:
`spectralNorm Φ ≤ 1`, `0 ≤ 1 - Φ * Φᵀ ≤ 1`, and `(1 - Φ * Φᵀ).singularValue 0 ∈ [0, 1]`. -/
theorem one_sub_symPhi_mul_transpose_mem_Icc {m rB r : ℕ}
    {U : Matrix (Fin m) (Fin rB) ℝ} (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB))
    {s : SymRGDState (Fin m) (Fin r)} (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    let Φ := symPhi U s
    Matrix.spectralNorm Φ ≤ 1 ∧ (Φ * Φᵀ).PosSemidef ∧ Φ * Φᵀ ≤ 1 ∧
      (1 - Φ * Φᵀ).PosSemidef ∧ 1 - Φ * Φᵀ ≤ 1 ∧
      (1 - Φ * Φᵀ).singularValue 0 ∈ Set.Icc (0 : ℝ) 1 := by
  intro Φ
  have hsn : Matrix.spectralNorm Φ ≤ 1 := by
    rw [show Φ = Uᵀ * s.X from symPhi_def U s]
    exact (Matrix.spectralNorm_mul_le _ _).trans <| (mul_le_of_le_one_right
      (Matrix.spectralNorm_nonneg _) (mem_stiefelMatrixSet_iff.mp hs).spectralNorm_le_one).trans
      (by rw [Matrix.spectralNorm_transpose]
          exact (mem_stiefelMatrixSet_iff.mp hU).spectralNorm_le_one)
  have hΦΦt_psd : (Φ * Φᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Φ
  have hΦΦt_le : Φ * Φᵀ ≤ 1 := by
    simpa only [Matrix.transpose_transpose] using
      transpose_mul_self_le_one_of_spectralNorm_le_one (A := Φᵀ)
        (by rw [Matrix.spectralNorm_transpose]; exact hsn)
  have h1sub_psd : (1 - Φ * Φᵀ).PosSemidef := Matrix.le_iff.mp hΦΦt_le
  have h1sub_le : 1 - Φ * Φᵀ ≤ 1 := by rw [Matrix.le_iff, sub_sub_cancel]; exact hΦΦt_psd
  exact ⟨hsn, hΦΦt_psd, hΦΦt_le, h1sub_psd, h1sub_le, ⟨Matrix.singularValue_nonneg _ 0,
    singularValue_zero_le_of_posSemidef_le_one h1sub_psd h1sub_le⟩⟩

private lemma spectralNorm_symTheta_one_le_one {m rB r : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) (hσ0 : ∀ i, 0 ≤ σ i) (hσ1 : ∀ i, σ i ≤ 1)
    {s : SymRGDState (Fin m) (Fin r)} (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    Matrix.spectralNorm (symTheta B 1 s) ≤ 1 := by
  obtain ⟨hΦ_sn, -, -, -, -, -⟩ := one_sub_symPhi_mul_transpose_mem_Icc hU hs
  rw [symTheta_one_eq_phi_mul_diagonal_mul_phi hB s]
  exact (Matrix.spectralNorm_mul_le _ _).trans <| (mul_le_of_le_one_right
    (Matrix.spectralNorm_nonneg _) hΦ_sn).trans <| (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _)
        (spectralNorm_diagonal_le_one hσ0 hσ1)).trans
        (by simpa [Matrix.spectralNorm_transpose] using hΦ_sn))

/-- **Equation (`eq.apdx.ub-GG-sym`)**:
`σ₀(G_tᵀ * G_t) ≤ σ₀(I_{rB} - Φ_t * Φ_tᵀ) = β_t` and `G_tᵀ * G_t ≤ β_t • 1`. -/
theorem symG_transpose_mul_symG_singularValue_zero_le {m rB r : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) (hσ0 : ∀ i, 0 ≤ σ i) (hσ1 : ∀ i, σ i ≤ 1)
    {s : SymRGDState (Fin m) (Fin r)} (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    let Φ := symPhi U s; let G := symG B s.X; let β := (1 - Φ * Φᵀ).singularValue 0
    (Gᵀ * G).singularValue 0 ≤ β ∧ Gᵀ * G ≤ β • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  intro Φ G β
  obtain ⟨hΦ_sn, -, -, -, -, -⟩ := one_sub_symPhi_mul_transpose_mem_Icc hU hs
  have hK_sn : Matrix.spectralNorm (Matrix.diagonal σ * Φ * symTheta B 1 s) ≤ 1 :=
    (Matrix.spectralNorm_mul_le _ _).trans <| (mul_le_of_le_one_right
      (Matrix.spectralNorm_nonneg _) (spectralNorm_symTheta_one_le_one hB hU hσ0 hσ1 hs)).trans <|
        (Matrix.spectralNorm_mul_le _ _).trans ((mul_le_of_le_one_right
          (Matrix.spectralNorm_nonneg _) hΦ_sn).trans (spectralNorm_diagonal_le_one hσ0 hσ1))
  have hKt_sn : Matrix.spectralNorm (symTheta B 1 s * Φᵀ * Matrix.diagonal σ) ≤ 1 := by
    rw [show symTheta B 1 s * Φᵀ * Matrix.diagonal σ =
          (Matrix.diagonal σ * Φ * symTheta B 1 s)ᵀ by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
          (isSymm_symTheta_one hB s).eq]; simp only [Matrix.mul_assoc],
      Matrix.spectralNorm_transpose]; exact hK_sn
  have hGtG_eq := symG_transpose_mul_symG_eq hB hU hs; dsimp only at hGtG_eq
  have hGG_le : (Gᵀ * G).singularValue 0 ≤ β := by
    rw [Matrix.singularValue_zero_eq_spectralNorm, hGtG_eq]
    simpa only [Matrix.mul_assoc] using (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) hK_sn).trans <|
        (Matrix.spectralNorm_mul_le _ _).trans <| (mul_le_of_le_one_left
          (Matrix.spectralNorm_nonneg _) hKt_sn).trans_eq
          (Matrix.singularValue_zero_eq_spectralNorm _).symm
  exact ⟨hGG_le, (posSemidef_le_singularValue_zero_smul_one
    (posSemidef_transpose_mul_self G)).trans (smul_one_le_smul_one hGG_le)⟩

/-- Exact one-step recurrence for `Φ_{t+1} = symPhi U (symRGDStep B η 1 s)`
(`proofs-symmetric-mf.tex:84`). -/
theorem symPhi_step_eq {m rB r : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) (η : ℝ) (s : SymRGDState (Fin m) (Fin r)) :
    let Φ := symPhi U s; let sig := Matrix.diagonal σ; let G := symG B s.X
    symPhi U (symRGDStep B η 1 s) = (1 + η • (1 - Φ * Φᵀ) * sig * Φ * Φᵀ * sig) * Φ *
      (CFC.sqrt ((1 : Matrix (Fin r) (Fin r) ℝ) + (η ^ 2) • (Gᵀ * G)))⁻¹ := by
  intro Φ sig G
  have hUtG := transpose_mul_symG_eq hB hU s; dsimp only at hUtG
  rw [symPhi_def, symRGDStep_def, polarRetractStep_def]
  change Uᵀ * ((s.X - η • G) * (CFC.sqrt (1 + (η ^ 2) • (Gᵀ * G)))⁻¹) = _
  rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul, ← symPhi_def, hUtG, smul_neg,
    sub_neg_eq_add, symTheta_one_eq_phi_mul_diagonal_mul_phi hB s]
  dsimp only [Φ, sig]; congr 1
  rw [Matrix.add_mul, Matrix.one_mul]; simp only [Matrix.smul_mul, Matrix.mul_assoc]

/-- **Equation (`eq.phiphi-sym`)**: exact one-step recurrence for `Φ_{t+1} * Φ_{t+1}ᵀ`. -/
theorem symPhi_step_mul_transpose_eq {m rB r : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) (η : ℝ) (s : SymRGDState (Fin m) (Fin r)) :
    let Φ := symPhi U s; let Φ' := symPhi U (symRGDStep B η 1 s)
    let sig := Matrix.diagonal σ; let G := symG B s.X
    Φ' * Φ'ᵀ = (1 + η • (1 - Φ * Φᵀ) * sig * Φ * Φᵀ * sig) * Φ *
      ((1 : Matrix (Fin r) (Fin r) ℝ) + (η ^ 2) • (Gᵀ * G))⁻¹ * Φᵀ *
      (1 + η • sig * Φ * Φᵀ * sig * (1 - Φ * Φᵀ)) := by
  intro Φ Φ' sig G
  have hstep := symPhi_step_eq hB hU η s; dsimp only at hstep
  let A : Matrix (Fin rB) (Fin rB) ℝ := 1 + η • (1 - Φ * Φᵀ) * sig * Φ * Φᵀ * sig
  let M : Matrix (Fin r) (Fin r) ℝ := (1 : Matrix (Fin r) (Fin r) ℝ) + (η ^ 2) • (Gᵀ * G)
  obtain ⟨hinv_symm, hinv_sq, -⟩ := cfc_sqrt_posDef_props
    (Matrix.PosDef.one.add_posSemidef ((posSemidef_transpose_mul_self G).smul (sq_nonneg η)))
  have hAt : Aᵀ = 1 + η • sig * Φ * Φᵀ * sig * (1 - Φ * Φᵀ) := by
    simp only [A, sig, Matrix.transpose_add, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  dsimp only [Φ']; rw [hstep, ← hAt]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt M)⁻¹ ((CFC.sqrt M)⁻¹)ᵀ, hinv_symm, hinv_sq]
  simp only [Φ, A, sig, Matrix.mul_assoc]

/-! ### 4. Symmetric Increasing Alignment (`eq.apdx.discrete-psl-goal-sym`,
`eq.apdx.discrete-psl-goal-var-sym`, `lemma.alignment-ascent-sym`) -/

private lemma symPhi_trace_quad_ge {m rB r : ℕ} (hrB : 1 ≤ rB)
    {U : Matrix (Fin m) (Fin rB) ℝ} (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB))
    {σ : Fin rB → ℝ} {κ : ℝ} (hκ : 0 < κ) (hσ_lo : ∀ i, κ⁻¹ ≤ σ i)
    {s : SymRGDState (Fin m) (Fin r)} (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    let Φ := symPhi U s; let sig := Matrix.diagonal σ; let H := Φ * Φᵀ
    Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 * ((1 - H) * H).trace ≤
      ((1 - H) * sig * H * sig * H).trace := by
  intro Φ sig H; let : Nonempty (Fin rB) := ⟨⟨0, hrB⟩⟩
  obtain ⟨-, hH_psd, hH_le, -, -, -⟩ := one_sub_symPhi_mul_transpose_mem_Icc hU hs
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  let Q : Matrix (Fin rB) (Fin rB) ℝ := hH_herm.eigenvectorUnitary
  let lam : Fin rB → ℝ := hH_herm.eigenvalues
  have hQQ : Q * Qᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hH_herm.eigenvectorUnitary.2
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hH_herm.eigenvectorUnitary.2
  have hQs (X Y : Matrix (Fin rB) (Fin rB) ℝ) :
      (Q * X * Qᵀ) * (Q * Y * Qᵀ) = Q * (X * Y) * Qᵀ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Qᵀ Q, hQtQ, Matrix.one_mul]
  have hH_spec : H = Q * Matrix.diagonal lam * Qᵀ := by
    simpa only [Q, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH_herm.spectral_theorem
  have hlam0 : ∀ i, 0 ≤ lam i := fun i ↦ hH_psd.eigenvalues_nonneg i
  have hlam1 : ∀ i, lam i ≤ 1 := fun i ↦ (hH_herm.eigenvalues_le_maxEigenvalue i).trans <| by
    rw [← hH_psd.l2_opNorm_eq_maxEigenvalue, ← Matrix.spectralNorm_eq_l2OpNorm,
      ← Matrix.singularValue_zero_eq_spectralNorm]
    exact singularValue_zero_le_of_posSemidef_le_one hH_psd hH_le
  let S : Matrix (Fin rB) (Fin rB) ℝ := Qᵀ * sig * Q
  have hsig_eq : sig = Q * S * Qᵀ := by
    rw [show Q * S * Qᵀ = (Q * Qᵀ) * sig * (Q * Qᵀ) by simp only [S, Matrix.mul_assoc],
      hQQ, Matrix.one_mul, Matrix.mul_one]
  have h1H_spec : 1 - H = Q * Matrix.diagonal (fun i ↦ 1 - lam i) * Qᵀ := by
    rw [show Matrix.diagonal (fun i ↦ 1 - lam i) = 1 - Matrix.diagonal lam by
        ext i j; by_cases hij : i = j <;> simp [hij],
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQ, ← hH_spec]
  let M : Matrix (Fin rB) (Fin rB) ℝ := S * Matrix.diagonal lam * S
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [M, S, sig, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have htr_eq : ((1 - H) * sig * H * sig * H).trace =
      (Matrix.diagonal (fun i ↦ 1 - lam i) * M * Matrix.diagonal lam).trace := by
    rw [show (1 - H) * sig * H * sig * H = Q * (Matrix.diagonal (fun i ↦ 1 - lam i) * M *
          Matrix.diagonal lam) * Qᵀ by
        rw [h1H_spec, hsig_eq, hH_spec, hQs, hQs, hQs, hQs]; simp only [M, Matrix.mul_assoc],
      Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul]
  have htr1H_eq : ((1 - H) * H).trace =
      (Matrix.diagonal (fun i ↦ 1 - lam i) * Matrix.diagonal lam).trace := by
    rw [show (1 - H) * H = Q * (Matrix.diagonal (fun i ↦ 1 - lam i) * Matrix.diagonal lam) * Qᵀ
      by rw [h1H_spec, hH_spec, hQs], Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul]
  have htr_nonneg : 0 ≤ ((1 - H) * H).trace := by
    rw [htr1H_eq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hlam1 i)) (hlam0 i)
  have hM_eq : M = (Φᵀ * sig * Q)ᵀ * (Φᵀ * sig * Q) := by
    have hH_rhs : Φ * (Φᵀ * (sig * Q)) = Q * Matrix.diagonal lam * Qᵀ * (sig * Q) := by
      rw [← Matrix.mul_assoc Φ Φᵀ, show Φ * Φᵀ = H from rfl, hH_spec]
    dsimp only [M, S]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      show sigᵀ = sig by simp [sig], Matrix.mul_assoc, hH_rhs]
  have hmin_le : Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 ≤ hM_herm.minEigenvalue := by
    rw [← Matrix.IsHermitian.minEigenvalue_congr hM_eq.symm
      (Matrix.posSemidef_transpose_mul_self (Φᵀ * sig * Q)).isHermitian hM_herm]
    simpa only [inv_pow, div_eq_mul_inv, mul_comm] using
      minEigenvalue_quad_sandwich_ge hrB hQtQ (inv_nonneg.mpr hκ.le) hσ_lo Φ
  have htr_lb := trace_diagonal_mul_hermitian_mul_ge (fun i ↦ 1 - lam i) lam
    (fun i ↦ sub_nonneg.mpr (hlam1 i)) hlam0 hM_herm; rw [← htr_eq, ← htr1H_eq] at htr_lb
  exact (mul_le_mul_of_nonneg_right hmin_le htr_nonneg).trans htr_lb

private lemma symPhi_step_mul_transpose_trace_ge {m rB r : ℕ} (hrB : 1 ≤ rB)
    {B : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ}
    (hB : B = U * Matrix.diagonal σ * Uᵀ) (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB))
    {κ : ℝ} (hκ : 0 < κ) (hσ_lo : ∀ i, κ⁻¹ ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {s : SymRGDState (Fin m) (Fin r)}
    (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    let Φ := symPhi U s; let Φ' := symPhi U (symRGDStep B η 1 s)
    let β := (1 - Φ * Φᵀ).singularValue 0
    (1 - η ^ 2 * β) * ((Φ * Φᵀ).trace + 2 * η * Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 *
      ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace) ≤ (Φ' * Φ'ᵀ).trace := by
  intro Φ Φ' β
  have hσ0 : ∀ i, 0 ≤ σ i := fun i ↦ (inv_pos.mpr hκ).le.trans (hσ_lo i)
  obtain ⟨-, hΦΦt_psd, -, -, -, hβ_mem⟩ := one_sub_symPhi_mul_transpose_mem_Icc hU hs
  obtain ⟨-, hGG_le⟩ := symG_transpose_mul_symG_singularValue_zero_le hB hU hσ0 hσ_hi hs
  have hrec := symPhi_step_mul_transpose_eq hB hU η s; dsimp only at hrec
  let G := symG B s.X; let sig := Matrix.diagonal σ; let H := Φ * Φᵀ
  let W : Matrix (Fin rB) (Fin rB) ℝ := (1 - H) * sig * H * sig
  let A : Matrix (Fin rB) (Fin rB) ℝ := 1 + η • W
  let M : Matrix (Fin r) (Fin r) ℝ := (1 : Matrix (Fin r) (Fin r) ℝ) + (η ^ 2) • (Gᵀ * G)
  have hM_loew : (1 - η ^ 2 * β) • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ M⁻¹ := by
    refine (?_ : _ ≤ 1 - (η ^ 2) • (Gᵀ * G)).trans (inv_one_add_ge_one_sub
      ((posSemidef_transpose_mul_self G).smul (sq_nonneg η)))
    rw [sub_smul, one_smul, mul_smul, Matrix.le_iff,
      show (1 - (η ^ 2) • (Gᵀ * G)) - (1 - (η ^ 2) • (β • (1 : Matrix (Fin r) (Fin r) ℝ))) =
        (η ^ 2) • (β • 1 - Gᵀ * G) by rw [smul_sub]; abel]
    exact (Matrix.le_iff.mp hGG_le).smul (sq_nonneg η)
  have hAt_def : Aᵀ = 1 + η • Wᵀ := by
    simp only [A, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
  have hΦ' : (1 - η ^ 2 * β) • (A * H * Aᵀ) ≤ Φ' * Φ'ᵀ := by
    have hAt : Aᵀ = 1 + η • sig * Φ * Φᵀ * sig * (1 - Φ * Φᵀ) := by
      rw [hAt_def]; simp only [W, H, sig, Matrix.transpose_mul, Matrix.transpose_sub,
        Matrix.transpose_one, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.smul_mul, Matrix.mul_assoc]
    have hrecA : Φ' * Φ'ᵀ = A * Φ * M⁻¹ * Φᵀ * Aᵀ := by
      rw [hrec, hAt]; dsimp only [Φ, G, sig, H, W, A, M]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    rw [hrecA]; simpa only [H, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.transpose_mul, Matrix.mul_assoc] using mul_le_mul_transpose_of_le (A * Φ) hM_loew
  have hA_exp : A * H * Aᵀ = H + η • (W * H + H * Wᵀ) + (η ^ 2) • (W * H * Wᵀ) := by
    rw [hAt_def]; simp only [A, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Matrix.mul_assoc, smul_add]; abel
  have htr_lin : H.trace + η * (W * H + H * Wᵀ).trace ≤ (A * H * Aᵀ).trace := by
    have hlin : H + η • (W * H + H * Wᵀ) ≤ A * H * Aᵀ := by
      rw [hA_exp, Matrix.le_iff, add_sub_cancel_left]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hΦΦt_psd.mul_mul_conjTranspose_same W).smul (sq_nonneg η)
    simpa only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] using trace_le_of_le hlin
  have htr_sym : (H * Wᵀ).trace = (W * H).trace := by
    rw [← Matrix.trace_transpose (H * Wᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
      show Hᵀ = H by simp only [H, Matrix.transpose_mul, Matrix.transpose_transpose]]
  have htr_quad := symPhi_trace_quad_ge hrB hU hκ hσ_lo hs; dsimp only at htr_quad
  rw [Matrix.trace_add, htr_sym, ← two_mul,
    show W * H = (1 - H) * sig * H * sig * H by simp only [W, Matrix.mul_assoc],
    ← mul_assoc, mul_comm η 2] at htr_lin
  have htr_step2 : H.trace + 2 * η * Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 *
      ((1 - H) * H).trace ≤ (A * H * Aᵀ).trace := by
    linarith [mul_le_mul_of_nonneg_left htr_quad (mul_nonneg zero_le_two hη0),
      show 2 * η * Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 * ((1 - H) * H).trace =
        2 * η * (Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 * ((1 - H) * H).trace) by ring]
  exact (mul_le_mul_of_nonneg_left htr_step2
    (by nlinarith [hη0, hη1, hβ_mem.1, hβ_mem.2])).trans
    (by simpa only [Matrix.trace_smul, smul_eq_mul] using trace_le_of_le hΦ')

/-- **Equation (`eq.apdx.discrete-psl-goal-sym`)**: divided one-step trace lower bound for
symmetric PoLAR RGD (`0 ≤ η < 1`, `γ = 1`). -/
theorem symPhi_trace_step_div_ge {m rB r : ℕ} (hrB : 1 ≤ rB) {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) {κ : ℝ} (hκ : 0 < κ) (hσ_lo : ∀ i, κ⁻¹ ≤ σ i)
    (hσ_hi : ∀ i, σ i ≤ 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {s : SymRGDState (Fin m) (Fin r)}
    (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    let Φ := symPhi U s; let Φ' := symPhi U (symRGDStep B η 1 s)
    let β := (1 - Φ * Φᵀ).singularValue 0
    (Φ * Φᵀ).trace + 2 * η * Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 *
      ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace ≤ (Φ' * Φ'ᵀ).trace / (1 - η ^ 2 * β) := by
  intro Φ Φ' β
  obtain ⟨-, -, -, -, -, hβ_mem⟩ := one_sub_symPhi_mul_transpose_mem_Icc hU hs
  rw [le_div_iff₀ (by nlinarith [hη0, hη1, hβ_mem.1, hβ_mem.2]), mul_comm]
  exact symPhi_step_mul_transpose_trace_ge hrB hB hU hκ hσ_lo hσ_hi hη0 hη1 hs

/-- **Equation (`eq.apdx.discrete-psl-goal-var-sym`)**: one-step trace increment lower bound for
symmetric PoLAR RGD (`0 ≤ η < 1`, `γ = 1`), exported for convergence regime analysis. -/
theorem symPhi_trace_step_sub_ge {m rB r : ℕ} (hrB : 1 ≤ rB) {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) {κ : ℝ} (hκ : 0 < κ) (hσ_lo : ∀ i, κ⁻¹ ≤ σ i)
    (hσ_hi : ∀ i, σ i ≤ 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {s : SymRGDState (Fin m) (Fin r)}
    (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    let Φ := symPhi U s; let Φ' := symPhi U (symRGDStep B η 1 s)
    let β := (1 - Φ * Φᵀ).singularValue 0
    2 * η * Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 * (1 - η ^ 2 * β) *
      ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace - η ^ 2 * β * (Φ * Φᵀ).trace ≤
      (Φ' * Φ'ᵀ).trace - (Φ * Φᵀ).trace := by
  intro Φ Φ' β
  have h := symPhi_step_mul_transpose_trace_ge hrB hB hU hκ hσ_lo hσ_hi hη0 hη1 hs
  dsimp only at h
  linarith [show (1 - η ^ 2 * β) * ((Φ * Φᵀ).trace + 2 * η * Φ.singularValue (rB - 1) ^ 2 /
      κ ^ 2 * ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace) - (Φ * Φᵀ).trace =
    2 * η * Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 * (1 - η ^ 2 * β) *
      ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace - η ^ 2 * β * (Φ * Φᵀ).trace by ring]

/-- **Lemma (`lemma.alignment-ascent-sym`)**: under `0 ≤ η < 1`, `γ = 1`, and
`η * β * tr(Φ * Φᵀ) ≤ 2 * (1 - η^2 * β) * σ_{rB - 1}(Φ)^2 / κ^2 *
tr((1 - Φ * Φᵀ) * (Φ * Φᵀ))`, alignment trace increases: `tr(Φ * Φᵀ) ≤ tr(Φ' * Φ'ᵀ)`. -/
theorem symPhi_trace_mono_step {m rB r : ℕ} (hrB : 1 ≤ rB) {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ} (hB : B = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB)) {κ : ℝ} (hκ : 0 < κ) (hσ_lo : ∀ i, κ⁻¹ ≤ σ i)
    (hσ_hi : ∀ i, σ i ≤ 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {s : SymRGDState (Fin m) (Fin r)}
    (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hcond :
      let Φ := symPhi U s; let β := (1 - Φ * Φᵀ).singularValue 0
      η * β * (Φ * Φᵀ).trace ≤ 2 * (1 - η ^ 2 * β) * Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 *
        ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace) :
    (symPhi U s * (symPhi U s)ᵀ).trace ≤
      (symPhi U (symRGDStep B η 1 s) * (symPhi U (symRGDStep B η 1 s))ᵀ).trace := by
  let Φ := symPhi U s; let β := (1 - Φ * Φᵀ).singularValue 0
  have hsub := symPhi_trace_step_sub_ge hrB hB hU hκ hσ_lo hσ_hi hη0 hη1 hs
  dsimp only at hsub hcond
  linarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hcond) hη0,
    show η * (2 * (1 - η ^ 2 * β) * Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 *
        ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace - η * β * (Φ * Φᵀ).trace) =
      2 * η * Φ.singularValue (rB - 1) ^ 2 / κ ^ 2 * (1 - η ^ 2 * β) *
        ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace - η ^ 2 * β * (Φ * Φᵀ).trace by ring]

/-! ### 5. Non-Increasing Misalignment (`lemma.residual-sym`,
`proofs-symmetric-mf.tex:149-169`) -/

/-- Exact one-step recurrence for `Ψ_{t+1} = Uperpᵀ * X_{t+1}` (`proofs-symmetric-mf.tex:158`):
`Ψ_{t+1} = Ψ_t * (1 - η • (Θ_t * Θ_t)) * (CFC.sqrt (1 + η^2 • (G_tᵀ * G_t)))⁻¹`. -/
theorem symPsi_step_eq {m rB sB r : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {Uperp : Matrix (Fin m) (Fin sB) ℝ} {σ : Fin rB → ℝ}
    (hB : B = U * Matrix.diagonal σ * Uᵀ) (hUTUp : Uᵀ * Uperp = 0)
    (η : ℝ) (s : SymRGDState (Fin m) (Fin r)) :
    let Ψ := symPsi Uperp s; let Θ := symTheta B 1 s; let G := symG B s.X
    symPsi Uperp (symRGDStep B η 1 s) = Ψ * (1 - η • (Θ * Θ)) *
      (CFC.sqrt ((1 : Matrix (Fin r) (Fin r) ℝ) + (η ^ 2) • (Gᵀ * G)))⁻¹ := by
  intro Ψ Θ G
  have hUpB : Uperpᵀ * B = 0 := by
    rw [hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show Uperpᵀ * U = 0 by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
        congrArg Matrix.transpose hUTUp, Matrix.zero_mul, Matrix.zero_mul]
  have hUpG : Uperpᵀ * G = Ψ * (Θ * Θ) := by
    dsimp only [G, Ψ, Θ]; rw [symG_def, symPsi_def, symTheta_one,
      show -((1 : Matrix (Fin m) (Fin m) ℝ) - s.X * s.Xᵀ) * B = s.X * s.Xᵀ * B - B by
        rw [Matrix.neg_mul, Matrix.sub_mul, Matrix.one_mul, neg_sub]]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uperpᵀ B, hUpB, Matrix.zero_mul, sub_zero]
  rw [symPsi_def, symRGDStep_def, polarRetractStep_def]
  change Uperpᵀ * ((s.X - η • G) * (CFC.sqrt (1 + (η ^ 2) • (Gᵀ * G)))⁻¹) = _
  rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul, ← symPsi_def, hUpG]
  congr 1; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]

/-- **Lemma (`lemma.residual-sym`, part 1)**: for `0 ≤ η < 1` and `γ = 1`,
`Ψ_{t+1} * Ψ_{t+1}ᵀ ≤ Ψ_t * Ψ_tᵀ` in the Loewner order. -/
theorem symPsi_step_mul_transpose_le {m rB sB r : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin rB) ℝ} {Uperp : Matrix (Fin m) (Fin sB) ℝ} {σ : Fin rB → ℝ}
    (hB : B = U * Matrix.diagonal σ * Uᵀ) (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB))
    (hUTUp : Uᵀ * Uperp = 0) (hσ0 : ∀ i, 0 ≤ σ i) (hσ1 : ∀ i, σ i ≤ 1)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {s : SymRGDState (Fin m) (Fin r)}
    (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    let Ψ := symPsi Uperp s; let Ψ' := symPsi Uperp (symRGDStep B η 1 s)
    Ψ' * Ψ'ᵀ ≤ Ψ * Ψᵀ := by
  intro Ψ Ψ'
  let Θ := symTheta B 1 s; let G := symG B s.X
  let K : Matrix (Fin r) (Fin r) ℝ := 1 - η • (Θ * Θ)
  let M : Matrix (Fin r) (Fin r) ℝ := (1 : Matrix (Fin r) (Fin r) ℝ) + (η ^ 2) • (Gᵀ * G)
  obtain ⟨hinv_symm, hinv_sq, -⟩ := cfc_sqrt_posDef_props
    (Matrix.PosDef.one.add_posSemidef ((posSemidef_transpose_mul_self G).smul (sq_nonneg η)))
  have hΘ_symm : Θᵀ = Θ := (isSymm_symTheta_one hB s).eq
  have hK_symm : Kᵀ = K := by
    simp only [K, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_mul, hΘ_symm]
  have hstep := symPsi_step_eq hB hUTUp η s; dsimp only at hstep
  have hΨ' : Ψ' * Ψ'ᵀ = Ψ * K * M⁻¹ * Kᵀ * Ψᵀ := by
    dsimp only [Ψ']; rw [hstep]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt M)⁻¹ ((CFC.sqrt M)⁻¹)ᵀ, hinv_symm, hinv_sq]
  have hM_ge : (1 : Matrix (Fin r) (Fin r) ℝ) ≤ M := by
    rw [Matrix.le_iff, add_sub_cancel_left]
    exact (posSemidef_transpose_mul_self G).smul (sq_nonneg η)
  have hMinv : M⁻¹ ≤ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    simpa only [inv_one] using Matrix.PosDef.inv_le_inv Matrix.PosDef.one hM_ge
  have hstep1 : Ψ * K * M⁻¹ * Kᵀ * Ψᵀ ≤ Ψ * (K * K) * Ψᵀ := by
    simpa only [Matrix.mul_one, Matrix.transpose_mul, Matrix.mul_assoc, hK_symm] using
      mul_le_mul_transpose_of_le (Ψ * K) hMinv
  have hΘsq_le : Θ * Θ ≤ 1 := by
    rw [show Θ * Θ = (symTheta B 1 s)ᵀ * symTheta B 1 s by rw [hΘ_symm]]
    exact transpose_mul_self_le_one_of_spectralNorm_le_one
      (spectralNorm_symTheta_one_le_one hB hU hσ0 hσ1 hs)
  have hK_psd : K.PosSemidef := Matrix.le_iff.mp <|
    (by rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hΘsq_le).smul hη0 :
      η • (Θ * Θ) ≤ η • (1 : Matrix (Fin r) (Fin r) ℝ)).trans
        ((smul_one_le_smul_one hη1.le).trans_eq (one_smul _ _))
  have hK_le : K ≤ 1 := by
    rw [Matrix.le_iff, sub_sub_cancel]
    exact Matrix.PosSemidef.smul
      (by simpa only [hΘ_symm] using posSemidef_transpose_mul_self Θ) hη0
  have hstep2 : Ψ * (K * K) * Ψᵀ ≤ Ψ * Ψᵀ := by
    simpa only [Matrix.mul_one, hK_symm] using mul_le_mul_transpose_of_le Ψ
      (transpose_mul_self_le_one_of_spectralNorm_le_one
        ((Matrix.singularValue_zero_eq_spectralNorm K).symm.trans_le
          (singularValue_zero_le_of_posSemidef_le_one hK_psd hK_le)))
  rw [hΨ']; exact hstep1.trans hstep2

/-- **Lemma (`lemma.residual-sym`, part 2, explicit complement form)**:
`σ_{r_B - 1}(Φ_t)^2 ≤ σ_{r_B - 1}(Φ_{t+1})^2` for `1 ≤ r_B`, `0 ≤ η < 1`, and `γ = 1`.
Note the paper's minor typo `Ω_t` for `Ψ_t` at `proofs-symmetric-mf.tex:168`; using the repaired
reverse-order sine–cosine identity `singularValue_sq_add_compl_rev_eq_one`, monotonicity holds for
all `1 ≤ r_B` (including `r_B ≤ r` and `2 * r_B ≤ m`). -/
theorem symPhi_singularValue_sq_mono_step_of_compl {m rB r : ℕ} (hrB : 1 ≤ rB)
    {B : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin rB) ℝ}
    {Uperp : Matrix (Fin m) (Fin (m - rB)) ℝ} {σ : Fin rB → ℝ}
    (hB : B = U * Matrix.diagonal σ * Uᵀ) (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB))
    (hUTUp : Uᵀ * Uperp = 0) (hsum : U * Uᵀ + Uperp * Uperpᵀ = 1) (hσ0 : ∀ i, 0 ≤ σ i)
    (hσ1 : ∀ i, σ i ≤ 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {s : SymRGDState (Fin m) (Fin r)}
    (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    (symPhi U s).singularValue (rB - 1) ^ 2 ≤
      (symPhi U (symRGDStep B η 1 s)).singularValue (rB - 1) ^ 2 := by
  by_cases hle : rB ≤ r
  · let k : Fin r := ⟨rB - 1, by omega⟩
    have hs' : (symRGDStep B η 1 s).X ∈ stiefelMatrixSet (Fin m) (Fin r) := by
      rw [symRGDStep_def]; exact polarRetractStep_mem_stiefelMatrixSet η hs
        (symG_mem_stiefelTangentSubspace B hs)
    have hsc := (singularValue_sq_add_compl_rev_eq_one hs hsum k).1
    have hsc' := (singularValue_sq_add_compl_rev_eq_one hs' hsum k).1
    have hΨ := symPsi_step_mul_transpose_le hB hU hUTUp hσ0 hσ1 hη0 hη1 hs; dsimp only at hΨ
    have hΨ_sv := singularValue_sq_le_of_mul_transpose_le hΨ (r - 1 - (rB - 1))
    dsimp only [k] at hsc hsc'; rw [← symPhi_def, ← symPsi_def] at hsc hsc'; linarith
  · have hrank : (symPhi U s).rank ≤ rB - 1 :=
      (Matrix.rank_le_card_width (symPhi U s)).trans (by simp; omega)
    rw [Matrix.singularValue_eq_zero_of_rank_le hrank, zero_pow two_ne_zero]; exact sq_nonneg _

/-- **Lemma (`lemma.residual-sym`, part 2)**: complement-existential form of
`symPhi_singularValue_sq_mono_step_of_compl`, obtaining `Uperp` internally from `hU`. -/
theorem symPhi_singularValue_sq_mono_step {m rB r : ℕ} (hrB : 1 ≤ rB)
    {B : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ}
    (hB : B = U * Matrix.diagonal σ * Uᵀ) (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB))
    (hσ0 : ∀ i, 0 ≤ σ i) (hσ1 : ∀ i, σ i ≤ 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    {s : SymRGDState (Fin m) (Fin r)} (hs : s.X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    (symPhi U s).singularValue (rB - 1) ^ 2 ≤
      (symPhi U (symRGDStep B η 1 s)).singularValue (rB - 1) ^ 2 := by
  obtain ⟨Uperp, -, hUTUp, hsum⟩ :=
    Matrix.exists_isOrthonormalCols_compl (mem_stiefelMatrixSet_iff.mp hU)
  exact symPhi_singularValue_sq_mono_step_of_compl hrB hB hU hUTUp hsum hσ0 hσ1 hη0 hη1 hs

/-- Iterated monotonicity of `σ_{r_B - 1}(Φ_t)^2` along `symRGDIter B η 1 s₀` for `0 ≤ η < 1`. -/
theorem symPhi_iter_singularValue_sq_mono {m rB r : ℕ} (hrB : 1 ≤ rB)
    {B : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ}
    (hB : B = U * Matrix.diagonal σ * Uᵀ) (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB))
    (hσ0 : ∀ i, 0 ≤ σ i) (hσ1 : ∀ i, σ i ≤ 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    {s₀ : SymRGDState (Fin m) (Fin r)} (hs₀ : s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r)) :
    Monotone (fun t : ℕ ↦ (symPhi U (symRGDIter B η 1 s₀ t)).singularValue (rB - 1) ^ 2) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [symRGDIter_succ]
    exact symPhi_singularValue_sq_mono_step hrB hB hU hσ0 hσ1 hη0 hη1
      (symRGDIter_mem_stiefel B η 1 hs₀ t)

/-- Initialization lower bound along all iterates (`lemma.residual-sym`):
`σ_{r_B - 1}(Φ₀)^2 ≤ σ_{r_B - 1}(Φ_t)^2` for every `t : ℕ`. -/
theorem symPhi_iter_singularValue_sq_ge_init {m rB r : ℕ} (hrB : 1 ≤ rB)
    {B : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin rB) ℝ} {σ : Fin rB → ℝ}
    (hB : B = U * Matrix.diagonal σ * Uᵀ) (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rB))
    (hσ0 : ∀ i, 0 ≤ σ i) (hσ1 : ∀ i, σ i ≤ 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    {s₀ : SymRGDState (Fin m) (Fin r)} (hs₀ : s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r)) (t : ℕ) :
    (symPhi U s₀).singularValue (rB - 1) ^ 2 ≤
      (symPhi U (symRGDIter B η 1 s₀ t)).singularValue (rB - 1) ^ 2 := by
  simpa only [symRGDIter_zero] using
    symPhi_iter_singularValue_sq_mono hrB hB hU hσ0 hσ1 hη0 hη1 hs₀ (Nat.zero_le t)

end Papers.arxiv_2506_03133
