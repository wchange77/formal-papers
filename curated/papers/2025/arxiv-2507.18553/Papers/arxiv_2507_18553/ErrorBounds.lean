module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Yalda Shabanzadeh, Elvir
   Crnčević, Torsten Hoefler, Dan Alistarh, "The Geometry of LLM Quantization: GPTQ as Babai's
   Nearest Plane Algorithm", arXiv:2507.18553 (v4), https://arxiv.org/abs/2507.18553. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18553.BatchedBabai
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Papers.arxiv_2507_18553.GPTQEquivalence
import Mathlib.Algebra.Order.Star.Real
import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Probability.ConditionalProbability

/-!
# GPTQ Quantization Error Bounds and Expected Error over a Uniform Hyper-Cuboid

This module formalizes the no-clipping absolute and relative layer-wise quantization error bounds
for GPTQ and Babai's nearest plane algorithm, their damped counterparts, and the expected squared
error under a uniform prior on Babai's orthogonalized hyper-cuboid from `arXiv:2507.18553v4`
(*"The Geometry of LLM Quantization: GPTQ as Babai's Nearest Plane Algorithm"*). All results are
proved under standard Lean axioms.

## Main declarations

- `posDef_hessian`, `posDef_perm_hessian`, `posDef_scaled_perm_hessian`,
  `posDef_perm_dampedHessian`, `ldl_diagEntries_eq_choleskyUpper_sq`,
  `ldl_diag_eq_choleskyUpper_sq`, `ldl_diag_eq_norm_gramSchmidtUnnormCol_sq`,
  `ldl_diag_scaled_perm_hessian`, `ldl_lower_scaled_perm_hessian`,
  `sum_norm_gramSchmidtUnnormCol_sq_eq_trace`, `ldl_diag_scaled_trace_eq`: permuted Hessian
  positive definiteness, Cholesky-LDL diagonal identities, Gram-Schmidt column norm squared
  characterization, and scaled LDL factorization.
- `gptqUndampedOriginal`, `gptqUndampedAlg`, `gptqUndampedAlg_eq_babaiNearestPlane`: undamped
  full-rank GPTQ and its equivalence with Babai's nearest plane under `Fin.revPerm * σ`.
- `toEuclideanLin_mem_span_scaled_perm`, `babai_quant_abs_error_bound`, `gptq_abs_error_bound`,
  `gptq_abs_error_bound_tight`, `gptqDiagScale`, `gptqRelFactor`,
  `gptqDiagScale_eq_norm_gramSchmidtUnnormCol`, `gptqRelFactor_eq_babaiRelFactor`,
  `one_le_gptqRelFactor`, `gptqRelFactor_le`, `gptq_rel_error_bound`, `gptq_rel_error_optimalSq`,
  `babaiQuantize_damped_abs_error_bound`, `gptqAlg_damped_abs_error_bound`: tight absolute and
  relative no-clipping quantization error bounds in undamped and damped forms.
- `integrable_sq_of_isUniform_Ioo`, `integral_sq_of_isUniform_Ioo`,
  `integral_sq_of_isUniform_Icc`, `integral_sum_sq_of_isUniform_Ioo`,
  `babai_expected_l2QuantErrorSq_uniform_hypercuboid`,
  `gptq_expected_l2QuantErrorSq_uniform_hypercuboid`, `hypercuboidUniformMeasure`,
  `isProbabilityMeasure_hypercuboidUniformMeasure`, `isUniform_eval_hypercuboidUniformMeasure`,
  `iIndepFun_eval_hypercuboidUniformMeasure`, `exists_random_weight_hypercuboidUniformMeasure`,
  `errorBounds_witness_fin_two`: uniform hyper-cuboid `1 / 12` expectation and `2 × 2` witness.

## Source correspondence

- `main.tex` (`arXiv:2507.18553v4`): Section 4.4
  (`sec:error_bound`, `thm:error_bound`) and Appendix C (`sec:app_error_bound`,
  `sec:app_error_bound_proof`, `sec:app_expected_error`, `thm:uniform_square`, `eq:B1`, `eq:B2`,
  `eq:B3`).
-/

public section

namespace Papers.arxiv_2507_18553

open Matrix InnerProductSpace MeasureTheory

/-! ### Private Matrix, Lattice, and Rounding Helpers -/

section PrivateHelpers

private lemma permMatrix_int_mul_transpose {c : ℕ} (τ : Equiv.Perm (Fin c)) :
    τ.permMatrix ℤ * (τ.permMatrix ℤ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

private lemma permMatrix_int_map_cast_real {c : ℕ} (τ : Equiv.Perm (Fin c)) :
    (τ.permMatrix ℤ).map Int.cast = τ.permMatrix ℝ := by
  ext i j; simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma isUnit_det_permMatrix_int {c : ℕ} (τ : Equiv.Perm (Fin c)) :
    IsUnit (τ.permMatrix ℤ).det := by
  rw [Matrix.det_permutation]; exact Units.isUnit _

private lemma matCol_mul_perm {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) (τ : Equiv.Perm (Fin c)) :
    matCol (X * τ.permMatrix ℝ) = matCol X ∘ (τ⁻¹ : Equiv.Perm (Fin c)) := by
  funext j; ext i
  rw [matCol_apply, Function.comp_apply, matCol_apply, Matrix.mul_apply,
    Fintype.sum_eq_single (τ⁻¹ j)]
  · simp
  · intro k hk
    have hne : τ k ≠ j := fun h ↦ hk (by simpa using congrArg (⇑τ⁻¹) h)
    simp [hne]

private lemma matCol_mul_diag {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) (s : Fin c → ℝ)
    (j : Fin c) : matCol (X * Matrix.diagonal s) j = s j • matCol X j := by
  ext i; simp [matCol_apply, Matrix.mul_diagonal, mul_comm]

/-- Permuting the columns of `X` by `τ.permMatrix ℝ` preserves column linear independence. -/
theorem linearIndependent_matCol_mul_perm {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) (τ : Equiv.Perm (Fin c)) :
    LinearIndependent ℝ (matCol (X * τ.permMatrix ℝ)) := by
  rw [matCol_mul_perm]; exact hX.comp _ (Equiv.injective _)

private lemma linearIndependent_matCol_scaled_perm {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0)
    (τ : Equiv.Perm (Fin c)) :
    LinearIndependent ℝ (matCol (X * Matrix.diagonal s * τ.permMatrix ℝ)) := by
  refine linearIndependent_matCol_mul_perm (Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_) τ
  have hsum : ∑ i : Fin c, (g i * s i) • matCol X i = 0 := by
    simpa [matCol_mul_diag, mul_smul] using hg
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hX _ hsum j)).resolve_right (hs j)

private lemma linearIndependent_matCol_of_posDef {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hH : (Xᵀ * X).PosDef) : LinearIndependent ℝ (matCol X) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  have hg_ne : g ≠ 0 := fun h ↦ hne (congrFun h)
  have hXg : X *ᵥ g = 0 := by
    simpa using congrArg WithLp.ofLp ((mulVec_eq_sum_matCol X g).trans hg)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hg_ne
  rw [star_trivial, ← Matrix.mulVec_mulVec, hXg, Matrix.mulVec_zero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma toEuclideanLin_toLp {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) (v : Fin c → ℝ) :
    X.toEuclideanLin (WithLp.toLp 2 v) = WithLp.toLp 2 (X *ᵥ v) :=
  Matrix.toLpLin_apply 2 2 X (WithLp.toLp 2 v)

private lemma toEuclideanLin_eq_sum {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) (v : Fin c → ℝ) :
    X.toEuclideanLin (WithLp.toLp 2 v) = ∑ j : Fin c, v j • matCol X j := by
  rw [toEuclideanLin_toLp, mulVec_eq_sum_matCol]

private lemma exists_vec_of_mem_span_matCol {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Submodule.span ℝ (Set.range (matCol X))) :
    ∃ w : Fin c → ℝ, X.toEuclideanLin (WithLp.toLp 2 w) = y := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine ⟨Pi.single k 1, ?_⟩
    rw [toEuclideanLin_eq_sum, Fintype.sum_eq_single k]
    · simp
    · intro j hj; simp [Pi.single_eq_of_ne hj]
  | zero => exact ⟨0, by rw [show WithLp.toLp 2 (0 : Fin c → ℝ) = 0 by ext; simp, map_zero]⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨w₁, rfl⟩ := ih₁; obtain ⟨w₂, rfl⟩ := ih₂
    exact ⟨w₁ + w₂, by rw [← map_add]; congr 1⟩
  | smul a _ _ ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨a • w, by rw [← map_smul]; congr 1⟩

private lemma span_scaled_perm_le_span_matCol {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (s : Fin c → ℝ) (τ : Equiv.Perm (Fin c)) :
    Submodule.span ℝ (Set.range (matCol (X * Matrix.diagonal s * τ.permMatrix ℝ))) ≤
      Submodule.span ℝ (Set.range (matCol X)) := by
  refine Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ ?_
  rw [← hj, matCol_mul_perm, Function.comp_apply, matCol_mul_diag]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

private lemma isSemidefLDLT_of_posDef {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    M.IsSemidefLDLT (LDL.lower hM) (LDL.diagEntries hM) := by
  refine ⟨⟨LDL.isLowerTriangular_lower hM, LDL.lower_apply_diag hM⟩,
    fun i ↦ (LDL.diagEntries_pos hM i).le,
    fun _ j hdj _ ↦ absurd hdj (LDL.diagEntries_pos hM j).ne', ?_⟩
  change M = LDL.lower hM * LDL.diag hM * (LDL.lower hM)ᵀ
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (LDL.lower_conj_diag hM).symm

private lemma ldl_lower_congr {c : ℕ} {M₁ M₂ : Matrix (Fin c) (Fin c) ℝ}
    (h₁ : M₁.PosDef) (h₂ : M₂.PosDef) (hM : M₁ = M₂) : LDL.lower h₁ = LDL.lower h₂ := by
  subst hM; rfl

private lemma ldl_diag_congr {c : ℕ} {M₁ M₂ : Matrix (Fin c) (Fin c) ℝ}
    (h₁ : M₁.PosDef) (h₂ : M₂.PosDef) (hM : M₁ = M₂) : LDL.diag h₁ = LDL.diag h₂ := by
  subst hM; rfl

private lemma exists_dampedHessian_eq_of_posDef {c : ℕ} {H : Matrix (Fin c) (Fin c) ℝ}
    (hH : H.PosDef) :
    ∃ (damp : ℝ) (_ : 0 < damp) (X' : Matrix (Fin c) (Fin c) ℝ), dampedHessian X' damp = H := by
  let A := hH.choleskyUpper
  have hinv_mul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hH.isUnit_choleskyUpper)
  let C : ℝ := ∑ i : Fin c, ∑ j : Fin c, (A⁻¹ i j) ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let damp : ℝ := (C + 1)⁻¹
  have hdamp : 0 < damp := inv_pos.mpr (by linarith)
  have hpsd : (H - damp • (1 : Matrix (Fin c) (Fin c) ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have h1H : (damp • (1 : Matrix (Fin c) (Fin c) ℝ)).IsHermitian := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
    refine ⟨hH.1.sub h1H, fun x ↦ ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hx_eq : A⁻¹ *ᵥ (A *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
    have hnorm_x : x ⬝ᵥ x ≤ C * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
      calc x ⬝ᵥ x = ∑ i : Fin c, (x i) ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ i : Fin c, (∑ j : Fin c, (A⁻¹ i j) ^ 2) * ∑ j : Fin c, ((A *ᵥ x) j) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              have hxi : x i = ∑ j : Fin c, A⁻¹ i j * (A *ᵥ x) j := by
                simpa [Matrix.mulVec, dotProduct] using (congrFun hx_eq i).symm
              rw [hxi]
              exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = C * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by rw [← Finset.sum_mul]; simp [C, dotProduct, sq]
    have hquad : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (H *ᵥ x) := by
      conv_rhs => rw [← hH.transpose_choleskyUpper_mul_self, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hHx : 0 ≤ x ⬝ᵥ (H *ᵥ x) := by
      rw [← hquad]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hCdamp : damp * C ≤ 1 := by dsimp [damp]; rw [inv_mul_le_iff₀ (by linarith)]; linarith
    have h1 := mul_le_mul_of_nonneg_left hnorm_x hdamp.le
    have h2 := mul_le_mul_of_nonneg_right hCdamp hHx
    rw [hquad, ← mul_assoc] at h1; linarith
  obtain ⟨X', _, _, hX'⟩ := hpsd.exists_isUpperTriangular_transpose_mul_self
  exact ⟨damp, hdamp, X', by rw [dampedHessian_def, ← hX', sub_add_cancel]⟩

private lemma round_add_of_abs_lt_half (m : ℤ) {r : ℝ} (hr₁ : -(1 / 2 : ℝ) < r)
    (hr₂ : r < 1 / 2) : round ((m : ℝ) + r) = m := by
  rw [round_eq, Int.floor_eq_iff]; constructor <;> linarith

end PrivateHelpers

/-! ### Part 1: Permuted Hessian LDL vs Gram-Schmidt and Scaled LDL -/

section PermutedHessianLDL

/-- Positive definiteness of the undamped Hessian `Xᵀ * X` for full-column-rank `X`. -/
theorem posDef_hessian {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) : (Xᵀ * X).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hsymm : (Xᵀ * X).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian
  refine ⟨hsymm, fun v hv ↦ ?_⟩
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hne : WithLp.toLp 2 (X *ᵥ v) ≠ 0 := by
    rw [mulVec_eq_sum_matCol]
    exact fun h0 ↦ hv (funext fun j ↦ Fintype.linearIndependent_iff.mp hX v h0 j)
  have hnorm : 0 < ‖WithLp.toLp 2 (X *ᵥ v)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [EuclideanSpace.norm_sq_eq] at hnorm
  have hterm : ∀ i : Fin n, ‖(WithLp.toLp 2 (X *ᵥ v)) i‖ ^ 2 = (X *ᵥ v) i * (X *ᵥ v) i :=
    fun i ↦ by simp [Real.norm_eq_abs, sq]
  simpa only [dotProduct, hterm] using hnorm

/-- Positive definiteness of the permuted Hessian `Tᵀ * (Xᵀ * X) * T` for full-column-rank `X`. -/
theorem posDef_perm_hessian {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) (τ : Equiv.Perm (Fin c)) :
    ((τ.permMatrix ℝ)ᵀ * (Xᵀ * X) * τ.permMatrix ℝ).PosDef := by
  have hmul : (τ.permMatrix ℝ)ᵀ * (Xᵀ * X) * τ.permMatrix ℝ =
      (X * τ.permMatrix ℝ)ᵀ * (X * τ.permMatrix ℝ) := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmul]; exact posDef_hessian (linearIndependent_matCol_mul_perm hX τ)

/-- Positive definiteness of `(X * diagonal s * T)ᵀ * (X * diagonal s * T)` for full-rank `X` and
nonzero scales `s`. -/
theorem posDef_scaled_perm_hessian {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0)
    (τ : Equiv.Perm (Fin c)) :
    ((X * Matrix.diagonal s * τ.permMatrix ℝ)ᵀ *
      (X * Matrix.diagonal s * τ.permMatrix ℝ)).PosDef :=
  posDef_hessian (linearIndependent_matCol_scaled_perm hX hs τ)

/-- Positive definiteness of the permuted damped Hessian `Tᵀ * dampedHessian X damp * T` for
`0 < damp`. -/
theorem posDef_perm_dampedHessian {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (τ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp) :
    ((τ.permMatrix ℝ)ᵀ * dampedHessian X damp * τ.permMatrix ℝ).PosDef := by
  rw [← dampedHessian_mul_permMatrix]
  exact posDef_dampedHessian (X * τ.permMatrix ℝ) hdamp

/-- Each diagonal entry `LDL.diagEntries hM j` of a positive definite real matrix `M` equals the
squared diagonal entry `(hM.choleskyUpper j j) ^ 2` of its upper-triangular Cholesky factor. -/
theorem ldl_diagEntries_eq_choleskyUpper_sq {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ}
    (hM : M.PosDef) (j : Fin c) :
    LDL.diagEntries hM j = (hM.choleskyUpper j j) ^ 2 := by
  let A := hM.choleskyUpper
  have hA_pos : ∀ k, 0 < A k k := hM.choleskyUpper_diag_pos
  let L₀ : Matrix (Fin c) (Fin c) ℝ := Matrix.of fun i k ↦ A k i / A k k
  have hL₀_unit : L₀.IsUnitLowerTriangular :=
    ⟨fun i k hik ↦ by
      simp only [L₀, Matrix.of_apply]
      have h0 : A k i = 0 := hM.isUpperTriangular_choleskyUpper (show i < k from hik)
      rw [h0, zero_div],
     fun i ↦ by simp only [L₀, Matrix.of_apply]; exact div_self (hA_pos i).ne'⟩
  have hA_eq : A = Matrix.diagonal (fun k ↦ A k k) * L₀ᵀ := by
    ext i k; simp only [L₀, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.of_apply]
    exact (mul_div_cancel₀ _ (hA_pos i).ne').symm
  have hldlt₀ : M.IsSemidefLDLT L₀ (fun k ↦ (A k k) ^ 2) := by
    refine ⟨hL₀_unit, fun _ ↦ sq_nonneg _,
      fun _ k hk _ ↦ absurd hk (pow_ne_zero 2 (hA_pos k).ne'), ?_⟩
    calc M = Aᵀ * A := hM.transpose_choleskyUpper_mul_self.symm
      _ = (L₀ * Matrix.diagonal (fun k ↦ A k k)) * (Matrix.diagonal (fun k ↦ A k k) * L₀ᵀ) := by
            conv_lhs => rw [hA_eq]
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
      _ = L₀ * (Matrix.diagonal (fun k ↦ A k k) * Matrix.diagonal (fun k ↦ A k k)) * L₀ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = L₀ * Matrix.diagonal (fun k ↦ (A k k) ^ 2) * L₀ᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; simp_rw [sq]
  exact congrFun ((isSemidefLDLT_of_posDef hM).unique hldlt₀).2 j

/-- Diagonal matrix form of the Cholesky-LDL identity:
`LDL.diag hM j j = (hM.choleskyUpper j j) ^ 2`. -/
theorem ldl_diag_eq_choleskyUpper_sq {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ}
    (hM : M.PosDef) (j : Fin c) : LDL.diag hM j j = (hM.choleskyUpper j j) ^ 2 := by
  change Matrix.diagonal (LDL.diagEntries hM) j j = (hM.choleskyUpper j j) ^ 2
  rw [Matrix.diagonal_apply_eq, ldl_diagEntries_eq_choleskyUpper_sq]

/-- Diagonal entries of `LDL.diag` on `Tᵀ * (Xᵀ * X) * T` equal the squared norms of the
unnormalized Gram-Schmidt columns of `X * T`. -/
theorem ldl_diag_eq_norm_gramSchmidtUnnormCol_sq {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (τ : Equiv.Perm (Fin c))
    (hHT : ((τ.permMatrix ℝ)ᵀ * (Xᵀ * X) * τ.permMatrix ℝ).PosDef) (j : Fin c) :
    LDL.diag hHT j j = ‖gramSchmidtUnnormCol (X * τ.permMatrix ℝ) j‖ ^ 2 := by
  have hgram : hHT.choleskyUpperᵀ * hHT.choleskyUpper =
      (X * τ.permMatrix ℝ)ᵀ * (X * τ.permMatrix ℝ) := by
    rw [hHT.transpose_choleskyUpper_mul_self]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [ldl_diag_eq_choleskyUpper_sq hHT j,
    ← norm_gramSchmidtUnnormCol_eq_of_transpose_mul_self_eq hgram j,
    (gramSchmidt_upperTriangular_pos_diag hHT.isUpperTriangular_choleskyUpper
      hHT.choleskyUpper_diag_pos j).1,
    norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]

private lemma isSemidefLDLT_scaled_perm {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0)
    (τ : Equiv.Perm (Fin c)) :
    let T := τ.permMatrix ℝ
    let u := T⁻¹ *ᵥ s
    let hHT := posDef_perm_hessian hX τ
    ((X * Matrix.diagonal s * T)ᵀ * (X * Matrix.diagonal s * T)).IsSemidefLDLT
      (Matrix.diagonal u * LDL.lower hHT * Matrix.diagonal (fun j ↦ (u j)⁻¹))
      (fun j ↦ u j * LDL.diagEntries hHT j * u j) := by
  intro T u hHT
  have hu_ne : ∀ j, u j ≠ 0 := fun j ↦ by
    dsimp only [u, T]
    rw [(diagonal_mul_permMatrix τ s).2.1, (diagonal_mul_permMatrix τ s).2.2]
    exact hs (τ⁻¹ j)
  let L' := Matrix.diagonal u * LDL.lower hHT * Matrix.diagonal (fun j ↦ (u j)⁻¹)
  have hL'_unit : L'.IsUnitLowerTriangular :=
    ⟨fun i j hij ↦ by
      simp only [L', Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [LDL.isLowerTriangular_lower hHT hij, mul_zero, zero_mul],
     fun i ↦ by
      simp only [L', Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [LDL.lower_apply_diag hHT i, mul_one, mul_inv_cancel₀ (hu_ne i)]⟩
  have hd'_pos : ∀ j, 0 < u j * LDL.diagEntries hHT j * u j := fun j ↦ by
    nlinarith [sq_pos_of_ne_zero (hu_ne j), LDL.diagEntries_pos hHT j]
  refine ⟨hL'_unit, fun j ↦ (hd'_pos j).le, fun _ j hdj _ ↦ absurd hdj (hd'_pos j).ne', ?_⟩
  have hAi_eq : (X * Matrix.diagonal s * T)ᵀ * (X * Matrix.diagonal s * T) =
      Matrix.diagonal u * (Tᵀ * (Xᵀ * X) * T) * Matrix.diagonal u := by
    have hcomm : X * Matrix.diagonal s * T = X * T * Matrix.diagonal u := by
      rw [Matrix.mul_assoc, (diagonal_mul_permMatrix τ s).1, ← Matrix.mul_assoc]
    rw [hcomm]; simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hinv_u : Matrix.diagonal (fun j ↦ (u j)⁻¹) * Matrix.diagonal u = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext j
    exact inv_mul_cancel₀ (hu_ne j)
  have hu_inv : Matrix.diagonal u * Matrix.diagonal (fun j ↦ (u j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext j
    exact mul_inv_cancel₀ (hu_ne j)
  have hdiag_prod : Matrix.diagonal (fun j ↦ u j * LDL.diagEntries hHT j * u j) =
      Matrix.diagonal u * LDL.diag hHT * Matrix.diagonal u := by
    change Matrix.diagonal (fun j ↦ u j * LDL.diagEntries hHT j * u j) =
      Matrix.diagonal u * Matrix.diagonal (LDL.diagEntries hHT) * Matrix.diagonal u
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hHT_eq : Tᵀ * (Xᵀ * X) * T = LDL.lower hHT * LDL.diag hHT * (LDL.lower hHT)ᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (LDL.lower_conj_diag hHT).symm
  rw [hAi_eq, hdiag_prod]
  calc Matrix.diagonal u * (Tᵀ * (Xᵀ * X) * T) * Matrix.diagonal u
      = Matrix.diagonal u * (LDL.lower hHT * LDL.diag hHT * (LDL.lower hHT)ᵀ) *
          Matrix.diagonal u := congrArg (fun M ↦ Matrix.diagonal u * M * Matrix.diagonal u) hHT_eq
    _ = Matrix.diagonal u * LDL.lower hHT *
          (Matrix.diagonal (fun j ↦ (u j)⁻¹) * Matrix.diagonal u) * LDL.diag hHT *
          (Matrix.diagonal u * Matrix.diagonal (fun j ↦ (u j)⁻¹)) * (LDL.lower hHT)ᵀ *
          Matrix.diagonal u := by
            rw [hinv_u, hu_inv, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = L' * (Matrix.diagonal u * LDL.diag hHT * Matrix.diagonal u) * L'ᵀ := by
          dsimp only [L']
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]

/-- Diagonal factor of the LDL decomposition of `(X * diagonal s * T)ᵀ * (X * diagonal s * T)`. -/
theorem ldl_diag_scaled_perm_hessian {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0)
    (τ : Equiv.Perm (Fin c)) :
    let T := τ.permMatrix ℝ
    let u := T⁻¹ *ᵥ s
    LDL.diag (posDef_scaled_perm_hessian hX hs τ) =
      Matrix.diagonal u * LDL.diag (posDef_perm_hessian hX τ) * Matrix.diagonal u := by
  intro T u
  have huniq := (isSemidefLDLT_of_posDef (posDef_scaled_perm_hessian hX hs τ)).unique
    (isSemidefLDLT_scaled_perm hX hs τ)
  change Matrix.diagonal (LDL.diagEntries (posDef_scaled_perm_hessian hX hs τ)) =
    Matrix.diagonal u * Matrix.diagonal (LDL.diagEntries (posDef_perm_hessian hX τ)) *
      Matrix.diagonal u
  rw [huniq.2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]

/-- Unit-lower-triangular factor of the LDL decomposition of
`(X * diagonal s * T)ᵀ * (X * diagonal s * T)`. -/
theorem ldl_lower_scaled_perm_hessian {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0)
    (τ : Equiv.Perm (Fin c)) :
    let T := τ.permMatrix ℝ
    let u := T⁻¹ *ᵥ s
    LDL.lower (posDef_scaled_perm_hessian hX hs τ) =
      Matrix.diagonal u * LDL.lower (posDef_perm_hessian hX τ) *
        Matrix.diagonal (fun j ↦ (u j)⁻¹) :=
  ((isSemidefLDLT_of_posDef (posDef_scaled_perm_hessian hX hs τ)).unique
    (isSemidefLDLT_scaled_perm hX hs τ)).1

/-- Sum of squared Gram-Schmidt column norms of `X * diagonal s * T` equals the trace of the LDL
diagonal matrix of `(X * diagonal s * T)ᵀ * (X * diagonal s * T)`. -/
theorem sum_norm_gramSchmidtUnnormCol_sq_eq_trace {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0)
    (τ : Equiv.Perm (Fin c)) :
    ∑ j : Fin c, ‖gramSchmidtUnnormCol (X * Matrix.diagonal s * τ.permMatrix ℝ) j‖ ^ 2 =
      (LDL.diag (posDef_scaled_perm_hessian hX hs τ)).trace := by
  let A_i := X * Matrix.diagonal s * τ.permMatrix ℝ
  have hAi := posDef_scaled_perm_hessian hX hs τ
  have hAi_one : ((1 : Equiv.Perm (Fin c)).permMatrix ℝ)ᵀ * (A_iᵀ * A_i) *
      (1 : Equiv.Perm (Fin c)).permMatrix ℝ = A_iᵀ * A_i := by simp [Matrix.permMatrix_one]
  have hHT₁ : (((1 : Equiv.Perm (Fin c)).permMatrix ℝ)ᵀ * (A_iᵀ * A_i) *
      (1 : Equiv.Perm (Fin c)).permMatrix ℝ).PosDef := by rwa [hAi_one]
  have hmul₁ : A_i * (1 : Equiv.Perm (Fin c)).permMatrix ℝ = A_i := by
    rw [Matrix.permMatrix_one, Matrix.mul_one]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ‖gramSchmidtUnnormCol A_i j‖ ^ 2
      = ‖gramSchmidtUnnormCol (A_i * (1 : Equiv.Perm (Fin c)).permMatrix ℝ) j‖ ^ 2 := by
          rw [hmul₁]
    _ = LDL.diag hHT₁ j j := (ldl_diag_eq_norm_gramSchmidtUnnormCol_sq 1 hHT₁ j).symm
    _ = (LDL.diag hAi).diag j := by rw [Matrix.diag_apply, ldl_diag_congr hHT₁ hAi hAi_one]

/-- Trace of the scaled permuted LDL diagonal expressed as `(T⁻¹ *ᵥ s) ⬝ᵥ (D *ᵥ (T⁻¹ *ᵥ s))`. -/
theorem ldl_diag_scaled_trace_eq {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0)
    (τ : Equiv.Perm (Fin c)) :
    let T := τ.permMatrix ℝ
    (LDL.diag (posDef_scaled_perm_hessian hX hs τ)).trace =
      (T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag (posDef_perm_hessian hX τ) *ᵥ (T⁻¹ *ᵥ s)) := by
  intro T
  rw [ldl_diag_scaled_perm_hessian hX hs τ, Matrix.trace, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (Matrix.diagonal (T⁻¹ *ᵥ s) *
      Matrix.diagonal (LDL.diagEntries (posDef_perm_hessian hX τ)) *
      Matrix.diagonal (T⁻¹ *ᵥ s)) j j =
    (T⁻¹ *ᵥ s) j *
      (Matrix.diagonal (LDL.diagEntries (posDef_perm_hessian hX τ)) *ᵥ (T⁻¹ *ᵥ s)) j
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    Matrix.mulVec_diagonal, mul_assoc]

end PermutedHessianLDL

/-! ### Part 2: Undamped and Damped GPTQ Quantization Error Bounds -/

section GPTQErrorBounds

/-- Undamped front-to-back GPTQ (`P = I`) for full-column-rank `X` using `LDL.lower ((Xᵀ * X)⁻¹)`.
-/
noncomputable def gptqUndampedOriginal {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (hX : LinearIndependent ℝ (matCol X))
    (rnd : RoundingFn) : Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ :=
  let L := LDL.lower (posDef_hessian hX).inv
  let out := runForward (gptq1Step L S rnd) c le_rfl ⟨W, W, 0⟩
  (out.intW, out.dequant)

/-- Definitional expansion of `gptqUndampedOriginal`. -/
theorem gptqUndampedOriginal_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (hX : LinearIndependent ℝ (matCol X)) (rnd : RoundingFn) :
    gptqUndampedOriginal X W S hX rnd =
      let L := LDL.lower (posDef_hessian hX).inv
      let out := runForward (gptq1Step L S rnd) c le_rfl ⟨W, W, 0⟩
      (out.intW, out.dequant) := by rfl

/-- Undamped GPTQ with coordinate permutation `σ : Equiv.Perm (Fin c)` for full-column-rank
`X`. -/
noncomputable def gptqUndampedAlg {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c))
    (hX : LinearIndependent ℝ (matCol X)) (rnd : RoundingFn) :
    Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ :=
  let P := σ.permMatrix ℝ
  let Pℤ := σ.permMatrix ℤ
  let res := gptqUndampedOriginal (X * P) (Pᵀ * W) (Pᵀ * S)
    (linearIndependent_matCol_mul_perm hX σ) rnd
  (Pℤ * res.1, P * res.2)

/-- Definitional expansion of `gptqUndampedAlg`. -/
theorem gptqUndampedAlg_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c))
    (hX : LinearIndependent ℝ (matCol X)) (rnd : RoundingFn) :
    gptqUndampedAlg X W S σ hX rnd =
      let P := σ.permMatrix ℝ
      let Pℤ := σ.permMatrix ℤ
      let res := gptqUndampedOriginal (X * P) (Pᵀ * W) (Pᵀ * S)
        (linearIndependent_matCol_mul_perm hX σ) rnd
      (Pℤ * res.1, P * res.2) := by rfl

/-- Column-wise equivalence between undamped GPTQ under coordinate order `σ` and Babai's nearest
plane algorithm under the reversed column order `Fin.revPerm * σ`. -/
theorem gptqUndampedAlg_eq_babaiNearestPlane {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c))
    (hX : LinearIndependent ℝ (matCol X)) (rnd : RoundingFn)
    (col : Fin r) (hScol : ∀ j, S j col ≠ 0) :
    (fun j ↦ (gptqUndampedAlg X W S σ hX rnd).1 j col) =
      babaiNearestPlane (X * Matrix.diagonal (fun j ↦ S j col))
        ((Fin.revPerm * σ).permMatrix ℤ) rnd
        (X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ W j col))) := by
  obtain ⟨damp, hdamp, X', hX'⟩ := exists_dampedHessian_eq_of_posDef (posDef_hessian hX)
  have hP_hess : dampedHessian (X' * σ.permMatrix ℝ) damp =
      (X * σ.permMatrix ℝ)ᵀ * (X * σ.permMatrix ℝ) := by
    rw [dampedHessian_mul_permMatrix, hX']; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have halg : gptqUndampedAlg X W S σ hX rnd = gptqAlg X' W S σ hdamp rnd := by
    rw [gptqUndampedAlg_def, gptqAlg_def]; dsimp only
    rw [gptqUndampedOriginal_def, gptqOriginal_def]; dsimp only
    rw [ldl_lower_congr (posDef_hessian (linearIndependent_matCol_mul_perm hX σ)).inv
      (posDef_dampedHessian (X' * σ.permMatrix ℝ) hdamp).inv (congrArg Inv.inv hP_hess.symm)]
  rw [halg, gptqAlg_eq_babaiQuantize X' W S σ hdamp rnd]
  exact babaiQuantize_eq_babaiNearestPlane X' W S (Fin.revPerm * σ) hdamp rnd hX'.symm col hScol

/-- Automatic column-span membership: whenever `∀ j, s j ≠ 0`, `X * w` lies in the column span of
the scaled permuted lattice basis `X * diagonal s * τ.permMatrix ℝ`. -/
theorem toEuclideanLin_mem_span_scaled_perm {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0) (τ : Equiv.Perm (Fin c)) (w : Fin c → ℝ) :
    X.toEuclideanLin (WithLp.toLp 2 w) ∈
      Submodule.span ℝ (Set.range (matCol (X * Matrix.diagonal s * τ.permMatrix ℝ))) := by
  let T := τ.permMatrix ℝ
  let u : Fin c → ℝ := fun j ↦ w (τ⁻¹ j) / s (τ⁻¹ j)
  have hmul : (Matrix.diagonal s * T) *ᵥ u = w := by
    ext k
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.permMatrix_mulVec]
    dsimp only [u, Function.comp_apply]
    simp [mul_div_cancel₀ _ (hs k)]
  have heq : X.toEuclideanLin (WithLp.toLp 2 w) =
      (X * Matrix.diagonal s * T).toEuclideanLin (WithLp.toLp 2 u) := by
    rw [toEuclideanLin_toLp, toEuclideanLin_toLp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hmul]
  rw [heq, toEuclideanLin_eq_sum]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-- Absolute no-clipping quantization error bound for Babai's nearest plane algorithm under
permutation `τ` (`T = τ.permMatrix ℝ`). -/
theorem babai_quant_abs_error_bound {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0)
    (w : Fin c → ℝ) (τ : Equiv.Perm (Fin c)) :
    let T := τ.permMatrix ℝ
    let z := babaiNearestPlane (X * Matrix.diagonal s) (τ.permMatrix ℤ) round
      (X.toEuclideanLin (WithLp.toLp 2 w))
    l2QuantErrorSq X s w z ≤
      (1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag (posDef_perm_hessian hX τ) *ᵥ (T⁻¹ *ᵥ s))) := by
  intro T z
  have hcast : X * Matrix.diagonal s * (τ.permMatrix ℤ).map Int.cast =
      X * Matrix.diagonal s * T := by rw [permMatrix_int_map_cast_real]
  have hA : LinearIndependent ℝ
      (matCol (X * Matrix.diagonal s * (τ.permMatrix ℤ).map Int.cast)) := by
    rw [hcast]; exact linearIndependent_matCol_scaled_perm hX hs τ
  have hy : X.toEuclideanLin (WithLp.toLp 2 w) ∈ Submodule.span ℝ
      (Set.range (matCol (X * Matrix.diagonal s * (τ.permMatrix ℤ).map Int.cast))) := by
    rw [hcast]; exact toEuclideanLin_mem_span_scaled_perm X hs τ w
  have hbabai := (babaiNearestPlane_abs_error_bound (X * Matrix.diagonal s) (τ.permMatrix ℤ)
    hA hy).1
  rw [l2QuantErrorSq_eq_cvpErrorSq, cvpErrorSq_def]
  calc ‖(X * Matrix.diagonal s).toEuclideanLin (WithLp.toLp 2 (fun j ↦ (z j : ℝ))) -
          X.toEuclideanLin (WithLp.toLp 2 w)‖ ^ 2
      ≤ (1 / 4 : ℝ) * ∑ j : Fin c, ‖gramSchmidtUnnormCol (X * Matrix.diagonal s * T) j‖ ^ 2 := by
        simpa only [hcast] using hbabai
    _ = (1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag (posDef_perm_hessian hX τ) *ᵥ (T⁻¹ *ᵥ s))) := by
        rw [sum_norm_gramSchmidtUnnormCol_sq_eq_trace hX hs τ, ldl_diag_scaled_trace_eq hX hs τ]

/-- Absolute no-clipping quantization error bound for undamped GPTQ under coordinate order `σ`
(`τ = Fin.revPerm * σ`, `T = τ.permMatrix ℝ`). -/
theorem gptq_abs_error_bound {n c r : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) (W S : Matrix (Fin c) (Fin r) ℝ)
    (σ : Equiv.Perm (Fin c)) (col : Fin r) (hScol : ∀ j, S j col ≠ 0) :
    let τ := Fin.revPerm * σ
    let T := τ.permMatrix ℝ
    let s := fun j ↦ S j col
    let w := fun j ↦ W j col
    let z_col := fun j ↦ (gptqUndampedAlg X W S σ hX round).1 j col
    l2QuantErrorSq X s w z_col ≤
      (1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag (posDef_perm_hessian hX τ) *ᵥ (T⁻¹ *ᵥ s))) := by
  intro τ T s w z_col
  rw [show z_col = babaiNearestPlane (X * Matrix.diagonal s) (τ.permMatrix ℤ) round
    (X.toEuclideanLin (WithLp.toLp 2 w)) from
    gptqUndampedAlg_eq_babaiNearestPlane X W S σ hX round col hScol]
  exact babai_quant_abs_error_bound hX hScol w τ

/-- Tightness of the no-clipping absolute error bound: for any full-column-rank `X`, nonzero
scales `s`, and GPTQ permutation `σ`, there exists `w : Fin c → ℝ` on which both Babai's algorithm
and undamped GPTQ attain exact equality with `(1 / 4) * ((T⁻¹ *ᵥ s) ⬝ᵥ (D *ᵥ (T⁻¹ *ᵥ s)))`. -/
theorem gptq_abs_error_bound_tight {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0)
    (σ : Equiv.Perm (Fin c)) :
    let τ := Fin.revPerm * σ
    let T := τ.permMatrix ℝ
    ∃ w : Fin c → ℝ,
      let z_babai := babaiNearestPlane (X * Matrix.diagonal s) (τ.permMatrix ℤ) round
        (X.toEuclideanLin (WithLp.toLp 2 w))
      let z_gptq := fun j ↦
        (gptqUndampedAlg X (Matrix.of fun k (_ : Fin 1) ↦ w k)
          (Matrix.of fun k (_ : Fin 1) ↦ s k) σ hX round).1 j 0
      z_gptq = z_babai ∧
      l2QuantErrorSq X s w z_babai =
        (1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag (posDef_perm_hessian hX τ) *ᵥ (T⁻¹ *ᵥ s))) ∧
      l2QuantErrorSq X s w z_gptq =
        (1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag (posDef_perm_hessian hX τ) *ᵥ (T⁻¹ *ᵥ s))) := by
  intro τ T
  have hcast : X * Matrix.diagonal s * (τ.permMatrix ℤ).map Int.cast =
      X * Matrix.diagonal s * T := by rw [permMatrix_int_map_cast_real]
  have hA : LinearIndependent ℝ
      (matCol (X * Matrix.diagonal s * (τ.permMatrix ℤ).map Int.cast)) := by
    rw [hcast]; exact linearIndependent_matCol_scaled_perm hX hs τ
  obtain ⟨hy_mem, _, htight⟩ := babaiNearestPlane_abs_error_tight
    (X * Matrix.diagonal s) (τ.permMatrix ℤ) hA
  rw [hcast] at hy_mem
  obtain ⟨w, hw⟩ := exists_vec_of_mem_span_matCol X (span_scaled_perm_le_span_matCol X s τ hy_mem)
  refine ⟨w, ?_⟩
  dsimp only
  have hgptq : (fun j ↦ (gptqUndampedAlg X (Matrix.of fun k (_ : Fin 1) ↦ w k)
      (Matrix.of fun k (_ : Fin 1) ↦ s k) σ hX round).1 j 0) =
      babaiNearestPlane (X * Matrix.diagonal s) (τ.permMatrix ℤ) round
        (X.toEuclideanLin (WithLp.toLp 2 w)) := by
    simpa only [Matrix.of_apply] using gptqUndampedAlg_eq_babaiNearestPlane X
      (Matrix.of fun k (_ : Fin 1) ↦ w k) (Matrix.of fun k (_ : Fin 1) ↦ s k) σ hX round 0 hs
  have hbabai_eq : l2QuantErrorSq X s w
      (babaiNearestPlane (X * Matrix.diagonal s) (τ.permMatrix ℤ) round
        (X.toEuclideanLin (WithLp.toLp 2 w))) =
      (1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag (posDef_perm_hessian hX τ) *ᵥ (T⁻¹ *ᵥ s))) := by
    rw [l2QuantErrorSq_eq_cvpErrorSq, cvpErrorSq_def, hw]
    calc ‖(X * Matrix.diagonal s).toEuclideanLin
            (WithLp.toLp 2 (fun j ↦ (babaiNearestPlane (X * Matrix.diagonal s)
              (τ.permMatrix ℤ) round _ j : ℝ))) - _‖ ^ 2
        = (1 / 4 : ℝ) *
            ∑ j : Fin c, ‖gramSchmidtUnnormCol (X * Matrix.diagonal s * T) j‖ ^ 2 := by
          simpa only [hcast] using htight
      _ = (1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag (posDef_perm_hessian hX τ) *ᵥ (T⁻¹ *ᵥ s))) := by
          rw [sum_norm_gramSchmidtUnnormCol_sq_eq_trace hX hs τ, ldl_diag_scaled_trace_eq hX hs τ]
  exact ⟨hgptq, hbabai_eq, by rw [hgptq, hbabai_eq]⟩

/-- Weighted LDL diagonal scale entries `d_j = √(D[j, j]) * |(T⁻¹ *ᵥ s)[j]|`. -/
noncomputable def gptqDiagScale {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ}
    (hHT : M.PosDef) (τ : Equiv.Perm (Fin c)) (s : Fin c → ℝ) : Fin c → ℝ :=
  fun j ↦ Real.sqrt (LDL.diag hHT j j) * |((τ.permMatrix ℝ)⁻¹ *ᵥ s) j|

/-- Definitional expansion of `gptqDiagScale`. -/
theorem gptqDiagScale_def {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ}
    (hHT : M.PosDef) (τ : Equiv.Perm (Fin c)) (s : Fin c → ℝ) :
    gptqDiagScale hHT τ s =
      fun j ↦ Real.sqrt (LDL.diag hHT j j) * |((τ.permMatrix ℝ)⁻¹ *ᵥ s) j| := by rfl

/-- Coordinate evaluation of `gptqDiagScale`. -/
@[simp, grind =]
theorem gptqDiagScale_apply {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ}
    (hHT : M.PosDef) (τ : Equiv.Perm (Fin c)) (s : Fin c → ℝ) (j : Fin c) :
    gptqDiagScale hHT τ s j =
      Real.sqrt (LDL.diag hHT j j) * |((τ.permMatrix ℝ)⁻¹ *ᵥ s) j| := by rfl

/-- Relative error approximation factor expressed in terms of `gptqDiagScale hHT τ s`. -/
noncomputable def gptqRelFactor {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ}
    (hHT : M.PosDef) (τ : Equiv.Perm (Fin c)) (s : Fin c → ℝ) : ℝ :=
  Real.sqrt (1 + ⨆ j : Fin c,
    (∑ j' ∈ Finset.Iic j, gptqDiagScale hHT τ s j' ^ 2) / gptqDiagScale hHT τ s j ^ 2)

/-- Definitional expansion of `gptqRelFactor`. -/
theorem gptqRelFactor_def {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ}
    (hHT : M.PosDef) (τ : Equiv.Perm (Fin c)) (s : Fin c → ℝ) :
    gptqRelFactor hHT τ s =
      Real.sqrt (1 + ⨆ j : Fin c,
        (∑ j' ∈ Finset.Iic j, gptqDiagScale hHT τ s j' ^ 2) / gptqDiagScale hHT τ s j ^ 2) := by
  rfl

/-- Each weighted LDL diagonal scale `gptqDiagScale hHT τ s j` equals the `j`-th unnormalized
Gram-Schmidt column norm of `X * diagonal s * T`. -/
theorem gptqDiagScale_eq_norm_gramSchmidtUnnormCol {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (τ : Equiv.Perm (Fin c)) (hHT : ((τ.permMatrix ℝ)ᵀ * (Xᵀ * X) * τ.permMatrix ℝ).PosDef)
    {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0) (j : Fin c) :
    gptqDiagScale hHT τ s j =
      ‖gramSchmidtUnnormCol (X * Matrix.diagonal s * τ.permMatrix ℝ) j‖ := by
  rw [gptqDiagScale_apply, ldl_diag_eq_norm_gramSchmidtUnnormCol_sq τ hHT j,
    Real.sqrt_sq (norm_nonneg _), gramSchmidtUnnormCol_mul_diagonal_perm X τ hs j,
    norm_smul, Real.norm_eq_abs, mul_comm]

/-- Agreement between `gptqRelFactor` and `babaiRelFactor` on `X * diagonal s * T`. -/
theorem gptqRelFactor_eq_babaiRelFactor {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (τ : Equiv.Perm (Fin c)) (hHT : ((τ.permMatrix ℝ)ᵀ * (Xᵀ * X) * τ.permMatrix ℝ).PosDef)
    {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0) :
    gptqRelFactor hHT τ s = babaiRelFactor (X * Matrix.diagonal s * τ.permMatrix ℝ) := by
  rw [gptqRelFactor_def, babaiRelFactor_def]
  simp_rw [gptqDiagScale_eq_norm_gramSchmidtUnnormCol τ hHT hs]

/-- Universal lower bound `1 ≤ gptqRelFactor hHT τ s`. -/
theorem one_le_gptqRelFactor {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ}
    (hHT : M.PosDef) (τ : Equiv.Perm (Fin c)) (s : Fin c → ℝ) :
    1 ≤ gptqRelFactor hHT τ s := by
  rw [gptqRelFactor_def]
  have hnonneg : 0 ≤ ⨆ j : Fin c,
      (∑ j' ∈ Finset.Iic j, gptqDiagScale hHT τ s j' ^ 2) / gptqDiagScale hHT τ s j ^ 2 := by
    by_cases hc : c = 0
    · subst hc; simp
    · have : Nonempty (Fin c) := ⟨⟨0, Nat.pos_of_ne_zero hc⟩⟩
      exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, Nat.pos_of_ne_zero hc⟩
        (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt (by linarith)

/-- Pairwise scale-ratio upper bound on `gptqRelFactor` for `0 < c` and nonzero scales `s`. -/
theorem gptqRelFactor_le {c : ℕ} (hc : 0 < c) {M : Matrix (Fin c) (Fin c) ℝ}
    (hHT : M.PosDef) (τ : Equiv.Perm (Fin c)) {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0) :
    gptqRelFactor hHT τ s ≤
      Real.sqrt ((c : ℝ) + 1) *
        ⨆ p : {p : Fin c × Fin c // p.1 ≤ p.2},
          gptqDiagScale hHT τ s p.1.1 / gptqDiagScale hHT τ s p.1.2 := by
  have hd_pos : ∀ j : Fin c, 0 < gptqDiagScale hHT τ s j := fun j ↦ by
    rw [gptqDiagScale_apply]
    have hdiag_pos : 0 < LDL.diag hHT j j := by
      change 0 < Matrix.diagonal (LDL.diagEntries hHT) j j
      rw [Matrix.diagonal_apply_eq]; exact LDL.diagEntries_pos hHT j
    have hu_ne : ((τ.permMatrix ℝ)⁻¹ *ᵥ s) j ≠ 0 := by
      rw [(diagonal_mul_permMatrix τ s).2.1, (diagonal_mul_permMatrix τ s).2.2]
      exact hs (τ⁻¹ j)
    exact mul_pos (Real.sqrt_pos.mpr hdiag_pos) (abs_pos.mpr hu_ne)
  let ratio : {p : Fin c × Fin c // p.1 ≤ p.2} → ℝ :=
    fun p ↦ gptqDiagScale hHT τ s p.1.1 / gptqDiagScale hHT τ s p.1.2
  let Rmax : ℝ := ⨆ p : {p : Fin c × Fin c // p.1 ≤ p.2}, ratio p
  have hR_ge_one : 1 ≤ Rmax := by
    let p₀ : {p : Fin c × Fin c // p.1 ≤ p.2} := ⟨(⟨0, hc⟩, ⟨0, hc⟩), le_rfl⟩
    calc (1 : ℝ) = ratio p₀ := (div_self (hd_pos ⟨0, hc⟩).ne').symm
      _ ≤ Rmax := le_ciSup (f := ratio) (Set.finite_range ratio).bddAbove p₀
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  have hsup_le : ⨆ j : Fin c,
      (∑ j' ∈ Finset.Iic j, gptqDiagScale hHT τ s j' ^ 2) / gptqDiagScale hHT τ s j ^ 2 ≤
        (c : ℝ) * Rmax ^ 2 := by
    refine ciSup_le fun j ↦ ?_
    rw [Finset.sum_div]
    calc ∑ j' ∈ Finset.Iic j, gptqDiagScale hHT τ s j' ^ 2 / gptqDiagScale hHT τ s j ^ 2
        ≤ ∑ _j' ∈ Finset.Iic j, Rmax ^ 2 := Finset.sum_le_sum fun j' hj' ↦ by
          rw [← div_pow]
          exact pow_le_pow_left₀ (div_nonneg (hd_pos j').le (hd_pos j).le)
            (le_ciSup (f := ratio) (Set.finite_range ratio).bddAbove
              ⟨(j', j), Finset.mem_Iic.mp hj'⟩) 2
      _ = ((Finset.Iic j).card : ℝ) * Rmax ^ 2 := by simp
      _ ≤ (c : ℝ) * Rmax ^ 2 := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin c))) (sq_nonneg _)
  rw [gptqRelFactor_def]
  calc Real.sqrt (1 + ⨆ j : Fin c,
          (∑ j' ∈ Finset.Iic j, gptqDiagScale hHT τ s j' ^ 2) / gptqDiagScale hHT τ s j ^ 2)
      ≤ Real.sqrt (((c : ℝ) + 1) * Rmax ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hR_ge_one, hsup_le])
    _ = Real.sqrt ((c : ℝ) + 1) * Rmax := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (zero_le_one.trans hR_ge_one)]

/-- Pointwise relative no-clipping quantization error bound for undamped GPTQ against every
integer candidate `z' : Fin c → ℤ`. -/
theorem gptq_rel_error_bound {n c r : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) (W S : Matrix (Fin c) (Fin r) ℝ)
    (σ : Equiv.Perm (Fin c)) (col : Fin r) (hScol : ∀ j, S j col ≠ 0) (z' : Fin c → ℤ) :
    let τ := Fin.revPerm * σ
    let hHT := posDef_perm_hessian hX τ
    let s := fun j ↦ S j col
    let w := fun j ↦ W j col
    let z_col := fun j ↦ (gptqUndampedAlg X W S σ hX round).1 j col
    ‖X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * (z_col j : ℝ) - w j))‖ ≤
      gptqRelFactor hHT τ s *
        ‖X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * (z' j : ℝ) - w j))‖ := by
  intro τ hHT s w z_col
  have hz := gptqUndampedAlg_eq_babaiNearestPlane X W S σ hX round col hScol
  have hcast : X * Matrix.diagonal s * (τ.permMatrix ℤ).map Int.cast =
      X * Matrix.diagonal s * τ.permMatrix ℝ := by rw [permMatrix_int_map_cast_real]
  have hA : LinearIndependent ℝ
      (matCol (X * Matrix.diagonal s * (τ.permMatrix ℤ).map Int.cast)) := by
    rw [hcast]; exact linearIndependent_matCol_scaled_perm hX hScol τ
  have hnorm_eq : ∀ z₀ : Fin c → ℤ,
      ‖X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * (z₀ j : ℝ) - w j))‖ =
        ‖(X * Matrix.diagonal s).toEuclideanLin (WithLp.toLp 2 (fun j ↦ (z₀ j : ℝ))) -
          X.toEuclideanLin (WithLp.toLp 2 w)‖ := fun z₀ ↦ by
    have hsq := l2QuantErrorSq_eq_cvpErrorSq X s w z₀
    rw [l2QuantErrorSq_def, cvpErrorSq_def] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hnorm_eq z_col, hnorm_eq z', show z_col = _ from hz,
    gptqRelFactor_eq_babaiRelFactor τ hHT hScol, ← hcast]
  exact babaiNearestPlane_rel_error_bound (X * Matrix.diagonal s) (τ.permMatrix ℤ)
    (isUnit_det_permMatrix_int τ) hA (X.toEuclideanLin (WithLp.toLp 2 w)) z'

/-- Optimal squared L2 form of the relative no-clipping quantization error bound for undamped
GPTQ over `ℤ^c`. -/
theorem gptq_rel_error_optimalSq {n c r : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) (W S : Matrix (Fin c) (Fin r) ℝ)
    (σ : Equiv.Perm (Fin c)) (col : Fin r) (hScol : ∀ j, S j col ≠ 0) :
    let τ := Fin.revPerm * σ
    let hHT := posDef_perm_hessian hX τ
    let s := fun j ↦ S j col
    let w := fun j ↦ W j col
    let z_col := fun j ↦ (gptqUndampedAlg X W S σ hX round).1 j col
    l2QuantErrorSq X s w z_col ≤ gptqRelFactor hHT τ s ^ 2 * l2QuantOptimalSq X s w Set.univ := by
  intro τ hHT s w z_col
  have hz := gptqUndampedAlg_eq_babaiNearestPlane X W S σ hX round col hScol
  have hcast : X * Matrix.diagonal s * (τ.permMatrix ℤ).map Int.cast =
      X * Matrix.diagonal s * τ.permMatrix ℝ := by rw [permMatrix_int_map_cast_real]
  have hA : LinearIndependent ℝ
      (matCol (X * Matrix.diagonal s * (τ.permMatrix ℤ).map Int.cast)) := by
    rw [hcast]; exact linearIndependent_matCol_scaled_perm hX hScol τ
  rw [show z_col = _ from hz, l2QuantErrorSq_eq_cvpErrorSq, l2QuantOptimalSq_eq_cvpOptimalSq,
    gptqRelFactor_eq_babaiRelFactor τ hHT hScol, ← hcast]
  exact babaiNearestPlane_rel_error_optimalSq (X * Matrix.diagonal s) (τ.permMatrix ℤ)
    (isUnit_det_permMatrix_int τ) hA (X.toEuclideanLin (WithLp.toLp 2 w))

/-- Damped absolute quantization error bound for `babaiQuantize` (`0 < damp`). -/
theorem babaiQuantize_damped_abs_error_bound {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (τ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (col : Fin r) (hScol : ∀ j, S j col ≠ 0) :
    let T := τ.permMatrix ℝ
    let hHT_damp := posDef_perm_dampedHessian X τ hdamp
    let s := fun j ↦ S j col
    let w := fun j ↦ W j col
    let z_col := fun j ↦ (babaiQuantize X W S τ hdamp round).1 j col
    l2QuantErrorSq X s w z_col + damp * ∑ j : Fin c, (s j * (z_col j : ℝ) - w j) ^ 2 ≤
      (1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag hHT_damp *ᵥ (T⁻¹ *ᵥ s))) ∧
    l2QuantErrorSq X s w z_col ≤
      (1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag hHT_damp *ᵥ (T⁻¹ *ᵥ s))) := by
  intro T hHT_damp s w z_col
  let hH := posDef_dampedHessian X hdamp
  let X_fac := hH.choleskyUpper
  have hfac : X_facᵀ * X_fac = dampedHessian X damp := hH.transpose_choleskyUpper_mul_self
  have hX_fac : LinearIndependent ℝ (matCol X_fac) :=
    linearIndependent_matCol_of_posDef (by rwa [hfac])
  have hz : z_col = babaiNearestPlane (X_fac * Matrix.diagonal s) (τ.permMatrix ℤ) round
      (X_fac.toEuclideanLin (WithLp.toLp 2 w)) :=
    babaiQuantize_eq_babaiNearestPlane X W S τ hdamp round hfac col hScol
  have hfac_bound := babai_quant_abs_error_bound hX_fac hScol w τ
  dsimp only at hfac_bound
  rw [← hz, ldl_diag_congr _ hHT_damp (by rw [hfac])] at hfac_bound
  let δ : EuclideanSpace ℝ (Fin c) := WithLp.toLp 2 (fun j ↦ s j * (z_col j : ℝ) - w j)
  have hdecomp : l2QuantErrorSq X_fac s w z_col =
      l2QuantErrorSq X s w z_col + damp * ∑ j : Fin c, (s j * (z_col j : ℝ) - w j) ^ 2 := by
    rw [l2QuantErrorSq_def, l2QuantErrorSq_def]
    change ‖X_fac.toEuclideanLin δ‖ ^ 2 =
      ‖X.toEuclideanLin δ‖ ^ 2 + damp * ∑ j : Fin c, (s j * (z_col j : ℝ) - w j) ^ 2
    rw [← Matrix.inner_transpose_mul_self_toEuclideanLin X_fac δ, hfac, dampedHessian_def,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      real_inner_smul_right, Matrix.inner_transpose_mul_self_toEuclideanLin X δ,
      show (1 : Matrix (Fin c) (Fin c) ℝ).toEuclideanLin δ = δ by
        rw [toEuclideanLin_toLp, Matrix.one_mulVec]]
    congr 2
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [δ, Real.norm_eq_abs]
  rw [hdecomp] at hfac_bound
  have hreg : 0 ≤ damp * ∑ j : Fin c, (s j * (z_col j : ℝ) - w j) ^ 2 :=
    mul_nonneg hdamp.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact ⟨hfac_bound, by linarith⟩

/-- Damped absolute quantization error bound for `gptqAlg` (`0 < damp`) under coordinate order `σ`
(`τ = Fin.revPerm * σ`, `T = τ.permMatrix ℝ`). -/
theorem gptqAlg_damped_abs_error_bound {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (col : Fin r) (hScol : ∀ j, S j col ≠ 0) :
    let τ := Fin.revPerm * σ
    let T := τ.permMatrix ℝ
    let hHT_damp := posDef_perm_dampedHessian X τ hdamp
    let s := fun j ↦ S j col
    let w := fun j ↦ W j col
    let z_col := fun j ↦ (gptqAlg X W S σ hdamp round).1 j col
    l2QuantErrorSq X s w z_col + damp * ∑ j : Fin c, (s j * (z_col j : ℝ) - w j) ^ 2 ≤
      (1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag hHT_damp *ᵥ (T⁻¹ *ᵥ s))) ∧
    l2QuantErrorSq X s w z_col ≤
      (1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag hHT_damp *ᵥ (T⁻¹ *ᵥ s))) := by
  intro τ T hHT_damp s w z_col
  rw [show z_col = fun j ↦ (babaiQuantize X W S τ hdamp round).1 j col by
    rw [← gptqAlg_eq_babaiQuantize X W S σ hdamp round]]
  exact babaiQuantize_damped_abs_error_bound X W S τ hdamp col hScol

end GPTQErrorBounds

/-! ### Part 3: Expected Quantization Error over a Uniform Hyper-Cuboid -/

section UniformHyperCuboidExpectation

private lemma integral_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    have ha_int := hf a (Finset.mem_insert_self a s)
    rw [hsum]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, Finset.sum_insert ha, hs_eq]⟩

/-- Integrability of `u^2` for a scalar random variable `u` uniformly distributed on `(-a, a)`. -/
theorem integrable_sq_of_isUniform_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → ℝ} {a : ℝ} (hu : pdf.IsUniform u (Set.Ioo (-a) a) P) :
    Integrable (fun ω ↦ (u ω) ^ 2) P := by
  have hcond : Integrable (fun x : ℝ ↦ x ^ 2)
      (ProbabilityTheory.cond volume (Set.Ioo (-a) a)) := by
    refine ProbabilityTheory.integrable_cond_of_norm_le
      (continuous_pow 2).aestronglyMeasurable (C := a ^ 2) fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    nlinarith [sq_abs x, abs_nonneg x, abs_le.mpr ⟨hx.1.le, hx.2.le⟩]
  rw [← hu.map_eq] at hcond
  exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hu.aemeasurable).mp hcond

/-- Second moment of a scalar random variable uniformly distributed on `(-a, a)` for `0 < a`. -/
theorem integral_sq_of_isUniform_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hu : pdf.IsUniform u (Set.Ioo (-a) a) P) :
    ∫ ω, (u ω) ^ 2 ∂P = a ^ 2 / 3 := by
  rw [← integral_map hu.aemeasurable (continuous_pow 2).aestronglyMeasurable, hu.map_eq]
  have hvol : volume (Set.Ioo (-a) a) = ENNReal.ofReal (2 * a) := by
    rw [Real.volume_Ioo]; congr 1; ring
  have hsmul := MeasureTheory.Measure.toNNReal_smul_integral_cond_eq_setIntegral
    volume (Set.Ioo (-a) a) (fun x : ℝ ↦ x ^ 2) (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  rw [NNReal.smul_def, ENNReal.coe_toNNReal_eq_toReal, hvol,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a), integral_pow 2] at hsmul
  exact mul_left_cancel₀ (by positivity : (2 * a : ℝ) ≠ 0) (by linarith)

/-- Closed-interval counterpart: for `0 < a` and `u` uniformly distributed on `[-a, a]`,
`∫ ω, (u ω) ^ 2 ∂P = a ^ 2 / 3`. -/
theorem integral_sq_of_isUniform_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hu : pdf.IsUniform u (Set.Icc (-a) a) P) :
    ∫ ω, (u ω) ^ 2 ∂P = a ^ 2 / 3 :=
  integral_sq_of_isUniform_Ioo ha
    ⟨hu.aemeasurable, hu.map_eq.trans (ProbabilityTheory.cond_congr_ae Ioo_ae_eq_Icc.symm)⟩

/-- Expected squared Euclidean norm of `u : Fin c → Ω → ℝ` with coordinates uniformly distributed
on `(-a_j, a_j)`: `∫ ω, (∑ j, (u j ω)^2) ∂P = (1 / 3) * ∑ j, a_j^2`. -/
theorem integral_sum_sq_of_isUniform_Ioo {c : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Fin c → ℝ} (ha : ∀ j, 0 < a j) {u : Fin c → Ω → ℝ}
    (hu : ∀ j, pdf.IsUniform (u j) (Set.Ioo (-a j) (a j)) P) :
    ∫ ω, (∑ j : Fin c, (u j ω) ^ 2) ∂P = (1 / 3 : ℝ) * ∑ j : Fin c, (a j) ^ 2 := by
  rw [(integral_finset_sum_real P Finset.univ fun j _ ↦
    integrable_sq_of_isUniform_Ioo (hu j)).2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_sq_of_isUniform_Ioo (ha j) (hu j)]; ring

private lemma babaiNearestPlane_eq_of_mem_hypercuboid {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0)
    (τ : Equiv.Perm (Fin c)) (z₀ : Fin c → ℤ) (u₀ : Fin c → ℝ)
    (hu₀ : ∀ j : Fin c,
      u₀ j ∈ Set.Ioo (-((1 / 2 : ℝ) * ‖gramSchmidtUnnormCol (X * Matrix.diagonal s *
          τ.permMatrix ℝ) j‖))
        ((1 / 2 : ℝ) * ‖gramSchmidtUnnormCol (X * Matrix.diagonal s * τ.permMatrix ℝ) j‖))
    (w₀ : Fin c → ℝ)
    (hw₀ : X.toEuclideanLin (WithLp.toLp 2 w₀) =
      X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * (z₀ j : ℝ))) +
        ∑ j : Fin c, u₀ j • gramSchmidtNormedCol (X * Matrix.diagonal s * τ.permMatrix ℝ) j) :
    babaiNearestPlane (X * Matrix.diagonal s) (τ.permMatrix ℤ) round
        (X.toEuclideanLin (WithLp.toLp 2 w₀)) = z₀ ∧
      l2QuantErrorSq X s w₀ z₀ = ∑ j : Fin c, (u₀ j) ^ 2 := by
  let B := X * Matrix.diagonal s
  let Tℤ := τ.permMatrix ℤ
  let T := τ.permMatrix ℝ
  let A := B * T
  have hA : LinearIndependent ℝ (matCol A) := linearIndependent_matCol_scaled_perm hX hs τ
  have hortho : Orthonormal ℝ (gramSchmidtNormedCol A) := by
    rw [funext (gramSchmidtNormedCol_def A)]
    exact InnerProductSpace.gramSchmidtNormed_orthonormal hA
  let zA₀ : Fin c → ℤ := Tℤᵀ *ᵥ z₀
  have hTzA₀ : Tℤ *ᵥ zA₀ = z₀ := by
    rw [Matrix.mulVec_mulVec, permMatrix_int_mul_transpose τ, Matrix.one_mulVec]
  let u_vec : EuclideanSpace ℝ (Fin n) := ∑ j : Fin c, u₀ j • gramSchmidtNormedCol A j
  have hanchor : X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * (z₀ j : ℝ))) =
      ∑ m : Fin c, (zA₀ m : ℝ) • matCol A m := by
    have h1 : X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * (z₀ j : ℝ))) =
        B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (z₀ j : ℝ))) := by
      rw [toEuclideanLin_toLp, toEuclideanLin_toLp, ← Matrix.mulVec_mulVec]
      congr 2; ext j; exact (Matrix.mulVec_diagonal s (fun k ↦ (z₀ k : ℝ)) j).symm
    have hcast_mul : (fun j ↦ ((Tℤ *ᵥ zA₀) j : ℝ)) =
        (Tℤ.map Int.cast) *ᵥ (fun j ↦ (zA₀ j : ℝ)) := by
      ext i; simp [Matrix.mulVec, dotProduct]
    have h2 : (fun j ↦ (z₀ j : ℝ)) = T *ᵥ (fun j ↦ (zA₀ j : ℝ)) := by
      rw [← hTzA₀, hcast_mul, permMatrix_int_map_cast_real τ]
    rw [h1, h2, toEuclideanLin_toLp, Matrix.mulVec_mulVec, ← toEuclideanLin_toLp,
      toEuclideanLin_eq_sum]
  let φ := matrixOfCols (gramSchmidtNormedCol A)
  have hdiag_norm : ∀ j : Fin c, ⟪gramSchmidtNormedCol A j, matCol A j⟫_ℝ =
      ‖gramSchmidtUnnormCol A j‖ := fun j ↦ by
    rw [gramSchmidtNormedCol_def, gramSchmidtUnnormCol_def,
      InnerProductSpace.inner_gramSchmidtNormed_eq_norm]; simp
  have hloop : ∀ (k : ℕ) (hk : k ≤ c) (z_cur : Fin c → ℤ),
      (∀ m : Fin c, k ≤ m.val → z_cur m = zA₀ m) →
      babaiNearestPlaneDown A φ round k hk
        ((∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.val < k),
          (zA₀ m : ℝ) • matCol A m) + u_vec, z_cur) = (u_vec, zA₀) := by
    intro k; induction k with
    | zero =>
      intro hk z_cur hz_cur
      rw [babaiNearestPlaneDown_zero]
      have hempty : Finset.univ.filter (fun m : Fin c ↦ m.val < 0) = ∅ := by ext m; simp
      rw [hempty, Finset.sum_empty, zero_add]
      exact Prod.ext rfl (funext fun m ↦ hz_cur m (Nat.zero_le _))
    | succ k ih =>
      intro hk z_cur hz_cur
      rw [babaiNearestPlaneDown_succ]
      let j₀ : Fin c := ⟨k, hk⟩
      let y_cur := (∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.val < k + 1),
        (zA₀ m : ℝ) • matCol A m) + u_vec
      have hfilt : Finset.univ.filter (fun m : Fin c ↦ m.val < k + 1) =
          insert j₀ (Finset.univ.filter (fun m : Fin c ↦ m.val < k)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]; omega
      have hy_split : y_cur = (zA₀ j₀ : ℝ) • matCol A j₀ +
          ((∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.val < k),
            (zA₀ m : ℝ) • matCol A m) + u_vec) := by
        dsimp only [y_cur]; rw [hfilt, Finset.sum_insert (by simp [j₀]), add_assoc]
      have hd_pos : 0 < ‖gramSchmidtUnnormCol A j₀‖ := by
        rw [gramSchmidtUnnormCol_def]
        exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero j₀ hA)
      have hinner_u : ⟪gramSchmidtNormedCol A j₀, u_vec⟫_ℝ = u₀ j₀ := by
        simp only [u_vec, inner_sum]; rw [Finset.sum_eq_single j₀]
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hortho.1 j₀, one_pow, mul_one]
        · intro m _ hmj; rw [real_inner_smul_right, hortho.2 hmj.symm, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
      have hinner_lt : ⟪gramSchmidtNormedCol A j₀,
          ∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.val < k),
            (zA₀ m : ℝ) • matCol A m⟫_ℝ = 0 := by
        rw [inner_sum]; refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmj₀ : m < j₀ := (Finset.mem_filter.mp hm).2
        rw [real_inner_smul_right, gramSchmidtNormedCol_def, InnerProductSpace.gramSchmidtNormed,
          real_inner_smul_left, InnerProductSpace.gramSchmidt_inv_triangular ℝ (matCol A) hmj₀,
          mul_zero, mul_zero]
      have hzeta : ⟪matCol φ j₀, y_cur⟫_ℝ / ⟪matCol φ j₀, matCol A j₀⟫_ℝ =
          (zA₀ j₀ : ℝ) + u₀ j₀ / ‖gramSchmidtUnnormCol A j₀‖ := by
        rw [matCol_matrixOfCols, hdiag_norm, hy_split, inner_add_right, inner_add_right,
          real_inner_smul_right, hdiag_norm, hinner_lt, hinner_u, zero_add]
        field_simp [hd_pos.ne']
      have hrnd : round (⟪matCol φ j₀, y_cur⟫_ℝ / ⟪matCol φ j₀, matCol A j₀⟫_ℝ) = zA₀ j₀ := by
        rw [hzeta]; refine round_add_of_abs_lt_half (zA₀ j₀) ?_ ?_
        · rw [lt_div_iff₀ hd_pos]; linarith [(hu₀ j₀).1]
        · rw [div_lt_iff₀ hd_pos]; exact (hu₀ j₀).2
      have hstep : babaiStep A φ round j₀ (y_cur, z_cur) =
          ((∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.val < k),
            (zA₀ m : ℝ) • matCol A m) + u_vec, Function.update z_cur j₀ (zA₀ j₀)) := by
        rw [babaiStep_def]; dsimp only; rw [hrnd]
        exact Prod.ext (by rw [hy_split, add_sub_cancel_left]) rfl
      rw [hstep]
      refine ih (Nat.le_of_lt hk) (Function.update z_cur j₀ (zA₀ j₀)) fun m hm ↦ ?_
      by_cases hmj : m = j₀
      · subst hmj; simp
      · rw [Function.update_of_ne hmj]
        exact hz_cur m (by have : m.val ≠ k := fun h ↦ hmj (Fin.ext h); omega)
  have hbabai : babaiNearestPlane B Tℤ round (X.toEuclideanLin (WithLp.toLp 2 w₀)) = z₀ := by
    rw [babaiNearestPlane_def]; dsimp only; rw [permMatrix_int_map_cast_real]
    change Tℤ *ᵥ (babaiNearestPlaneDown A φ round c le_rfl
      (X.toEuclideanLin (WithLp.toLp 2 w₀), 0)).2 = z₀
    have hy_init : X.toEuclideanLin (WithLp.toLp 2 w₀) =
        (∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.val < c),
          (zA₀ m : ℝ) • matCol A m) + u_vec := by
      rw [show Finset.univ.filter (fun m : Fin c ↦ m.val < c) = Finset.univ by ext; simp,
        hw₀, hanchor]
    rw [hy_init, hloop c le_rfl 0 (fun m hm ↦ absurd hm (not_le_of_gt m.isLt)), hTzA₀]
  refine ⟨hbabai, ?_⟩
  have hdiff : X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * (z₀ j : ℝ) - w₀ j)) = -u_vec := by
    have hsub : WithLp.toLp 2 (fun j ↦ s j * (z₀ j : ℝ) - w₀ j) =
        WithLp.toLp 2 (fun j ↦ s j * (z₀ j : ℝ)) - WithLp.toLp 2 w₀ := by ext j; simp
    rw [hsub, map_sub, hw₀]; abel
  rw [l2QuantErrorSq_def, hdiff, norm_neg, ← real_inner_self_eq_norm_sq]
  simp only [u_vec, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hortho.1 j,
      one_pow, mul_one, sq]
  · intro m _ hmj
    rw [real_inner_smul_left, real_inner_smul_right, hortho.2 hmj.symm, mul_zero, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

/-- End-to-end expected L2 quantization error under a uniform prior on Babai's orthogonalized
hyper-cuboid: `P`-almost surely Babai's nearest plane recovers `z₀`, and its expected squared L2
error equals `(1 / 12)` of the weighted LDL quadratic form (`1 / 3` of the worst-case bound). -/
theorem babai_expected_l2QuantErrorSq_uniform_hypercuboid {n c : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Matrix (Fin n) (Fin c) ℝ} (hX : LinearIndependent ℝ (matCol X))
    {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0) (τ : Equiv.Perm (Fin c))
    (z₀ : Fin c → ℤ) (u : Fin c → Ω → ℝ)
    (hu : ∀ j : Fin c,
      let a_j := (1 / 2 : ℝ) * ‖gramSchmidtUnnormCol (X * Matrix.diagonal s * τ.permMatrix ℝ) j‖
      pdf.IsUniform (u j) (Set.Ioo (-a_j) a_j) P)
    (w : Ω → Fin c → ℝ)
    (hw : ∀ ω : Ω,
      X.toEuclideanLin (WithLp.toLp 2 (w ω)) =
        X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * (z₀ j : ℝ))) +
          ∑ j : Fin c,
            u j ω • gramSchmidtNormedCol (X * Matrix.diagonal s * τ.permMatrix ℝ) j) :
    let T := τ.permMatrix ℝ
    (∀ᵐ ω ∂P,
      babaiNearestPlane (X * Matrix.diagonal s) (τ.permMatrix ℤ) round
        (X.toEuclideanLin (WithLp.toLp 2 (w ω))) = z₀) ∧
    ∫ ω, l2QuantErrorSq X s (w ω)
        (babaiNearestPlane (X * Matrix.diagonal s) (τ.permMatrix ℤ) round
          (X.toEuclideanLin (WithLp.toLp 2 (w ω)))) ∂P =
      (1 / 12 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag (posDef_perm_hessian hX τ) *ᵥ (T⁻¹ *ᵥ s))) ∧
    (1 / 12 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag (posDef_perm_hessian hX τ) *ᵥ (T⁻¹ *ᵥ s))) =
      (1 / 3 : ℝ) *
        ((1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag (posDef_perm_hessian hX τ) *ᵥ (T⁻¹ *ᵥ s)))) := by
  intro T
  let A_i := X * Matrix.diagonal s * T
  let a : Fin c → ℝ := fun j ↦ (1 / 2 : ℝ) * ‖gramSchmidtUnnormCol A_i j‖
  have hA_i : LinearIndependent ℝ (matCol A_i) := linearIndependent_matCol_scaled_perm hX hs τ
  have ha_pos : ∀ j : Fin c, 0 < a j := fun j ↦ by
    dsimp only [a]
    have hd : 0 < ‖gramSchmidtUnnormCol A_i j‖ := by
      rw [gramSchmidtUnnormCol_def]
      exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero j hA_i)
    positivity
  have hae_mem : ∀ᵐ ω ∂P, ∀ j : Fin c, u j ω ∈ Set.Ioo (-a j) (a j) := by
    rw [Filter.eventually_all]; intro j; rw [ae_iff]
    change P ((u j) ⁻¹' (Set.Ioo (-a j) (a j))ᶜ) = 0
    rw [(hu j).measure_preimage measurableSet_Ioo.compl, Set.inter_compl_self, measure_empty,
      ENNReal.zero_div]
  have hae_babai : ∀ᵐ ω ∂P,
      babaiNearestPlane (X * Matrix.diagonal s) (τ.permMatrix ℤ) round
        (X.toEuclideanLin (WithLp.toLp 2 (w ω))) = z₀ := by
    filter_upwards [hae_mem] with ω hω
    exact (babaiNearestPlane_eq_of_mem_hypercuboid hX hs τ z₀ (fun j ↦ u j ω) hω (w ω) (hw ω)).1
  have hae_err : (fun ω ↦ l2QuantErrorSq X s (w ω)
      (babaiNearestPlane (X * Matrix.diagonal s) (τ.permMatrix ℤ) round
        (X.toEuclideanLin (WithLp.toLp 2 (w ω))))) =ᵐ[P] fun ω ↦ ∑ j : Fin c, (u j ω) ^ 2 := by
    filter_upwards [hae_mem] with ω hω
    obtain ⟨hb, herr⟩ :=
      babaiNearestPlane_eq_of_mem_hypercuboid hX hs τ z₀ (fun j ↦ u j ω) hω (w ω) (hw ω)
    rw [hb, herr]
  refine ⟨hae_babai, ?_, by ring⟩
  rw [integral_congr_ae hae_err, integral_sum_sq_of_isUniform_Ioo ha_pos hu]
  have hsum_a : ∑ j : Fin c, (a j) ^ 2 =
      (1 / 4 : ℝ) * ∑ j : Fin c, ‖gramSchmidtUnnormCol A_i j‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [a]; ring
  rw [hsum_a, sum_norm_gramSchmidtUnnormCol_sq_eq_trace hX hs τ, ldl_diag_scaled_trace_eq hX hs τ]
  ring

/-- Undamped GPTQ counterpart of the uniform hyper-cuboid `1 / 12` expectation theorem. -/
theorem gptq_expected_l2QuantErrorSq_uniform_hypercuboid {n c : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Matrix (Fin n) (Fin c) ℝ} (hX : LinearIndependent ℝ (matCol X))
    {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0) (σ : Equiv.Perm (Fin c))
    (z₀ : Fin c → ℤ) (u : Fin c → Ω → ℝ)
    (hu : ∀ j : Fin c,
      let a_j := (1 / 2 : ℝ) *
        ‖gramSchmidtUnnormCol (X * Matrix.diagonal s * (Fin.revPerm * σ).permMatrix ℝ) j‖
      pdf.IsUniform (u j) (Set.Ioo (-a_j) a_j) P)
    (w : Ω → Fin c → ℝ)
    (hw : ∀ ω : Ω,
      X.toEuclideanLin (WithLp.toLp 2 (w ω)) =
        X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * (z₀ j : ℝ))) +
          ∑ j : Fin c, u j ω •
            gramSchmidtNormedCol (X * Matrix.diagonal s * (Fin.revPerm * σ).permMatrix ℝ) j) :
    let τ := Fin.revPerm * σ
    let T := τ.permMatrix ℝ
    let S_col : Matrix (Fin c) (Fin 1) ℝ := Matrix.of fun k _ ↦ s k
    ∫ ω, l2QuantErrorSq X s (w ω)
        (fun j ↦ (gptqUndampedAlg X (Matrix.of fun k (_ : Fin 1) ↦ w ω k) S_col σ hX round).1
          j 0) ∂P =
      (1 / 12 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag (posDef_perm_hessian hX τ) *ᵥ (T⁻¹ *ᵥ s))) := by
  intro τ T S_col
  have hgptq : ∀ ω : Ω,
      (fun j ↦ (gptqUndampedAlg X (Matrix.of fun k (_ : Fin 1) ↦ w ω k) S_col σ hX round).1 j 0) =
      babaiNearestPlane (X * Matrix.diagonal s) (τ.permMatrix ℤ) round
        (X.toEuclideanLin (WithLp.toLp 2 (w ω))) := fun ω ↦ by
    simpa only [S_col, Matrix.of_apply] using gptqUndampedAlg_eq_babaiNearestPlane X
      (Matrix.of fun k (_ : Fin 1) ↦ w ω k) S_col σ hX round 0 hs
  simp_rw [hgptq]
  exact (babai_expected_l2QuantErrorSq_uniform_hypercuboid hX hs τ z₀ u hu w hw).2.1

/-- Canonical uniform probability measure on the open hyper-cuboid
`∏ j, (-a j, a j) ⊆ (Fin c → ℝ)`. -/
noncomputable def hypercuboidUniformMeasure {c : ℕ} (a : Fin c → ℝ) : Measure (Fin c → ℝ) :=
  ProbabilityTheory.cond volume (Set.pi Set.univ fun j ↦ Set.Ioo (-a j) (a j))

/-- Definitional expansion of `hypercuboidUniformMeasure`. -/
theorem hypercuboidUniformMeasure_def {c : ℕ} (a : Fin c → ℝ) :
    hypercuboidUniformMeasure a =
      ProbabilityTheory.cond volume (Set.pi Set.univ fun j ↦ Set.Ioo (-a j) (a j)) := by rfl

private lemma isProbabilityMeasure_cond_Ioo {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ioo (-b) b)) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  · rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top

private lemma prod_inv_ennreal {ι : Type*} (s : Finset ι) {f : ι → ENNReal}
    (h0 : ∀ i ∈ s, f i ≠ 0) (htop : ∀ i ∈ s, f i ≠ ⊤) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.mul_inv (.inl (h0 a (Finset.mem_insert_self a s)))
        (.inl (htop a (Finset.mem_insert_self a s))),
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ htop i (Finset.mem_insert_of_mem hi))]

private lemma hypercuboidUniformMeasure_eq_pi {c : ℕ} {a : Fin c → ℝ} (ha : ∀ j, 0 < a j) :
    hypercuboidUniformMeasure a =
      Measure.pi (fun j : Fin c ↦ ProbabilityTheory.cond volume (Set.Ioo (-a j) (a j))) := by
  have hprob : ∀ j : Fin c,
      IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ioo (-a j) (a j))) :=
    fun j ↦ isProbabilityMeasure_cond_Ioo (ha j)
  symm
  refine Measure.pi_eq fun t ht ↦ ?_
  rw [hypercuboidUniformMeasure_def, ProbabilityTheory.cond_apply' (MeasurableSet.univ_pi ht),
    ← Set.pi_inter_distrib, MeasureTheory.volume_pi_pi, MeasureTheory.volume_pi_pi,
    prod_inv_ennreal Finset.univ
      (fun j _ ↦ by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith [ha j])).ne')
      (fun j _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ (ProbabilityTheory.cond_apply' (ht j) volume).symm

/-- For strictly positive half-edge lengths `0 < a j`, `hypercuboidUniformMeasure a` is a
probability measure on `Fin c → ℝ`. -/
theorem isProbabilityMeasure_hypercuboidUniformMeasure {c : ℕ} {a : Fin c → ℝ}
    (ha : ∀ j, 0 < a j) : IsProbabilityMeasure (hypercuboidUniformMeasure a) := by
  have hprob : ∀ j : Fin c,
      IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ioo (-a j) (a j))) :=
    fun j ↦ isProbabilityMeasure_cond_Ioo (ha j)
  rw [hypercuboidUniformMeasure_eq_pi ha]
  infer_instance

/-- Under `hypercuboidUniformMeasure a`, every coordinate evaluation `fun ω ↦ ω j` is uniformly
distributed on `(-a j, a j)`. -/
theorem isUniform_eval_hypercuboidUniformMeasure {c : ℕ} {a : Fin c → ℝ}
    (ha : ∀ j, 0 < a j) (j : Fin c) :
    pdf.IsUniform (fun ω : Fin c → ℝ ↦ ω j) (Set.Ioo (-a j) (a j))
      (hypercuboidUniformMeasure a) := by
  let μ : Fin c → Measure ℝ := fun k ↦ ProbabilityTheory.cond volume (Set.Ioo (-a k) (a k))
  have hprob : ∀ k : Fin c, IsProbabilityMeasure (μ k) :=
    fun k ↦ isProbabilityMeasure_cond_Ioo (ha k)
  refine ⟨(measurable_pi_apply j).aemeasurable, ?_⟩
  rw [hypercuboidUniformMeasure_eq_pi ha]
  ext t ht
  rw [Measure.map_apply (measurable_pi_apply j) ht]
  have hpre : (fun ω : Fin c → ℝ ↦ ω j) ⁻¹' t =
      Set.pi Set.univ (Function.update (fun _ : Fin c ↦ (Set.univ : Set ℝ)) j t) := by
    ext ω; simp [Set.mem_pi, Function.update_apply]
  rw [hpre, Measure.pi_pi, Finset.prod_eq_single j]
  · simp
  · intro k _ hkj
    rw [Function.update_of_ne hkj]
    exact @measure_univ _ _ (μ k) (hprob k)
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

/-- Under `hypercuboidUniformMeasure a`, the coordinate evaluations `fun ω ↦ ω j` are mutually
independent. -/
theorem iIndepFun_eval_hypercuboidUniformMeasure {c : ℕ} {a : Fin c → ℝ}
    (ha : ∀ j, 0 < a j) :
    ProbabilityTheory.iIndepFun (fun j (ω : Fin c → ℝ) ↦ ω j) (hypercuboidUniformMeasure a) := by
  have hprob : ∀ k : Fin c,
      IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ioo (-a k) (a k))) :=
    fun k ↦ isProbabilityMeasure_cond_Ioo (ha k)
  rw [hypercuboidUniformMeasure_eq_pi ha]
  exact ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Concrete random weight family `w : (Fin c → ℝ) → Fin c → ℝ` on the canonical hyper-cuboid
probability space realizing the `1 / 12` expected L2 quantization error identity. -/
theorem exists_random_weight_hypercuboidUniformMeasure {n c : ℕ}
    {X : Matrix (Fin n) (Fin c) ℝ} (hX : LinearIndependent ℝ (matCol X))
    {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0) (τ : Equiv.Perm (Fin c)) (z₀ : Fin c → ℤ) :
    let T := τ.permMatrix ℝ
    let a : Fin c → ℝ := fun j ↦
      (1 / 2 : ℝ) * ‖gramSchmidtUnnormCol (X * Matrix.diagonal s * T) j‖
    let P := hypercuboidUniformMeasure a
    IsProbabilityMeasure P ∧
      (∀ j : Fin c, pdf.IsUniform (fun ω : Fin c → ℝ ↦ ω j) (Set.Ioo (-a j) (a j)) P) ∧
      ProbabilityTheory.iIndepFun (fun j (ω : Fin c → ℝ) ↦ ω j) P ∧
      ∃ w : (Fin c → ℝ) → Fin c → ℝ,
        (∀ ω : Fin c → ℝ,
          X.toEuclideanLin (WithLp.toLp 2 (w ω)) =
            X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * (z₀ j : ℝ))) +
              ∑ j : Fin c, ω j • gramSchmidtNormedCol (X * Matrix.diagonal s * T) j) ∧
        ∫ ω, l2QuantErrorSq X s (w ω)
            (babaiNearestPlane (X * Matrix.diagonal s) (τ.permMatrix ℤ) round
              (X.toEuclideanLin (WithLp.toLp 2 (w ω)))) ∂P =
          (1 / 12 : ℝ) *
            ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag (posDef_perm_hessian hX τ) *ᵥ (T⁻¹ *ᵥ s))) := by
  intro T a P
  have hA : LinearIndependent ℝ (matCol (X * Matrix.diagonal s * T)) :=
    linearIndependent_matCol_scaled_perm hX hs τ
  have ha : ∀ j : Fin c, 0 < a j := fun j ↦ by
    dsimp only [a]
    have hd : 0 < ‖gramSchmidtUnnormCol (X * Matrix.diagonal s * T) j‖ := by
      rw [gramSchmidtUnnormCol_def]
      exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero j hA)
    positivity
  have hφ_mem : ∀ j : Fin c, ∃ v : Fin c → ℝ,
      X.toEuclideanLin (WithLp.toLp 2 v) =
        gramSchmidtNormedCol (X * Matrix.diagonal s * T) j := fun j ↦ by
    refine exists_vec_of_mem_span_matCol X (span_scaled_perm_le_span_matCol X s τ ?_)
    rw [gramSchmidtNormedCol_def, InnerProductSpace.gramSchmidtNormed]
    exact Submodule.smul_mem _ _ (Submodule.span_mono (Set.image_subset_range _ _)
      (InnerProductSpace.gramSchmidt_mem_span (𝕜 := ℝ) (matCol _) (le_refl j)))
  choose v hv using hφ_mem
  let w : (Fin c → ℝ) → Fin c → ℝ := fun ω k ↦ s k * (z₀ k : ℝ) + ∑ j : Fin c, ω j * v j k
  have hw : ∀ ω : Fin c → ℝ,
      X.toEuclideanLin (WithLp.toLp 2 (w ω)) =
        X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * (z₀ j : ℝ))) +
          ∑ j : Fin c, ω j • gramSchmidtNormedCol (X * Matrix.diagonal s * T) j := fun ω ↦ by
    have hlp : WithLp.toLp 2 (w ω) =
        WithLp.toLp 2 (fun k ↦ s k * (z₀ k : ℝ)) + ∑ j : Fin c, ω j • WithLp.toLp 2 (v j) := by
      ext k
      have hsum_eval : (∑ j : Fin c, ω j • WithLp.toLp 2 (v j)) k = ∑ j : Fin c, ω j * v j k := by
        simp [Finset.sum_apply]
      rw [PiLp.add_apply, hsum_eval]
    rw [hlp, map_add, map_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hv j]
  have hunif := isUniform_eval_hypercuboidUniformMeasure ha
  refine ⟨isProbabilityMeasure_hypercuboidUniformMeasure ha, hunif,
    iIndepFun_eval_hypercuboidUniformMeasure ha, w, hw, ?_⟩
  exact (babai_expected_l2QuantErrorSq_uniform_hypercuboid hX hs τ z₀
    (fun j ω ↦ ω j) hunif w hw).2.1

end UniformHyperCuboidExpectation

/-! ### Part 4: Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete `2 × 2` non-orthogonal full-rank witness simultaneously verifying the absolute GPTQ
error bound, tightness of the absolute bound, the relative GPTQ error bound, and the `1 / 12`
uniform hyper-cuboid expectation identity. -/
theorem errorBounds_witness_fin_two :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let s : Fin 2 → ℝ := ![2, 3]
    let w₀ : Fin 2 → ℝ := ![1 / 3, -3 / 4]
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ w₀ j
    let S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ s j
    let σ : Equiv.Perm (Fin 2) := 1
    let τ : Equiv.Perm (Fin 2) := Fin.revPerm * σ
    let T := τ.permMatrix ℝ
    let a : Fin 2 → ℝ := fun j ↦
      (1 / 2 : ℝ) * ‖gramSchmidtUnnormCol (X * Matrix.diagonal s * T) j‖
    let P := hypercuboidUniformMeasure a
    ⟪matCol X 0, matCol X 1⟫_ℝ ≠ 0 ∧
    (∃ hX : LinearIndependent ℝ (matCol X),
      let hHT := posDef_perm_hessian hX τ
      let z_col := fun j ↦ (gptqUndampedAlg X W S σ hX round).1 j 0
      l2QuantErrorSq X s w₀ z_col ≤
        (1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag hHT *ᵥ (T⁻¹ *ᵥ s))) ∧
      (∃ w_tight : Fin 2 → ℝ,
        l2QuantErrorSq X s w_tight
          (fun j ↦ (gptqUndampedAlg X (Matrix.of fun k (_ : Fin 1) ↦ w_tight k) S σ hX round).1
            j 0) =
          (1 / 4 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag hHT *ᵥ (T⁻¹ *ᵥ s)))) ∧
      l2QuantErrorSq X s w₀ z_col ≤
        gptqRelFactor hHT τ s ^ 2 * l2QuantOptimalSq X s w₀ Set.univ ∧
      IsProbabilityMeasure P ∧
      ∃ w_rand : (Fin 2 → ℝ) → Fin 2 → ℝ,
        ∫ ω, l2QuantErrorSq X s (w_rand ω)
            (babaiNearestPlane (X * Matrix.diagonal s) (τ.permMatrix ℤ) round
              (X.toEuclideanLin (WithLp.toLp 2 (w_rand ω)))) ∂P =
          (1 / 12 : ℝ) * ((T⁻¹ *ᵥ s) ⬝ᵥ (LDL.diag hHT *ᵥ (T⁻¹ *ᵥ s)))) := by
  intro X s w₀ W S σ τ T a P
  have hnonorth : ⟪matCol X 0, matCol X 1⟫_ℝ ≠ 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [X, matCol_def, dotProduct, Fin.sum_univ_two]
  have hX : LinearIndependent ℝ (matCol X) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 + g 1 = 0 := by
      simpa [Fin.sum_univ_two, X, matCol_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have h1 : g 1 = 0 := by
      simpa [Fin.sum_univ_two, X, matCol_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    intro j; fin_cases j
    · change g 0 = 0; linarith
    · change g 1 = 0; exact h1
  have hs : ∀ j : Fin 2, s j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [s]
  have hScol : ∀ j : Fin 2, S j 0 ≠ 0 := fun j ↦ hs j
  obtain ⟨w_tight, _, _, htight_gptq⟩ := gptq_abs_error_bound_tight hX hs σ
  obtain ⟨hprob, _, _, w_rand, _, hexp⟩ :=
    exists_random_weight_hypercuboidUniformMeasure hX hs τ 0
  refine ⟨hnonorth, hX, gptq_abs_error_bound hX W S σ 0 hScol, ⟨w_tight, htight_gptq⟩,
    gptq_rel_error_optimalSq hX W S σ 0 hScol, hprob, w_rand, hexp⟩

end NonVacuityWitness

end Papers.arxiv_2507_18553
