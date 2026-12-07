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

public import Papers.arxiv_2507_18553.Defs
public import Mathlib.Data.Nat.Log

import Papers.arxiv_2507_18553.GPTQEquivalence
import Mathlib.Order.Lattice.Nat
import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
import TauCeti.Analysis.Matrix.LDL

/-!
# Overflow-Tolerant Quantization Guarantees: SSQR, HPTQ, and HRTN

This module formalizes the overflow-tolerant post-training quantization schemes and their
no-clipping error guarantees from `arXiv:2507.18553v4` (*"The Geometry of LLM Quantization: GPTQ
as Babai's Nearest Plane Algorithm"*). All results are proved under standard Lean axioms.

## Main declarations

- `ssqrInnerOriginal_dequant_eq`, `ssqrInnerAlg_dequant_eq`, `ssqrInnerAlg_intW_mem_grid`,
  `gptqAlg_intW_mem_grid`: exact sparse-plus-quantized weight decomposition
  `Q j col = Z j col * S j col + Xi j col` and low-bitwidth integer grid membership.
- `ssqrInnerOriginal_eq_gptqOriginal_of_no_overflow`, `ssqrInnerAlg_eq_gptqAlg_of_eq`:
  exact reduction of SSQR to standard GPTQ with zero sparse outliers whenever no overflow occurs.
- `ssqrInnerStep_outlier_of_ne_round`, `ssqrInnerStep_inlier_of_eq_round`,
  `ssqrInnerStep_abs_eps_bound`, `ssqrInnerStep_eps_bound`: step-level overflow cancellation
  on outlier coordinates and uniform `(1 / 4) * S^2` step-error bound across all coordinates.
- `runSSQRForward_dequant_of_le`, `runSSQRForward_res_eq_sub_lowerInv_mul`,
  `ssqrInner_stepError_eq_lowerInv_mul`, `ssqrInnerAlg_damped_error_bound`,
  `ssqrInnerAlg_error_bound`: global layer-wise quadratic error guarantee for `ssqrInnerAlg`
  under arbitrary clipped rounding `rndClip`, matching the unclipped GPTQ Hessian `LDL` bound.
- `outlierColCount`, `SSQRBracket`, `ssqrOuterStep`, `ssqrOuterLoop`, `ssqrAlg`,
  `ssqrOuterLoop_bracket_bounds`, `ssqrAlg_dequant_eq`, `ssqrAlg_intW_mem_grid`,
  `ssqrAlg_damped_error_bound`, `ssqrAlg_error_bound`: outer per-channel scale-bisection SSQR
  algorithm, strict-positivity bracket invariants on `[0, 2]`, and global Hessian `LDL` error
  bounds.
- `matInfNorm`, `symbolSupport`, `IsPrefixCodeLengths`, `minPrefixCodeBits`,
  `avgHuffmanBitwidth`, `exists_optimal_prefixCodeLengths`, `avgHuffmanBitwidth_bounds`:
  entrywise infinity norm and canonical Kraft/Huffman optimal binary prefix-code average
  bitwidth with fixed-length `Nat.clog` upper bound.
- `hptqQuantize`, `hrtnQuantize`, `hptqQuantize_dequant_eq`, `hptqQuantize_error_bound`,
  `hrtnQuantize_abs_error_le`, `hptqOuterStep`, `hptqOuterLoop`, `hptqAlg`, `hrtnOuterStep`,
  `hrtnOuterLoop`, `hrtnAlg`, `hptqOuterLoop_bracket_bounds`, `hrtnOuterLoop_bracket_bounds`,
  `hptqAlg_dequant_eq`, `hptqAlg_error_bound`, `hrtnAlg_abs_error_le`: uniform-scale HPTQ and
  HRTN kernels, entropy-guided scale-bisection outer loops on `[0, matInfNorm W]`, and global
  trace / entrywise error guarantees.
- `clipRound`, `clipRound_mem_Icc`, `exists_clipped_gptq_violation_ssqr_guarantee`: clipped
  integer rounding onto `[lo, hi]` and concrete `2 × 1` INT2 outlier separation where clipped
  GPTQ violates the `(1 / 4)` bound while SSQR preserves both grid membership and the bound.

## Source correspondence

- `main.tex` (`arXiv:2507.18553v4`): Section 5 (`sec:experiments`)
  and Appendix E.1 (`sec:app_experiments_algo`: `alg:ssqr`, `alg:ssqr_inner`, `alg:hptq`,
  `alg:hrtn`).
-/

public section

namespace Papers.arxiv_2507_18553

open Matrix

private lemma permMatrix_apply_eq {c : ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin c)) (i j : Fin c) :
    σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma permMatrix_mul_apply {c r : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin c)) (M : Matrix (Fin c) (Fin r) R) (a : Fin c) (b : Fin r) :
    (σ.permMatrix R * M) a b = M (σ a) b := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (σ a) fun k hk ↦ by
    rw [permMatrix_apply_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), zero_mul]]
  rw [permMatrix_apply_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]

private lemma permMatrix_mulVec_apply {c : ℕ} (σ : Equiv.Perm (Fin c)) (v : Fin c → ℝ)
    (a : Fin c) : (σ.permMatrix ℝ *ᵥ v) a = v (σ a) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (σ a) fun k hk ↦ by
    rw [permMatrix_apply_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), zero_mul]]
  rw [permMatrix_apply_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]

private lemma permMatrix_transpose_mul_apply {c r : ℕ} (σ : Equiv.Perm (Fin c))
    (M : Matrix (Fin c) (Fin r) ℝ) (a : Fin c) (b : Fin r) :
    ((σ.permMatrix ℝ)ᵀ * M) a b = M (σ⁻¹ a) b := by
  rw [Matrix.transpose_permMatrix, permMatrix_mul_apply]

private lemma permMatrix_inv_mulVec_apply {c : ℕ} (σ : Equiv.Perm (Fin c)) (v : Fin c → ℝ)
    (a : Fin c) : ((σ.permMatrix ℝ)⁻¹ *ᵥ v) a = v (σ⁻¹ a) := by
  have hinv : (σ.permMatrix ℝ)⁻¹ = (σ.permMatrix ℝ)ᵀ := Matrix.inv_eq_right_inv (by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one])
  rw [hinv, Matrix.transpose_permMatrix, permMatrix_mulVec_apply]

private lemma ldl_lowerInv_mul_lower {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    LDL.lowerInv hM * LDL.lower hM = 1 := by
  rw [LDL.lower, Matrix.mul_inv_eq_iff_eq_mul_of_invertible, Matrix.one_mul]

private lemma ldl_lower_mul_lowerInv {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    LDL.lower hM * LDL.lowerInv hM = 1 := by
  have hL : (LDL.lower hM).IsUnitLowerTriangular := (Matrix.isUnitLowerTriangular_def _).mpr
    ⟨LDL.isLowerTriangular_lower hM, LDL.lower_apply_diag hM⟩
  rw [(Matrix.inv_eq_left_inv (ldl_lowerInv_mul_lower hM)).symm]; exact hL.mul_inv

private lemma ldl_diag_eq_diagonal {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    LDL.diag hM = Matrix.diagonal (LDL.diagEntries hM) := rfl

private lemma inv_eq_lowerInv_transpose_mul_diagInv_mul {c : ℕ}
    {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    M⁻¹ = (LDL.lowerInv hM)ᵀ * Matrix.diagonal (fun j ↦ (LDL.diagEntries hM j)⁻¹) *
      LDL.lowerInv hM := by
  set K := (LDL.lowerInv hM)ᵀ * Matrix.diagonal (fun j ↦ (LDL.diagEntries hM j)⁻¹) *
    LDL.lowerInv hM
  have hD : Matrix.diagonal (fun j ↦ (LDL.diagEntries hM j)⁻¹) * LDL.diag hM = 1 := by
    rw [ldl_diag_eq_diagonal, Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (ne_of_gt (LDL.diagEntries_pos hM i))]
    · simp [hij]
  have hconj := LDL.lower_conj_diag hM
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hconj
  refine Matrix.inv_eq_left_inv ?_
  calc K * M = K * (LDL.lower hM * LDL.diag hM * (LDL.lower hM)ᵀ) := congrArg (K * ·) hconj.symm
    _ = (LDL.lowerInv hM)ᵀ * Matrix.diagonal (fun j ↦ (LDL.diagEntries hM j)⁻¹) *
          (LDL.lowerInv hM * LDL.lower hM) * LDL.diag hM * (LDL.lower hM)ᵀ := by
        simp only [K, Matrix.mul_assoc]
    _ = (LDL.lowerInv hM)ᵀ * (Matrix.diagonal (fun j ↦ (LDL.diagEntries hM j)⁻¹) * LDL.diag hM) *
          (LDL.lower hM)ᵀ := by
        rw [ldl_lowerInv_mul_lower hM, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = (LDL.lower hM * LDL.lowerInv hM)ᵀ := by rw [hD, Matrix.mul_one, Matrix.transpose_mul]
    _ = 1 := by rw [ldl_lower_mul_lowerInv hM, Matrix.transpose_one]

private lemma posDef_quadForm_eq_sum_ldl_inv {c : ℕ}
    {H : Matrix (Fin c) (Fin c) ℝ} (hH : H.PosDef) (v : Fin c → ℝ) :
    v ⬝ᵥ (H *ᵥ v) =
      ∑ j : Fin c, (LDL.diagEntries hH.inv j)⁻¹ * (LDL.lowerInv hH.inv *ᵥ v) j ^ 2 := by
  have hHdet : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hHeq : H = (LDL.lowerInv hH.inv)ᵀ *
      Matrix.diagonal (fun j ↦ (LDL.diagEntries hH.inv j)⁻¹) * LDL.lowerInv hH.inv :=
    (Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv H hHdet)).symm.trans
      (inv_eq_lowerInv_transpose_mul_diagInv_mul hH.inv)
  conv_lhs => rw [hHeq]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma damped_quadForm_eq {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (damp : ℝ) (v : Fin c → ℝ) :
    ‖X.toEuclideanLin (WithLp.toLp 2 v)‖ ^ 2 + damp * ∑ j : Fin c, (v j) ^ 2 =
      v ⬝ᵥ (dampedHessian X damp *ᵥ v) := by
  rw [Matrix.toLpLin_apply 2 2 X (WithLp.toLp 2 v), EuclideanSpace.norm_sq_eq]
  have hnorm : ∑ i : Fin n, ‖(WithLp.toLp 2 (X *ᵥ v)) i‖ ^ 2 = (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hXtX : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = v ⬝ᵥ ((Xᵀ * X) *ᵥ v) := by
    symm; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hdamp_term : damp * ∑ j : Fin c, (v j) ^ 2 =
      v ⬝ᵥ ((damp • (1 : Matrix (Fin c) (Fin c) ℝ)) *ᵥ v) := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, sq]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hnorm, hXtX, hdamp_term, dampedHessian_def, Matrix.add_mulVec, dotProduct_add]

private lemma ldl_diagEntries_inv_revConj {c : ℕ} {M N : Matrix (Fin c) (Fin c) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hNM : N = revPermMat c * M * revPermMat c) (j : Fin c) :
    (LDL.diagEntries hN.inv j)⁻¹ = LDL.diagEntries hM j.rev := by
  have h1 : N⁻¹.IsSemidefLDLT (LDL.lower hN.inv) (LDL.diagEntries hN.inv) := by
    rw [Matrix.isSemidefLDLT_def]
    have hconj := (LDL.lower_conj_diag hN.inv).symm
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ldl_diag_eq_diagonal] at hconj
    exact ⟨(Matrix.isUnitLowerTriangular_def _).mpr
        ⟨LDL.isLowerTriangular_lower hN.inv, LDL.lower_apply_diag hN.inv⟩,
      fun i ↦ le_of_lt (LDL.diagEntries_pos hN.inv i),
      fun _ k hk ↦ absurd hk (ne_of_gt (LDL.diagEntries_pos hN.inv k)), hconj⟩
  let L₂ := revPermMat c * (LDL.lowerInv hM)ᵀ * revPermMat c
  let d₂ : Fin c → ℝ := fun k ↦ (LDL.diagEntries hM k.rev)⁻¹
  have hNinv : N⁻¹ = revPermMat c * M⁻¹ * revPermMat c := by
    have hMdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
    refine Matrix.inv_eq_left_inv ?_; rw [hNM]
    calc revPermMat c * M⁻¹ * revPermMat c * (revPermMat c * M * revPermMat c)
        = revPermMat c * M⁻¹ * (revPermMat c * revPermMat c) * M * revPermMat c := by
            simp only [Matrix.mul_assoc]
      _ = revPermMat c * (M⁻¹ * M) * revPermMat c := by
            rw [revPermMat_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hMdet, Matrix.mul_one, revPermMat_mul_self]
  have h2 : N⁻¹.IsSemidefLDLT L₂ d₂ := by
    rw [Matrix.isSemidefLDLT_def]
    have hL₂_unit : L₂.IsUnitLowerTriangular := (Matrix.isUnitLowerTriangular_def _).mpr
      ⟨fun a b hab ↦ by dsimp only [L₂]; rw [revPermMat_conj_apply, Matrix.transpose_apply]
                        exact LDL.isLowerTriangular_lowerInv hM (Fin.rev_lt_rev.mpr hab),
       fun a ↦ by dsimp only [L₂]; rw [revPermMat_conj_apply, Matrix.transpose_apply]
                  exact LDL.lowerInv_apply_diag hM a.rev⟩
    have hd₂_pos : ∀ k, 0 < d₂ k := fun k ↦ inv_pos.mpr (LDL.diagEntries_pos hM k.rev)
    refine ⟨hL₂_unit, fun k ↦ le_of_lt (hd₂_pos k),
      fun _ k hk ↦ absurd hk (ne_of_gt (hd₂_pos k)), ?_⟩
    have hdiag : Matrix.diagonal d₂ =
        revPermMat c * Matrix.diagonal (fun k ↦ (LDL.diagEntries hM k)⁻¹) * revPermMat c := by
      ext a b; rw [revPermMat_conj_apply]; simp only [d₂, Matrix.diagonal_apply, Fin.rev_inj]
    have hL₂T : L₂ᵀ = revPermMat c * LDL.lowerInv hM * revPermMat c := by
      simp [L₂, Matrix.transpose_mul, revPermMat_transpose, Matrix.mul_assoc]
    rw [hNinv, inv_eq_lowerInv_transpose_mul_diagInv_mul hM, hdiag, hL₂T]
    calc revPermMat c * ((LDL.lowerInv hM)ᵀ * Matrix.diagonal (fun k ↦ (LDL.diagEntries hM k)⁻¹) *
            LDL.lowerInv hM) * revPermMat c
        = revPermMat c * (LDL.lowerInv hM)ᵀ * (revPermMat c * revPermMat c) *
            Matrix.diagonal (fun k ↦ (LDL.diagEntries hM k)⁻¹) *
            (revPermMat c * revPermMat c) * LDL.lowerInv hM * revPermMat c := by
            simp only [revPermMat_mul_self, Matrix.mul_one, Matrix.mul_assoc]
      _ = L₂ * (revPermMat c * Matrix.diagonal (fun k ↦ (LDL.diagEntries hM k)⁻¹) *
            revPermMat c) * (revPermMat c * LDL.lowerInv hM * revPermMat c) := by
          simp only [L₂, Matrix.mul_assoc]
  rw [congrFun (Matrix.IsSemidefLDLT.unique h1 h2).2 j]; exact inv_inv (LDL.diagEntries hM j.rev)

private lemma ldl_diag_trace_le_trace {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    (LDL.diag hM).trace ≤ M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hconj := congrFun (congrFun (LDL.lower_conj_diag hM) i) i
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, ldl_diag_eq_diagonal] at hconj
  rw [← hconj, ldl_diag_eq_diagonal, Matrix.diagonal_apply_eq, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), LDL.lower_apply_diag hM i, one_mul, mul_one]
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ.erase i) ↦
    show 0 ≤ LDL.lower hM i k * LDL.diagEntries hM k * LDL.lower hM i k by
      nlinarith [sq_nonneg (LDL.lower hM i k), le_of_lt (LDL.diagEntries_pos hM k)]]

/-! ### Part 1: Structural Properties of the SSQR Inner Procedure -/

private lemma ssqrInnerStep_preserve_other {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rndClip rndUnclipped : RoundingFn)
    {i j : Fin c} (hij : i ≠ j) (st : SSQRState c r) (col : Fin r) :
    (ssqrInnerStep L S rndClip rndUnclipped j st).intW i col = st.intW i col ∧
      (ssqrInnerStep L S rndClip rndUnclipped j st).outlier i col = st.outlier i col ∧
      (ssqrInnerStep L S rndClip rndUnclipped j st).dequant i col = st.dequant i col := by
  rw [ssqrInnerStep_def]; simp [hij]

private lemma runSSQRForward_dequant_eq_prefix {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rndClip rndUnclipped : RoundingFn) :
    ∀ (k : ℕ) (hk : k ≤ c) (i : Fin c) (col : Fin r), i.1 < k →
      let out := runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) k hk ⟨W, 0, 0, W⟩
      out.dequant i col = (out.intW i col : ℝ) * S i col + out.outlier i col
  | 0, _, i, _, hi => (Nat.not_lt_zero i.1 hi).elim
  | k + 1, hk, i, col, hi => by
      dsimp only; rw [runSSQRForward_succ]
      by_cases hij : i = ⟨k, hk⟩
      · subst hij; rw [ssqrInnerStep_def]; simp
      · obtain ⟨h1, h2, h3⟩ := ssqrInnerStep_preserve_other L S rndClip rndUnclipped hij _ col
        rw [h1, h2, h3]
        exact runSSQRForward_dequant_eq_prefix L W S rndClip rndUnclipped k (Nat.le_of_lt hk)
          i col (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h ↦ hij (Fin.ext h)))

/-- Exact sparse-plus-quantized decomposition for the unpermuted SSQR inner procedure: every
dequantized entry equals `(Z j col : ℝ) * S j col + Xi j col`. -/
theorem ssqrInnerOriginal_dequant_eq {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) (j : Fin c) (col : Fin r) :
    let out := ssqrInnerOriginal X W S hdamp rndClip rndUnclipped
    out.2.2 j col = (out.1 j col : ℝ) * S j col + out.2.1 j col := by
  rw [ssqrInnerOriginal_def]
  exact runSSQRForward_dequant_eq_prefix _ W S rndClip rndUnclipped c le_rfl j col j.isLt

/-- Exact sparse-plus-quantized weight representation for `ssqrInnerAlg`: for every row `j` and
column `col`, `Q j col = (Z j col : ℝ) * S j col + Xi j col`. -/
theorem ssqrInnerAlg_dequant_eq {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) (j : Fin c) (col : Fin r) :
    let out := ssqrInnerAlg X W S σ hdamp rndClip rndUnclipped
    out.2.2 j col = (out.1 j col : ℝ) * S j col + out.2.1 j col := by
  dsimp only; rw [ssqrInnerAlg_def]; dsimp only
  have hσ : σ⁻¹ (σ j) = j := σ.symm_apply_apply j
  rw [permMatrix_mul_apply, permMatrix_mul_apply, permMatrix_mul_apply,
    ssqrInnerOriginal_dequant_eq, permMatrix_transpose_mul_apply, hσ]

private lemma runSSQRForward_intW_mem_prefix {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {rndClip : RoundingFn} (rndUnclipped : RoundingFn)
    {grid : Set ℤ} (hrnd : ∀ x : ℝ, rndClip x ∈ grid) :
    ∀ (k : ℕ) (hk : k ≤ c) (i : Fin c) (col : Fin r), i.1 < k →
      (runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) k hk ⟨W, 0, 0, W⟩).intW i col ∈
        grid
  | 0, _, i, _, hi => (Nat.not_lt_zero i.1 hi).elim
  | k + 1, hk, i, col, hi => by
      rw [runSSQRForward_succ]
      by_cases hij : i = ⟨k, hk⟩
      · subst hij; rw [ssqrInnerStep_def]; simp [hrnd]
      · rw [(ssqrInnerStep_preserve_other L S rndClip rndUnclipped hij _ col).1]
        exact runSSQRForward_intW_mem_prefix L W S rndUnclipped hrnd k (Nat.le_of_lt hk) i col
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h ↦ hij (Fin.ext h)))

/-- Grid membership for `ssqrInnerAlg`: if `rndClip` maps every real number into `grid`, then
every entry of the integer weight matrix `Z` lies in `grid`. -/
theorem ssqrInnerAlg_intW_mem_grid {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    {rndClip : RoundingFn} (rndUnclipped : RoundingFn) {grid : Set ℤ}
    (hrnd : ∀ x : ℝ, rndClip x ∈ grid) (j : Fin c) (col : Fin r) :
    (ssqrInnerAlg X W S σ hdamp rndClip rndUnclipped).1 j col ∈ grid := by
  rw [ssqrInnerAlg_def]; dsimp only; rw [permMatrix_mul_apply, ssqrInnerOriginal_def]
  exact runSSQRForward_intW_mem_prefix _ _ _ rndUnclipped hrnd c le_rfl (σ j) col (σ j).isLt

private lemma runSSQRForward_eq_runForward_of_no_overflow {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rndClip rndUnclipped : RoundingFn)
    (hno : ∀ (m : Fin c) (col : Fin r),
      let gst := runForward (gptq1Step L S rndClip) m.1 m.isLt.le ⟨W, W, 0⟩
      rndClip (gst.res m col / S m col) = rndUnclipped (gst.res m col / S m col)) :
    ∀ (k : ℕ) (hk : k ≤ c),
      runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) k hk ⟨W, 0, 0, W⟩ =
        let gst := runForward (gptq1Step L S rndClip) k hk ⟨W, W, 0⟩
        ⟨gst.res, gst.intW, 0, gst.dequant⟩
  | 0, _ => by simp
  | k + 1, hk => by
      have ih := runSSQRForward_eq_runForward_of_no_overflow L W S rndClip rndUnclipped hno
        k (Nat.le_of_lt hk)
      rw [runSSQRForward_succ, ih, runForward_succ, ssqrInnerStep_def, gptq1Step_def]; dsimp only
      set gst := runForward (gptq1Step L S rndClip) k (Nat.le_of_lt hk) ⟨W, W, 0⟩
      have hxi : ∀ col : Fin r,
          (if roundVec rndClip (fun b ↦ gst.res ⟨k, hk⟩ b / S ⟨k, hk⟩ b) col ≠
              rndUnclipped (gst.res ⟨k, hk⟩ col / S ⟨k, hk⟩ col) then
            gst.res ⟨k, hk⟩ col -
              (roundVec rndClip (fun b ↦ gst.res ⟨k, hk⟩ b / S ⟨k, hk⟩ b) col : ℝ) *
                S ⟨k, hk⟩ col
          else 0) = 0 := fun col ↦ by
        have hj := hno ⟨k, hk⟩ col; dsimp only at hj; rw [roundVec_apply]
        exact ite_eq_right_iff.mpr fun hne ↦ absurd hj hne
      have hset0 : setRow (0 : Matrix (Fin c) (Fin r) ℝ) ⟨k, hk⟩ (fun _ ↦ 0) = 0 := by
        ext a b; simp [setRow_apply]
      simp only [hxi, add_zero, hset0]

/-- General no-overflow reduction: whenever no step's pre-rounding ratio overflows relative to
`rndUnclipped`, `ssqrInnerOriginal` produces `Xi = 0` and coincides with `gptqOriginal`. -/
theorem ssqrInnerOriginal_eq_gptqOriginal_of_no_overflow {n c r : ℕ}
    (X : Matrix (Fin n) (Fin c) ℝ) (W S : Matrix (Fin c) (Fin r) ℝ)
    {damp : ℝ} (hdamp : 0 < damp) (rndClip rndUnclipped : RoundingFn)
    (hno : ∀ (m : Fin c) (col : Fin r),
      let L := LDL.lower (posDef_dampedHessian X hdamp).inv
      let gst := runForward (gptq1Step L S rndClip) m.1 m.isLt.le ⟨W, W, 0⟩
      rndClip (gst.res m col / S m col) = rndUnclipped (gst.res m col / S m col)) :
    ssqrInnerOriginal X W S hdamp rndClip rndUnclipped =
      ((gptqOriginal X W S hdamp rndClip).1, 0, (gptqOriginal X W S hdamp rndClip).2) := by
  rw [ssqrInnerOriginal_def, gptqOriginal_def]; dsimp only
  rw [runSSQRForward_eq_runForward_of_no_overflow _ W S rndClip rndUnclipped hno c le_rfl]

/-- When `rndClip` and `rndUnclipped` coincide, no coordinate ever overflows, so `ssqrInnerAlg`
returns zero outlier matrix `Xi = 0` and reduces identically to `gptqAlg`. -/
theorem ssqrInnerAlg_eq_gptqAlg_of_eq {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rnd : RoundingFn) :
    ssqrInnerAlg X W S σ hdamp rnd rnd =
      ((gptqAlg X W S σ hdamp rnd).1, 0, (gptqAlg X W S σ hdamp rnd).2) := by
  rw [ssqrInnerAlg_def, gptqAlg_def]; dsimp only
  rw [ssqrInnerOriginal_eq_gptqOriginal_of_no_overflow _ _ _ hdamp rnd rnd
    (fun _ _ ↦ rfl), Matrix.mul_zero]

/-- Grid membership for `gptqAlg`: if `rnd` maps into `grid`, every quantized integer entry of
`gptqAlg` belongs to `grid`. -/
theorem gptqAlg_intW_mem_grid {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    {rnd : RoundingFn} {grid : Set ℤ} (hrnd : ∀ x : ℝ, rnd x ∈ grid)
    (j : Fin c) (col : Fin r) :
    (gptqAlg X W S σ hdamp rnd).1 j col ∈ grid := by
  rw [← congrArg Prod.fst (ssqrInnerAlg_eq_gptqAlg_of_eq X W S σ hdamp rnd)]
  exact ssqrInnerAlg_intW_mem_grid X W S σ hdamp rnd hrnd j col

/-- Overflow cancellation at step `j`: on any outlier coordinate where `rndClip` differs from
unclipped `round`, `ssqrInnerStep` records the exact residual discrepancy in `outlier`, so
`dequant j col = st.res j col` and the step quantization error vanishes identically. -/
theorem ssqrInnerStep_outlier_of_ne_round {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rndClip : RoundingFn) (j : Fin c) (col : Fin r)
    (st : SSQRState c r)
    (hover : rndClip (st.res j col / S j col) ≠ round (st.res j col / S j col)) :
    let st' := ssqrInnerStep L S rndClip round j st
    st'.outlier j col = st.res j col - (st'.intW j col : ℝ) * S j col ∧
      st'.dequant j col = st.res j col ∧ st'.dequant j col - st.res j col = 0 := by
  dsimp only; rw [ssqrInnerStep_def]
  simp only [setRow_apply, Matrix.of_apply, roundVec_apply, ↓reduceIte, ne_eq, hover,
    not_false_eq_true]
  exact ⟨trivial, by ring, by ring⟩

/-- Inlier behavior at step `j`: on any coordinate where `rndClip` agrees with unclipped `round`
and `S j col ≠ 0`, the sparse outlier entry is `0` and the absolute step error is at most
`(1 / 2) * |S j col|`. -/
theorem ssqrInnerStep_inlier_of_eq_round {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rndClip : RoundingFn) (j : Fin c) (col : Fin r)
    (st : SSQRState c r)
    (hin : rndClip (st.res j col / S j col) = round (st.res j col / S j col))
    (hS : S j col ≠ 0) :
    let st' := ssqrInnerStep L S rndClip round j st
    st'.outlier j col = 0 ∧ |st'.dequant j col - st.res j col| ≤ (1 / 2 : ℝ) * |S j col| := by
  dsimp only; rw [ssqrInnerStep_def]
  simp only [setRow_apply, roundVec_apply, ↓reduceIte, hin, ne_eq, not_true_eq_false, add_zero]
  refine ⟨trivial, ?_⟩
  set ζ := st.res j col / S j col
  have hsub : (round ζ : ℝ) * S j col - st.res j col = (round ζ - ζ) * S j col := by
    rw [(div_mul_cancel₀ (st.res j col) hS).symm]; ring
  rw [hsub, abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (abs_sub_round ζ) (abs_nonneg (S j col))

/-- Uniform absolute step-error bound for `ssqrInnerStep` with `rndUnclipped = round`: for any
clipped rounding `rndClip` and nonzero scale `S j col ≠ 0`,
`|Q' j col - st.res j col| ≤ (1 / 2) * |S j col|`. -/
theorem ssqrInnerStep_abs_eps_bound {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rndClip : RoundingFn) (j : Fin c) (col : Fin r)
    (st : SSQRState c r) (hS : S j col ≠ 0) :
    |(ssqrInnerStep L S rndClip round j st).dequant j col - st.res j col| ≤
      (1 / 2 : ℝ) * |S j col| := by
  by_cases h : rndClip (st.res j col / S j col) = round (st.res j col / S j col)
  · exact (ssqrInnerStep_inlier_of_eq_round L S rndClip j col st h hS).2
  · rw [(ssqrInnerStep_outlier_of_ne_round L S rndClip j col st h).2.2, abs_zero]
    exact mul_nonneg (by norm_num) (abs_nonneg (S j col))

/-- Uniform squared step-error bound for `ssqrInnerStep` with `rndUnclipped = round`: across both
inlier and overflowed coordinates, `(Q' j col - st.res j col) ^ 2 ≤ (1 / 4) * (S j col) ^ 2`
whenever `S j col ≠ 0`. -/
theorem ssqrInnerStep_eps_bound {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rndClip : RoundingFn) (j : Fin c) (col : Fin r)
    (st : SSQRState c r) (hS : S j col ≠ 0) :
    ((ssqrInnerStep L S rndClip round j st).dequant j col - st.res j col) ^ 2 ≤
      (1 / 4 : ℝ) * (S j col) ^ 2 := by
  have habs := ssqrInnerStep_abs_eps_bound L S rndClip j col st hS
  set e := (ssqrInnerStep L S rndClip round j st).dequant j col - st.res j col
  nlinarith [sq_abs e, sq_abs (S j col), abs_nonneg e, abs_nonneg (S j col)]

/-! ### Part 2: Global No-Clipping Error Bound for SSQR -/

/-- Before coordinate `m` is processed (`k ≤ m.1`), row `m` of `dequant` in `runSSQRForward`
remains equal to the initial weight row `W m`. -/
theorem runSSQRForward_dequant_of_le {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rndClip rndUnclipped : RoundingFn) :
    ∀ (k : ℕ) (hk : k ≤ c) (m : Fin c), k ≤ m.1 →
      (runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) k hk ⟨W, 0, 0, W⟩).dequant m = W m
  | 0, _, _, _ => by simp
  | k + 1, hk, m, hkm => by
      rw [runSSQRForward_succ]
      have hne : m ≠ ⟨k, hk⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      ext col; rw [(ssqrInnerStep_preserve_other L S rndClip rndUnclipped hne _ col).2.2]
      exact congrFun (runSSQRForward_dequant_of_le L W S rndClip rndUnclipped
        k (Nat.le_of_lt hk) m (by omega)) col

private lemma runSSQRForward_dequant_freeze {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rndClip rndUnclipped : RoundingFn) :
    ∀ (k : ℕ) (hk : k ≤ c) (m : Fin c), m.1 < k →
      (runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) k hk ⟨W, 0, 0, W⟩).dequant m =
        (runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) (m.1 + 1) m.isLt
          ⟨W, 0, 0, W⟩).dequant m
  | 0, _, m, hm => (Nat.not_lt_zero m.1 hm).elim
  | k + 1, hk, m, hm => by
      by_cases hmk : m.1 = k
      · subst hmk; rfl
      · rw [runSSQRForward_succ]
        have hne : m ≠ ⟨k, hk⟩ := fun h ↦ hmk (congrArg Fin.val h)
        ext col; rw [(ssqrInnerStep_preserve_other L S rndClip rndUnclipped hne _ col).2.2]
        exact congrFun (runSSQRForward_dequant_freeze L W S rndClip rndUnclipped
          k (Nat.le_of_lt hk) m (by omega)) col

private lemma runSSQRForward_res_cumulative {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rndClip rndUnclipped : RoundingFn) :
    ∀ (k : ℕ) (hk : k ≤ c) (a : Fin c) (col : Fin r),
      (runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) k hk ⟨W, 0, 0, W⟩).res a col =
        W a col +
          ∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.1 < k),
            L a m *
              ((runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) (m.1 + 1) m.isLt
                  ⟨W, 0, 0, W⟩).dequant m col -
                (runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) m.1 m.isLt.le
                  ⟨W, 0, 0, W⟩).res m col)
  | 0, _, _, _ => by simp
  | k + 1, hk, a, col => by
      let j : Fin c := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun m : Fin c ↦ m.1 < k + 1) =
          insert j (Finset.univ.filter (fun m : Fin c ↦ m.1 < k)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j]; omega
      rw [hfilt, Finset.sum_insert (by simp [j])]
      have ih :=
        runSSQRForward_res_cumulative L W S rndClip rndUnclipped k (Nat.le_of_lt hk) a col
      have hstep :
          (runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) (k + 1) hk
              ⟨W, 0, 0, W⟩).res a col =
            (runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) k (Nat.le_of_lt hk)
                ⟨W, 0, 0, W⟩).res a col +
              L a j *
                ((runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) (k + 1) hk
                    ⟨W, 0, 0, W⟩).dequant j col -
                  (runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) k (Nat.le_of_lt hk)
                    ⟨W, 0, 0, W⟩).res j col) := by
        rw [runSSQRForward_succ, ssqrInnerStep_def]; simp [j]
      rw [hstep, ih]; ring

/-- Cumulative triangular error identity for `ssqrInnerOriginal`: the step quantization error at
coordinate `j` equals `(LDL.lowerInv hH.inv * (Q - W)) j col`. -/
theorem ssqrInner_stepError_eq_lowerInv_mul {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) (j : Fin c) (col : Fin r) :
    let hHinv := (posDef_dampedHessian X hdamp).inv
    let L := LDL.lower hHinv
    let stj := runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) j.1 j.isLt.le ⟨W, 0, 0, W⟩
    let Q := (ssqrInnerOriginal X W S hdamp rndClip rndUnclipped).2.2
    (ssqrInnerStep L S rndClip rndUnclipped j stj).dequant j col - stj.res j col =
      (LDL.lowerInv hHinv * (Q - W)) j col := by
  intro hHinv L stj Q
  set E : Matrix (Fin c) (Fin r) ℝ := Matrix.of fun m b ↦
    (runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) (m.1 + 1) m.isLt
        ⟨W, 0, 0, W⟩).dequant m b -
      (runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) m.1 m.isLt.le
        ⟨W, 0, 0, W⟩).res m b
  have hLE : L * E = Q - W := by
    ext i b; rw [Matrix.mul_apply, Matrix.sub_apply]
    have hQi : Q i b = (runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) (i.1 + 1) i.isLt
        ⟨W, 0, 0, W⟩).dequant i b := by
      simp only [Q, ssqrInnerOriginal_def]
      exact congrFun
        (runSSQRForward_dequant_freeze L W S rndClip rndUnclipped c le_rfl i i.isLt) b
    have hresi := runSSQRForward_res_cumulative L W S rndClip rndUnclipped i.1 i.isLt.le i b
    have hLii : L i i = 1 := LDL.lower_apply_diag hHinv i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hLii, one_mul]
    have herase : ∑ m ∈ Finset.univ.erase i, L i m * E m b =
        ∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.1 < i.1), L i m * E m b := by
      refine (Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)).symm
      · have hmi : m.1 < i.1 := (Finset.mem_filter.mp hm).2
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; omega, Finset.mem_univ m⟩
      · have hne : m ≠ i := Finset.ne_of_mem_erase hm
        have hnotlt : ¬ m.1 < i.1 :=
          fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
        have hilt : i < m := lt_of_le_of_ne (Fin.le_def.mpr (not_lt.mp hnotlt)) hne.symm
        have hLim : L i m = 0 := LDL.isLowerTriangular_lower hHinv hilt
        rw [hLim, zero_mul]
    rw [herase]; simp only [E, Matrix.of_apply]; linarith
  have hE_eq : E = LDL.lowerInv hHinv * (Q - W) := by
    rw [← hLE, ← Matrix.mul_assoc, ldl_lowerInv_mul_lower hHinv, Matrix.one_mul]
  have hLHS : (ssqrInnerStep L S rndClip rndUnclipped j stj).dequant j col - stj.res j col =
      E j col := by simp only [E, stj, Matrix.of_apply, runSSQRForward_succ]
  rw [hLHS, hE_eq]

/-- Cumulative-error residual identity at active coordinate `j`: immediately prior to quantizing
row `j`, `st_j.res j` agrees with `(W - LDL.lowerInv hH.inv * (st_j.dequant - W)) j`. -/
theorem runSSQRForward_res_eq_sub_lowerInv_mul {n c r : ℕ}
    (X : Matrix (Fin n) (Fin c) ℝ) (W S : Matrix (Fin c) (Fin r) ℝ)
    {damp : ℝ} (hdamp : 0 < damp) (rndClip rndUnclipped : RoundingFn) (j : Fin c) (col : Fin r) :
    let hHinv := (posDef_dampedHessian X hdamp).inv
    let L := LDL.lower hHinv
    let stj := runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) j.1 j.isLt.le ⟨W, 0, 0, W⟩
    stj.res j col = (W - LDL.lowerInv hHinv * (stj.dequant - W)) j col := by
  intro hHinv L stj
  set Q := (ssqrInnerOriginal X W S hdamp rndClip rndUnclipped).2.2
  have hstep := ssqrInner_stepError_eq_lowerInv_mul X W S hdamp rndClip rndUnclipped j col
  dsimp only at hstep
  have hdiff : (LDL.lowerInv hHinv * (Q - W)) j col -
      (LDL.lowerInv hHinv * (stj.dequant - W)) j col =
      (ssqrInnerStep L S rndClip rndUnclipped j stj).dequant j col - W j col := by
    rw [← Matrix.sub_apply, ← Matrix.mul_sub, Matrix.mul_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), LDL.lowerInv_apply_diag hHinv j, one_mul]
    have hQj : Q j col = (ssqrInnerStep L S rndClip rndUnclipped j stj).dequant j col := by
      simpa only [Q, stj, ssqrInnerOriginal_def, runSSQRForward_succ] using
        congrFun (runSSQRForward_dequant_freeze L W S rndClip rndUnclipped c le_rfl j j.isLt) col
    have hstj : stj.dequant j col = W j col := congrFun
      (runSSQRForward_dequant_of_le L W S rndClip rndUnclipped j.1 j.isLt.le j le_rfl) col
    have hdiag : (Q - W - (stj.dequant - W)) j col =
        (ssqrInnerStep L S rndClip rndUnclipped j stj).dequant j col - W j col := by
      simp only [Matrix.sub_apply, hQj, hstj]; ring
    have hrest : ∑ l ∈ Finset.univ.erase j,
        LDL.lowerInv hHinv j l * (Q - W - (stj.dequant - W)) l col = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hne : l ≠ j := Finset.ne_of_mem_erase hl
      by_cases hjl : j < l
      · rw [LDL.isLowerTriangular_lowerInv hHinv hjl, zero_mul]
      · have hlj : l.1 < j.1 := lt_of_le_of_ne (not_lt.mp hjl) (Fin.val_ne_of_ne hne)
        have h1 := congrFun (runSSQRForward_dequant_freeze L W S rndClip rndUnclipped c le_rfl
          l l.isLt) col
        have h2 := congrFun (runSSQRForward_dequant_freeze L W S rndClip rndUnclipped
          j.1 j.isLt.le l hlj) col
        simp only [Q, stj, ssqrInnerOriginal_def, Matrix.sub_apply] at h1 h2 ⊢
        rw [h1, h2]; ring
    rw [hdiag, hrest, add_zero]
  rw [Matrix.sub_apply]
  change stj.res j col = W j col - (LDL.lowerInv hHinv * (stj.dequant - W)) j col
  linarith

/-- Global damped quadratic error bound for `ssqrInnerAlg`: for any clipped rounding function
`rndClip` and nonzero column scales `S · col ≠ 0`, `ssqrInnerAlg` with `rndUnclipped = round`
satisfies the exact unclipped GPTQ Hessian `LDL` upper bound. -/
theorem ssqrInnerAlg_damped_error_bound {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip : RoundingFn) {col : Fin r} (hS : ∀ j : Fin c, S j col ≠ 0) :
    let out := ssqrInnerAlg X W S σ hdamp rndClip round
    let T := (Fin.revPerm * σ).permMatrix ℝ
    let hHT_damp := posDef_dampedHessian (X * T) hdamp
    ‖X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ out.2.2 j col - W j col))‖ ^ 2 +
        damp * ∑ j : Fin c, (out.2.2 j col - W j col) ^ 2 ≤
      (1 / 4 : ℝ) *
        ((T⁻¹ *ᵥ fun j ↦ S j col) ⬝ᵥ (LDL.diag hHT_damp *ᵥ (T⁻¹ *ᵥ fun j ↦ S j col))) := by
  intro out T hHT_damp
  set P := σ.permMatrix ℝ
  set W₀ := Pᵀ * W
  set S₀ := Pᵀ * S
  set Q₀ := (ssqrInnerOriginal (X * P) W₀ S₀ hdamp rndClip round).2.2
  set v := fun j : Fin c ↦ out.2.2 j col - W j col
  set v₀ := fun j : Fin c ↦ Q₀ j col - W₀ j col
  have hv : v = P *ᵥ v₀ := by
    ext j
    have hσ : σ⁻¹ (σ j) = j := σ.symm_apply_apply j
    have hQ : out.2.2 j col = Q₀ (σ j) col := by
      simp only [out, ssqrInnerAlg_def, P, W₀, S₀, Q₀, permMatrix_mul_apply]
    have hW : W j col = W₀ (σ j) col := by
      simp only [W₀, P, permMatrix_transpose_mul_apply, hσ]
    simp only [v, v₀, P, permMatrix_mulVec_apply, hQ, hW]
  have hquad_perm : v ⬝ᵥ (dampedHessian X damp *ᵥ v) =
      v₀ ⬝ᵥ (dampedHessian (X * P) damp *ᵥ v₀) := by
    symm; rw [hv, dampedHessian_mul_permMatrix X σ damp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  set hHP := posDef_dampedHessian (X * P) hdamp
  have hHP_eq : dampedHessian (X * P) damp =
      revPermMat c * dampedHessian (X * T) damp * revPermMat c := by
    have hT : T = P * revPermMat c := by simp only [T, P, revPermMat_def, Matrix.permMatrix_mul]
    rw [hT, ← Matrix.mul_assoc X, dampedHessian_mul_revPermMat]
    calc
      dampedHessian (X * P) damp
        = (revPermMat c * revPermMat c) * dampedHessian (X * P) damp *
            (revPermMat c * revPermMat c) := by
            rw [revPermMat_mul_self, Matrix.one_mul, Matrix.mul_one]
      _ = revPermMat c * (revPermMat c * dampedHessian (X * P) damp * revPermMat c) *
            revPermMat c := by simp only [Matrix.mul_assoc]
  have hstep_bound : ∀ j : Fin c,
      (LDL.lowerInv hHP.inv *ᵥ v₀) j ^ 2 ≤ (1 / 4 : ℝ) * (S₀ j col) ^ 2 := fun j ↦ by
    have hmv : (LDL.lowerInv hHP.inv *ᵥ v₀) j = (LDL.lowerInv hHP.inv * (Q₀ - W₀)) j col := by
      simp only [v₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply]
    rw [hmv, ← ssqrInner_stepError_eq_lowerInv_mul (X * P) W₀ S₀ hdamp rndClip round j col]
    refine ssqrInnerStep_eps_bound _ S₀ rndClip j col _ ?_
    simp only [S₀, P, permMatrix_transpose_mul_apply]; exact hS (σ⁻¹ j)
  have hsum_le : v₀ ⬝ᵥ (dampedHessian (X * P) damp *ᵥ v₀) ≤
      ∑ j : Fin c, LDL.diagEntries hHT_damp j.rev * ((1 / 4 : ℝ) * (S₀ j col) ^ 2) := by
    rw [posDef_quadForm_eq_sum_ldl_inv hHP v₀]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [ldl_diagEntries_inv_revConj hHT_damp hHP hHP_eq j]
    exact mul_le_mul_of_nonneg_left (hstep_bound j)
      (le_of_lt (LDL.diagEntries_pos hHT_damp j.rev))
  have hRHS : ∑ j : Fin c, LDL.diagEntries hHT_damp j.rev * ((1 / 4 : ℝ) * (S₀ j col) ^ 2) =
      (1 / 4 : ℝ) *
        ((T⁻¹ *ᵥ fun j ↦ S j col) ⬝ᵥ (LDL.diag hHT_damp *ᵥ (T⁻¹ *ᵥ fun j ↦ S j col))) := by
    have hTinv : ∀ k : Fin c, (T⁻¹ *ᵥ fun j ↦ S j col) k = S₀ k.rev col := fun k ↦ by
      simp only [T, S₀, P, permMatrix_inv_mulVec_apply, permMatrix_transpose_mul_apply]; rfl
    rw [ldl_diag_eq_diagonal]
    simp only [dotProduct, Matrix.mulVec_diagonal, hTinv, Finset.mul_sum]
    rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin c))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrev : (Fin.revPerm : Equiv.Perm (Fin c)) j = j.rev := rfl
    rw [hrev, Fin.rev_rev]; ring
  rw [damped_quadForm_eq X damp v, hquad_perm, ← hRHS]; exact hsum_le

/-- Global layer-wise L2 quantization error bound for `ssqrInnerAlg`: for any clipped rounding
`rndClip` and nonzero scales `S · col ≠ 0`, the sparse-plus-quantized representation
`Z j col * S j col + Xi j col` satisfies the `(1 / 4)` Hessian `LDL` bound without clipping
loss. -/
theorem ssqrInnerAlg_error_bound {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip : RoundingFn) {col : Fin r} (hS : ∀ j : Fin c, S j col ≠ 0) :
    let out := ssqrInnerAlg X W S σ hdamp rndClip round
    let T := (Fin.revPerm * σ).permMatrix ℝ
    let hHT_damp := posDef_dampedHessian (X * T) hdamp
    ‖X.toEuclideanLin (WithLp.toLp 2
        (fun j ↦ ((out.1 j col : ℝ) * S j col + out.2.1 j col) - W j col))‖ ^ 2 ≤
      (1 / 4 : ℝ) *
        ((T⁻¹ *ᵥ fun j ↦ S j col) ⬝ᵥ (LDL.diag hHT_damp *ᵥ (T⁻¹ *ᵥ fun j ↦ S j col))) := by
  intro out T hHT_damp
  have hdamped := ssqrInnerAlg_damped_error_bound X W S σ hdamp rndClip hS
  dsimp only at hdamped
  have hdeq : (fun j ↦ ((out.1 j col : ℝ) * S j col + out.2.1 j col) - W j col) =
      (fun j ↦ out.2.2 j col - W j col) := by ext j; rw [ssqrInnerAlg_dequant_eq]
  rw [hdeq]
  linarith [mul_nonneg (le_of_lt hdamp)
    (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (out.2.2 j col - W j col))]

/-! ### Part 3: Outer SSQR Scale-Adjustment Loop and Error Guarantee -/

section OuterSSQR

private lemma halve_iter_bounds {α : Type*} (step : α → α) (lo hi : α → ℝ)
    (hstep : ∀ x, (lo (step x) = lo x ∧ hi (step x) = (lo x + hi x) / 2) ∨
      (lo (step x) = (lo x + hi x) / 2 ∧ hi (step x) = hi x))
    (k : ℕ) {x₀ : α} (hle : lo x₀ ≤ hi x₀) :
    let xk := step^[k] x₀
    let mk := (lo xk + hi xk) / 2
    hi xk - lo xk = (hi x₀ - lo x₀) / (2 : ℝ) ^ k ∧
      lo x₀ ≤ lo xk ∧ lo xk ≤ hi xk ∧ hi xk ≤ hi x₀ ∧
      lo x₀ + (hi x₀ - lo x₀) / (2 : ℝ) ^ (k + 1) ≤ mk ∧
      mk ≤ hi x₀ - (hi x₀ - lo x₀) / (2 : ℝ) ^ (k + 1) := by
  have hmain : ∀ m : ℕ, hi (step^[m] x₀) - lo (step^[m] x₀) = (hi x₀ - lo x₀) / (2 : ℝ) ^ m ∧
      lo x₀ ≤ lo (step^[m] x₀) ∧ lo (step^[m] x₀) ≤ hi (step^[m] x₀) ∧
      hi (step^[m] x₀) ≤ hi x₀ := fun m ↦ by
    induction m with
    | zero => simp [hle]
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        rcases hstep (step^[m] x₀) with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
        · rw [hlo, hhi]
          exact ⟨by rw [pow_succ, ← div_div, ← ih.1]; ring, by linarith, by linarith, by linarith⟩
  obtain ⟨hw, hlo, hmid_le, hhi⟩ := hmain k
  have hw2 : (hi (step^[k] x₀) - lo (step^[k] x₀)) / 2 =
      (hi x₀ - lo x₀) / (2 : ℝ) ^ (k + 1) := by rw [hw, pow_succ, div_div]
  exact ⟨hw, hlo, hmid_le, hhi, by linarith, by linarith⟩

private lemma halve_iter_midpoint_strict {α : Type*} (step : α → α) (lo hi : α → ℝ)
    (hstep : ∀ x, (lo (step x) = lo x ∧ hi (step x) = (lo x + hi x) / 2) ∨
      (lo (step x) = (lo x + hi x) / 2 ∧ hi (step x) = hi x))
    (k : ℕ) {x₀ : α} (hlo0 : lo x₀ = 0) (hhi_pos : 0 < hi x₀) :
    0 < (lo (step^[k] x₀) + hi (step^[k] x₀)) / 2 ∧
      (lo (step^[k] x₀) + hi (step^[k] x₀)) / 2 < hi x₀ := by
  have hb := halve_iter_bounds step lo hi hstep k (by linarith : lo x₀ ≤ hi x₀)
  dsimp only at hb
  have hpos : 0 < (hi x₀ - lo x₀) / (2 : ℝ) ^ (k + 1) :=
    div_pos (by linarith) (pow_pos zero_lt_two _)
  exact ⟨by linarith [hb.2.2.2.2.1], by linarith [hb.2.2.2.2.2]⟩

/-- Number of nonzero outlier entries `‖Ξ[:, col]‖_0` in output channel `col` of `Xi`. -/
noncomputable def outlierColCount {c r : ℕ} (Xi : Matrix (Fin c) (Fin r) ℝ) (col : Fin r) : ℕ :=
  (@Finset.filter (Fin c) (fun j : Fin c ↦ Xi j col ≠ 0) (Classical.decPred _) Finset.univ).card

theorem outlierColCount_def {c r : ℕ} (Xi : Matrix (Fin c) (Fin r) ℝ) :
    outlierColCount Xi = fun col ↦
      (@Finset.filter (Fin c) (fun j : Fin c ↦ Xi j col ≠ 0) (Classical.decPred _)
        Finset.univ).card := by
  rfl

@[simp, grind =]
theorem outlierColCount_apply {c r : ℕ} (Xi : Matrix (Fin c) (Fin r) ℝ) (col : Fin r) :
    outlierColCount Xi col =
      (@Finset.filter (Fin c) (fun j : Fin c ↦ Xi j col ≠ 0) (Classical.decPred _)
        Finset.univ).card := by
  rfl

/-- The outlier count in any output channel is at most the input dimension `c`. -/
theorem outlierColCount_le {c r : ℕ} (Xi : Matrix (Fin c) (Fin r) ℝ) (col : Fin r) :
    outlierColCount Xi col ≤ c := by
  rw [outlierColCount_apply]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin c)

/-- Per-output-channel binary search bracket `(sMin, sMax)` for SSQR scale adjustment. -/
abbrev SSQRBracket (r : ℕ) := (Fin r → ℝ) × (Fin r → ℝ)

/-- One outer scale-bisection iteration of SSQR: evaluates channel midpoints `s`, scales `S_mse`
column-wise by `s`, runs `ssqrInnerAlg`, and halves each channel's bracket according to whether
its outlier count is strictly below `ρ * c`. -/
noncomputable def ssqrOuterStep {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S_mse : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) (ρ : ℝ) (bracket : SSQRBracket r) : SSQRBracket r :=
  let s : Fin r → ℝ := fun i ↦ (bracket.1 i + bracket.2 i) / 2
  let S : Matrix (Fin c) (Fin r) ℝ := S_mse * Matrix.diagonal s
  let Xi := (ssqrInnerAlg X W S σ hdamp rndClip rndUnclipped).2.1
  (fun i ↦ @ite _ ((outlierColCount Xi i : ℝ) < ρ * (c : ℝ)) (Classical.propDecidable _)
      (bracket.1 i) (s i),
   fun i ↦ @ite _ ((outlierColCount Xi i : ℝ) < ρ * (c : ℝ)) (Classical.propDecidable _)
      (s i) (bracket.2 i))

theorem ssqrOuterStep_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S_mse : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) (ρ : ℝ) (bracket : SSQRBracket r) :
    ssqrOuterStep X W S_mse σ hdamp rndClip rndUnclipped ρ bracket =
      let s : Fin r → ℝ := fun i ↦ (bracket.1 i + bracket.2 i) / 2
      let S : Matrix (Fin c) (Fin r) ℝ := S_mse * Matrix.diagonal s
      let Xi := (ssqrInnerAlg X W S σ hdamp rndClip rndUnclipped).2.1
      (fun i ↦ @ite _ ((outlierColCount Xi i : ℝ) < ρ * (c : ℝ)) (Classical.propDecidable _)
          (bracket.1 i) (s i),
       fun i ↦ @ite _ ((outlierColCount Xi i : ℝ) < ρ * (c : ℝ)) (Classical.propDecidable _)
          (s i) (bracket.2 i)) := by
  rfl

/-- Iterated `k`-step outer per-channel scale-bisection loop of SSQR. -/
noncomputable def ssqrOuterLoop {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S_mse : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) (ρ : ℝ) : ℕ → SSQRBracket r → SSQRBracket r
  | 0, bracket => bracket
  | k + 1, bracket =>
      ssqrOuterStep X W S_mse σ hdamp rndClip rndUnclipped ρ
        (ssqrOuterLoop X W S_mse σ hdamp rndClip rndUnclipped ρ k bracket)

@[simp, grind =]
theorem ssqrOuterLoop_zero {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S_mse : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) (ρ : ℝ) (bracket : SSQRBracket r) :
    ssqrOuterLoop X W S_mse σ hdamp rndClip rndUnclipped ρ 0 bracket = bracket := by rfl

@[simp, grind =]
theorem ssqrOuterLoop_succ {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S_mse : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) (ρ : ℝ) (k : ℕ) (bracket : SSQRBracket r) :
    ssqrOuterLoop X W S_mse σ hdamp rndClip rndUnclipped ρ (k + 1) bracket =
      ssqrOuterStep X W S_mse σ hdamp rndClip rndUnclipped ρ
        (ssqrOuterLoop X W S_mse σ hdamp rndClip rndUnclipped ρ k bracket) := by rfl

theorem ssqrOuterLoop_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S_mse : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) (ρ : ℝ) (k : ℕ) (bracket : SSQRBracket r) :
    ssqrOuterLoop X W S_mse σ hdamp rndClip rndUnclipped ρ k bracket =
      (ssqrOuterStep X W S_mse σ hdamp rndClip rndUnclipped ρ)^[k] bracket := by
  induction k generalizing bracket with
  | zero => rw [ssqrOuterLoop_zero]; rfl
  | succ k ih => rw [ssqrOuterLoop_succ, Function.iterate_succ_apply', ih]

/-- Full `k`-iteration SSQR algorithm from initial per-channel bracket `(0, fun _ ↦ 2)`,
returning `(Z, S, Xi, Q)`. -/
noncomputable def ssqrAlg {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S_mse : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) (ρ : ℝ) (k : ℕ) :
    Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ ×
      Matrix (Fin c) (Fin r) ℝ × Matrix (Fin c) (Fin r) ℝ :=
  let bracket := ssqrOuterLoop X W S_mse σ hdamp rndClip rndUnclipped ρ k (0, fun _ ↦ 2)
  let s : Fin r → ℝ := fun i ↦ (bracket.1 i + bracket.2 i) / 2
  let S : Matrix (Fin c) (Fin r) ℝ := S_mse * Matrix.diagonal s
  let inner := ssqrInnerAlg X W S σ hdamp rndClip rndUnclipped
  (inner.1, S, inner.2.1, inner.2.2)

theorem ssqrAlg_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S_mse : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) (ρ : ℝ) (k : ℕ) :
    ssqrAlg X W S_mse σ hdamp rndClip rndUnclipped ρ k =
      let bracket := ssqrOuterLoop X W S_mse σ hdamp rndClip rndUnclipped ρ k (0, fun _ ↦ 2)
      let s : Fin r → ℝ := fun i ↦ (bracket.1 i + bracket.2 i) / 2
      let S : Matrix (Fin c) (Fin r) ℝ := S_mse * Matrix.diagonal s
      let inner := ssqrInnerAlg X W S σ hdamp rndClip rndUnclipped
      (inner.1, S, inner.2.1, inner.2.2) := by rfl

/-- Per-channel bracket width and strict-interior midpoint invariants for `ssqrOuterLoop` on
`(0, fun _ ↦ 2)`: `sMax_k col - sMin_k col = 2 / 2 ^ k`, `0 ≤ sMin_k col`, `sMax_k col ≤ 2`, and
`0 < (sMin_k col + sMax_k col) / 2 < 2`. -/
theorem ssqrOuterLoop_bracket_bounds {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S_mse : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) (ρ : ℝ) (k : ℕ) (col : Fin r) :
    let bk := ssqrOuterLoop X W S_mse σ hdamp rndClip rndUnclipped ρ k (0, fun _ ↦ 2)
    bk.2 col - bk.1 col = 2 / (2 : ℝ) ^ k ∧ 0 ≤ bk.1 col ∧ bk.2 col ≤ 2 ∧
      0 < (bk.1 col + bk.2 col) / 2 ∧ (bk.1 col + bk.2 col) / 2 < 2 := by
  classical
  dsimp only; rw [ssqrOuterLoop_def]
  set step := ssqrOuterStep X W S_mse σ hdamp rndClip rndUnclipped ρ
  have hstep : ∀ b : SSQRBracket r,
      ((step b).1 col = b.1 col ∧ (step b).2 col = (b.1 col + b.2 col) / 2) ∨
        ((step b).1 col = (b.1 col + b.2 col) / 2 ∧ (step b).2 col = b.2 col) := fun b ↦ by
    dsimp only [step]; rw [ssqrOuterStep_def]; dsimp only
    split_ifs <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
  have hb := halve_iter_bounds step (fun b ↦ b.1 col) (fun b ↦ b.2 col) hstep k
    (x₀ := ((0 : Fin r → ℝ), fun _ : Fin r ↦ (2 : ℝ))) (by norm_num)
  have hm := halve_iter_midpoint_strict step (fun b ↦ b.1 col) (fun b ↦ b.2 col) hstep k
    (x₀ := ((0 : Fin r → ℝ), fun _ : Fin r ↦ (2 : ℝ))) rfl zero_lt_two
  dsimp only [Pi.zero_apply] at hb hm; rw [sub_zero] at hb
  exact ⟨hb.1, hb.2.1, hb.2.2.2.1, hm.1, hm.2⟩

/-- Exact sparse-plus-quantized decomposition `Q_k j col = Z_k j col * S_k j col + Xi_k j col`
for `ssqrAlg`. -/
theorem ssqrAlg_dequant_eq {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S_mse : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) (ρ : ℝ) (k : ℕ) (j : Fin c) (col : Fin r) :
    let out := ssqrAlg X W S_mse σ hdamp rndClip rndUnclipped ρ k
    out.2.2.2 j col = (out.1 j col : ℝ) * out.2.1 j col + out.2.2.1 j col := by
  dsimp only; rw [ssqrAlg_def]
  exact ssqrInnerAlg_dequant_eq X W _ σ hdamp rndClip rndUnclipped j col

/-- Grid membership for `ssqrAlg`: if `rndClip` maps into `grid`, every quantized integer entry
`Z_k j col` lies in `grid`. -/
theorem ssqrAlg_intW_mem_grid {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S_mse : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    {rndClip : RoundingFn} (rndUnclipped : RoundingFn) (ρ : ℝ) (k : ℕ) {grid : Set ℤ}
    (hrnd : ∀ x : ℝ, rndClip x ∈ grid) (j : Fin c) (col : Fin r) :
    (ssqrAlg X W S_mse σ hdamp rndClip rndUnclipped ρ k).1 j col ∈ grid := by
  rw [ssqrAlg_def]; exact ssqrInnerAlg_intW_mem_grid X W _ σ hdamp rndUnclipped hrnd j col

/-- Global damped quadratic error guarantee for `ssqrAlg` after `k` bisection iterations whenever
`S_mse · col ≠ 0`. -/
theorem ssqrAlg_damped_error_bound {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S_mse : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip : RoundingFn) (ρ : ℝ) (k : ℕ) {col : Fin r} (hS : ∀ j : Fin c, S_mse j col ≠ 0) :
    let out := ssqrAlg X W S_mse σ hdamp rndClip round ρ k
    let T := (Fin.revPerm * σ).permMatrix ℝ
    let hHT_damp := posDef_dampedHessian (X * T) hdamp
    ‖X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ out.2.2.2 j col - W j col))‖ ^ 2 +
        damp * ∑ j : Fin c, (out.2.2.2 j col - W j col) ^ 2 ≤
      (1 / 4 : ℝ) * ((T⁻¹ *ᵥ fun j ↦ out.2.1 j col) ⬝ᵥ
        (LDL.diag hHT_damp *ᵥ (T⁻¹ *ᵥ fun j ↦ out.2.1 j col))) := by
  intro out T hHT_damp
  have hs_pos : 0 < ((ssqrOuterLoop X W S_mse σ hdamp rndClip round ρ k (0, fun _ ↦ 2)).1 col +
      (ssqrOuterLoop X W S_mse σ hdamp rndClip round ρ k (0, fun _ ↦ 2)).2 col) / 2 :=
    (ssqrOuterLoop_bracket_bounds X W S_mse σ hdamp rndClip round ρ k col).2.2.2.1
  have hSk : ∀ j : Fin c, out.2.1 j col ≠ 0 := fun j ↦ by
    simp only [out, ssqrAlg_def, Matrix.mul_diagonal]; exact mul_ne_zero (hS j) (ne_of_gt hs_pos)
  simpa only [out, ssqrAlg_def] using
    ssqrInnerAlg_damped_error_bound X W out.2.1 σ hdamp rndClip hSk

/-- Global layer-wise L2 quantization error guarantee (damped and undamped) for `ssqrAlg` whenever
`S_mse · col ≠ 0`. -/
theorem ssqrAlg_error_bound {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S_mse : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip : RoundingFn) (ρ : ℝ) (k : ℕ) {col : Fin r} (hS : ∀ j : Fin c, S_mse j col ≠ 0) :
    let out := ssqrAlg X W S_mse σ hdamp rndClip round ρ k
    let T := (Fin.revPerm * σ).permMatrix ℝ
    let hHT_damp := posDef_dampedHessian (X * T) hdamp
    (‖X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ out.2.2.2 j col - W j col))‖ ^ 2 +
        damp * ∑ j : Fin c, (out.2.2.2 j col - W j col) ^ 2 ≤
      (1 / 4 : ℝ) * ((T⁻¹ *ᵥ fun j ↦ out.2.1 j col) ⬝ᵥ
        (LDL.diag hHT_damp *ᵥ (T⁻¹ *ᵥ fun j ↦ out.2.1 j col)))) ∧
      ‖X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ out.2.2.2 j col - W j col))‖ ^ 2 ≤
        (1 / 4 : ℝ) * ((T⁻¹ *ᵥ fun j ↦ out.2.1 j col) ⬝ᵥ
          (LDL.diag hHT_damp *ᵥ (T⁻¹ *ᵥ fun j ↦ out.2.1 j col))) := by
  intro out T hHT_damp
  have hdamped := ssqrAlg_damped_error_bound X W S_mse σ hdamp rndClip ρ k hS
  dsimp only at hdamped
  have hnonneg : 0 ≤ damp * ∑ j : Fin c, (out.2.2.2 j col - W j col) ^ 2 :=
    mul_nonneg (le_of_lt hdamp)
      (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (out.2.2.2 j col - W j col))
  exact ⟨hdamped, by linarith⟩

end OuterSSQR

/-! ### Part 4: Kraft/Huffman Average Bitwidth and Outer HPTQ and HRTN Loops -/

/-- Uniform-scale unclipped GPTQ quantization kernel used in Huffman-encoded post-training
quantization, broadcasting a single scalar scale `s` across all entries onto `ℤ`. -/
noncomputable def hptqQuantize {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) (s : ℝ) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) : Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ :=
  gptqAlg X W (Matrix.of fun _ _ ↦ s) σ hdamp round

theorem hptqQuantize_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) (s : ℝ) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) :
    hptqQuantize X W s σ hdamp = gptqAlg X W (Matrix.of fun _ _ ↦ s) σ hdamp round := by rfl

/-- Uniform-scale unclipped round-to-nearest quantization kernel used in Huffman-encoded RTN. -/
noncomputable def hrtnQuantize {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) (s : ℝ) :
    Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ :=
  (Matrix.of fun j i ↦ round (W j i / s), Matrix.of fun j i ↦ s * (round (W j i / s) : ℝ))

theorem hrtnQuantize_def {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) (s : ℝ) :
    hrtnQuantize W s = (Matrix.of fun j i ↦ round (W j i / s),
      Matrix.of fun j i ↦ s * (round (W j i / s) : ℝ)) := by rfl

@[simp, grind =]
theorem hrtnQuantize_fst_apply {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) (s : ℝ)
    (j : Fin c) (col : Fin r) : (hrtnQuantize W s).1 j col = round (W j col / s) := by rfl

@[simp, grind =]
theorem hrtnQuantize_snd_apply {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) (s : ℝ)
    (j : Fin c) (col : Fin r) :
    (hrtnQuantize W s).2 j col = s * (round (W j col / s) : ℝ) := by rfl

/-- Exact scalar-scale weight representation `Q j col = (Z j col : ℝ) * s` for `hptqQuantize`. -/
theorem hptqQuantize_dequant_eq {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) (s : ℝ) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) (j : Fin c) (col : Fin r) :
    (hptqQuantize X W s σ hdamp).2 j col = ((hptqQuantize X W s σ hdamp).1 j col : ℝ) * s := by
  rw [hptqQuantize_def]
  have heq := ssqrInnerAlg_eq_gptqAlg_of_eq X W (Matrix.of fun _ _ ↦ s) σ hdamp round
  have hdeq := ssqrInnerAlg_dequant_eq X W (Matrix.of fun _ _ ↦ s) σ hdamp round round j col
  dsimp only at hdeq; rw [heq] at hdeq; simpa using hdeq

/-- Uniform-scale trace error bound for `hptqQuantize`: for any nonzero scalar scale `s ≠ 0`, the
column-wise L2 quantization squared error is bounded by `(1 / 4) * s ^ 2 * trace(D)`. -/
theorem hptqQuantize_error_bound {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) {s : ℝ} (hs : s ≠ 0) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) (col : Fin r) :
    let T := (Fin.revPerm * σ).permMatrix ℝ
    let hHT_damp := posDef_dampedHessian (X * T) hdamp
    l2QuantErrorSq X (fun _ ↦ s) (fun j ↦ W j col)
        (fun j ↦ (hptqQuantize X W s σ hdamp).1 j col) ≤
      (1 / 4 : ℝ) * s ^ 2 * (LDL.diag hHT_damp).trace := by
  intro T hHT_damp
  set S : Matrix (Fin c) (Fin r) ℝ := Matrix.of fun _ _ ↦ s
  have hbound := ssqrInnerAlg_error_bound X W S σ hdamp round (col := col) (fun _ ↦ hs)
  dsimp only at hbound; rw [ssqrInnerAlg_eq_gptqAlg_of_eq] at hbound
  have hLHS : l2QuantErrorSq X (fun _ ↦ s) (fun j ↦ W j col)
        (fun j ↦ (hptqQuantize X W s σ hdamp).1 j col) =
      ‖X.toEuclideanLin (WithLp.toLp 2
        (fun j ↦ (((gptqAlg X W S σ hdamp round).1 j col : ℝ) * S j col +
          (0 : Matrix (Fin c) (Fin r) ℝ) j col) - W j col))‖ ^ 2 := by
    rw [l2QuantErrorSq_def, hptqQuantize_def]; congr 2; ext j; simp [S, mul_comm]
  have hRHS : (1 / 4 : ℝ) *
        ((T⁻¹ *ᵥ fun j ↦ S j col) ⬝ᵥ (LDL.diag hHT_damp *ᵥ (T⁻¹ *ᵥ fun j ↦ S j col))) =
      (1 / 4 : ℝ) * s ^ 2 * (LDL.diag hHT_damp).trace := by
    have hconst : (T⁻¹ *ᵥ fun j ↦ S j col) = fun _ ↦ s := by
      ext k; simp only [T, S, permMatrix_inv_mulVec_apply, Matrix.of_apply]
    rw [hconst, ldl_diag_eq_diagonal]
    simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.trace, Matrix.diag_apply,
      Matrix.diagonal_apply_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hLHS, ← hRHS]; exact hbound

/-- Entrywise absolute rounding error guarantee for `hrtnQuantize`: for any `s ≠ 0`, every
dequantized weight lies within `|s| / 2` of the original weight. -/
theorem hrtnQuantize_abs_error_le {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ)
    {s : ℝ} (hs : s ≠ 0) (j : Fin c) (col : Fin r) :
    |(hrtnQuantize W s).2 j col - W j col| ≤ |s| / 2 := by
  rw [hrtnQuantize_snd_apply]
  have hsub : s * (round (W j col / s) : ℝ) - W j col =
      s * ((round (W j col / s) : ℝ) - W j col / s) := by rw [mul_sub, mul_div_cancel₀ _ hs]
  rw [hsub, abs_mul, abs_sub_comm]
  linarith [mul_le_mul_of_nonneg_left (abs_sub_round (W j col / s)) (abs_nonneg s)]

section HuffmanOuterLoops

private noncomputable def bisectScaleStep (p : ℝ → Prop) (bracket : ℝ × ℝ) : ℝ × ℝ :=
  let s := (bracket.1 + bracket.2) / 2
  @ite _ (p s) (Classical.propDecidable _) (bracket.1, s) (s, bracket.2)

private noncomputable def bisectScaleLoop (p : ℝ → Prop) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, bracket => bracket
  | k + 1, bracket => bisectScaleStep p (bisectScaleLoop p k bracket)

private lemma bisectScaleLoop_strict_bounds (p : ℝ → Prop) (k : ℕ) {hi₀ : ℝ} (hhi : 0 ≤ hi₀) :
    let bk := bisectScaleLoop p k (0, hi₀)
    bk.2 - bk.1 = hi₀ / (2 : ℝ) ^ k ∧ 0 ≤ bk.1 ∧ bk.2 ≤ hi₀ ∧
      (0 < hi₀ → 0 < (bk.1 + bk.2) / 2 ∧ (bk.1 + bk.2) / 2 < hi₀) := by
  classical
  have hit : ∀ m b, bisectScaleLoop p m b = (bisectScaleStep p)^[m] b := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro b; rw [Function.iterate_succ_apply']; exact congrArg _ (ih b)
  dsimp only; rw [hit]
  have hstep : ∀ b : ℝ × ℝ,
      ((bisectScaleStep p b).1 = b.1 ∧ (bisectScaleStep p b).2 = (b.1 + b.2) / 2) ∨
        ((bisectScaleStep p b).1 = (b.1 + b.2) / 2 ∧ (bisectScaleStep p b).2 = b.2) := fun b ↦ by
    dsimp only [bisectScaleStep]; split_ifs <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
  have hb := halve_iter_bounds (bisectScaleStep p) Prod.fst Prod.snd hstep k (x₀ := (0, hi₀)) hhi
  dsimp only at hb; rw [sub_zero] at hb
  exact ⟨hb.1, hb.2.1, hb.2.2.2.1,
    halve_iter_midpoint_strict (bisectScaleStep p) Prod.fst Prod.snd hstep k (x₀ := (0, hi₀)) rfl⟩

/-- Entrywise `ℓ_∞` norm `‖W‖_∞ = max_{j, col} |W j col|` of a real matrix `W`. -/
noncomputable def matInfNorm {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin c × Fin r)).sup fun p ↦ ‖W p.1 p.2‖₊ : NNReal) : ℝ)

theorem matInfNorm_def {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) :
    matInfNorm W =
      (((Finset.univ : Finset (Fin c × Fin r)).sup fun p ↦ ‖W p.1 p.2‖₊ : NNReal) : ℝ) := by
  rfl

theorem matInfNorm_nonneg {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) : 0 ≤ matInfNorm W := by
  rw [matInfNorm_def]; exact NNReal.coe_nonneg _

theorem abs_entry_le_matInfNorm {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ)
    (j : Fin c) (col : Fin r) : |W j col| ≤ matInfNorm W := by
  rw [matInfNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun p : Fin c × Fin r ↦ ‖W p.1 p.2‖₊) (Finset.mem_univ (j, col)))

@[simp]
theorem matInfNorm_eq_zero_iff {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) :
    matInfNorm W = 0 ↔ W = 0 := by
  refine ⟨fun h0 ↦ Matrix.ext fun j col ↦ ?_, ?_⟩
  · have hle := abs_entry_le_matInfNorm W j col; rw [h0] at hle; exact abs_nonpos_iff.mp hle
  · rintro rfl; rw [matInfNorm_def]; simp

/-- Strict positivity characterization: `0 < matInfNorm W` if and only if `W ≠ 0`. -/
theorem matInfNorm_pos_iff {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) :
    0 < matInfNorm W ↔ W ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (matInfNorm_nonneg W), ne_comm, ne_eq,
    matInfNorm_eq_zero_iff]

/-- Finite alphabet of distinct integer symbols appearing in `Z : Matrix (Fin c) (Fin r) ℤ`. -/
def symbolSupport {c r : ℕ} (Z : Matrix (Fin c) (Fin r) ℤ) : Finset ℤ :=
  (Finset.univ : Finset (Fin c × Fin r)).image (fun p ↦ Z p.1 p.2)

theorem symbolSupport_def {c r : ℕ} (Z : Matrix (Fin c) (Fin r) ℤ) :
    symbolSupport Z = (Finset.univ : Finset (Fin c × Fin r)).image (fun p ↦ Z p.1 p.2) := by
  rfl

theorem mem_symbolSupport {c r : ℕ} (Z : Matrix (Fin c) (Fin r) ℤ) (j : Fin c) (col : Fin r) :
    Z j col ∈ symbolSupport Z :=
  Finset.mem_image.mpr ⟨(j, col), Finset.mem_univ _, rfl⟩

/-- Kraft inequality characterization of positive codeword length functions `ℓ : ℤ → ℕ` for
binary prefix-free codes on a finite integer alphabet `A`. -/
def IsPrefixCodeLengths (A : Finset ℤ) (ℓ : ℤ → ℕ) : Prop :=
  (∀ z ∈ A, 1 ≤ ℓ z) ∧ ∑ z ∈ A, (1 / 2 : ℝ) ^ (ℓ z) ≤ 1

theorem isPrefixCodeLengths_def (A : Finset ℤ) (ℓ : ℤ → ℕ) :
    IsPrefixCodeLengths A ℓ = ((∀ z ∈ A, 1 ≤ ℓ z) ∧ ∑ z ∈ A, (1 / 2 : ℝ) ^ (ℓ z) ≤ 1) := by
  rfl

@[simp, grind =]
theorem isPrefixCodeLengths_iff (A : Finset ℤ) (ℓ : ℤ → ℕ) :
    IsPrefixCodeLengths A ℓ ↔ (∀ z ∈ A, 1 ≤ ℓ z) ∧ ∑ z ∈ A, (1 / 2 : ℝ) ^ (ℓ z) ≤ 1 := by
  rw [isPrefixCodeLengths_def]

/-- Canonical fixed-length binary code on `A`: constant length `max 1 (Nat.clog 2 A.card)`
satisfies Kraft's inequality. -/
theorem isPrefixCodeLengths_const_clog (A : Finset ℤ) :
    IsPrefixCodeLengths A (fun _ ↦ max 1 (Nat.clog 2 A.card)) := by
  set m := max 1 (Nat.clog 2 A.card)
  rw [isPrefixCodeLengths_iff]
  refine ⟨fun _ _ ↦ le_max_left 1 _, ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (A.card : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (Nat.le_pow_clog Nat.one_lt_two A.card).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (le_max_right 1 _))
  calc (A.card : ℝ) * (1 / 2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hcard (pow_nonneg (by norm_num) m)
    _ = (2 * (1 / 2 : ℝ)) ^ m := (mul_pow 2 (1 / 2 : ℝ) m).symm
    _ = 1 := by norm_num

/-- Minimum total encoded bit length of `Z` across all binary prefix-free codes on
`symbolSupport Z` (attained by Huffman coding). -/
noncomputable def minPrefixCodeBits {c r : ℕ} (Z : Matrix (Fin c) (Fin r) ℤ) : ℕ :=
  sInf {bits : ℕ | ∃ ℓ : ℤ → ℕ,
    IsPrefixCodeLengths (symbolSupport Z) ℓ ∧ bits = ∑ j : Fin c, ∑ i : Fin r, ℓ (Z j i)}

theorem minPrefixCodeBits_def {c r : ℕ} (Z : Matrix (Fin c) (Fin r) ℤ) :
    minPrefixCodeBits Z = sInf {bits : ℕ | ∃ ℓ : ℤ → ℕ,
      IsPrefixCodeLengths (symbolSupport Z) ℓ ∧ bits = ∑ j : Fin c, ∑ i : Fin r, ℓ (Z j i)} := by
  rfl

/-- Optimal average binary prefix-code (Huffman) bitwidth per entry of `Z`. -/
noncomputable def avgHuffmanBitwidth {c r : ℕ} (Z : Matrix (Fin c) (Fin r) ℤ) : ℝ :=
  (minPrefixCodeBits Z : ℝ) / ((c * r : ℕ) : ℝ)

theorem avgHuffmanBitwidth_def {c r : ℕ} (Z : Matrix (Fin c) (Fin r) ℤ) :
    avgHuffmanBitwidth Z = (minPrefixCodeBits Z : ℝ) / ((c * r : ℕ) : ℝ) := by rfl

/-- Existence of an optimal binary prefix-free codeword length assignment attaining
`minPrefixCodeBits Z`. -/
theorem exists_optimal_prefixCodeLengths {c r : ℕ} (Z : Matrix (Fin c) (Fin r) ℤ) :
    ∃ ℓ : ℤ → ℕ, IsPrefixCodeLengths (symbolSupport Z) ℓ ∧
      minPrefixCodeBits Z = ∑ j : Fin c, ∑ i : Fin r, ℓ (Z j i) := by
  let S : Set ℕ := {bits : ℕ | ∃ ℓ : ℤ → ℕ,
    IsPrefixCodeLengths (symbolSupport Z) ℓ ∧ bits = ∑ j : Fin c, ∑ i : Fin r, ℓ (Z j i)}
  have hne : S.Nonempty := ⟨_, _, isPrefixCodeLengths_const_clog (symbolSupport Z), rfl⟩
  obtain ⟨ℓ, hℓ, heq⟩ := Nat.sInf_mem hne
  exact ⟨ℓ, hℓ, heq⟩

/-- For nonempty dimensions `0 < c` and `0 < r`, `avgHuffmanBitwidth Z` lies in
`[1, max 1 (Nat.clog 2 (symbolSupport Z).card)]`. -/
theorem avgHuffmanBitwidth_bounds {c r : ℕ} (hc : 0 < c) (hr : 0 < r)
    (Z : Matrix (Fin c) (Fin r) ℤ) :
    1 ≤ avgHuffmanBitwidth Z ∧
      avgHuffmanBitwidth Z ≤ (max 1 (Nat.clog 2 (symbolSupport Z).card) : ℝ) := by
  have hcr_pos : (0 : ℝ) < ((c * r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hc hr)
  rw [avgHuffmanBitwidth_def]; constructor
  · obtain ⟨ℓ, hℓ, hbits⟩ := exists_optimal_prefixCodeLengths Z
    have hge_nat : c * r ≤ minPrefixCodeBits Z := by
      rw [hbits]; calc c * r = ∑ _j : Fin c, ∑ _i : Fin r, 1 := by simp
        _ ≤ ∑ j : Fin c, ∑ i : Fin r, ℓ (Z j i) := Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun i _ ↦
              ((isPrefixCodeLengths_iff _ _).mp hℓ).1 (Z j i) (mem_symbolSupport Z j i)
    exact (one_le_div hcr_pos).mpr (Nat.cast_le.mpr hge_nat)
  · set m := max 1 (Nat.clog 2 (symbolSupport Z).card)
    have hle_nat : minPrefixCodeBits Z ≤ (c * r) * m := by
      rw [minPrefixCodeBits_def]
      exact Nat.sInf_le ⟨fun _ ↦ m, isPrefixCodeLengths_const_clog (symbolSupport Z),
        by simp [mul_assoc]⟩
    have hle : (minPrefixCodeBits Z : ℝ) ≤ (((c * r) * m : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
    rw [Nat.cast_mul, Nat.cast_max, Nat.cast_one] at hle
    exact (div_le_iff₀ hcr_pos).mpr (by linarith)

/-- One entropy-guided scale-bisection step of HPTQ comparing `avgHuffmanBitwidth Z` with `h`. -/
noncomputable def hptqOuterStep {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) (h : ℝ) (bracket : ℝ × ℝ) : ℝ × ℝ :=
  let s := (bracket.1 + bracket.2) / 2
  let Z := (hptqQuantize X W s σ hdamp).1
  @ite _ (avgHuffmanBitwidth Z < h) (Classical.propDecidable _) (bracket.1, s) (s, bracket.2)

theorem hptqOuterStep_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) (h : ℝ) (bracket : ℝ × ℝ) :
    hptqOuterStep X W σ hdamp h bracket =
      let s := (bracket.1 + bracket.2) / 2
      let Z := (hptqQuantize X W s σ hdamp).1
      @ite _ (avgHuffmanBitwidth Z < h) (Classical.propDecidable _)
        (bracket.1, s) (s, bracket.2) := by
  rfl

/-- Iterated `k`-step outer scale-bisection loop of HPTQ. -/
noncomputable def hptqOuterLoop {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) (h : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, bracket => bracket
  | k + 1, bracket => hptqOuterStep X W σ hdamp h (hptqOuterLoop X W σ hdamp h k bracket)

@[simp, grind =]
theorem hptqOuterLoop_zero {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) (h : ℝ) (bracket : ℝ × ℝ) :
    hptqOuterLoop X W σ hdamp h 0 bracket = bracket := by rfl

@[simp, grind =]
theorem hptqOuterLoop_succ {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) (h : ℝ) (k : ℕ) (bracket : ℝ × ℝ) :
    hptqOuterLoop X W σ hdamp h (k + 1) bracket =
      hptqOuterStep X W σ hdamp h (hptqOuterLoop X W σ hdamp h k bracket) := by rfl

theorem hptqOuterLoop_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) (h : ℝ) (k : ℕ) (bracket : ℝ × ℝ) :
    hptqOuterLoop X W σ hdamp h k bracket = (hptqOuterStep X W σ hdamp h)^[k] bracket := by
  induction k generalizing bracket with
  | zero => rw [hptqOuterLoop_zero]; rfl
  | succ k ih => rw [hptqOuterLoop_succ, Function.iterate_succ_apply', ih]

/-- Full `k`-iteration HPTQ algorithm initialized on `(0, matInfNorm W)`, returning
`(Z, s, Q)`. -/
noncomputable def hptqAlg {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) (h : ℝ) (k : ℕ) :
    Matrix (Fin c) (Fin r) ℤ × ℝ × Matrix (Fin c) (Fin r) ℝ :=
  let bracket := hptqOuterLoop X W σ hdamp h k (0, matInfNorm W)
  let s := (bracket.1 + bracket.2) / 2
  let res := hptqQuantize X W s σ hdamp
  (res.1, s, res.2)

theorem hptqAlg_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) (h : ℝ) (k : ℕ) :
    hptqAlg X W σ hdamp h k =
      let bracket := hptqOuterLoop X W σ hdamp h k (0, matInfNorm W)
      let s := (bracket.1 + bracket.2) / 2
      let res := hptqQuantize X W s σ hdamp
      (res.1, s, res.2) := by rfl

/-- One entropy-guided scale-bisection iteration of HRTN using `hrtnQuantize` and
`avgHuffmanBitwidth`. -/
noncomputable def hrtnOuterStep {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) (h : ℝ)
    (bracket : ℝ × ℝ) : ℝ × ℝ :=
  let s := (bracket.1 + bracket.2) / 2
  let Z := (hrtnQuantize W s).1
  @ite _ (avgHuffmanBitwidth Z < h) (Classical.propDecidable _) (bracket.1, s) (s, bracket.2)

theorem hrtnOuterStep_def {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) (h : ℝ) (bracket : ℝ × ℝ) :
    hrtnOuterStep W h bracket =
      let s := (bracket.1 + bracket.2) / 2
      let Z := (hrtnQuantize W s).1
      @ite _ (avgHuffmanBitwidth Z < h) (Classical.propDecidable _)
        (bracket.1, s) (s, bracket.2) := by
  rfl

/-- Iterated `k`-step outer scale-bisection loop of HRTN. -/
noncomputable def hrtnOuterLoop {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) (h : ℝ) :
    ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, bracket => bracket
  | k + 1, bracket => hrtnOuterStep W h (hrtnOuterLoop W h k bracket)

@[simp, grind =]
theorem hrtnOuterLoop_zero {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) (h : ℝ) (bracket : ℝ × ℝ) :
    hrtnOuterLoop W h 0 bracket = bracket := by rfl

@[simp, grind =]
theorem hrtnOuterLoop_succ {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) (h : ℝ)
    (k : ℕ) (bracket : ℝ × ℝ) :
    hrtnOuterLoop W h (k + 1) bracket = hrtnOuterStep W h (hrtnOuterLoop W h k bracket) := by rfl

theorem hrtnOuterLoop_def {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) (h : ℝ)
    (k : ℕ) (bracket : ℝ × ℝ) :
    hrtnOuterLoop W h k bracket = (hrtnOuterStep W h)^[k] bracket := by
  induction k generalizing bracket with
  | zero => rw [hrtnOuterLoop_zero]; rfl
  | succ k ih => rw [hrtnOuterLoop_succ, Function.iterate_succ_apply', ih]

/-- Full `k`-iteration HRTN algorithm initialized on `(0, matInfNorm W)`, returning
`(Z, s, Q)`. -/
noncomputable def hrtnAlg {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) (h : ℝ) (k : ℕ) :
    Matrix (Fin c) (Fin r) ℤ × ℝ × Matrix (Fin c) (Fin r) ℝ :=
  let bracket := hrtnOuterLoop W h k (0, matInfNorm W)
  let s := (bracket.1 + bracket.2) / 2
  let res := hrtnQuantize W s
  (res.1, s, res.2)

theorem hrtnAlg_def {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) (h : ℝ) (k : ℕ) :
    hrtnAlg W h k =
      let bracket := hrtnOuterLoop W h k (0, matInfNorm W)
      let s := (bracket.1 + bracket.2) / 2
      let res := hrtnQuantize W s
      (res.1, s, res.2) := by rfl

/-- Bracket width and strict midpoint positivity for `hptqOuterLoop` on `(0, matInfNorm W)`. -/
theorem hptqOuterLoop_bracket_bounds {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) (h : ℝ) (k : ℕ) :
    let bk := hptqOuterLoop X W σ hdamp h k (0, matInfNorm W)
    bk.2 - bk.1 = matInfNorm W / (2 : ℝ) ^ k ∧ 0 ≤ bk.1 ∧ bk.2 ≤ matInfNorm W ∧
      (W ≠ 0 → 0 < (bk.1 + bk.2) / 2 ∧ (bk.1 + bk.2) / 2 < matInfNorm W) := by
  classical
  have heq : ∀ m b, hptqOuterLoop X W σ hdamp h m b =
      bisectScaleLoop (fun s ↦ avgHuffmanBitwidth (hptqQuantize X W s σ hdamp).1 < h) m b := by
    intro m; induction m with
    | zero => intro b; rw [hptqOuterLoop_zero]; rfl
    | succ m ih => intro b; rw [hptqOuterLoop_succ, hptqOuterStep_def, ih b]; rfl
  dsimp only; rw [heq]
  have hb := bisectScaleLoop_strict_bounds
    (fun s ↦ avgHuffmanBitwidth (hptqQuantize X W s σ hdamp).1 < h) k (matInfNorm_nonneg W)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, fun hW ↦ hb.2.2.2 ((matInfNorm_pos_iff W).mpr hW)⟩

/-- Bracket width and strict midpoint positivity for `hrtnOuterLoop` on `(0, matInfNorm W)`. -/
theorem hrtnOuterLoop_bracket_bounds {c r : ℕ} (W : Matrix (Fin c) (Fin r) ℝ) (h : ℝ) (k : ℕ) :
    let bk := hrtnOuterLoop W h k (0, matInfNorm W)
    bk.2 - bk.1 = matInfNorm W / (2 : ℝ) ^ k ∧ 0 ≤ bk.1 ∧ bk.2 ≤ matInfNorm W ∧
      (W ≠ 0 → 0 < (bk.1 + bk.2) / 2 ∧ (bk.1 + bk.2) / 2 < matInfNorm W) := by
  classical
  have heq : ∀ m b, hrtnOuterLoop W h m b =
      bisectScaleLoop (fun s ↦ avgHuffmanBitwidth (hrtnQuantize W s).1 < h) m b := by
    intro m; induction m with
    | zero => intro b; rw [hrtnOuterLoop_zero]; rfl
    | succ m ih => intro b; rw [hrtnOuterLoop_succ, hrtnOuterStep_def, ih b]; rfl
  dsimp only; rw [heq]
  have hb := bisectScaleLoop_strict_bounds
    (fun s ↦ avgHuffmanBitwidth (hrtnQuantize W s).1 < h) k (matInfNorm_nonneg W)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, fun hW ↦ hb.2.2.2 ((matInfNorm_pos_iff W).mpr hW)⟩

/-- Exact scalar-scale dequantization identity `Q_k j col = (Z_k j col : ℝ) * s_k` for
`hptqAlg`. -/
theorem hptqAlg_dequant_eq {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) (h : ℝ) (k : ℕ) (j : Fin c) (col : Fin r) :
    let out := hptqAlg X W σ hdamp h k
    out.2.2 j col = (out.1 j col : ℝ) * out.2.1 := by
  dsimp only; rw [hptqAlg_def]; exact hptqQuantize_dequant_eq X W _ σ hdamp j col

/-- Global trace quantization error guarantee for `hptqAlg` whenever `W ≠ 0`. -/
theorem hptqAlg_error_bound {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    {W : Matrix (Fin c) (Fin r) ℝ} (hW : W ≠ 0) (σ : Equiv.Perm (Fin c))
    {damp : ℝ} (hdamp : 0 < damp) (h : ℝ) (k : ℕ) (col : Fin r) :
    let out := hptqAlg X W σ hdamp h k
    let T := (Fin.revPerm * σ).permMatrix ℝ
    let hHT_damp := posDef_dampedHessian (X * T) hdamp
    0 < out.2.1 ∧ (∀ j : Fin c, out.2.2 j col = (out.1 j col : ℝ) * out.2.1) ∧
      l2QuantErrorSq X (fun _ ↦ out.2.1) (fun j ↦ W j col) (fun j ↦ out.1 j col) ≤
        (1 / 4 : ℝ) * out.2.1 ^ 2 * (LDL.diag hHT_damp).trace := by
  intro out T hHT_damp
  have hs_pos : 0 < out.2.1 := ((hptqOuterLoop_bracket_bounds X W σ hdamp h k).2.2.2 hW).1
  refine ⟨hs_pos, fun j ↦ hptqAlg_dequant_eq X W σ hdamp h k j col, ?_⟩
  simpa only [out, hptqAlg_def] using hptqQuantize_error_bound X W (ne_of_gt hs_pos) σ hdamp col

/-- Entrywise absolute rounding error guarantee for `hrtnAlg` whenever `W ≠ 0`. -/
theorem hrtnAlg_abs_error_le {c r : ℕ} {W : Matrix (Fin c) (Fin r) ℝ} (hW : W ≠ 0)
    (h : ℝ) (k : ℕ) (j : Fin c) (col : Fin r) :
    let out := hrtnAlg W h k
    0 < out.2.1 ∧ out.2.2 j col = out.2.1 * (out.1 j col : ℝ) ∧
      |out.2.2 j col - W j col| ≤ out.2.1 / 2 := by
  intro out
  have hs_pos : 0 < out.2.1 := ((hrtnOuterLoop_bracket_bounds W h k).2.2.2 hW).1
  refine ⟨hs_pos, by simp [out, hrtnAlg_def], ?_⟩
  have herr := hrtnQuantize_abs_error_le W (ne_of_gt hs_pos) j col
  rw [abs_of_pos hs_pos] at herr; simpa only [out, hrtnAlg_def] using herr

end HuffmanOuterLoops

/-! ### Part 5: Clipped Integer Rounding and Concrete INT2 Overflow Witness -/

/-- Nearest-integer rounding clamped to the closed integer interval `[lo, hi]`. -/
noncomputable def clipRound (lo hi : ℤ) (x : ℝ) : ℤ := max lo (min hi (round x))

theorem clipRound_def (lo hi : ℤ) :
    clipRound lo hi = fun x ↦ max lo (min hi (round x)) := by rfl

@[simp, grind =]
theorem clipRound_apply (lo hi : ℤ) (x : ℝ) :
    clipRound lo hi x = max lo (min hi (round x)) := by rfl

/-- Whenever `lo ≤ hi`, `clipRound lo hi` maps every real input into `Set.Icc lo hi`. -/
theorem clipRound_mem_Icc {lo hi : ℤ} (h : lo ≤ hi) (x : ℝ) :
    clipRound lo hi x ∈ Set.Icc lo hi := by
  rw [clipRound_apply, Set.mem_Icc]; exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- On inlier inputs whose nearest integer already lies in `[lo, hi]`, `clipRound` agrees with
unclipped `round`. -/
theorem clipRound_eq_round_of_mem_Icc {lo hi : ℤ} {x : ℝ} (hx : round x ∈ Set.Icc lo hi) :
    clipRound lo hi x = round x := by
  rw [Set.mem_Icc] at hx; rw [clipRound_apply, min_eq_right hx.2, max_eq_right hx.1]

private def int2OutlierX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
private def int2OutlierW : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 10 else 0
private def int2OutlierS : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

private lemma int2Outlier_error_ge_64 {z : Fin 2 → ℤ} (hz : ∀ j, z j ∈ Set.Icc (-2 : ℤ) 1) :
    (64 : ℝ) ≤
      l2QuantErrorSq int2OutlierX (fun j ↦ int2OutlierS j 0) (fun j ↦ int2OutlierW j 0) z := by
  have hz0 : (z 0 : ℝ) ≤ 1 := by exact_mod_cast (Set.mem_Icc.mp (hz 0)).2
  have hz1 : (z 1 : ℝ) ≤ 1 := by exact_mod_cast (Set.mem_Icc.mp (hz 1)).2
  rw [l2QuantErrorSq_def, Matrix.toLpLin_apply 2 2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : ‖(WithLp.toLp 2 (int2OutlierX *ᵥ
      fun j ↦ int2OutlierS j 0 * (z j : ℝ) - int2OutlierW j 0)) 0‖ ^ 2 =
      ((z 0 : ℝ) + (z 1 : ℝ) - 10) ^ 2 := by
    change ‖(int2OutlierX *ᵥ fun j ↦ int2OutlierS j 0 * (z j : ℝ) - int2OutlierW j 0) 0‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, int2OutlierX, int2OutlierW,
      int2OutlierS, Matrix.of_apply, Fin.isValue]; norm_num; ring
  have h1 : 0 ≤ ‖(WithLp.toLp 2 (int2OutlierX *ᵥ
      fun j ↦ int2OutlierS j 0 * (z j : ℝ) - int2OutlierW j 0)) 1‖ ^ 2 := sq_nonneg _
  rw [h0]; nlinarith

private lemma int2Outlier_ldl_bound_le_one :
    let T := (Fin.revPerm : Equiv.Perm (Fin 2)).permMatrix ℝ
    let hHT := posDef_dampedHessian (int2OutlierX * T) (zero_lt_one : (0 : ℝ) < 1)
    (1 / 4 : ℝ) * ((T⁻¹ *ᵥ fun j ↦ int2OutlierS j 0) ⬝ᵥ
      (LDL.diag hHT *ᵥ (T⁻¹ *ᵥ fun j ↦ int2OutlierS j 0))) ≤ 1 := by
  intro T hHT
  have hconst : (T⁻¹ *ᵥ fun j ↦ int2OutlierS j 0) = fun _ ↦ (1 : ℝ) := by
    ext k; simp only [T, int2OutlierS, permMatrix_inv_mulVec_apply, Matrix.of_apply]
  have hdot :
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (LDL.diag hHT *ᵥ fun _ ↦ (1 : ℝ))) = (LDL.diag hHT).trace := by
    rw [ldl_diag_eq_diagonal]; simp [dotProduct, Matrix.mulVec_diagonal, Matrix.trace]
  have htr_le := ldl_diag_trace_le_trace hHT
  have hXT : int2OutlierX * T = int2OutlierX := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [T, int2OutlierX]
  have htr_val : (dampedHessian (int2OutlierX * T) 1).trace = 4 := by
    rw [hXT, dampedHessian_def]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      int2OutlierX, Matrix.of_apply, smul_eq_mul, Fin.isValue]; norm_num
  rw [hconst, hdot]; linarith

/-- Concrete `2 × 1` INT2 outlier separation on `[-2, 1]`: clipped `gptqAlg` strictly violates the
`(1 / 4)` Hessian `LDL` error bound, whereas `ssqrInnerAlg` with `clipRound (-2) 1` and `round`
keeps all integer weights inside `[-2, 1]`, records `Xi ≠ 0`, and satisfies the `(1 / 4)` bound.
-/
theorem exists_clipped_gptq_violation_ssqr_guarantee :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (W S : Matrix (Fin 2) (Fin 1) ℝ),
      (∀ j, S j 0 ≠ 0) ∧
      let hdamp : (0 : ℝ) < 1 := zero_lt_one
      let T := (Fin.revPerm : Equiv.Perm (Fin 2)).permMatrix ℝ
      let hHT := posDef_dampedHessian (X * T) hdamp
      let bound := (1 / 4 : ℝ) *
        ((T⁻¹ *ᵥ fun j ↦ S j 0) ⬝ᵥ (LDL.diag hHT *ᵥ (T⁻¹ *ᵥ fun j ↦ S j 0)))
      let gptqOut := gptqAlg X W S 1 hdamp (clipRound (-2) 1)
      let ssqrOut := ssqrInnerAlg X W S 1 hdamp (clipRound (-2) 1) round
      bound < l2QuantErrorSq X (fun j ↦ S j 0) (fun j ↦ W j 0) (fun j ↦ gptqOut.1 j 0) ∧
      (∀ j, ssqrOut.1 j 0 ∈ Set.Icc (-2 : ℤ) 1) ∧ ssqrOut.2.1 ≠ 0 ∧
      ‖X.toEuclideanLin (WithLp.toLp 2 (fun j ↦
        ((ssqrOut.1 j 0 : ℝ) * S j 0 + ssqrOut.2.1 j 0) - W j 0))‖ ^ 2 ≤ bound := by
  refine ⟨int2OutlierX, int2OutlierW, int2OutlierS, fun _ ↦ one_ne_zero, ?_⟩; dsimp only
  have hS : ∀ j : Fin 2, int2OutlierS j 0 ≠ 0 := fun _ ↦ one_ne_zero
  have hgrid : ∀ x : ℝ, clipRound (-2) 1 x ∈ Set.Icc (-2 : ℤ) 1 := clipRound_mem_Icc (by decide)
  have hgptq_mem : ∀ j : Fin 2,
      (gptqAlg int2OutlierX int2OutlierW int2OutlierS 1 zero_lt_one (clipRound (-2) 1)).1 j 0 ∈
        Set.Icc (-2 : ℤ) 1 := fun j ↦ gptqAlg_intW_mem_grid _ _ _ 1 zero_lt_one hgrid j 0
  have hssqr_mem : ∀ j : Fin 2,
      (ssqrInnerAlg int2OutlierX int2OutlierW int2OutlierS 1 zero_lt_one
        (clipRound (-2) 1) round).1 j 0 ∈ Set.Icc (-2 : ℤ) 1 :=
    fun j ↦ ssqrInnerAlg_intW_mem_grid _ _ _ 1 zero_lt_one round hgrid j 0
  have hgptq_ge := int2Outlier_error_ge_64 hgptq_mem
  have hbound_le := int2Outlier_ldl_bound_le_one; dsimp only at hbound_le
  have hssqr_err := ssqrInnerAlg_error_bound int2OutlierX int2OutlierW int2OutlierS 1
    zero_lt_one (clipRound (-2) 1) hS
  dsimp only at hssqr_err
  rw [(mul_one _ : (Fin.revPerm : Equiv.Perm (Fin 2)) * 1 = Fin.revPerm)] at hssqr_err
  refine ⟨by linarith, hssqr_mem, fun hXi0 ↦ ?_, hssqr_err⟩
  have hssqr_ge := int2Outlier_error_ge_64 hssqr_mem; rw [l2QuantErrorSq_def] at hssqr_ge
  have heq_vec : (fun j ↦
      (((ssqrInnerAlg int2OutlierX int2OutlierW int2OutlierS 1 zero_lt_one
          (clipRound (-2) 1) round).1 j 0 : ℝ) * int2OutlierS j 0 +
        (ssqrInnerAlg int2OutlierX int2OutlierW int2OutlierS 1 zero_lt_one
          (clipRound (-2) 1) round).2.1 j 0) - int2OutlierW j 0) =
      (fun j ↦ int2OutlierS j 0 * ((ssqrInnerAlg int2OutlierX int2OutlierW int2OutlierS 1
        zero_lt_one (clipRound (-2) 1) round).1 j 0 : ℝ) - int2OutlierW j 0) := by
    ext j; rw [hXi0, Matrix.zero_apply, add_zero, mul_comm]
  rw [heq_vec] at hssqr_err; linarith

end Papers.arxiv_2507_18553
