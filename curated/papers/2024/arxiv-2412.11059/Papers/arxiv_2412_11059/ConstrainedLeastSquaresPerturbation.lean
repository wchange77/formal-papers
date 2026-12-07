module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sk. Safique Ahmad, Neha Bhadala, "On the
   specific solutions of reduced biquaternion equality constrained least squares problem and
   their relative forward error bound", arXiv:2412.11059, https://arxiv.org/abs/2412.11059.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2412_11059.ConstrainedLeastSquares

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Perturbation Sensitivity for Equality-Constrained Matrix Least Squares

This module establishes perturbed rank stability and the Cox–Higham (1999) Equation 4.11
normwise forward-error perturbation bounds for equality-constrained matrix least-squares (LSE)
problems over `RCLike` scalar fields (`ℝ` and `ℂ`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.11059».exists_lse_perturbation_abs_bound`: denominator-free forward-error
  perturbation bound `‖X̂ - X‖_F ≤ ε * C₀ + K * ε ^ 2` together with preservation of
  `(C + ΔC).rank = p` and `(Matrix.fromRows (C + ΔC) (A + ΔA)).rank = n`.
- `Papers.«arxiv-2412.11059».exists_lse_perturbation_rel_bound`: relative forward-error bound
  `‖X̂ - X‖_F / ‖X‖_F ≤ ε * lseRelBoundCoeff A B C D + K * ε ^ 2` for nonzero `A, C, X`.
- `Papers.«arxiv-2412.11059».exists_isBigO_lse_perturbation_rel_bound`: asymptotic
  `Asymptotics.IsBigO` `O(ε²)` relative forward-error bound along `nhdsWithin 0 (Set.Ici 0)`.
- `Papers.«arxiv-2412.11059».exists_nondegenerate_lse_witness`: concrete `2 × 2` real witness
  inhabiting every hypothesis of `exists_lse_perturbation_rel_bound` with nonzero residual.

## Source correspondence

- Anthony J. Cox and Nicholas J. Higham, *Accuracy and stability of the null space method for
  solving the equality constrained least squares problem*, BIT Numerical Mathematics 39(1):34–50
  (1999), Equation 4.11, as invoked over `ℝ` and `ℂ` in `\label{thm4.8}` (`\label{url}`) and
  `\label{thm4.7}` (`\label{ucl}`) of `arXiv:2412.11059`:
  `exists_lse_perturbation_abs_bound`, `exists_lse_perturbation_rel_bound`,
  `exists_isBigO_lse_perturbation_rel_bound`.

## Formalization notes

Note that Cox and Higham (1999, Section 2 and Equation 4.11) work under the standard LSE
uniqueness hypotheses $\mathrm{rank}(C) = p$ and $\mathrm{rank}([C^H, A^H]^H) = n$ together with
nonzero denominators $\|A\|_F, \|C\|_F, \|X\|_F \neq 0$ in the relative forward-error ratio; these
standing hypotheses are made explicit in `exists_lse_perturbation_rel_bound` and
`exists_isBigO_lse_perturbation_rel_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2412_11059

open scoped Matrix ComplexOrder Matrix.Norms.Frobenius

/-! ### 1. Perturbed Rank Stability and Exact Error Decomposition -/

section PerturbationSensitivity

private lemma perturbed_fullRowRank_pinv_bounds {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {C ΔC : Matrix (Fin p) (Fin n) 𝕜} (hC : C.rank = p)
    (hsmall : spectralNorm ΔC * spectralNorm C.pinv ≤ 1 / 2) :
    (C + ΔC).rank = p ∧
      (C + ΔC) * (C + ΔC).pinv = 1 ∧
      spectralNorm (C + ΔC).pinv ≤ 2 * spectralNorm C.pinv ∧
      spectralNorm ((C + ΔC).pinv - C.pinv) ≤
        6 * spectralNorm C.pinv ^ 2 * spectralNorm ΔC := by
  set C_hat := C + ΔC
  have hCC : C * C.pinv = 1 := mul_pinv_eq_one_of_fullRowRank hC
  obtain ⟨hU_unit, hU_inv_le⟩ :=
    isUnit_one_add_and_spectralNorm_inv_le_two ((spectralNorm_mul_le ΔC C.pinv).trans hsmall)
  set U := 1 + ΔC * C.pinv
  let Y : Matrix (Fin n) (Fin p) 𝕜 := C.pinv * U⁻¹
  have hChatY : C_hat * Y = 1 := by
    calc C_hat * Y = (C_hat * C.pinv) * U⁻¹ := (Matrix.mul_assoc C_hat C.pinv U⁻¹).symm
      _ = U * U⁻¹ := by dsimp only [C_hat, U]; rw [Matrix.add_mul, hCC]
      _ = 1 := Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU_unit)
  have hChat_rank : C_hat.rank = p := by
    refine le_antisymm (by simpa using C_hat.rank_le_card_height) ?_
    have h1 : (1 : Matrix (Fin p) (Fin p) 𝕜).rank ≤ C_hat.rank := by
      rw [← hChatY]; exact Matrix.rank_mul_le_left C_hat Y
    simpa using h1
  have hChat_pinv_mul : C_hat * C_hat.pinv = 1 := mul_pinv_eq_one_of_fullRowRank hChat_rank
  have hChat_pinv_eq : C_hat.pinv = (C_hat.pinv * C_hat) * Y := by
    let Z := C_hat.pinv - (C_hat.pinv * C_hat) * Y
    have hCZ : C_hat * Z = 0 := by
      dsimp only [Z]
      rw [Matrix.mul_sub, hChat_pinv_mul, ← Matrix.mul_assoc C_hat (C_hat.pinv * C_hat) Y,
        ← Matrix.mul_assoc C_hat C_hat.pinv C_hat, Matrix.mul_pinv_mul_self, hChatY, sub_self]
    have hZZ : Zᴴ * Z = 0 := by
      have hZH : Zᴴ = (1 - Yᴴ * C_hatᴴ) * C_hat.pinvᴴ := by
        dsimp only [Z]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul (C_hat.pinv * C_hat) Y,
          Matrix.conjTranspose_mul C_hat.pinv C_hat, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_assoc]
      have hpinvH : C_hat.pinvᴴ = C_hat.pinvᴴ * (C_hat.pinv * C_hat) := by
        have h := congrArg Matrix.conjTranspose (Matrix.pinv_mul_self_mul_pinv C_hat)
        rw [Matrix.conjTranspose_mul, (Matrix.isHermitian_pinv_mul C_hat).eq] at h
        exact h.symm
      calc Zᴴ * Z = (1 - Yᴴ * C_hatᴴ) * C_hat.pinvᴴ * Z := by rw [hZH]
        _ = (1 - Yᴴ * C_hatᴴ) * (C_hat.pinvᴴ * (C_hat.pinv * C_hat)) * Z := by
              conv_lhs => enter [1, 2]; rw [hpinvH]
        _ = (1 - Yᴴ * C_hatᴴ) * C_hat.pinvᴴ * C_hat.pinv * (C_hat * Z) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hCZ, Matrix.mul_zero]
    exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hZZ)
  have hPhat_le : spectralNorm (C_hat.pinv * C_hat) ≤ 1 := by
    refine spectralNorm_le_one_of_isHermitian_idempotent (Matrix.isHermitian_pinv_mul C_hat) ?_
    rw [Matrix.mul_assoc C_hat.pinv C_hat, ← Matrix.mul_assoc C_hat C_hat.pinv C_hat,
      Matrix.mul_pinv_mul_self]
  have hChat_pinv_le : spectralNorm C_hat.pinv ≤ 2 * spectralNorm C.pinv := by
    rw [hChat_pinv_eq]
    calc spectralNorm ((C_hat.pinv * C_hat) * (C.pinv * U⁻¹))
        ≤ spectralNorm (C_hat.pinv * C_hat) * (spectralNorm C.pinv * spectralNorm U⁻¹) :=
          (spectralNorm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (spectralNorm_mul_le _ _) (spectralNorm_nonneg _))
      _ ≤ 1 * (spectralNorm C.pinv * 2) :=
          mul_le_mul hPhat_le
            (mul_le_mul_of_nonneg_left hU_inv_le (spectralNorm_nonneg C.pinv))
            (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _)) zero_le_one
      _ = 2 * spectralNorm C.pinv := by ring
  have hdiff_eq : C_hat.pinv - C.pinv =
      -(C.pinv * ΔC * C_hat.pinv) + lseNullProj C * ΔCᴴ * C_hat.pinvᴴ * C_hat.pinv := by
    have h1 : C.pinv * C * C_hat.pinv = C.pinv - C.pinv * ΔC * C_hat.pinv := by
      have hC_sub : C = C_hat - ΔC := eq_sub_of_add_eq rfl
      conv_lhs => enter [1, 2]; rw [hC_sub]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc C.pinv C_hat C_hat.pinv,
        hChat_pinv_mul, Matrix.mul_one]
    have h2 : lseNullProj C * C_hat.pinv = lseNullProj C * ΔCᴴ * C_hat.pinvᴴ * C_hat.pinv := by
      have hpinv_exp : C_hat.pinv = C_hatᴴ * C_hat.pinvᴴ * C_hat.pinv := by
        calc C_hat.pinv = (C_hat.pinv * C_hat)ᴴ * C_hat.pinv := by
              rw [(Matrix.isHermitian_pinv_mul C_hat).eq, Matrix.pinv_mul_self_mul_pinv]
          _ = C_hatᴴ * C_hat.pinvᴴ * C_hat.pinv := by rw [Matrix.conjTranspose_mul]
      have hPChatH : lseNullProj C * C_hatᴴ = lseNullProj C * ΔCᴴ := by
        dsimp only [C_hat]
        rw [Matrix.conjTranspose_add, Matrix.mul_add, lseNullProj_mul_conjTranspose, zero_add]
      calc lseNullProj C * C_hat.pinv
          = (lseNullProj C * C_hatᴴ) * C_hat.pinvᴴ * C_hat.pinv := by
              conv_lhs => enter [2]; rw [hpinv_exp]
              simp only [Matrix.mul_assoc]
        _ = lseNullProj C * ΔCᴴ * C_hat.pinvᴴ * C_hat.pinv := by rw [hPChatH]
    have hsplit : C_hat.pinv = C.pinv * C * C_hat.pinv + lseNullProj C * C_hat.pinv := by
      rw [lseNullProj_def, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    calc C_hat.pinv - C.pinv
        = (C.pinv * C * C_hat.pinv + lseNullProj C * C_hat.pinv) - C.pinv := by rw [← hsplit]
      _ = -(C.pinv * ΔC * C_hat.pinv) + lseNullProj C * ΔCᴴ * C_hat.pinvᴴ * C_hat.pinv := by
            rw [h1, h2]; abel
  have hdiff_le :
      spectralNorm (C_hat.pinv - C.pinv) ≤ 6 * spectralNorm C.pinv ^ 2 * spectralNorm ΔC := by
    rw [hdiff_eq]
    have h2nn : 0 ≤ 2 * spectralNorm C.pinv := mul_nonneg zero_le_two (spectralNorm_nonneg _)
    have ht1 : spectralNorm (-(C.pinv * ΔC * C_hat.pinv)) ≤
        2 * spectralNorm C.pinv ^ 2 * spectralNorm ΔC := by
      rw [spectralNorm_neg]
      calc spectralNorm (C.pinv * ΔC * C_hat.pinv)
          ≤ spectralNorm C.pinv * spectralNorm ΔC * spectralNorm C_hat.pinv :=
            spectralNorm_mul₃_le _ _ _
        _ ≤ spectralNorm C.pinv * spectralNorm ΔC * (2 * spectralNorm C.pinv) :=
            mul_le_mul_of_nonneg_left hChat_pinv_le
              (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))
        _ = 2 * spectralNorm C.pinv ^ 2 * spectralNorm ΔC := by ring
    have ht2 : spectralNorm (lseNullProj C * ΔCᴴ * C_hat.pinvᴴ * C_hat.pinv) ≤
        4 * spectralNorm C.pinv ^ 2 * spectralNorm ΔC := by
      calc spectralNorm (lseNullProj C * ΔCᴴ * C_hat.pinvᴴ * C_hat.pinv)
          ≤ spectralNorm (lseNullProj C) * spectralNorm ΔCᴴ *
              spectralNorm C_hat.pinvᴴ * spectralNorm C_hat.pinv :=
            spectralNorm_mul₄_le _ _ _ _
        _ = spectralNorm (lseNullProj C) * spectralNorm ΔC *
              (spectralNorm C_hat.pinv * spectralNorm C_hat.pinv) := by
            rw [spectralNorm_conjTranspose, spectralNorm_conjTranspose]; ring
        _ ≤ 1 * spectralNorm ΔC * ((2 * spectralNorm C.pinv) * (2 * spectralNorm C.pinv)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right (spectralNorm_lseNullProj_le_one C)
                (spectralNorm_nonneg _))
              (mul_le_mul hChat_pinv_le hChat_pinv_le (spectralNorm_nonneg _) h2nn)
              (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))
              (mul_nonneg zero_le_one (spectralNorm_nonneg _))
        _ = 4 * spectralNorm C.pinv ^ 2 * spectralNorm ΔC := by ring
    exact (spectralNorm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  exact ⟨hChat_rank, hChat_pinv_mul, hChat_pinv_le, hdiff_le⟩

private lemma perturbed_fromRows_fullColRank {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A ΔA : Matrix (Fin m) (Fin n) 𝕜} {C ΔC : Matrix (Fin p) (Fin n) 𝕜}
    (hCA : (Matrix.fromRows C A).rank = n)
    (hsmall : spectralNorm (lseAuxL A C * ΔC + (A * lseNullProj C).pinv * ΔA) ≤ 1 / 2) :
    (Matrix.fromRows (C + ΔC) (A + ΔA)).rank = n := by
  set E := lseAuxL A C * ΔC + (A * lseNullProj C).pinv * ΔA
  obtain ⟨hU_unit, -⟩ := isUnit_one_add_and_spectralNorm_inv_le_two hsmall
  have hU_det : IsUnit (1 + E).det := (Matrix.isUnit_iff_isUnit_det _).mp hU_unit
  have hleft : lseAuxL A C * (C + ΔC) + (A * lseNullProj C).pinv * (A + ΔA) = 1 + E := by
    rw [← lseAuxL_mul_add_pinv_mul hCA]; dsimp only [E]; simp only [Matrix.mul_add]; abel
  have hinj : Function.Injective (Matrix.fromRows (C + ΔC) (A + ΔA)).mulVec := fun u v huv ↦ by
    have hdiff : (Matrix.fromRows (C + ΔC) (A + ΔA)) *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hC0 : (C + ΔC) *ᵥ (u - v) = 0 := funext fun i ↦ by
      simpa [Matrix.fromRows_apply_inl, Matrix.mulVec, dotProduct] using
        congrFun hdiff (Sum.inl i)
    have hA0 : (A + ΔA) *ᵥ (u - v) = 0 := funext fun i ↦ by
      simpa [Matrix.fromRows_apply_inr, Matrix.mulVec, dotProduct] using
        congrFun hdiff (Sum.inr i)
    have h1E0 : (1 + E) *ᵥ (u - v) = 0 := by
      rw [← hleft, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hC0, hA0,
        Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    refine sub_eq_zero.mp ?_
    calc u - v = ((1 + E)⁻¹ * (1 + E)) *ᵥ (u - v) := by
          rw [Matrix.nonsing_inv_mul _ hU_det, Matrix.one_mulVec]
      _ = (1 + E)⁻¹ *ᵥ ((1 + E) *ᵥ (u - v)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h1E0, Matrix.mulVec_zero]
  exact ((Matrix.fromRows (C + ΔC) (A + ΔA)).rank_eq_card_iff_mulVec_injective.mpr hinj).trans
    (Fintype.card_fin n)

private lemma lse_error_decomposition {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A ΔA : Matrix (Fin m) (Fin n) 𝕜) (B ΔB : Matrix (Fin m) (Fin d) 𝕜)
    (C ΔC : Matrix (Fin p) (Fin n) 𝕜) (D ΔD : Matrix (Fin p) (Fin d) 𝕜)
    (hC : C.rank = p) (hCA : (Matrix.fromRows C A).rank = n) (hChat : (C + ΔC).rank = p) :
    let P := lseNullProj C
    let W := A * P
    let L := lseAuxL A C
    let X := lseSol A B C D
    let R := lseResidual A B C D
    let C_hat := C + ΔC
    let ΔX := lseSol (A + ΔA) (B + ΔB) C_hat (D + ΔD) - X
    let G := W.pinv * W.pinvᴴ
    let S := ΔB - ΔA * X
    let E₁ := G * (ΔAᴴ - ΔCᴴ * (A * C.pinv)ᴴ)
    let E₂ := -(G * ΔCᴴ * (C_hat.pinv - C.pinv)ᴴ * Aᴴ) - G * ΔCᴴ * C_hat.pinvᴴ * ΔAᴴ
    let T₁ := L * (ΔD - ΔC * X) + W.pinv * S + G * (ΔAᴴ - ΔCᴴ * (A * L)ᴴ) * R
    let Q₁ := E₂ * R + (E₁ + E₂) * S
    let Q₂ := -(L * ΔC) - (E₁ + E₂) * A - (W.pinv + E₁ + E₂) * ΔA
    ΔX = T₁ + Q₁ + Q₂ * ΔX := by
  intro P W L X R C_hat ΔX G S E₁ E₂ T₁ Q₁ Q₂
  have hX_hat_sol : lseSol (A + ΔA) (B + ΔB) C_hat (D + ΔD) = X + ΔX := by dsimp only [ΔX]; abel
  have hCX : C * X = D := mul_lseSol_eq A B D hC
  have hChatXhat : C_hat * (X + ΔX) = D + ΔD := by
    rw [← hX_hat_sol]; exact mul_lseSol_eq (A + ΔA) (B + ΔB) (D + ΔD) hChat
  have hCΔX : C * ΔX = ΔD - ΔC * X - ΔC * ΔX := by
    have h1 : (C + ΔC) * (X + ΔX) = D + ΔD := hChatXhat
    simp only [Matrix.add_mul, Matrix.mul_add, hCX] at h1
    refine eq_sub_of_add_eq (eq_sub_of_add_eq (add_left_cancel (a := D) ?_))
    calc D + (C * ΔX + ΔC * ΔX + ΔC * X)
        = D + ΔC * X + (C * ΔX + ΔC * ΔX) := by abel
      _ = D + ΔD := h1
  have hPPhat : P * lseNullProj C_hat = P - P * ΔCᴴ * C_hat.pinvᴴ := by
    have hPChatH : P * C_hatᴴ = P * ΔCᴴ := by
      dsimp only [P, C_hat]
      rw [Matrix.conjTranspose_add, Matrix.mul_add, lseNullProj_mul_conjTranspose, zero_add]
    have hP_proj : P * (C_hat.pinv * C_hat) = P * ΔCᴴ * C_hat.pinvᴴ := by
      calc P * (C_hat.pinv * C_hat)
          = P * (C_hat.pinv * C_hat)ᴴ := by rw [(Matrix.isHermitian_pinv_mul C_hat).eq]
        _ = (P * C_hatᴴ) * C_hat.pinvᴴ := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = P * ΔCᴴ * C_hat.pinvᴴ := by rw [hPChatH]
    rw [lseNullProj_def, Matrix.mul_sub, Matrix.mul_one, hP_proj]
  have hGP : G * P = G := by
    have hPW : W.pinvᴴ * P = W.pinvᴴ := by
      simpa only [Matrix.conjTranspose_mul, conjTranspose_lseNullProj] using
        congrArg Matrix.conjTranspose (lseNullProj_mul_pinv_mul_lseNullProj A C)
    dsimp only [G]; rw [Matrix.mul_assoc, hPW]
  have hGPhat : G * lseNullProj C_hat = G - G * ΔCᴴ * C_hat.pinvᴴ := by
    calc G * lseNullProj C_hat = G * (P * lseNullProj C_hat) := by rw [← Matrix.mul_assoc, hGP]
      _ = G * P - G * (P * ΔCᴴ * C_hat.pinvᴴ) := by rw [hPPhat, Matrix.mul_sub]
      _ = G - G * ΔCᴴ * C_hat.pinvᴴ := by
            simp only [← Matrix.mul_assoc, hGP]
  have hGA : G * Aᴴ = W.pinv := pinv_mul_pinv_conjTranspose_mul_conjTranspose A C
  have hop_eq : G * lseNullProj C_hat * (A + ΔA)ᴴ = W.pinv + E₁ + E₂ := by
    rw [hGPhat]
    have hsplit : C_hat.pinvᴴ = C.pinvᴴ + (C_hat.pinv - C.pinv)ᴴ := by
      rw [Matrix.conjTranspose_sub, add_sub_cancel]
    have hterm1 : (G - G * ΔCᴴ * C_hat.pinvᴴ) * Aᴴ =
        W.pinv - G * ΔCᴴ * (A * C.pinv)ᴴ - G * ΔCᴴ * (C_hat.pinv - C.pinv)ᴴ * Aᴴ := by
      rw [Matrix.sub_mul, hGA]
      conv_lhs => enter [2, 1, 2]; rw [hsplit]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      abel
    have hterm2 : (G - G * ΔCᴴ * C_hat.pinvᴴ) * ΔAᴴ =
        G * ΔAᴴ - G * ΔCᴴ * C_hat.pinvᴴ * ΔAᴴ := by
      rw [Matrix.sub_mul, Matrix.mul_assoc]
    rw [Matrix.conjTranspose_add, Matrix.mul_add, hterm1, hterm2]
    dsimp only [E₁, E₂]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hRhat_eq : lseResidual (A + ΔA) (B + ΔB) C_hat (D + ΔD) = R + S - A * ΔX - ΔA * ΔX := by
    dsimp only [R, S]; rw [lseResidual_def, lseResidual_def, hX_hat_sol]
    simp only [Matrix.add_mul, Matrix.mul_add]; abel
  have horth_hat : (W.pinv + E₁ + E₂) * (R + S - A * ΔX - ΔA * ΔX) = 0 := by
    rw [← hop_eq, ← hRhat_eq, Matrix.mul_assoc G, Matrix.mul_assoc G,
      lseNullProj_mul_conjTranspose_mul_lseResidual_eq_zero, Matrix.mul_zero]
  have hWR0 : W.pinv * R = 0 := pinv_mul_lseResidual_eq_zero A B C D
  have hCR : (A * C.pinv)ᴴ * R = (A * L)ᴴ * R := conjTranspose_mul_pinv_mul_lseResidual A B C D
  have hE1R : E₁ * R = G * (ΔAᴴ - ΔCᴴ * (A * L)ᴴ) * R := by
    dsimp only [E₁]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hCR]
  have hWAΔX : W.pinv * (A * ΔX) =
      W.pinv * S + G * (ΔAᴴ - ΔCᴴ * (A * L)ᴴ) * R + Q₁ +
        (-(E₁ + E₂) * A - (W.pinv + E₁ + E₂) * ΔA) * ΔX := by
    have hexp : W.pinv * (A * ΔX) =
        (W.pinv * R + W.pinv * S + E₁ * R + Q₁ +
          (-(E₁ + E₂) * A - (W.pinv + E₁ + E₂) * ΔA) * ΔX) -
          (W.pinv + E₁ + E₂) * (R + S - A * ΔX - ΔA * ΔX) := by
      dsimp only [Q₁]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul,
        Matrix.mul_assoc]
      abel
    rw [hexp, horth_hat, sub_zero, hWR0, zero_add, hE1R]
  have hΔX_split : ΔX = L * (C * ΔX) + W.pinv * (A * ΔX) := by
    calc ΔX = (L * C + W.pinv * A) * ΔX := by rw [lseAuxL_mul_add_pinv_mul hCA, Matrix.one_mul]
      _ = L * (C * ΔX) + W.pinv * (A * ΔX) := by rw [Matrix.add_mul, Matrix.mul_assoc,
          Matrix.mul_assoc]
  conv_lhs => rw [hΔX_split, hCΔX, hWAΔX]
  dsimp only [T₁, Q₂]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]; abel

private lemma spectralNorm_conj_sub_mul_le {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A ΔA : Matrix (Fin m) (Fin n) 𝕜} {C ΔC : Matrix (Fin p) (Fin n) 𝕜}
    (M : Matrix (Fin m) (Fin p) 𝕜) {ε : ℝ}
    (hΔA : spectralNorm ΔA ≤ ε * ‖A‖) (hΔC : spectralNorm ΔC ≤ ε * ‖C‖) :
    spectralNorm (ΔAᴴ - ΔCᴴ * Mᴴ) ≤ ε * (‖C‖ * spectralNorm M + ‖A‖) := by
  calc spectralNorm (ΔAᴴ - ΔCᴴ * Mᴴ)
      ≤ spectralNorm ΔAᴴ + spectralNorm ΔCᴴ * spectralNorm Mᴴ :=
        (spectralNorm_sub_le _ _).trans (add_le_add le_rfl (spectralNorm_mul_le _ _))
    _ = spectralNorm ΔA + spectralNorm ΔC * spectralNorm M := by
        rw [spectralNorm_conjTranspose, spectralNorm_conjTranspose, spectralNorm_conjTranspose]
    _ ≤ ε * ‖A‖ + (ε * ‖C‖) * spectralNorm M :=
        add_le_add hΔA (mul_le_mul_of_nonneg_right hΔC (spectralNorm_nonneg M))
    _ = ε * (‖C‖ * spectralNorm M + ‖A‖) := by ring

private lemma real_bootstrap_threshold {c₁ c₂ C₀ C₁ C₂ ε : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hε : ε ∈ Set.Icc 0 (1 / (2 * (1 + c₁ + c₂ + C₂)))) :
    ε ≤ 1 ∧ ε ^ 2 ≤ ε ∧ ε * c₁ ≤ 1 / 2 ∧ ε * c₂ ≤ 1 / 2 ∧ C₂ * ε ≤ 1 / 2 ∧
      0 ≤ C₁ + 2 * C₂ * (C₀ + C₁) := by
  rcases hε with ⟨hε0, hε_hi⟩
  set M := 1 + c₁ + c₂ + C₂
  have hM : 0 < M := by linarith
  have hεM : ε * M ≤ 1 / 2 := by
    calc ε * M ≤ (1 / (2 * M)) * M := mul_le_mul_of_nonneg_right hε_hi hM.le
      _ = 1 / 2 := by field_simp [hM.ne']
  have hε1 : ε ≤ 1 := by nlinarith
  refine ⟨hε1, by nlinarith, ?_, ?_, ?_, by positivity⟩
  · exact (mul_le_mul_of_nonneg_left (by linarith : c₁ ≤ M) hε0).trans hεM
  · exact (mul_le_mul_of_nonneg_left (by linarith : c₂ ≤ M) hε0).trans hεM
  · rw [mul_comm]; exact (mul_le_mul_of_nonneg_left (by linarith : C₂ ≤ M) hε0).trans hεM

private lemma real_bootstrap_quad {C₀ C₁ C₂ ε d t q₁ s : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hε0 : 0 ≤ ε) (hε_sq : ε ^ 2 ≤ ε) (hd : 0 ≤ d)
    (hC₂ε : C₂ * ε ≤ 1 / 2) (htri : d ≤ t + q₁ + s * d)
    (ht : t ≤ ε * C₀) (hq₁ : q₁ ≤ C₁ * ε ^ 2) (hs : s ≤ C₂ * ε) :
    d ≤ ε * C₀ + (C₁ + 2 * C₂ * (C₀ + C₁)) * ε ^ 2 := by
  have hs_half : s * d ≤ (1 / 2) * d := mul_le_mul_of_nonneg_right (hs.trans hC₂ε) hd
  have hq₁_lin : C₁ * ε ^ 2 ≤ C₁ * ε := mul_le_mul_of_nonneg_left hε_sq hC₁
  have hd_coarse : d ≤ 2 * (C₀ + C₁) * ε := by linarith
  have hsd_quad : s * d ≤ 2 * C₂ * (C₀ + C₁) * ε ^ 2 := by
    calc s * d ≤ (C₂ * ε) * (2 * (C₀ + C₁) * ε) :=
          mul_le_mul hs hd_coarse hd (mul_nonneg hC₂ hε0)
      _ = 2 * C₂ * (C₀ + C₁) * ε ^ 2 := by ring
  linarith

end PerturbationSensitivity

/-! ### 2. Cox–Higham (1999) Eq. 4.11 Main Forward-Error Bounds and Witness -/

section MainBounds

/-- **Denominator-free normwise forward-error perturbation bound for equality-constrained least
squares**: if `C.rank = p` and `(Matrix.fromRows C A).rank = n`, there exist `ε₀ > 0` and `K ≥ 0`
such that for all `ε ∈ [0, ε₀]` and all `ε`-bounded normwise perturbations `(ΔA, ΔB, ΔC, ΔD)`,
the perturbed system preserves `(C + ΔC).rank = p` and
`(Matrix.fromRows (C + ΔC) (A + ΔA)).rank = n`, and satisfies the Cox–Higham absolute bound. -/
theorem exists_lse_perturbation_abs_bound {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜)
    (hC : C.rank = p) (hCA : (Matrix.fromRows C A).rank = n) :
    ∃ ε₀ > 0, ∃ K ≥ 0, ∀ ε ∈ Set.Icc 0 ε₀,
      ∀ (ΔA : Matrix (Fin m) (Fin n) 𝕜) (ΔB : Matrix (Fin m) (Fin d) 𝕜)
        (ΔC : Matrix (Fin p) (Fin n) 𝕜) (ΔD : Matrix (Fin p) (Fin d) 𝕜),
        ‖ΔA‖ ≤ ε * ‖A‖ → ‖ΔB‖ ≤ ε * ‖B‖ → ‖ΔC‖ ≤ ε * ‖C‖ → ‖ΔD‖ ≤ ε * ‖D‖ →
        (C + ΔC).rank = p ∧
        (Matrix.fromRows (C + ΔC) (A + ΔA)).rank = n ∧
        ‖lseSol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD) - lseSol A B C D‖ ≤
          ε * (spectralNorm (lseAuxL A C) * (‖D‖ + ‖C‖ * ‖lseSol A B C D‖) +
            spectralNorm (A * lseNullProj C).pinv * (‖B‖ + ‖A‖ * ‖lseSol A B C D‖) +
            spectralNorm (A * lseNullProj C).pinv ^ 2 *
              (‖C‖ * spectralNorm (A * lseAuxL A C) + ‖A‖) * ‖lseResidual A B C D‖) +
          K * ε ^ 2 := by
  let W := A * lseNullProj C
  let L := lseAuxL A C
  let X := lseSol A B C D
  let R := lseResidual A B C D
  let G := W.pinv * W.pinvᴴ
  let w_sp := spectralNorm W.pinv
  let c_sp := spectralNorm C.pinv
  let l_sp := spectralNorm L
  let a_sp := spectralNorm A
  have hw_nn : 0 ≤ w_sp := spectralNorm_nonneg W.pinv
  have hc_nn : 0 ≤ c_sp := spectralNorm_nonneg C.pinv
  have hl_nn : 0 ≤ l_sp := spectralNorm_nonneg L
  have ha_nn : 0 ≤ a_sp := spectralNorm_nonneg A
  have hAL_nn : 0 ≤ spectralNorm (A * L) := spectralNorm_nonneg (A * L)
  have hAC_nn : 0 ≤ spectralNorm (A * C.pinv) := spectralNorm_nonneg (A * C.pinv)
  let c_rankC : ℝ := ‖C‖ * c_sp
  let c_rankCA : ℝ := l_sp * ‖C‖ + w_sp * ‖A‖
  let c_S : ℝ := ‖B‖ + ‖A‖ * ‖X‖
  let c_E1 : ℝ := w_sp ^ 2 * (‖C‖ * spectralNorm (A * C.pinv) + ‖A‖)
  let c_E2 : ℝ := w_sp ^ 2 * (6 * c_sp ^ 2 * ‖C‖ ^ 2 * a_sp + 2 * c_sp * ‖C‖ * ‖A‖)
  let C₀ : ℝ := l_sp * (‖D‖ + ‖C‖ * ‖X‖) + w_sp * c_S +
    w_sp ^ 2 * (‖C‖ * spectralNorm (A * L) + ‖A‖) * ‖R‖
  let C₁ : ℝ := c_E2 * ‖R‖ + (c_E1 + c_E2) * c_S
  let C₂ : ℝ := l_sp * ‖C‖ + (c_E1 + c_E2) * a_sp + (w_sp + c_E1 + c_E2) * ‖A‖
  have hc1_nn : 0 ≤ c_rankC := mul_nonneg (norm_nonneg C) hc_nn
  have hc2_nn : 0 ≤ c_rankCA := add_nonneg (mul_nonneg hl_nn (norm_nonneg C))
    (mul_nonneg hw_nn (norm_nonneg A))
  have hcS_nn : 0 ≤ c_S := add_nonneg (norm_nonneg B) (mul_nonneg (norm_nonneg A) (norm_nonneg X))
  have hcE1_nn : 0 ≤ c_E1 := mul_nonneg (sq_nonneg w_sp)
    (add_nonneg (mul_nonneg (norm_nonneg C) hAC_nn) (norm_nonneg A))
  have hcE2_nn : 0 ≤ c_E2 := by
    dsimp only [c_E2]; positivity
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp only [C₀]; positivity
  have hC₁_nn : 0 ≤ C₁ := add_nonneg (mul_nonneg hcE2_nn (norm_nonneg R))
    (mul_nonneg (add_nonneg hcE1_nn hcE2_nn) hcS_nn)
  have hC₂_nn : 0 ≤ C₂ := by
    dsimp only [C₂]; positivity
  let ε₀ : ℝ := 1 / (2 * (1 + c_rankC + c_rankCA + C₂))
  have hε₀_pos : 0 < ε₀ := div_pos zero_lt_one (by linarith)
  let K : ℝ := C₁ + 2 * C₂ * (C₀ + C₁)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hG_le : spectralNorm G ≤ w_sp ^ 2 := by
    calc spectralNorm G ≤ spectralNorm W.pinv * spectralNorm W.pinvᴴ := spectralNorm_mul_le _ _
      _ = w_sp ^ 2 := by rw [spectralNorm_conjTranspose, sq]
  refine ⟨ε₀, hε₀_pos, K, hK_nn, fun ε hε ΔA ΔB ΔC ΔD hΔA hΔB hΔC hΔD ↦ ?_⟩
  obtain ⟨hε1, hε_sq, hε_c1, hε_c2, hC₂ε, -⟩ :=
    real_bootstrap_threshold hc1_nn hc2_nn hC₀_nn hC₁_nn hC₂_nn hε
  have hε0 : 0 ≤ ε := hε.1
  have hΔA_sp : spectralNorm ΔA ≤ ε * ‖A‖ := (spectralNorm_le_frobenius ΔA).trans hΔA
  have hΔC_sp : spectralNorm ΔC ≤ ε * ‖C‖ := (spectralNorm_le_frobenius ΔC).trans hΔC
  have hsmall_C : spectralNorm ΔC * spectralNorm C.pinv ≤ 1 / 2 := by
    calc spectralNorm ΔC * c_sp ≤ (ε * ‖C‖) * c_sp := mul_le_mul_of_nonneg_right hΔC_sp hc_nn
      _ = ε * c_rankC := by dsimp only [c_rankC]; ring
      _ ≤ 1 / 2 := hε_c1
  obtain ⟨hChat_rank, -, hChat_pinv_le, hChat_diff_le⟩ :=
    perturbed_fullRowRank_pinv_bounds hC hsmall_C
  have hsmall_CA : spectralNorm (L * ΔC + W.pinv * ΔA) ≤ 1 / 2 := by
    calc spectralNorm (L * ΔC + W.pinv * ΔA)
        ≤ l_sp * spectralNorm ΔC + w_sp * spectralNorm ΔA :=
          (spectralNorm_add_le _ _).trans (add_le_add (spectralNorm_mul_le _ _)
            (spectralNorm_mul_le _ _))
      _ ≤ l_sp * (ε * ‖C‖) + w_sp * (ε * ‖A‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hΔC_sp hl_nn)
            (mul_le_mul_of_nonneg_left hΔA_sp hw_nn)
      _ = ε * c_rankCA := by dsimp only [c_rankCA]; ring
      _ ≤ 1 / 2 := hε_c2
  refine ⟨hChat_rank, perturbed_fromRows_fullColRank hCA hsmall_CA, ?_⟩
  let C_hat := C + ΔC
  let ΔX := lseSol (A + ΔA) (B + ΔB) C_hat (D + ΔD) - X
  let S := ΔB - ΔA * X
  let E₁ := G * (ΔAᴴ - ΔCᴴ * (A * C.pinv)ᴴ)
  let E₂ := -(G * ΔCᴴ * (C_hat.pinv - C.pinv)ᴴ * Aᴴ) - G * ΔCᴴ * C_hat.pinvᴴ * ΔAᴴ
  let T₁ := L * (ΔD - ΔC * X) + W.pinv * S + G * (ΔAᴴ - ΔCᴴ * (A * L)ᴴ) * R
  let Q₁ := E₂ * R + (E₁ + E₂) * S
  let Q₂ := -(L * ΔC) - (E₁ + E₂) * A - (W.pinv + E₁ + E₂) * ΔA
  have hdecomp : ΔX = T₁ + Q₁ + Q₂ * ΔX :=
    lse_error_decomposition A ΔA B ΔB C ΔC D ΔD hC hCA hChat_rank
  have hS_norm : ‖S‖ ≤ ε * c_S := by
    calc ‖S‖ ≤ ‖ΔB‖ + spectralNorm ΔA * ‖X‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (frobenius_mul_le_spectralNorm_left ΔA X))
      _ ≤ ε * ‖B‖ + (ε * ‖A‖) * ‖X‖ :=
          add_le_add hΔB (mul_le_mul_of_nonneg_right hΔA_sp (norm_nonneg X))
      _ = ε * c_S := by dsimp only [c_S]; ring
  have hT₁_norm : ‖T₁‖ ≤ ε * C₀ := by
    have hD_sub : ‖ΔD - ΔC * X‖ ≤ ε * (‖D‖ + ‖C‖ * ‖X‖) := by
      calc ‖ΔD - ΔC * X‖ ≤ ‖ΔD‖ + spectralNorm ΔC * ‖X‖ :=
            (norm_sub_le _ _).trans (add_le_add le_rfl (frobenius_mul_le_spectralNorm_left ΔC X))
        _ ≤ ε * ‖D‖ + (ε * ‖C‖) * ‖X‖ :=
            add_le_add hΔD (mul_le_mul_of_nonneg_right hΔC_sp (norm_nonneg X))
        _ = ε * (‖D‖ + ‖C‖ * ‖X‖) := by ring
    have ht1 : ‖L * (ΔD - ΔC * X)‖ ≤ l_sp * (ε * (‖D‖ + ‖C‖ * ‖X‖)) :=
      (frobenius_mul_le_spectralNorm_left L _).trans (mul_le_mul_of_nonneg_left hD_sub hl_nn)
    have ht2 : ‖W.pinv * S‖ ≤ w_sp * (ε * c_S) :=
      (frobenius_mul_le_spectralNorm_left W.pinv S).trans (mul_le_mul_of_nonneg_left hS_norm hw_nn)
    have ht3 : ‖G * (ΔAᴴ - ΔCᴴ * (A * L)ᴴ) * R‖ ≤
        w_sp ^ 2 * (ε * (‖C‖ * spectralNorm (A * L) + ‖A‖)) * ‖R‖ := by
      have hmid := spectralNorm_conj_sub_mul_le (A * L) hΔA_sp hΔC_sp
      have hGM : spectralNorm (G * (ΔAᴴ - ΔCᴴ * (A * L)ᴴ)) ≤
          w_sp ^ 2 * (ε * (‖C‖ * spectralNorm (A * L) + ‖A‖)) :=
        (spectralNorm_mul_le _ _).trans (mul_le_mul hG_le hmid (spectralNorm_nonneg _)
          (sq_nonneg w_sp))
      exact (frobenius_mul_le_spectralNorm_left _ R).trans
        (mul_le_mul_of_nonneg_right hGM (norm_nonneg R))
    have hT₁_tri : ‖T₁‖ ≤
        ‖L * (ΔD - ΔC * X)‖ + ‖W.pinv * S‖ + ‖G * (ΔAᴴ - ΔCᴴ * (A * L)ᴴ) * R‖ := by
      have h12 := norm_add_le (L * (ΔD - ΔC * X)) (W.pinv * S)
      have h123 := norm_add_le (L * (ΔD - ΔC * X) + W.pinv * S)
        (G * (ΔAᴴ - ΔCᴴ * (A * L)ᴴ) * R)
      linarith
    have hC₀_id : l_sp * (ε * (‖D‖ + ‖C‖ * ‖X‖)) + w_sp * (ε * c_S) +
        w_sp ^ 2 * (ε * (‖C‖ * spectralNorm (A * L) + ‖A‖)) * ‖R‖ = ε * C₀ := by
      dsimp only [C₀]; ring
    linarith
  have hE₁_sp : spectralNorm E₁ ≤ ε * c_E1 := by
    have hmid := spectralNorm_conj_sub_mul_le (A * C.pinv) hΔA_sp hΔC_sp
    have hE₁_mul := spectralNorm_mul_le G (ΔAᴴ - ΔCᴴ * (A * C.pinv)ᴴ)
    have hmul : spectralNorm G * spectralNorm (ΔAᴴ - ΔCᴴ * (A * C.pinv)ᴴ) ≤
        w_sp ^ 2 * (ε * (‖C‖ * spectralNorm (A * C.pinv) + ‖A‖)) :=
      mul_le_mul hG_le hmid (spectralNorm_nonneg _) (sq_nonneg w_sp)
    have hcE1_id : w_sp ^ 2 * (ε * (‖C‖ * spectralNorm (A * C.pinv) + ‖A‖)) = ε * c_E1 := by
      dsimp only [c_E1]; ring
    linarith
  have hE₂_sp : spectralNorm E₂ ≤ ε ^ 2 * c_E2 := by
    have hdiff_ε : spectralNorm (C_hat.pinv - C.pinv) ≤ 6 * c_sp ^ 2 * (ε * ‖C‖) :=
      hChat_diff_le.trans (mul_le_mul_of_nonneg_left hΔC_sp (by positivity))
    have ht1 : spectralNorm (-(G * ΔCᴴ * (C_hat.pinv - C.pinv)ᴴ * Aᴴ)) ≤
        w_sp ^ 2 * (ε * ‖C‖) * (6 * c_sp ^ 2 * (ε * ‖C‖)) * a_sp := by
      rw [spectralNorm_neg]
      have h4 := spectralNorm_mul₄_le G ΔCᴴ (C_hat.pinv - C.pinv)ᴴ Aᴴ
      rw [spectralNorm_conjTranspose, spectralNorm_conjTranspose, spectralNorm_conjTranspose] at h4
      have h12 : spectralNorm G * spectralNorm ΔC ≤ w_sp ^ 2 * (ε * ‖C‖) :=
        mul_le_mul hG_le hΔC_sp (spectralNorm_nonneg _) (sq_nonneg w_sp)
      have h123 : spectralNorm G * spectralNorm ΔC * spectralNorm (C_hat.pinv - C.pinv) ≤
          w_sp ^ 2 * (ε * ‖C‖) * (6 * c_sp ^ 2 * (ε * ‖C‖)) :=
        mul_le_mul h12 hdiff_ε (spectralNorm_nonneg _) (by positivity)
      exact h4.trans (mul_le_mul_of_nonneg_right h123 ha_nn)
    have ht2 : spectralNorm (G * ΔCᴴ * C_hat.pinvᴴ * ΔAᴴ) ≤
        w_sp ^ 2 * (ε * ‖C‖) * (2 * c_sp) * (ε * ‖A‖) := by
      have h4 := spectralNorm_mul₄_le G ΔCᴴ C_hat.pinvᴴ ΔAᴴ
      rw [spectralNorm_conjTranspose, spectralNorm_conjTranspose, spectralNorm_conjTranspose] at h4
      have h12 : spectralNorm G * spectralNorm ΔC ≤ w_sp ^ 2 * (ε * ‖C‖) :=
        mul_le_mul hG_le hΔC_sp (spectralNorm_nonneg _) (sq_nonneg w_sp)
      have h123 : spectralNorm G * spectralNorm ΔC * spectralNorm C_hat.pinv ≤
          w_sp ^ 2 * (ε * ‖C‖) * (2 * c_sp) :=
        mul_le_mul h12 hChat_pinv_le (spectralNorm_nonneg _) (by positivity)
      exact h4.trans (mul_le_mul h123 hΔA_sp (spectralNorm_nonneg _) (by positivity))
    have hE₂_tri := spectralNorm_sub_le (-(G * ΔCᴴ * (C_hat.pinv - C.pinv)ᴴ * Aᴴ))
      (G * ΔCᴴ * C_hat.pinvᴴ * ΔAᴴ)
    have hcE2_id : w_sp ^ 2 * (ε * ‖C‖) * (6 * c_sp ^ 2 * (ε * ‖C‖)) * a_sp +
        w_sp ^ 2 * (ε * ‖C‖) * (2 * c_sp) * (ε * ‖A‖) = ε ^ 2 * c_E2 := by
      dsimp only [c_E2]; ring
    linarith
  have hE12_sp : spectralNorm (E₁ + E₂) ≤ ε * (c_E1 + c_E2) := by
    have htri := spectralNorm_add_le E₁ E₂
    have hE₂_lin : ε ^ 2 * c_E2 ≤ ε * c_E2 := mul_le_mul_of_nonneg_right hε_sq hcE2_nn
    linarith
  have hQ₁_norm : ‖Q₁‖ ≤ C₁ * ε ^ 2 := by
    have h1 : ‖E₂ * R‖ ≤ (ε ^ 2 * c_E2) * ‖R‖ :=
      (frobenius_mul_le_spectralNorm_left E₂ R).trans
        (mul_le_mul_of_nonneg_right hE₂_sp (norm_nonneg R))
    have h2 : ‖(E₁ + E₂) * S‖ ≤ (ε * (c_E1 + c_E2)) * (ε * c_S) :=
      (frobenius_mul_le_spectralNorm_left (E₁ + E₂) S).trans
        (mul_le_mul hE12_sp hS_norm (norm_nonneg S) (by positivity))
    have htri := norm_add_le (E₂ * R) ((E₁ + E₂) * S)
    have hC₁_id : (ε ^ 2 * c_E2) * ‖R‖ + (ε * (c_E1 + c_E2)) * (ε * c_S) = C₁ * ε ^ 2 := by
      dsimp only [C₁]; ring
    linarith
  have hQ₂_sp : spectralNorm Q₂ ≤ C₂ * ε := by
    have h1 : spectralNorm (-(L * ΔC)) ≤ l_sp * (ε * ‖C‖) := by
      rw [spectralNorm_neg]
      exact (spectralNorm_mul_le L ΔC).trans (mul_le_mul_of_nonneg_left hΔC_sp hl_nn)
    have h2 : spectralNorm ((E₁ + E₂) * A) ≤ (ε * (c_E1 + c_E2)) * a_sp :=
      (spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hE12_sp ha_nn)
    have hW12 : spectralNorm (W.pinv + E₁ + E₂) ≤ w_sp + c_E1 + c_E2 := by
      have hlin : ε * (c_E1 + c_E2) ≤ 1 * (c_E1 + c_E2) :=
        mul_le_mul_of_nonneg_right hε1 (add_nonneg hcE1_nn hcE2_nn)
      have htri : spectralNorm (W.pinv + E₁ + E₂) ≤ w_sp + spectralNorm (E₁ + E₂) := by
        rw [add_assoc]; exact spectralNorm_add_le W.pinv (E₁ + E₂)
      linarith
    have h3 : spectralNorm ((W.pinv + E₁ + E₂) * ΔA) ≤ (w_sp + c_E1 + c_E2) * (ε * ‖A‖) :=
      (spectralNorm_mul_le _ _).trans (mul_le_mul hW12 hΔA_sp (spectralNorm_nonneg ΔA)
        (by positivity))
    have hQ₂_tri : spectralNorm Q₂ ≤
        spectralNorm (-(L * ΔC)) + spectralNorm ((E₁ + E₂) * A) +
          spectralNorm ((W.pinv + E₁ + E₂) * ΔA) := by
      have h12 := spectralNorm_sub_le (-(L * ΔC)) ((E₁ + E₂) * A)
      have h123 := spectralNorm_sub_le (-(L * ΔC) - (E₁ + E₂) * A) ((W.pinv + E₁ + E₂) * ΔA)
      linarith
    have hC₂_id : l_sp * (ε * ‖C‖) + (ε * (c_E1 + c_E2)) * a_sp + (w_sp + c_E1 + c_E2) * (ε * ‖A‖) =
        C₂ * ε := by
      dsimp only [C₂]; ring
    linarith
  have htri : ‖ΔX‖ ≤ ‖T₁‖ + ‖Q₁‖ + spectralNorm Q₂ * ‖ΔX‖ := by
    have h12 := norm_add_le T₁ Q₁
    have h123 : ‖ΔX‖ ≤ ‖T₁ + Q₁‖ + ‖Q₂ * ΔX‖ :=
      (congrArg norm hdecomp).le.trans (norm_add_le (T₁ + Q₁) (Q₂ * ΔX))
    have hQ₂ΔX := frobenius_mul_le_spectralNorm_left Q₂ ΔX
    linarith
  exact real_bootstrap_quad hC₁_nn hC₂_nn hε0 hε_sq (norm_nonneg ΔX) hC₂ε htri hT₁_norm hQ₁_norm
    hQ₂_sp

/-- **Cox–Higham (1999) Eq. 4.11 uniform relative forward-error bound**: for nonzero `A`, `C`,
and `X = lseSol A B C D` with `C.rank = p` and `(Matrix.fromRows C A).rank = n`, there exist
`ε₀ > 0` and `K ≥ 0` such that for all `ε ∈ [0, ε₀]` and all `ε`-bounded normwise perturbations
`(ΔA, ΔB, ΔC, ΔD)`, the perturbed system preserves full row and stacked column ranks and satisfies
`‖X̂ - X‖_F / ‖X‖_F ≤ ε * lseRelBoundCoeff A B C D + K * ε ^ 2`. -/
theorem exists_lse_perturbation_rel_bound {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜)
    (hC : C.rank = p) (hCA : (Matrix.fromRows C A).rank = n)
    (hA : A ≠ 0) (hC0 : C ≠ 0) (hX : lseSol A B C D ≠ 0) :
    ∃ ε₀ > 0, ∃ K ≥ 0, ∀ ε ∈ Set.Icc 0 ε₀,
      ∀ (ΔA : Matrix (Fin m) (Fin n) 𝕜) (ΔB : Matrix (Fin m) (Fin d) 𝕜)
        (ΔC : Matrix (Fin p) (Fin n) 𝕜) (ΔD : Matrix (Fin p) (Fin d) 𝕜),
        ‖ΔA‖ ≤ ε * ‖A‖ → ‖ΔB‖ ≤ ε * ‖B‖ → ‖ΔC‖ ≤ ε * ‖C‖ → ‖ΔD‖ ≤ ε * ‖D‖ →
        (C + ΔC).rank = p ∧
        (Matrix.fromRows (C + ΔC) (A + ΔA)).rank = n ∧
        ‖lseSol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD) - lseSol A B C D‖ / ‖lseSol A B C D‖ ≤
          ε * lseRelBoundCoeff A B C D + K * ε ^ 2 := by
  obtain ⟨ε₀, hε₀_pos, K_abs, hK_abs_nn, habs⟩ :=
    exists_lse_perturbation_abs_bound A B C D hC hCA
  have hAnz : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  have hCnz : ‖C‖ ≠ 0 := norm_ne_zero_iff.mpr hC0
  have hX_pos : 0 < ‖lseSol A B C D‖ := norm_pos_iff.mpr hX
  have hXnz : ‖lseSol A B C D‖ ≠ 0 := hX_pos.ne'
  refine ⟨ε₀, hε₀_pos, K_abs / ‖lseSol A B C D‖, div_nonneg hK_abs_nn hX_pos.le,
    fun ε hε ΔA ΔB ΔC ΔD hΔA hΔB hΔC hΔD ↦ ?_⟩
  obtain ⟨hrankC, hrankCA, hbound⟩ := habs ε hε ΔA ΔB ΔC ΔD hΔA hΔB hΔC hΔD
  refine ⟨hrankC, hrankCA, (div_le_div_of_nonneg_right hbound hX_pos.le).trans_eq ?_⟩
  rw [lseRelBoundCoeff_def, lseCondA_def, lseCondB_def]
  field_simp [hAnz, hCnz, hXnz]

/-- **Cox–Higham (1999) Eq. 4.11 asymptotic `O(ε²)` relative forward-error bound**: for any
`ε`-indexed perturbation family `(ΔA ε, ΔB ε, ΔC ε, ΔD ε)` satisfying the normwise Frobenius
bounds for `0 ≤ ε`, there exists `r : ℝ → ℝ` with `r =O[nhdsWithin 0 (Set.Ici 0)] (fun ε ↦ ε ^ 2)`
such that eventually as `ε → 0⁺`, the perturbed ranks are preserved and
`‖X̂(ε) - X‖_F / ‖X‖_F ≤ ε * lseRelBoundCoeff A B C D + r ε`. -/
theorem exists_isBigO_lse_perturbation_rel_bound {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜)
    (hC : C.rank = p) (hCA : (Matrix.fromRows C A).rank = n)
    (hA : A ≠ 0) (hC0 : C ≠ 0) (hX : lseSol A B C D ≠ 0)
    (ΔA : ℝ → Matrix (Fin m) (Fin n) 𝕜) (ΔB : ℝ → Matrix (Fin m) (Fin d) 𝕜)
    (ΔC : ℝ → Matrix (Fin p) (Fin n) 𝕜) (ΔD : ℝ → Matrix (Fin p) (Fin d) 𝕜)
    (hΔA : ∀ ⦃ε : ℝ⦄, 0 ≤ ε → ‖ΔA ε‖ ≤ ε * ‖A‖)
    (hΔB : ∀ ⦃ε : ℝ⦄, 0 ≤ ε → ‖ΔB ε‖ ≤ ε * ‖B‖)
    (hΔC : ∀ ⦃ε : ℝ⦄, 0 ≤ ε → ‖ΔC ε‖ ≤ ε * ‖C‖)
    (hΔD : ∀ ⦃ε : ℝ⦄, 0 ≤ ε → ‖ΔD ε‖ ≤ ε * ‖D‖) :
    ∃ r : ℝ → ℝ,
      r =O[nhdsWithin 0 (Set.Ici 0)] (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ici 0),
        (C + ΔC ε).rank = p ∧
        (Matrix.fromRows (C + ΔC ε) (A + ΔA ε)).rank = n ∧
        ‖lseSol (A + ΔA ε) (B + ΔB ε) (C + ΔC ε) (D + ΔD ε) - lseSol A B C D‖ /
            ‖lseSol A B C D‖ ≤
          ε * lseRelBoundCoeff A B C D + r ε := by
  obtain ⟨ε₀, hε₀_pos, K, hK_nn, hrel⟩ :=
    exists_lse_perturbation_rel_bound A B C D hC hCA hA hC0 hX
  refine ⟨fun ε ↦ K * ε ^ 2, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨K, Filter.Eventually.of_forall fun ε ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
  · filter_upwards [Icc_mem_nhdsGE hε₀_pos] with ε hε
    exact hrel ε hε (ΔA ε) (ΔB ε) (ΔC ε) (ΔD ε) (hΔA hε.1) (hΔB hε.1) (hΔC hε.1) (hΔD hε.1)

/-- Concrete non-degenerate `2 × 2` witness over `ℝ` with nontrivial constraint and nonzero
residual satisfying every hypothesis of `exists_lse_perturbation_rel_bound`. -/
theorem exists_nondegenerate_lse_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ),
      C.rank = 1 ∧ (Matrix.fromRows C A).rank = 2 ∧
      A ≠ 0 ∧ C ≠ 0 ∧ lseSol A B C D ≠ 0 ∧ lseResidual A B C D ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)], ![3]]
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  have hA_ne : A ≠ 0 := one_ne_zero
  have hC_ne : C ≠ 0 := fun h0 ↦ by simpa [C] using congrArg (fun M ↦ M 0 0) h0
  have hCC : C * Cᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [C, Matrix.mul_apply, Fin.sum_univ_two]
  have hC_rank : C.rank = 1 := by
    refine le_antisymm (by simpa using C.rank_le_card_height) ?_
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank ≤ C.rank := by
      rw [← hCC]; exact Matrix.rank_mul_le_left C Cᵀ
    simpa using h1
  have hCA_rank : (Matrix.fromRows C A).rank = 2 := by
    have hinj : Function.Injective (Matrix.fromRows C A).mulVec := fun u v huv ↦ funext fun i ↦ by
      simpa [A, Matrix.fromRows_apply_inr, Matrix.one_mulVec] using congrFun huv (Sum.inr i)
    exact ((Matrix.fromRows C A).rank_eq_card_iff_mulVec_injective.mpr hinj).trans
      (Fintype.card_fin 2)
  have hCX : C * lseSol A B C D = D := mul_lseSol_eq A B D hC_rank
  have hX_ne : lseSol A B C D ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.mul_zero] at hCX
    have h10 := congrArg (fun M ↦ M 0 0) hCX
    simp [D] at h10
  have hX00 : lseSol A B C D 0 0 = 1 := by
    have h00 := congrArg (fun M ↦ M 0 0) hCX
    simpa [C, D, Matrix.mul_apply, Fin.sum_univ_two] using h00
  have hR_ne : lseResidual A B C D ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M ↦ M 0 0) h0
    simp [lseResidual_def, A, B, hX00] at h00
    norm_num at h00
  exact ⟨A, B, C, D, hC_rank, hCA_rank, hA_ne, hC_ne, hX_ne, hR_ne⟩

end MainBounds

end Papers.arxiv_2412_11059
