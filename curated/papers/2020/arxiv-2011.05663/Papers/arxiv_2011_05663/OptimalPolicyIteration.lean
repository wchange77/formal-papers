module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiang Zhou, Dewei Li, Furong Gao,
   "Optimal Synchronization Control for Heterogeneous Multi-Agent Systems: Online Adaptive
   Learning Solutions", arXiv:2011.05663 (v1), https://arxiv.org/abs/2011.05663. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05663.Defs

import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Optimal Synchronization Control via Distributed Policy Iteration

This module formalizes the completion-of-the-square equivalence between the cross-term
continuous-time algebraic Riccati equation (CARE) and a standard cross-term-free CARE, the
closed-loop ARE identity, the policy-evaluation Lyapunov equation, Theorem 2 (monotonicity and
convergence of Kleinman policy iteration), and infinite-horizon quadratic cost optimality for
`arXiv:2011.05663v1`.

## Main declarations

- `Papers.arxiv_2011_05663.crossReducedR_posDef`,
  `Papers.arxiv_2011_05663.transpose_D_mul_crossReducedC`,
  `Papers.arxiv_2011_05663.crossTermCareGain_eq_add_careGain`,
  `Papers.arxiv_2011_05663.closedLoop_eq_reduced_closedLoop`,
  `Papers.arxiv_2011_05663.outputCostGram_eq_reduced_add_sq`,
  `Papers.arxiv_2011_05663.crossTermCareResidual_eq_careResidual`,
  `Papers.arxiv_2011_05663.isCrossTermStabilizingCARE_iff_isStabilizingCARE`:
  completing-the-square reduction from the cross-term CARE (Eqs. (36)–(40))
  to a standard CARE on `(crossReducedA, B_c, crossReducedR, crossReducedCᵀ * crossReducedC)`.
- `Papers.arxiv_2011_05663.crossTermCareResidual_eq_closedLoop_lyapunov`,
  `Papers.arxiv_2011_05663.piEvalLyapunov_spec`,
  `Papers.arxiv_2011_05663.piEvalLyapunov_unique`: closed-loop ARE identity (Eq. (41))
  and existence/uniqueness of the policy-evaluation Lyapunov solution (Eq. (42)).
- `Papers.arxiv_2011_05663.existsUnique_crossTermStabilizingCARE`,
  `Papers.arxiv_2011_05663.piIterate_isHurwitzStable`,
  `Papers.arxiv_2011_05663.piIterate_antitone_and_ge_star`,
  `Papers.arxiv_2011_05663.piIterate_tendsto_star`,
  `Papers.arxiv_2011_05663.posDef_star_of_isObservable`,
  `Papers.arxiv_2011_05663.theorem2_distributed_pi_convergence`: Theorem 2 establishing
  closed-loop Hurwitz stability, Loewner monotonicity, and convergence of Kleinman policy
  iteration (Eqs. (42)–(44)) to the unique stabilizing CARE solution.
- `Papers.arxiv_2011_05663.quadCost_eq_dotProduct_piEvalLyapunov`,
  `Papers.arxiv_2011_05663.dotProduct_star_le_dotProduct_piEvalLyapunov`: finite- and
  infinite-horizon quadratic cost evaluation and optimality of the stabilizing CARE gain.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2011.05663v1`), Section 4:
- Output cost and cross-term CARE (`template.tex` lines 476–518, Eqs. (34)–(40)).
- Policy-iteration algorithm (`template.tex` lines 536–566, Algorithm 1, Eqs. (42)–(44)).
- Theorem 2 and proof (`template.tex` lines 571–590).

## Formalization notes

Algorithm 1 (Eq. (44)) in `template.tex` prints a minus sign in the gain update
`K_{ic}^{[k+1]} = -(D_{ic}ᵀ D_{ic})⁻¹ (D_{ic}ᵀ C_{ic} + B_{ic}ᵀ P_{ic}^{[k]})` opposite to
Eq. (39) and `\tilde{u}_i = -K_{ic} X_i` (Eqs. (35), (38)); see `README.md`
(`## Formalization Notes`). Here `piIterate` uses the sign-consistent gain `crossTermCareGain`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2011_05663

section PrivateHelpers

private lemma isSymm_transpose_mul_self {m p : ℕ} (D_c : Matrix (Fin p) (Fin m) ℝ) :
    (D_cᵀ * D_c).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← hM.eq, vecMul_transpose, dotProduct_comm, hM.eq]

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma posSemidef_transpose_mul_self {p m : ℕ} (M : Matrix (Fin p) (Fin m) ℝ) :
    (Mᵀ * M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  · rw [star_trivial, ← Matrix.mulVec_mulVec, dotProduct_comm, transpose_mulVec_dotProduct]
    exact dotProduct_self_star_nonneg (M *ᵥ x)

private lemma hasDerivAt_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ} {df dg : n → ℝ}
    {t : ℝ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (df ⬝ᵥ g t + f t ⬝ᵥ dg) t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

private lemma hasDerivAt_quadForm_const {n : Type*} [Fintype n] {z : ℝ → n → ℝ} {dz : n → ℝ}
    {P : Matrix n n ℝ} {t : ℝ} (hPsymm : P.IsSymm) (hz : HasDerivAt z dz t) :
    HasDerivAt (fun τ ↦ z τ ⬝ᵥ (P *ᵥ z τ)) (2 * (dz ⬝ᵥ (P *ᵥ z t))) t := by
  have hPz : HasDerivAt (fun τ ↦ P *ᵥ z τ) (P *ᵥ dz) t :=
    hasDerivAt_pi.mpr fun i ↦ by
      simpa only [mulVec, dotProduct, Pi.mul_apply] using
        HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp hz j).const_mul (P i j)
  convert hasDerivAt_dotProduct hz hPz using 1
  rw [dotProduct_mulVec_symm hPsymm (z t) dz]; ring

private lemma hasDerivAt_matrix_mulVec {n : Type*} [Fintype n] {M : ℝ → Matrix n n ℝ}
    {M' : Matrix n n ℝ} {z : ℝ → n → ℝ} {dz : n → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hz : HasDerivAt z dz t) :
    HasDerivAt (fun τ ↦ M τ *ᵥ z τ) (M' *ᵥ z t + M t *ᵥ dz) t :=
  hasDerivAt_pi.mpr fun i ↦ by
    simpa only [mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).mul (hasDerivAt_pi.mp hz j)

end PrivateHelpers

/-! ### 1. Completing-the-Square Equivalence to Standard CARE -/

section CompletingTheSquare

/-- When `D_cᵀ * D_c` is invertible, `crossReducedR D_c = D_cᵀ * D_c` is positive definite. -/
theorem crossReducedR_posDef {m p : ℕ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    (hD : IsUnit (D_cᵀ * D_c)) : (crossReducedR D_c).PosDef := by
  rw [crossReducedR_def, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_transpose_mul_self D_c).isHermitian, fun v hv ↦ ?_⟩
  rw [star_trivial]
  have hnn : 0 ≤ v ⬝ᵥ ((D_cᵀ * D_c) *ᵥ v) := by
    simpa only [star_trivial] using
      (posSemidef_transpose_mul_self D_c).dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hnn fun heq ↦ hv ?_
  have hDv0 : D_c *ᵥ v = 0 := by
    have hdot : (D_c *ᵥ v) ⬝ᵥ (D_c *ᵥ v) = 0 := by
      rw [← transpose_mulVec_dotProduct, Matrix.mulVec_mulVec,
        dotProduct_comm ((D_cᵀ * D_c) *ᵥ v)]
      exact heq.symm
    exact dotProduct_self_eq_zero.mp hdot
  have hDDv0 : (D_cᵀ * D_c) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hDv0, Matrix.mulVec_zero]
  obtain ⟨u, hu⟩ := hD
  have h1 : (((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ) *
      (u : Matrix (Fin m) (Fin m) ℝ)) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hu, hDDv0, Matrix.mulVec_zero]
  rwa [Units.inv_mul, Matrix.one_mulVec] at h1

/-- Orthogonality of `D_c` to the reduced output matrix `crossReducedC C_c D_c`:
`D_cᵀ * crossReducedC C_c D_c = 0`. -/
theorem transpose_D_mul_crossReducedC {N_aug m p : ℕ} (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    {D_c : Matrix (Fin p) (Fin m) ℝ} (hD : IsUnit (D_cᵀ * D_c)) :
    D_cᵀ * crossReducedC C_c D_c = 0 := by
  have hD_det : IsUnit (D_cᵀ * D_c).det := (Matrix.isUnit_iff_isUnit_det _).mp hD
  rw [crossReducedC_def, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hD_det,
    Matrix.one_mul, sub_self, Matrix.zero_mul]

/-- Decomposition of the cross-term CARE gain into the feedforward shift `(D_cᵀ D_c)⁻¹ D_cᵀ C_c`
plus the standard CARE gain `Matrix.careGain B_c (crossReducedR D_c) P`. -/
theorem crossTermCareGain_eq_add_careGain {N_aug m p : ℕ}
    (B_c : Matrix (Fin N_aug) (Fin m) ℝ) (C_c : Matrix (Fin p) (Fin N_aug) ℝ)
    (D_c : Matrix (Fin p) (Fin m) ℝ) (P : Matrix (Fin N_aug) (Fin N_aug) ℝ) :
    crossTermCareGain B_c C_c D_c P =
      (D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c) + Matrix.careGain B_c (crossReducedR D_c) P := by
  rw [crossTermCareGain_def, Matrix.careGain_def, crossReducedR_def, Matrix.mul_add,
    Matrix.mul_assoc]

/-- Shifted closed-loop drift identity: `A_c - B_c * K = Â_c - B_c * (K - R⁻¹ D_cᵀ C_c)`. -/
theorem closedLoop_eq_reduced_closedLoop {N_aug m p : ℕ}
    (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ) (B_c : Matrix (Fin N_aug) (Fin m) ℝ)
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) (D_c : Matrix (Fin p) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin N_aug) ℝ) :
    A_c - B_c * K =
      crossReducedA A_c B_c C_c D_c - B_c * (K - (D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c)) := by
  rw [crossReducedA_def, Matrix.mul_sub]
  abel

/-- The closed-loop matrix under `crossTermCareGain` coincides with `Matrix.careClosedLoop` of the
reduced system `(crossReducedA, B_c, crossReducedR)`. -/
theorem closedLoop_crossTermCareGain_eq_careClosedLoop {N_aug m p : ℕ}
    (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ) (B_c : Matrix (Fin N_aug) (Fin m) ℝ)
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) (D_c : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin N_aug) (Fin N_aug) ℝ) :
    A_c - B_c * crossTermCareGain B_c C_c D_c P =
      Matrix.careClosedLoop (crossReducedA A_c B_c C_c D_c) B_c (crossReducedR D_c) P := by
  rw [closedLoop_eq_reduced_closedLoop A_c B_c C_c D_c,
    crossTermCareGain_eq_add_careGain, add_sub_cancel_left, Matrix.careClosedLoop_def]

/-- Completing-the-square identity for the closed-loop output cost Gramian (Eq. (36)):
`(C_c - D_c K)ᵀ (C_c - D_c K) = Ĉ_cᵀ Ĉ_c + (K - R⁻¹ D_cᵀ C_c)ᵀ R (K - R⁻¹ D_cᵀ C_c)`. -/
theorem outputCostGram_eq_reduced_add_sq {N_aug m p : ℕ}
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) {D_c : Matrix (Fin p) (Fin m) ℝ}
    (hD : IsUnit (D_cᵀ * D_c)) (K : Matrix (Fin m) (Fin N_aug) ℝ) :
    (C_c - D_c * K)ᵀ * (C_c - D_c * K) =
      (crossReducedC C_c D_c)ᵀ * (crossReducedC C_c D_c) +
        (K - (D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c))ᵀ * (crossReducedR D_c) *
          (K - (D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c)) := by
  set K₀ : Matrix (Fin m) (Fin N_aug) ℝ := (D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c)
  set Chat : Matrix (Fin p) (Fin N_aug) ℝ := crossReducedC C_c D_c
  generalize hΔK : K - K₀ = ΔK
  have hK : K = K₀ + ΔK := by rw [← hΔK, add_sub_cancel]
  have hChat : C_c - D_c * K₀ = Chat := by
    dsimp only [Chat]
    rw [crossReducedC_def, Matrix.sub_mul, Matrix.one_mul]
    simp only [K₀, Matrix.mul_assoc]
  have hC_decomp : C_c - D_c * K = Chat - D_c * ΔK := by
    rw [hK, Matrix.mul_add, ← sub_sub, hChat]
  have horth₁' : D_cᵀ * Chat = 0 := transpose_D_mul_crossReducedC C_c hD
  have horth₁ : (D_c * ΔK)ᵀ * Chat = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, horth₁', Matrix.mul_zero]
  have horth₂ : Chatᵀ * (D_c * ΔK) = 0 := by
    have h := congrArg Matrix.transpose horth₁
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h
  rw [hC_decomp, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc, horth₁', horth₂, Matrix.mul_zero,
    sub_zero, zero_sub, sub_neg_eq_add, crossReducedR_def]

private lemma crossTermCareResidual_eq_careResidual_aux {N_aug m p : ℕ}
    (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ) (B_c : Matrix (Fin N_aug) (Fin m) ℝ)
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) (D_c : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin N_aug) (Fin N_aug) ℝ) (hP : P.IsSymm)
    (Rinv : Matrix (Fin m) (Fin m) ℝ) (hRinv : Rinv.IsSymm) :
    A_cᵀ * P + P * A_c + C_cᵀ * C_c -
        (D_cᵀ * C_c + B_cᵀ * P)ᵀ * Rinv * (D_cᵀ * C_c + B_cᵀ * P) =
      (A_c - B_c * (Rinv * (D_cᵀ * C_c)))ᵀ * P +
        P * (A_c - B_c * (Rinv * (D_cᵀ * C_c))) -
        P * B_c * Rinv * B_cᵀ * P +
        (C_cᵀ * C_c - C_cᵀ * D_c * Rinv * D_cᵀ * C_c) := by
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq,
    hRinv.eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- Equivalence between the cross-term CARE residual (Eq. (40)) and the standard CARE
residual on `(crossReducedA, B_c, (crossReducedR)⁻¹, crossReducedCᵀ * crossReducedC)` for
symmetric `P`. -/
theorem crossTermCareResidual_eq_careResidual {N_aug m p : ℕ}
    (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ) (B_c : Matrix (Fin N_aug) (Fin m) ℝ)
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) {D_c : Matrix (Fin p) (Fin m) ℝ}
    (hD : IsUnit (D_cᵀ * D_c)) {P : Matrix (Fin N_aug) (Fin N_aug) ℝ} (hP : P.IsSymm) :
    crossTermCareResidual A_c B_c C_c D_c P =
      Matrix.careResidual (crossReducedA A_c B_c C_c D_c) B_c (crossReducedR D_c)⁻¹
        ((crossReducedC C_c D_c)ᵀ * (crossReducedC C_c D_c)) P := by
  have hD_det : IsUnit (D_cᵀ * D_c).det := (Matrix.isUnit_iff_isUnit_det _).mp hD
  have hR_symm : (D_cᵀ * D_c).IsSymm := isSymm_transpose_mul_self D_c
  have hRinv_symm : (D_cᵀ * D_c)⁻¹.IsSymm := hR_symm.inv
  have hChat_sq : (crossReducedC C_c D_c)ᵀ * (crossReducedC C_c D_c) =
      C_cᵀ * C_c - C_cᵀ * D_c * (D_cᵀ * D_c)⁻¹ * D_cᵀ * C_c := by
    have h0 := outputCostGram_eq_reduced_add_sq C_c hD (0 : Matrix (Fin m) (Fin N_aug) ℝ)
    rw [Matrix.mul_zero, sub_zero, zero_sub, Matrix.transpose_neg, Matrix.neg_mul,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg] at h0
    have hK0_term :
        ((D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c))ᵀ * crossReducedR D_c * ((D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c)) =
          C_cᵀ * D_c * (D_cᵀ * D_c)⁻¹ * D_cᵀ * C_c := by
      rw [crossReducedR_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hRinv_symm.eq]
      calc (C_cᵀ * D_c) * (D_cᵀ * D_c)⁻¹ * (D_cᵀ * D_c) * ((D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c))
          = C_cᵀ * D_c * ((D_cᵀ * D_c)⁻¹ * (D_cᵀ * D_c)) * (D_cᵀ * D_c)⁻¹ * D_cᵀ * C_c := by
              simp only [Matrix.mul_assoc]
        _ = C_cᵀ * D_c * (D_cᵀ * D_c)⁻¹ * D_cᵀ * C_c := by
              rw [Matrix.nonsing_inv_mul _ hD_det, Matrix.mul_one]
    rw [hK0_term] at h0
    exact eq_sub_of_add_eq h0.symm
  rw [crossTermCareResidual_def, Matrix.careResidual_def, crossReducedA_def, crossReducedR_def,
    hChat_sq]
  exact crossTermCareResidual_eq_careResidual_aux A_c B_c C_c D_c P hP (D_cᵀ * D_c)⁻¹ hRinv_symm

/-- Equivalence between `IsCrossTermStabilizingCARE` (Eq. (40)) and
`Matrix.IsStabilizingCARE` for the completed-square reduced system. -/
theorem isCrossTermStabilizingCARE_iff_isStabilizingCARE {N_aug m p : ℕ}
    (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ) (B_c : Matrix (Fin N_aug) (Fin m) ℝ)
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) {D_c : Matrix (Fin p) (Fin m) ℝ}
    (hD : IsUnit (D_cᵀ * D_c)) (P : Matrix (Fin N_aug) (Fin N_aug) ℝ) :
    IsCrossTermStabilizingCARE A_c B_c C_c D_c P ↔
      Matrix.IsStabilizingCARE (crossReducedA A_c B_c C_c D_c) B_c (crossReducedR D_c)
        ((crossReducedC C_c D_c)ᵀ * (crossReducedC C_c D_c)) P := by
  rw [isCrossTermStabilizingCARE_iff, Matrix.isStabilizingCARE_iff, Matrix.isContinuousARE_iff]
  refine ⟨fun ⟨hP, hres, hcl⟩ ↦ ?_, fun ⟨⟨hP, hres⟩, hcl⟩ ↦ ?_⟩
  · refine ⟨⟨hP, ?_⟩, ?_⟩
    · rwa [← crossTermCareResidual_eq_careResidual A_c B_c C_c hD hP]
    · rwa [← closedLoop_crossTermCareGain_eq_careClosedLoop]
  · refine ⟨hP, ?_, ?_⟩
    · rwa [crossTermCareResidual_eq_careResidual A_c B_c C_c hD hP]
    · rwa [closedLoop_crossTermCareGain_eq_careClosedLoop]

end CompletingTheSquare

/-! ### 2. Closed-Loop ARE Identity and Policy-Evaluation Lyapunov Equation -/

section ClosedLoopAndPolicyEvaluation

/-- Closed-loop ARE identity (Eq. (41)): for symmetric `P` and
`Kstar = crossTermCareGain B_c C_c D_c P`, the cross-term CARE residual equals the closed-loop
Lyapunov operator
`(A_c - B_c Kstar)ᵀ P + P (A_c - B_c Kstar) + (C_c - D_c Kstar)ᵀ (C_c - D_c Kstar)`. -/
theorem crossTermCareResidual_eq_closedLoop_lyapunov {N_aug m p : ℕ}
    (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ) (B_c : Matrix (Fin N_aug) (Fin m) ℝ)
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) {D_c : Matrix (Fin p) (Fin m) ℝ}
    (hD : IsUnit (D_cᵀ * D_c)) {P : Matrix (Fin N_aug) (Fin N_aug) ℝ} (hP : P.IsSymm) :
    let Kstar := crossTermCareGain B_c C_c D_c P
    crossTermCareResidual A_c B_c C_c D_c P =
      (A_c - B_c * Kstar)ᵀ * P + P * (A_c - B_c * Kstar) +
        (C_c - D_c * Kstar)ᵀ * (C_c - D_c * Kstar) := by
  intro Kstar
  have hD_det : IsUnit (D_cᵀ * D_c).det := (Matrix.isUnit_iff_isUnit_det _).mp hD
  set R : Matrix (Fin m) (Fin m) ℝ := D_cᵀ * D_c
  set M : Matrix (Fin m) (Fin N_aug) ℝ := D_cᵀ * C_c + B_cᵀ * P
  have hR_symm : R.IsSymm := isSymm_transpose_mul_self D_c
  have hRinv_symm : R⁻¹.IsSymm := hR_symm.inv
  have hMT : Mᵀ = C_cᵀ * D_c + P * B_c := by
    dsimp only [M]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq]
  have hK_def : Kstar = R⁻¹ * M := rfl
  have hKT : Kstarᵀ = Mᵀ * R⁻¹ := by
    rw [hK_def, Matrix.transpose_mul, hRinv_symm.eq]
  have hRK : R * Kstar = M := by
    rw [hK_def, ← Matrix.mul_assoc]
    dsimp only [R]
    rw [Matrix.mul_nonsing_inv _ hD_det, Matrix.one_mul]
  rw [crossTermCareResidual_def, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.transpose_mul,
    Matrix.transpose_mul]
  have hquad : (Kstarᵀ * D_cᵀ) * (D_c * Kstar) = Kstarᵀ * M := by
    calc (Kstarᵀ * D_cᵀ) * (D_c * Kstar)
        = Kstarᵀ * (R * Kstar) := by simp only [R, Matrix.mul_assoc]
      _ = Kstarᵀ * M := by rw [hRK]
  have hcross1 : (Kstarᵀ * B_cᵀ) * P + (Kstarᵀ * D_cᵀ) * C_c = Kstarᵀ * M := by
    dsimp only [M]
    rw [Matrix.mul_add, add_comm]
    simp only [Matrix.mul_assoc]
  have hcross2 : P * (B_c * Kstar) + C_cᵀ * (D_c * Kstar) = Mᵀ * Kstar := by
    rw [hMT, Matrix.add_mul, add_comm]
    simp only [Matrix.mul_assoc]
  have hsym_term : Mᵀ * Kstar = Kstarᵀ * M := by
    rw [hKT, hK_def, Matrix.mul_assoc]
  calc A_cᵀ * P + P * A_c + C_cᵀ * C_c - Mᵀ * R⁻¹ * M
      = A_cᵀ * P + P * A_c + C_cᵀ * C_c - Kstarᵀ * M := by rw [hKT]
    _ = A_cᵀ * P + P * A_c + C_cᵀ * C_c - Kstarᵀ * M - Mᵀ * Kstar + Kstarᵀ * M := by
        rw [hsym_term]; abel
    _ = A_cᵀ * P + P * A_c + C_cᵀ * C_c -
          ((Kstarᵀ * B_cᵀ) * P + (Kstarᵀ * D_cᵀ) * C_c) -
          (P * (B_c * Kstar) + C_cᵀ * (D_c * Kstar)) + (Kstarᵀ * D_cᵀ) * (D_c * Kstar) := by
        rw [hcross1, hcross2, hquad]
    _ = (A_cᵀ * P - (Kstarᵀ * B_cᵀ) * P) + (P * A_c - P * (B_c * Kstar)) +
          (C_cᵀ * C_c - (Kstarᵀ * D_cᵀ) * C_c - (C_cᵀ * (D_c * Kstar) -
            (Kstarᵀ * D_cᵀ) * (D_c * Kstar))) := by abel
    _ = (A_cᵀ * P - (Kstarᵀ * B_cᵀ) * P) + (P * A_c - P * (B_c * Kstar)) +
          (C_cᵀ * C_c - C_cᵀ * (D_c * Kstar) - (Kstarᵀ * D_cᵀ * C_c -
            (Kstarᵀ * D_cᵀ) * (D_c * Kstar))) := by
        rw [sub_sub_sub_comm (C_cᵀ * C_c) (Kstarᵀ * D_cᵀ * C_c)]

private lemma closedLoop_lyapunov_add_delta_eq {N_aug m p : ℕ}
    (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ) (B_c : Matrix (Fin N_aug) (Fin m) ℝ)
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) {D_c : Matrix (Fin p) (Fin m) ℝ}
    (hD : IsUnit (D_cᵀ * D_c)) {P : Matrix (Fin N_aug) (Fin N_aug) ℝ} (hP : P.IsSymm)
    (ΔK : Matrix (Fin m) (Fin N_aug) ℝ) :
    let Kstar := crossTermCareGain B_c C_c D_c P
    (A_c - B_c * (Kstar + ΔK))ᵀ * P + P * (A_c - B_c * (Kstar + ΔK)) +
        (C_c - D_c * (Kstar + ΔK))ᵀ * (C_c - D_c * (Kstar + ΔK)) =
      crossTermCareResidual A_c B_c C_c D_c P +
        ΔKᵀ * (crossReducedR D_c) * ΔK := by
  intro Kstar
  have hD_det : IsUnit (D_cᵀ * D_c).det := (Matrix.isUnit_iff_isUnit_det _).mp hD
  have hR_symm : (D_cᵀ * D_c).IsSymm := isSymm_transpose_mul_self D_c
  have hRK : (D_cᵀ * D_c) * Kstar = D_cᵀ * C_c + B_cᵀ * P := by
    dsimp only [Kstar]
    rw [crossTermCareGain_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hD_det,
      Matrix.one_mul]
  have hKTR : Kstarᵀ * (D_cᵀ * D_c) = C_cᵀ * D_c + P * B_c := by
    have h := congrArg Matrix.transpose hRK
    simpa only [Matrix.transpose_mul, hR_symm.eq, Matrix.transpose_add,
      Matrix.transpose_transpose, hP.eq] using h
  have hcl : A_c - B_c * (Kstar + ΔK) = (A_c - B_c * Kstar) - B_c * ΔK := by
    rw [Matrix.mul_add, sub_sub]
  have hout : C_c - D_c * (Kstar + ΔK) = (C_c - D_c * Kstar) - D_c * ΔK := by
    rw [Matrix.mul_add, sub_sub]
  have hcancel : (ΔKᵀ * B_cᵀ) * P + P * (B_c * ΔK) +
      ((ΔKᵀ * D_cᵀ) * C_c - (ΔKᵀ * D_cᵀ) * (D_c * Kstar)) +
      (C_cᵀ * (D_c * ΔK) - (Kstarᵀ * D_cᵀ) * (D_c * ΔK)) = 0 := by
    have h1 : (ΔKᵀ * B_cᵀ) * P + (ΔKᵀ * D_cᵀ) * C_c = ΔKᵀ * ((D_cᵀ * D_c) * Kstar) := by
      rw [hRK, Matrix.mul_add, add_comm]
      simp only [Matrix.mul_assoc]
    have h2 : P * (B_c * ΔK) + C_cᵀ * (D_c * ΔK) = (Kstarᵀ * (D_cᵀ * D_c)) * ΔK := by
      rw [hKTR, Matrix.add_mul, add_comm]
      simp only [Matrix.mul_assoc]
    calc (ΔKᵀ * B_cᵀ) * P + P * (B_c * ΔK) +
            ((ΔKᵀ * D_cᵀ) * C_c - (ΔKᵀ * D_cᵀ) * (D_c * Kstar)) +
            (C_cᵀ * (D_c * ΔK) - (Kstarᵀ * D_cᵀ) * (D_c * ΔK))
        = ((ΔKᵀ * B_cᵀ) * P + (ΔKᵀ * D_cᵀ) * C_c - (ΔKᵀ * D_cᵀ) * (D_c * Kstar)) +
            (P * (B_c * ΔK) + C_cᵀ * (D_c * ΔK) - (Kstarᵀ * D_cᵀ) * (D_c * ΔK)) := by abel
      _ = 0 := by
          rw [h1, h2]
          simp only [Matrix.mul_assoc, sub_self, add_zero]
  have hcancel' :
      ΔKᵀ * (B_cᵀ * P) + P * (B_c * ΔK) +
        (ΔKᵀ * (D_cᵀ * C_c) - ΔKᵀ * (D_cᵀ * (D_c * Kstar))) +
        (C_cᵀ * (D_c * ΔK) - Kstarᵀ * (D_cᵀ * (D_c * ΔK))) = 0 := by
    simpa only [Matrix.mul_assoc] using hcancel
  rw [hcl, hout, crossTermCareResidual_eq_closedLoop_lyapunov A_c B_c C_c hD hP, crossReducedR_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc]
  have hgoal :
      (A_cᵀ * P - Kstarᵀ * (B_cᵀ * P) - ΔKᵀ * (B_cᵀ * P)) +
        (P * A_c - P * (B_c * Kstar) - P * (B_c * ΔK)) +
        (C_cᵀ * C_c - Kstarᵀ * (D_cᵀ * C_c) - ΔKᵀ * (D_cᵀ * C_c) -
          (C_cᵀ * (D_c * Kstar) - Kstarᵀ * (D_cᵀ * (D_c * Kstar)) -
            ΔKᵀ * (D_cᵀ * (D_c * Kstar))) -
          (C_cᵀ * (D_c * ΔK) - Kstarᵀ * (D_cᵀ * (D_c * ΔK)) -
            ΔKᵀ * (D_cᵀ * (D_c * ΔK)))) =
      (A_cᵀ * P - Kstarᵀ * (B_cᵀ * P) + (P * A_c - P * (B_c * Kstar)) +
        (C_cᵀ * C_c - C_cᵀ * (D_c * Kstar) -
          (Kstarᵀ * (D_cᵀ * C_c) - Kstarᵀ * (D_cᵀ * (D_c * Kstar)))) +
        ΔKᵀ * (D_cᵀ * (D_c * ΔK))) -
      (ΔKᵀ * (B_cᵀ * P) + P * (B_c * ΔK) +
        (ΔKᵀ * (D_cᵀ * C_c) - ΔKᵀ * (D_cᵀ * (D_c * Kstar))) +
        (C_cᵀ * (D_c * ΔK) - Kstarᵀ * (D_cᵀ * (D_c * ΔK)))) := by abel
  rw [hgoal, hcancel', sub_zero]
  abel

/-- Completion-of-squares relation between any feedback Lyapunov operator at `K` and the
cross-term CARE residual (Eqs. (40)–(42)): for symmetric `P`,
`(A_c - B_c K)ᵀ P + P (A_c - B_c K) + (C_c - D_c K)ᵀ (C_c - D_c K) =
  crossTermCareResidual A_c B_c C_c D_c P + (K - Kstar)ᵀ (D_cᵀ D_c) (K - Kstar)`. -/
theorem closedLoop_lyapunov_eq_crossTermCareResidual_add_sq {N_aug m p : ℕ}
    (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ) (B_c : Matrix (Fin N_aug) (Fin m) ℝ)
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) {D_c : Matrix (Fin p) (Fin m) ℝ}
    (hD : IsUnit (D_cᵀ * D_c)) {P : Matrix (Fin N_aug) (Fin N_aug) ℝ} (hP : P.IsSymm)
    (K : Matrix (Fin m) (Fin N_aug) ℝ) :
    let Kstar := crossTermCareGain B_c C_c D_c P
    (A_c - B_c * K)ᵀ * P + P * (A_c - B_c * K) + (C_c - D_c * K)ᵀ * (C_c - D_c * K) =
      crossTermCareResidual A_c B_c C_c D_c P +
        (K - Kstar)ᵀ * (crossReducedR D_c) * (K - Kstar) := by
  have h := closedLoop_lyapunov_add_delta_eq A_c B_c C_c hD hP
    (K - crossTermCareGain B_c C_c D_c P)
  dsimp only at h ⊢
  rwa [add_sub_cancel] at h

/-- `piEvalLyapunov A_c B_c C_c D_c K` is unconditionally positive semidefinite. -/
theorem piEvalLyapunov_posSemidef {N_aug m p : ℕ}
    (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ) (B_c : Matrix (Fin N_aug) (Fin m) ℝ)
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) (D_c : Matrix (Fin p) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin N_aug) ℝ) :
    (piEvalLyapunov A_c B_c C_c D_c K).PosSemidef :=
  Matrix.posSemidef_infiniteControllabilityGramian _ _

/-- `piEvalLyapunov A_c B_c C_c D_c K` is unconditionally symmetric. -/
theorem piEvalLyapunov_isSymm {N_aug m p : ℕ}
    (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ) (B_c : Matrix (Fin N_aug) (Fin m) ℝ)
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) (D_c : Matrix (Fin p) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin N_aug) ℝ) :
    (piEvalLyapunov A_c B_c C_c D_c K).IsSymm :=
  Matrix.isSymm_infiniteControllabilityGramian _ _

/-- Policy-evaluation Lyapunov specification (Eq. (42)): when `A_c - B_c * K` is Hurwitz
stable, `P = piEvalLyapunov A_c B_c C_c D_c K` is positive semidefinite, symmetric, and solves
`(A_c - B_c * K)ᵀ * P + P * (A_c - B_c * K) + (C_c - D_c * K)ᵀ * (C_c - D_c * K) = 0`. -/
theorem piEvalLyapunov_spec {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) (D_c : Matrix (Fin p) (Fin m) ℝ)
    {K : Matrix (Fin m) (Fin N_aug) ℝ} (hK : (A_c - B_c * K).IsHurwitzStable) :
    let P := piEvalLyapunov A_c B_c C_c D_c K
    P.PosSemidef ∧ P.IsSymm ∧
      (A_c - B_c * K)ᵀ * P + P * (A_c - B_c * K) +
        (C_c - D_c * K)ᵀ * (C_c - D_c * K) = 0 := by
  refine ⟨piEvalLyapunov_posSemidef A_c B_c C_c D_c K,
    piEvalLyapunov_isSymm A_c B_c C_c D_c K, ?_⟩
  have hlyap := hK.transpose.mul_infiniteControllabilityGramian_add_mul_transpose
    (C_c - D_c * K)ᵀ
  rw [Matrix.transpose_transpose, Matrix.transpose_transpose, ← piEvalLyapunov_def] at hlyap
  rw [hlyap, neg_add_cancel]

/-- Uniqueness of the policy-evaluation Lyapunov solution (Eq. (42)): when `A_c - B_c * K`
is Hurwitz stable, any matrix `P` solving
`(A_c - B_c * K)ᵀ * P + P * (A_c - B_c * K) + (C_c - D_c * K)ᵀ * (C_c - D_c * K) = 0` equals
`piEvalLyapunov A_c B_c C_c D_c K`. -/
theorem piEvalLyapunov_unique {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) (D_c : Matrix (Fin p) (Fin m) ℝ)
    {K : Matrix (Fin m) (Fin N_aug) ℝ} (hK : (A_c - B_c * K).IsHurwitzStable)
    {P : Matrix (Fin N_aug) (Fin N_aug) ℝ}
    (hP : (A_c - B_c * K)ᵀ * P + P * (A_c - B_c * K) +
      (C_c - D_c * K)ᵀ * (C_c - D_c * K) = 0) :
    P = piEvalLyapunov A_c B_c C_c D_c K := by
  set P₀ := piEvalLyapunov A_c B_c C_c D_c K
  have hP₀ := (piEvalLyapunov_spec C_c D_c hK).2.2
  have hdiff : (A_c - B_c * K)ᵀ * (P - P₀) + (P - P₀) * (A_c - B_c * K)ᵀᵀ = 0 := by
    rw [Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul]
    have hsub : ((A_c - B_c * K)ᵀ * P - (A_c - B_c * K)ᵀ * P₀) +
          (P * (A_c - B_c * K) - P₀ * (A_c - B_c * K)) =
        ((A_c - B_c * K)ᵀ * P + P * (A_c - B_c * K) +
          (C_c - D_c * K)ᵀ * (C_c - D_c * K)) -
        ((A_c - B_c * K)ᵀ * P₀ + P₀ * (A_c - B_c * K) +
          (C_c - D_c * K)ᵀ * (C_c - D_c * K)) := by abel
    rw [hsub, hP, hP₀, sub_self]
  exact sub_eq_zero.mp (hK.transpose.eq_zero_of_mul_add_mul_transpose_eq_zero hdiff)

end ClosedLoopAndPolicyEvaluation

/-! ### 3. Theorem 2: Convergence of Distributed Kleinman Policy Iteration -/

section Theorem2PolicyIteration

private lemma isContinuousStabilizable_crossReducedA_of_hurwitz {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) (D_c : Matrix (Fin p) (Fin m) ℝ)
    {K₀ : Matrix (Fin m) (Fin N_aug) ℝ} (hK₀ : (A_c - B_c * K₀).IsHurwitzStable) :
    Matrix.IsContinuousStabilizable (crossReducedA A_c B_c C_c D_c) B_c := by
  rw [Matrix.isContinuousStabilizable_iff]
  refine ⟨-(K₀ - (D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c)), ?_⟩
  have hcl := closedLoop_eq_reduced_closedLoop A_c B_c C_c D_c K₀
  rw [Matrix.mul_neg, ← sub_eq_add_neg, ← hcl]
  exact hK₀

/-- Existence and uniqueness of the positive semidefinite stabilizing solution `Pstar` to the
cross-term CARE (Eq. (40)) under `IsUnit (D_cᵀ * D_c)`, an initially Hurwitz-stabilizing
gain `K₀`, and continuous detectability of `(crossReducedA, crossReducedC)`. -/
theorem existsUnique_crossTermStabilizingCARE {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    {C_c : Matrix (Fin p) (Fin N_aug) ℝ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    {K₀ : Matrix (Fin m) (Fin N_aug) ℝ}
    (hD : IsUnit (D_cᵀ * D_c)) (hK₀ : (A_c - B_c * K₀).IsHurwitzStable)
    (hdet : Matrix.IsContinuousDetectable (crossReducedA A_c B_c C_c D_c)
      (crossReducedC C_c D_c)) :
    ∃! Pstar, Pstar.PosSemidef ∧ IsCrossTermStabilizingCARE A_c B_c C_c D_c Pstar := by
  have hstab := isContinuousStabilizable_crossReducedA_of_hurwitz C_c D_c hK₀
  obtain ⟨Pstar, ⟨hPstar_psd, hPstar_stab⟩, huniq⟩ :=
    Matrix.existsUnique_isStabilizingCARE_of_isContinuousStabilizable
      (crossReducedR_posDef hD) hstab hdet
  refine ⟨Pstar, ⟨hPstar_psd,
    (isCrossTermStabilizingCARE_iff_isStabilizingCARE A_c B_c C_c hD Pstar).mpr hPstar_stab⟩, ?_⟩
  intro P ⟨hP_psd, hP_stab⟩
  exact huniq P ⟨hP_psd,
    (isCrossTermStabilizingCARE_iff_isStabilizingCARE A_c B_c C_c hD P).mp hP_stab⟩

/-- Single Kleinman policy-iteration step for the cross-term LQR problem: if `A_c - B_c * K` is
Hurwitz stable, `P = piEvalLyapunov A_c B_c C_c D_c K`, and `K' = crossTermCareGain B_c C_c D_c P`,
then `A_c - B_c * K'` is Hurwitz stable, `(-(crossTermCareResidual A_c B_c C_c D_c P)).PosSemidef`,
and `(P - piEvalLyapunov A_c B_c C_c D_c K').PosSemidef`. -/
private lemma crossTerm_kleinman_step {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    {C_c : Matrix (Fin p) (Fin N_aug) ℝ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    (hD : IsUnit (D_cᵀ * D_c))
    (hdet : Matrix.IsContinuousDetectable (crossReducedA A_c B_c C_c D_c)
      (crossReducedC C_c D_c))
    {K : Matrix (Fin m) (Fin N_aug) ℝ} (hK : (A_c - B_c * K).IsHurwitzStable) :
    let P := piEvalLyapunov A_c B_c C_c D_c K
    let K' := crossTermCareGain B_c C_c D_c P
    let P' := piEvalLyapunov A_c B_c C_c D_c K'
    (-(crossTermCareResidual A_c B_c C_c D_c P)).PosSemidef ∧
      (A_c - B_c * K').IsHurwitzStable ∧
      (P - P').PosSemidef := by
  intro P K' P'
  have hR : (crossReducedR D_c).PosDef := crossReducedR_posDef hD
  obtain ⟨hP_psd, hP_symm, hP_lyap⟩ := piEvalLyapunov_spec C_c D_c hK
  have hres_eq : -(crossTermCareResidual A_c B_c C_c D_c P) =
      (D_c * (K - K'))ᵀ * (D_c * (K - K')) := by
    have hid := closedLoop_lyapunov_eq_crossTermCareResidual_add_sq A_c B_c C_c hD hP_symm K
    dsimp only at hid
    rw [hP_lyap, crossReducedR_def] at hid
    have hneg := add_eq_zero_iff_neg_eq.mp hid.symm
    rw [hneg, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have hres_psd : (-(crossTermCareResidual A_c B_c C_c D_c P)).PosSemidef := by
    rw [hres_eq]
    exact posSemidef_transpose_mul_self (D_c * (K - K'))
  have hred_res_psd :
      (-(Matrix.careResidual (crossReducedA A_c B_c C_c D_c) B_c (crossReducedR D_c)⁻¹
        ((crossReducedC C_c D_c)ᵀ * (crossReducedC C_c D_c)) P)).PosSemidef := by
    rwa [← crossTermCareResidual_eq_careResidual A_c B_c C_c hD hP_symm]
  have hK'_hurw : (A_c - B_c * K').IsHurwitzStable := by
    rw [closedLoop_crossTermCareGain_eq_careClosedLoop]
    exact Matrix.isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos
      hR hP_psd hred_res_psd hdet
  obtain ⟨_, hP'_symm, hP'_lyap⟩ := piEvalLyapunov_spec C_c D_c hK'_hurw
  have hP_K'_id := crossTermCareResidual_eq_closedLoop_lyapunov A_c B_c C_c hD hP_symm
  have hdiff_lyap : -((A_c - B_c * K')ᵀ * (P - P') + (P - P') * (A_c - B_c * K')) =
      -(crossTermCareResidual A_c B_c C_c D_c P) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : (A_c - B_c * K')ᵀ * P + P * (A_c - B_c * K') =
        crossTermCareResidual A_c B_c C_c D_c P -
          (C_c - D_c * K')ᵀ * (C_c - D_c * K') :=
      eq_sub_of_add_eq hP_K'_id.symm
    have h2 : (A_c - B_c * K')ᵀ * P' + P' * (A_c - B_c * K') =
        -((C_c - D_c * K')ᵀ * (C_c - D_c * K')) :=
      eq_neg_of_add_eq_zero_left hP'_lyap
    have h3 : -((A_c - B_c * K')ᵀ * P - (A_c - B_c * K')ᵀ * P' +
          (P * (A_c - B_c * K') - P' * (A_c - B_c * K'))) =
        ((A_c - B_c * K')ᵀ * P' + P' * (A_c - B_c * K')) -
          ((A_c - B_c * K')ᵀ * P + P * (A_c - B_c * K')) := by abel
    rw [h3, h1, h2]
    abel
  have hdiff_psd : (P - P').PosSemidef :=
    hK'_hurw.posSemidef_of_lyapunov_nonpos (hP_symm.sub hP'_symm) (hdiff_lyap ▸ hres_psd)
  exact ⟨hres_psd, hK'_hurw, hdiff_psd⟩

private lemma piIterate_snd_eq {N_aug m p : ℕ}
    (A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ) (B_c : Matrix (Fin N_aug) (Fin m) ℝ)
    (C_c : Matrix (Fin p) (Fin N_aug) ℝ) (D_c : Matrix (Fin p) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin N_aug) ℝ) (k : ℕ) :
    (piIterate A_c B_c C_c D_c K₀ k).2 =
      piEvalLyapunov A_c B_c C_c D_c (piIterate A_c B_c C_c D_c K₀ k).1 := by
  cases k <;> rfl

/-- **Theorem 2 (Part 1 — Closed-loop Hurwitz stabilization)**: every policy iterate `K^{[k]}`
generated by Kleinman policy iteration starting from a Hurwitz-stabilizing `K₀` yields a
Hurwitz-stable closed-loop matrix `A_c - B_c * K^{[k]}`. -/
theorem piIterate_isHurwitzStable {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    {C_c : Matrix (Fin p) (Fin N_aug) ℝ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    {K₀ : Matrix (Fin m) (Fin N_aug) ℝ}
    (hD : IsUnit (D_cᵀ * D_c)) (hK₀ : (A_c - B_c * K₀).IsHurwitzStable)
    (hdet : Matrix.IsContinuousDetectable (crossReducedA A_c B_c C_c D_c)
      (crossReducedC C_c D_c)) :
    ∀ k : ℕ, (A_c - B_c * (piIterate A_c B_c C_c D_c K₀ k).1).IsHurwitzStable
  | 0 => hK₀
  | k + 1 => by
      rw [piIterate_succ]
      dsimp only
      rw [piIterate_snd_eq]
      exact (crossTerm_kleinman_step hD hdet (piIterate_isHurwitzStable hD hK₀ hdet k)).2.1

/-- **Theorem 2 (Part 2 — Loewner monotonicity and lower bound)**: the cost matrices `P^{[k]}`
generated by Kleinman policy iteration form a Loewner-monotone non-increasing sequence bounded
below by the unique stabilizing CARE solution `Pstar`: `0 ⪯ Pstar ⪯ P^{[k+1]} ⪯ P^{[k]}`. -/
theorem piIterate_antitone_and_ge_star {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    {C_c : Matrix (Fin p) (Fin N_aug) ℝ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    {K₀ : Matrix (Fin m) (Fin N_aug) ℝ}
    (hD : IsUnit (D_cᵀ * D_c)) (hK₀ : (A_c - B_c * K₀).IsHurwitzStable)
    (hdet : Matrix.IsContinuousDetectable (crossReducedA A_c B_c C_c D_c)
      (crossReducedC C_c D_c))
    {Pstar : Matrix (Fin N_aug) (Fin N_aug) ℝ}
    (hPstar_psd : Pstar.PosSemidef)
    (hPstar_stab : IsCrossTermStabilizingCARE A_c B_c C_c D_c Pstar) :
    ∀ k : ℕ,
      ((piIterate A_c B_c C_c D_c K₀ k).2 - (piIterate A_c B_c C_c D_c K₀ (k + 1)).2).PosSemidef ∧
      ((piIterate A_c B_c C_c D_c K₀ k).2 - Pstar).PosSemidef ∧
      Pstar.PosSemidef := by
  intro k
  have hK_hurw := piIterate_isHurwitzStable hD hK₀ hdet k
  obtain ⟨hres_psd, -, hdiff_psd⟩ := crossTerm_kleinman_step hD hdet hK_hurw
  have hPk_psd : ((piIterate A_c B_c C_c D_c K₀ k).2).PosSemidef := by
    rw [piIterate_snd_eq]
    exact piEvalLyapunov_posSemidef _ _ _ _ _
  have hPk_symm : ((piIterate A_c B_c C_c D_c K₀ k).2).IsSymm := by
    rw [piIterate_snd_eq]
    exact piEvalLyapunov_isSymm _ _ _ _ _
  have hred_res_psd :
      (-(Matrix.careResidual (crossReducedA A_c B_c C_c D_c) B_c (crossReducedR D_c)⁻¹
        ((crossReducedC C_c D_c)ᵀ * (crossReducedC C_c D_c))
        (piIterate A_c B_c C_c D_c K₀ k).2)).PosSemidef := by
    rw [← crossTermCareResidual_eq_careResidual A_c B_c C_c hD hPk_symm, piIterate_snd_eq]
    exact hres_psd
  have hred_star :=
    (isCrossTermStabilizingCARE_iff_isStabilizingCARE A_c B_c C_c hD Pstar).mp hPstar_stab
  have hge_star := Matrix.posSemidef_sub_of_isStabilizingCARE_of_residual_nonpos
    (crossReducedR_posDef hD) hred_star hPk_psd hred_res_psd hdet
  refine ⟨?_, hge_star, hPstar_psd⟩
  rw [piIterate_succ, piIterate_snd_eq]
  exact hdiff_psd

/-- **Theorem 2 (Part 3 — Convergence to optimal cost and gain)**: as `k → ∞`,
`P^{[k]} → Pstar` and `K^{[k]} → crossTermCareGain B_c C_c D_c Pstar`. -/
theorem piIterate_tendsto_star {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    {C_c : Matrix (Fin p) (Fin N_aug) ℝ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    {K₀ : Matrix (Fin m) (Fin N_aug) ℝ}
    (hD : IsUnit (D_cᵀ * D_c)) (hK₀ : (A_c - B_c * K₀).IsHurwitzStable)
    (hdet : Matrix.IsContinuousDetectable (crossReducedA A_c B_c C_c D_c)
      (crossReducedC C_c D_c))
    {Pstar : Matrix (Fin N_aug) (Fin N_aug) ℝ}
    (hPstar_psd : Pstar.PosSemidef)
    (hPstar_stab : IsCrossTermStabilizingCARE A_c B_c C_c D_c Pstar) :
    Tendsto (fun k ↦ (piIterate A_c B_c C_c D_c K₀ k).2) atTop (𝓝 Pstar) ∧
      Tendsto (fun k ↦ (piIterate A_c B_c C_c D_c K₀ k).1) atTop
        (𝓝 (crossTermCareGain B_c C_c D_c Pstar)) := by
  let Pseq : ℕ → Matrix (Fin N_aug) (Fin N_aug) ℝ :=
    fun k ↦ (piIterate A_c B_c C_c D_c K₀ k).2
  let Kseq : ℕ → Matrix (Fin m) (Fin N_aug) ℝ :=
    fun k ↦ (piIterate A_c B_c C_c D_c K₀ k).1
  let Q : ℕ → Matrix (Fin N_aug) (Fin N_aug) ℝ := fun k ↦ Pseq 0 - Pseq k
  have hQ_mono : ∀ k, (Q (k + 1) - Q k).PosSemidef := fun k ↦ by
    have heq : Q (k + 1) - Q k = Pseq k - Pseq (k + 1) := by dsimp only [Q]; abel
    rw [heq]
    exact (piIterate_antitone_and_ge_star hD hK₀ hdet hPstar_psd hPstar_stab k).1
  have hQ_bdd : ∀ k, (Pseq 0 - Q k).PosSemidef := fun k ↦ by
    have heq : Pseq 0 - Q k = Pseq k := by dsimp only [Q]; abel
    rw [heq]
    dsimp only [Pseq]
    rw [piIterate_snd_eq]
    exact piEvalLyapunov_posSemidef _ _ _ _ _
  have hP0_symm : (Pseq 0).IsSymm := piEvalLyapunov_isSymm _ _ _ _ K₀
  have hQ_lim := Matrix.tendsto_loewnerLim hQ_mono hQ_bdd
  have hQ_symm : (Matrix.loewnerLim Q).IsSymm := Matrix.isSymm_loewnerLim hP0_symm hQ_mono hQ_bdd
  let Plim : Matrix (Fin N_aug) (Fin N_aug) ℝ := Pseq 0 - Matrix.loewnerLim Q
  have hPlim_symm : Plim.IsSymm := hP0_symm.sub hQ_symm
  have hPlim_psd : Plim.PosSemidef := Matrix.posSemidef_sub_loewnerLim hQ_mono hQ_bdd
  have hP_lim : Tendsto Pseq atTop (𝓝 Plim) := by
    have heq : Pseq = fun k ↦ Pseq 0 - Q k := funext fun k ↦ by dsimp only [Q]; abel
    rw [heq]
    exact tendsto_const_nhds.sub hQ_lim
  let Klim : Matrix (Fin m) (Fin N_aug) ℝ := crossTermCareGain B_c C_c D_c Plim
  have hK_succ_lim : Tendsto (fun k ↦ Kseq (k + 1)) atTop (𝓝 Klim) := by
    have hcont : Continuous (fun X : Matrix (Fin N_aug) (Fin N_aug) ℝ ↦
        (D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c + B_cᵀ * X)) := by fun_prop
    have heq : (fun k ↦ Kseq (k + 1)) =
        (fun X ↦ (D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c + B_cᵀ * X)) ∘ Pseq := rfl
    rw [heq]
    exact (hcont.tendsto Plim).comp hP_lim
  have hK_lim : Tendsto Kseq atTop (𝓝 Klim) :=
    (tendsto_add_atTop_iff_nat 1).mp hK_succ_lim
  have hlyap_lim :
      (A_c - B_c * Klim)ᵀ * Plim + Plim * (A_c - B_c * Klim) +
        (C_c - D_c * Klim)ᵀ * (C_c - D_c * Klim) = 0 := by
    have hcont : Continuous fun pair :
        Matrix (Fin m) (Fin N_aug) ℝ × Matrix (Fin N_aug) (Fin N_aug) ℝ ↦
        (A_c - B_c * pair.1)ᵀ * pair.2 + pair.2 * (A_c - B_c * pair.1) +
          (C_c - D_c * pair.1)ᵀ * (C_c - D_c * pair.1) := by fun_prop
    have hlim := (hcont.tendsto (Klim, Plim)).comp (hK_lim.prodMk_nhds hP_lim)
    have hconst : (fun k ↦ (A_c - B_c * Kseq k)ᵀ * Pseq k + Pseq k * (A_c - B_c * Kseq k) +
        (C_c - D_c * Kseq k)ᵀ * (C_c - D_c * Kseq k)) = fun _ ↦ 0 := by
      funext k
      dsimp only [Pseq, Kseq]
      rw [piIterate_snd_eq]
      exact (piEvalLyapunov_spec C_c D_c (piIterate_isHurwitzStable hD hK₀ hdet k)).2.2
    exact tendsto_nhds_unique (hlim.congr fun k ↦ congrFun hconst k) tendsto_const_nhds
  have hres_lim : crossTermCareResidual A_c B_c C_c D_c Plim = 0 := by
    rw [crossTermCareResidual_eq_closedLoop_lyapunov A_c B_c C_c hD hPlim_symm]
    exact hlyap_lim
  have hred_res_lim :
      Matrix.careResidual (crossReducedA A_c B_c C_c D_c) B_c (crossReducedR D_c)⁻¹
        ((crossReducedC C_c D_c)ᵀ * (crossReducedC C_c D_c)) Plim = 0 := by
    rwa [← crossTermCareResidual_eq_careResidual A_c B_c C_c hD hPlim_symm]
  have hcl_lim : (A_c - B_c * Klim).IsHurwitzStable := by
    dsimp only [Klim]
    rw [closedLoop_crossTermCareGain_eq_careClosedLoop]
    exact Matrix.isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos
      (crossReducedR_posDef hD) hPlim_psd
      (by rw [hred_res_lim, neg_zero]; exact PosSemidef.zero) hdet
  have hPlim_stab : IsCrossTermStabilizingCARE A_c B_c C_c D_c Plim :=
    ⟨hPlim_symm, hres_lim, hcl_lim⟩
  obtain ⟨w, _, huniq⟩ := existsUnique_crossTermStabilizingCARE hD hK₀ hdet
  have hPlim_eq : Plim = Pstar :=
    (huniq Plim ⟨hPlim_psd, hPlim_stab⟩).trans (huniq Pstar ⟨hPstar_psd, hPstar_stab⟩).symm
  rw [hPlim_eq] at hP_lim
  have hKlim_eq : Klim = crossTermCareGain B_c C_c D_c Pstar := by
    dsimp only [Klim]; rw [hPlim_eq]
  rw [hKlim_eq] at hK_lim
  exact ⟨hP_lim, hK_lim⟩

/-- Under observability of `(crossReducedA A_c B_c C_c D_c, crossReducedC C_c D_c)`, the unique
stabilizing cross-term CARE solution `Pstar` is strictly positive definite. -/
theorem posDef_star_of_isObservable {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    {C_c : Matrix (Fin p) (Fin N_aug) ℝ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    {K₀ : Matrix (Fin m) (Fin N_aug) ℝ}
    (hD : IsUnit (D_cᵀ * D_c)) (hK₀ : (A_c - B_c * K₀).IsHurwitzStable)
    (hobs : (crossReducedA A_c B_c C_c D_c).IsObservable (crossReducedC C_c D_c))
    {Pstar : Matrix (Fin N_aug) (Fin N_aug) ℝ}
    (hPstar_stab : IsCrossTermStabilizingCARE A_c B_c C_c D_c Pstar) :
    Pstar.PosDef := by
  have hstab := isContinuousStabilizable_crossReducedA_of_hurwitz C_c D_c hK₀
  have hR := crossReducedR_posDef hD
  obtain ⟨⟨P_pos, ⟨hP_pos, hP_are⟩, _⟩, hall_stab⟩ :=
    Matrix.existsUnique_posDef_isContinuousARE_of_isObservable hR hstab hobs
  have hP_stab := hall_stab P_pos hP_pos hP_are
  have hstar_red :=
    (isCrossTermStabilizingCARE_iff_isStabilizingCARE A_c B_c C_c hD Pstar).mp hPstar_stab
  have heq : Pstar = P_pos :=
    Matrix.eq_of_isStabilizingCARE hR.isHermitian.isSymm hstar_red hP_stab
  rwa [heq]

/-- **Theorem 2 (`arXiv:2011.05663v1`, Section 4)**: starting from any Hurwitz-stabilizing
gain `K₀`, Kleinman policy iteration (Eqs. (42)–(44)) produces Hurwitz-stable
closed-loop matrices `A_c - B_c K^{[k]}`, Loewner-monotone cost matrices
`0 ⪯ Pstar ⪯ P^{[k+1]} ⪯ P^{[k]}`, and converges to `(Kstar, Pstar)`. -/
theorem theorem2_distributed_pi_convergence {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    {C_c : Matrix (Fin p) (Fin N_aug) ℝ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    {K₀ : Matrix (Fin m) (Fin N_aug) ℝ}
    (hD : IsUnit (D_cᵀ * D_c)) (hK₀ : (A_c - B_c * K₀).IsHurwitzStable)
    (hdet : Matrix.IsContinuousDetectable (crossReducedA A_c B_c C_c D_c)
      (crossReducedC C_c D_c)) :
    ∃! Pstar, Pstar.PosSemidef ∧ IsCrossTermStabilizingCARE A_c B_c C_c D_c Pstar ∧
      (∀ k : ℕ, (A_c - B_c * (piIterate A_c B_c C_c D_c K₀ k).1).IsHurwitzStable) ∧
      (∀ k : ℕ,
        ((piIterate A_c B_c C_c D_c K₀ k).2 - (piIterate A_c B_c C_c D_c K₀ (k + 1)).2).PosSemidef ∧
        ((piIterate A_c B_c C_c D_c K₀ k).2 - Pstar).PosSemidef ∧
        Pstar.PosSemidef) ∧
      Tendsto (fun k ↦ (piIterate A_c B_c C_c D_c K₀ k).2) atTop (𝓝 Pstar) ∧
      Tendsto (fun k ↦ (piIterate A_c B_c C_c D_c K₀ k).1) atTop
        (𝓝 (crossTermCareGain B_c C_c D_c Pstar)) := by
  obtain ⟨Pstar, ⟨hPstar_psd, hPstar_stab⟩, huniq⟩ :=
    existsUnique_crossTermStabilizingCARE hD hK₀ hdet
  refine ⟨Pstar, ⟨hPstar_psd, hPstar_stab,
    piIterate_isHurwitzStable hD hK₀ hdet,
    piIterate_antitone_and_ge_star hD hK₀ hdet hPstar_psd hPstar_stab,
    piIterate_tendsto_star hD hK₀ hdet hPstar_psd hPstar_stab⟩, ?_⟩
  intro P ⟨hP_psd, hP_stab, _⟩
  exact huniq P ⟨hP_psd, hP_stab⟩

end Theorem2PolicyIteration

/-! ### 4. Quadratic Cost Evaluation and Optimality -/

section QuadraticCostOptimality

/-- Unique closed-form exponential solution for a linear autonomous ODE `X' t = M *ᵥ X t`. -/
theorem trajectory_eq_exp_smul_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {X : ℝ → n → ℝ} (hX : ∀ t : ℝ, HasDerivAt X (M *ᵥ X t) t) (t : ℝ) :
    X t = NormedSpace.exp (t • M) *ᵥ X 0 := by
  open scoped Matrix.Norms.L2Operator in
  let Φ : ℝ → n → ℝ := fun τ ↦ NormedSpace.exp ((t - τ) • M) *ᵥ X τ
  have hΦ_deriv : ∀ τ : ℝ, HasDerivAt Φ 0 τ := fun τ ↦ by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub t
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((t - s) • M))
        ((-1 : ℝ) • (NormedSpace.exp ((t - τ) • M) * M)) τ :=
      HasDerivAt.scomp τ (hasDerivAt_exp_smul_const M (t - τ)) hsub
    refine (hasDerivAt_matrix_mulVec hexp (hX τ)).congr_deriv ?_
    rw [neg_one_smul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hΦ_deriv s).differentiableAt)
    (fun s ↦ (hΦ_deriv s).deriv) t 0
  dsimp only [Φ] at hconst
  rw [sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, sub_zero] at hconst
  exact hconst

/-- Finite-horizon `[0, T]` quadratic output cost evaluation (Eq. (36), Eq. (42))
along a closed-loop trajectory `X' = (A_c - B_c K) X`:
`∫ t in 0..T, ‖(C_c - D_c K) X(t)‖₂² = X(0)ᵀ P X(0) - X(T)ᵀ P X(T)` where
`P = piEvalLyapunov A_c B_c C_c D_c K`. -/
theorem intervalIntegral_quadCost_eq_sub_piEvalLyapunov {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    {C_c : Matrix (Fin p) (Fin N_aug) ℝ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin N_aug) ℝ} (hK : (A_c - B_c * K).IsHurwitzStable)
    {X : ℝ → Fin N_aug → ℝ} (hX : ∀ t : ℝ, HasDerivAt X ((A_c - B_c * K) *ᵥ X t) t) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, ((C_c - D_c * K) *ᵥ X t) ⬝ᵥ ((C_c - D_c * K) *ᵥ X t)) =
      X 0 ⬝ᵥ (piEvalLyapunov A_c B_c C_c D_c K *ᵥ X 0) -
        X T ⬝ᵥ (piEvalLyapunov A_c B_c C_c D_c K *ᵥ X T) := by
  set P := piEvalLyapunov A_c B_c C_c D_c K
  obtain ⟨_, hP_symm, hP_lyap⟩ := piEvalLyapunov_spec C_c D_c hK
  set Acl := A_c - B_c * K
  set Ccl := C_c - D_c * K
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun τ ↦ X τ ⬝ᵥ (P *ᵥ X τ)) (-((Ccl *ᵥ X t) ⬝ᵥ (Ccl *ᵥ X t))) t := fun t _ ↦ by
    refine (hasDerivAt_quadForm_const (P := P) hP_symm (hX t)).congr_deriv ?_
    have h1 : 2 * ((Acl *ᵥ X t) ⬝ᵥ (P *ᵥ X t)) =
        X t ⬝ᵥ ((Aclᵀ * P + P * Acl) *ᵥ X t) := by
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_comm (X t) (Aclᵀ *ᵥ (P *ᵥ X t)),
        transpose_mulVec_dotProduct Acl (P *ᵥ X t) (X t),
        dotProduct_comm (P *ᵥ X t) (Acl *ᵥ X t),
        dotProduct_mulVec_symm hP_symm (X t) (Acl *ᵥ X t)]
      ring
    have h2 : (Ccl *ᵥ X t) ⬝ᵥ (Ccl *ᵥ X t) = X t ⬝ᵥ ((Cclᵀ * Ccl) *ᵥ X t) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm (X t),
        transpose_mulVec_dotProduct Ccl (Ccl *ᵥ X t) (X t), dotProduct_comm]
    have h3 : Aclᵀ * P + P * Acl = -(Cclᵀ * Ccl) := eq_neg_of_add_eq_zero_left hP_lyap
    rw [h1, h2, h3, Matrix.neg_mulVec, dotProduct_neg]
  have hint : IntervalIntegrable (fun t ↦ -((Ccl *ᵥ X t) ⬝ᵥ (Ccl *ᵥ X t))) volume 0 T := by
    have hcont : Continuous (fun t ↦ -((Ccl *ᵥ X t) ⬝ᵥ (Ccl *ᵥ X t))) := by
      have hX_cont : Continuous X := continuous_iff_continuousAt.mpr fun t ↦ (hX t).continuousAt
      fun_prop
    exact hcont.intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Finite-horizon quadratic cost converges to `X(0)ᵀ P X(0)` as `T → ∞` when `A_c - B_c * K`
is Hurwitz stable. -/
theorem tendsto_intervalIntegral_quadCost_piEvalLyapunov {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    {C_c : Matrix (Fin p) (Fin N_aug) ℝ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin N_aug) ℝ} (hK : (A_c - B_c * K).IsHurwitzStable)
    {X : ℝ → Fin N_aug → ℝ} (hX : ∀ t : ℝ, HasDerivAt X ((A_c - B_c * K) *ᵥ X t) t) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ((C_c - D_c * K) *ᵥ X t) ⬝ᵥ ((C_c - D_c * K) *ᵥ X t))
      atTop (𝓝 (X 0 ⬝ᵥ (piEvalLyapunov A_c B_c C_c D_c K *ᵥ X 0))) := by
  have heq : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ((C_c - D_c * K) *ᵥ X t) ⬝ᵥ ((C_c - D_c * K) *ᵥ X t)) =
      fun T : ℝ ↦ X 0 ⬝ᵥ (piEvalLyapunov A_c B_c C_c D_c K *ᵥ X 0) -
        X T ⬝ᵥ (piEvalLyapunov A_c B_c C_c D_c K *ᵥ X T) :=
    funext (intervalIntegral_quadCost_eq_sub_piEvalLyapunov hK hX)
  rw [heq]
  have hX_tendsto : Tendsto X atTop (𝓝 0) := by
    have hX_eq : X = fun t : ℝ ↦ NormedSpace.exp (t • (A_c - B_c * K)) *ᵥ X 0 :=
      funext (trajectory_eq_exp_smul_mulVec (A_c - B_c * K) hX)
    rw [hX_eq]
    have hcont : Continuous (fun M : Matrix (Fin N_aug) (Fin N_aug) ℝ ↦ M *ᵥ X 0) := by fun_prop
    simpa only [Function.comp_def, Matrix.zero_mulVec] using
      (hcont.tendsto 0).comp hK.tendsto_exp_smul_atTop_zero
  have hquad_tendsto :
      Tendsto (fun T : ℝ ↦ X T ⬝ᵥ (piEvalLyapunov A_c B_c C_c D_c K *ᵥ X T)) atTop (𝓝 0) := by
    have hcont : Continuous (fun v : Fin N_aug → ℝ ↦
        v ⬝ᵥ (piEvalLyapunov A_c B_c C_c D_c K *ᵥ v)) := by fun_prop
    simpa only [Function.comp_def, Matrix.mulVec_zero, dotProduct_zero] using
      (hcont.tendsto 0).comp hX_tendsto
  simpa only [sub_zero] using tendsto_const_nhds.sub hquad_tendsto

/-- Infinite-horizon quadratic output cost evaluation (Eq. (36), Eq. (34)): for any
Hurwitz-stabilizing gain `K` and closed-loop trajectory `X' = (A_c - B_c K) X`,
`∫ t in Set.Ioi 0, ‖(C_c - D_c K) X(t)‖₂² = X(0)ᵀ (piEvalLyapunov A_c B_c C_c D_c K) X(0)`. -/
theorem quadCost_eq_dotProduct_piEvalLyapunov {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    {C_c : Matrix (Fin p) (Fin N_aug) ℝ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin N_aug) ℝ} (hK : (A_c - B_c * K).IsHurwitzStable)
    {X : ℝ → Fin N_aug → ℝ} (hX : ∀ t : ℝ, HasDerivAt X ((A_c - B_c * K) *ᵥ X t) t) :
    (∫ t in Set.Ioi (0 : ℝ), ((C_c - D_c * K) *ᵥ X t) ⬝ᵥ ((C_c - D_c * K) *ᵥ X t)) =
      X 0 ⬝ᵥ (piEvalLyapunov A_c B_c C_c D_c K *ᵥ X 0) := by
  rw [← MeasureTheory.integral_Ici_eq_integral_Ioi, piEvalLyapunov_def,
    hK.transpose.dotProduct_infiniteControllabilityGramian_mulVec (C_c - D_c * K)ᵀ (X 0)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
  rw [Matrix.transpose_transpose, Matrix.transpose_transpose,
    trajectory_eq_exp_smul_mulVec (A_c - B_c * K) hX s]

/-- Cost-to-go optimality of the stabilizing cross-term CARE solution `Pstar`: for every
Hurwitz-stabilizing gain `K` and initial state `x₀`,
`x₀ᵀ Pstar x₀ ≤ x₀ᵀ (piEvalLyapunov A_c B_c C_c D_c K) x₀`. -/
theorem dotProduct_star_le_dotProduct_piEvalLyapunov {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    {C_c : Matrix (Fin p) (Fin N_aug) ℝ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    (hD : IsUnit (D_cᵀ * D_c))
    {Pstar : Matrix (Fin N_aug) (Fin N_aug) ℝ}
    (hPstar_stab : IsCrossTermStabilizingCARE A_c B_c C_c D_c Pstar)
    {K : Matrix (Fin m) (Fin N_aug) ℝ} (hK : (A_c - B_c * K).IsHurwitzStable)
    (x₀ : Fin N_aug → ℝ) :
    x₀ ⬝ᵥ (Pstar *ᵥ x₀) ≤ x₀ ⬝ᵥ (piEvalLyapunov A_c B_c C_c D_c K *ᵥ x₀) := by
  set P_K := piEvalLyapunov A_c B_c C_c D_c K
  obtain ⟨-, hPK_symm, hPK_lyap⟩ := piEvalLyapunov_spec C_c D_c hK
  set ΔK : Matrix (Fin m) (Fin N_aug) ℝ := K - (D_cᵀ * D_c)⁻¹ * (D_cᵀ * C_c)
  have hred_care :=
    ((isCrossTermStabilizingCARE_iff_isStabilizingCARE A_c B_c C_c hD Pstar).mp hPstar_stab).1
  have hK_hurw' : (crossReducedA A_c B_c C_c D_c + B_c * (-ΔK)).IsHurwitzStable := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg, ← closedLoop_eq_reduced_closedLoop]
    exact hK
  have hPK_lyap' :
      (crossReducedA A_c B_c C_c D_c + B_c * (-ΔK))ᵀ * P_K +
          P_K * (crossReducedA A_c B_c C_c D_c + B_c * (-ΔK)) +
        (crossReducedC C_c D_c)ᵀ * (crossReducedC C_c D_c) +
        (-ΔK)ᵀ * (crossReducedR D_c) * (-ΔK) = 0 := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg, ← closedLoop_eq_reduced_closedLoop,
      Matrix.transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_assoc,
      ← outputCostGram_eq_reduced_add_sq C_c hD K]
    exact hPK_lyap
  have hsub_psd := Matrix.posSemidef_sub_of_isContinuousARE_of_lyapunov_feedback
    (crossReducedR_posDef hD) hred_care hPK_symm hK_hurw' hPK_lyap'
  have hnn : 0 ≤ x₀ ⬝ᵥ ((P_K - Pstar) *ᵥ x₀) := by
    simpa only [star_trivial] using hsub_psd.dotProduct_mulVec_nonneg x₀
  rw [Matrix.sub_mulVec, dotProduct_sub] at hnn
  linarith

/-- Infinite-horizon quadratic output cost optimality (Eqs. (34)–(41)): among all
Hurwitz-stabilizing gains `K`, the cross-term CARE gain
`Kstar = crossTermCareGain B_c C_c D_c Pstar` minimizes the infinite-horizon quadratic cost
`J(X₀, K)`. -/
theorem quadCost_star_le_quadCost {N_aug m p : ℕ}
    {A_c : Matrix (Fin N_aug) (Fin N_aug) ℝ} {B_c : Matrix (Fin N_aug) (Fin m) ℝ}
    {C_c : Matrix (Fin p) (Fin N_aug) ℝ} {D_c : Matrix (Fin p) (Fin m) ℝ}
    (hD : IsUnit (D_cᵀ * D_c))
    {Pstar : Matrix (Fin N_aug) (Fin N_aug) ℝ}
    (hPstar_stab : IsCrossTermStabilizingCARE A_c B_c C_c D_c Pstar)
    {K : Matrix (Fin m) (Fin N_aug) ℝ} (hK : (A_c - B_c * K).IsHurwitzStable)
    {Xstar X : ℝ → Fin N_aug → ℝ}
    (hXstar : ∀ t : ℝ, HasDerivAt Xstar
      ((A_c - B_c * crossTermCareGain B_c C_c D_c Pstar) *ᵥ Xstar t) t)
    (hX : ∀ t : ℝ, HasDerivAt X ((A_c - B_c * K) *ᵥ X t) t)
    (hx₀ : Xstar 0 = X 0) :
    (∫ t in Set.Ioi (0 : ℝ),
        ((C_c - D_c * crossTermCareGain B_c C_c D_c Pstar) *ᵥ Xstar t) ⬝ᵥ
          ((C_c - D_c * crossTermCareGain B_c C_c D_c Pstar) *ᵥ Xstar t)) ≤
      (∫ t in Set.Ioi (0 : ℝ), ((C_c - D_c * K) *ᵥ X t) ⬝ᵥ ((C_c - D_c * K) *ᵥ X t)) := by
  have hKstar_hurw : (A_c - B_c * crossTermCareGain B_c C_c D_c Pstar).IsHurwitzStable :=
    hPstar_stab.2.2
  rw [quadCost_eq_dotProduct_piEvalLyapunov hKstar_hurw hXstar,
    quadCost_eq_dotProduct_piEvalLyapunov hK hX, hx₀]
  have hPstar_eq :
      Pstar = piEvalLyapunov A_c B_c C_c D_c (crossTermCareGain B_c C_c D_c Pstar) := by
    refine piEvalLyapunov_unique C_c D_c hKstar_hurw ?_
    rw [← crossTermCareResidual_eq_closedLoop_lyapunov A_c B_c C_c hD hPstar_stab.1]
    exact hPstar_stab.2.1
  rw [← hPstar_eq]
  exact dotProduct_star_le_dotProduct_piEvalLyapunov hD hPstar_stab hK (X 0)

end QuadraticCostOptimality

end Papers.arxiv_2011_05663
