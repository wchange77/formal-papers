module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiping Li, Weisheng Yan, "Receding Horizon
   Control Based Consensus Scheme in General Linear Multi-agent Systems", arXiv:1406.6167v1,
   https://arxiv.org/abs/1406.6167. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_1406_6167.Consensus
public import Papers.arxiv_1406_6167.SufficientConditions

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Sufficient Consensus Conditions, Riccati Monotonicity, and Multi-Agent Bridges

This module completes Section 4.2 (Lemmas 3–5, Theorem 3, and Corollary 1) of Huiping Li and
Weisheng Yan, *Receding Horizon Control Based Consensus Scheme in General Linear Multi-agent
Systems* (`arXiv:1406.6167v1`), building on `Consensus` and `SufficientConditions`, under standard
Lean axioms:

1. **Riccati monotonicity and closed-loop stability (repaired Lemma 3)**:
   - `posSemidef_riccatiIter_sub_of_le`: whenever `Q_N - riccatiStep A B Q R Q_N ⪰ 0`, the
     backward Riccati iterates satisfy `riccatiIter s₁ ⪰ riccatiIter s₂` for `s₁ ≤ s₂`.
   - `isUnit_lqrClosedLoop_of_isUnit` and `posDef_riccatiIter_sub_succ_of_isUnit`: when `A` is
     nonsingular (`IsUnit A`) and `Q_N - riccatiStep A B Q R Q_N ≻ 0`, strict positive
     definiteness `riccatiIter s - riccatiIter (s + 1) ≻ 0` propagates for all `s`.
   - `isSchurStable_lqrClosedLoop_of_riccatiIter_sub`: when `Q ≻ 0`, `Q_N ⪰ 0`, `R ≻ 0`, and
     `Q_N - riccatiStep A B Q R Q_N ⪰ 0`, `A - B K` is Schur stable for every `s`.
2. **Complex closed-loop Hermitian identity and strict definiteness (Lemma 4)**:
   - `lemma_special_G_i_identity` and `lemma_special_G_i_posDef_of_isUnit` express Lemma 4 in
     terms of `rhcGainKPos` and nonsingularity `IsUnit A`.
3. **Auxiliary matrix norm bound (repaired Lemma 5)**:
   - `rhcDeltaStepMatrix` and `norm_rhcDelta_le_repaired` bound `‖Δ(1)‖` in the `L²` operator norm
     by `ρ ^ s * ‖Q_N‖ + (∑ l ∈ Finset.range s, ρ ^ l) * ‖Q‖`.
4. **Multi-agent sufficient consensus bridges (repaired Theorem 3 and Corollary 1)**:
   - `rhcClosedLoopMode_eq_consensusMode`, `col_sufficient_LTI_direct_consensus`, and
     `col_sufficient_LTI_norm_consensus` lift the closed-loop mode conditions from
     `SufficientConditions` to full multi-agent `AchievesConsensus` via `thm_iff_sufficient`.
   - `sufficient_matrix_LTI_repaired` and `col_sufficient_LTI_norm_repaired` prove the
     `Q - Zᵀ Z - ‖μ - 1‖² (Δ₁ᵀ PiMat Δ₁)` and `L²`-operator-norm consensus theorems.
   - `cor_consensus_1D_repaired`, `cor_consensus_1D_quadratic_repaired`, and
     `cor_consensus_1D_theta_repaired` specialize the consensus guarantee to 1D agents using
     `riccati1D`, `delta1D`, and `theta1D` with parameter order `(a b q qN r)`.
5. **Non-vacuity witness**: `threeAgentBenchmark_sufficient_witness` verifies
   `cor_consensus_1D_repaired` on `threeAgentBenchmarkDigraph` (`Fin 3`) with `(a b q qN r) =
   (1 1 1 2 1)` and `N = 2`.

## Main declarations

- `Papers.«arxiv-1406.6167».posSemidef_riccatiIter_sub_of_le`,
  `Papers.«arxiv-1406.6167».isUnit_lqrClosedLoop_of_isUnit`,
  `Papers.«arxiv-1406.6167».posDef_riccatiIter_sub_succ_of_isUnit`,
  `Papers.«arxiv-1406.6167».isSchurStable_lqrClosedLoop_of_riccatiIter_sub`.
- `Papers.«arxiv-1406.6167».lemma_special_G_i_identity`,
  `Papers.«arxiv-1406.6167».lemma_special_G_i_posDef_of_isUnit`.
- `Papers.«arxiv-1406.6167».rhcDeltaStepMatrix`,
  `Papers.«arxiv-1406.6167».rhcDelta_succ_eq_stepMatrix`,
  `Papers.«arxiv-1406.6167».norm_rhcDelta_le_repaired`.
- `Papers.«arxiv-1406.6167».rhcClosedLoopMode_eq_consensusMode`,
  `Papers.«arxiv-1406.6167».col_sufficient_LTI_direct_consensus`,
  `Papers.«arxiv-1406.6167».col_sufficient_LTI_norm_consensus`,
  `Papers.«arxiv-1406.6167».sufficient_matrix_LTI_repaired`,
  `Papers.«arxiv-1406.6167».col_sufficient_LTI_norm_repaired`.
- `Papers.«arxiv-1406.6167».cor_consensus_1D_repaired`,
  `Papers.«arxiv-1406.6167».cor_consensus_1D_quadratic_repaired`,
  `Papers.«arxiv-1406.6167».cor_consensus_1D_theta_repaired`,
  `Papers.«arxiv-1406.6167».threeAgentBenchmark_sufficient_witness`.

## Source correspondence

- `Consensus_RHC_one_column.tex` (`arXiv:1406.6167v1`):
  - Section 4.2: Lemma 3 (`Consensus_RHC_one_column.tex:417-419`), Lemma 4
    (`Consensus_RHC_one_column.tex:421-428`), Lemma 5 (`Consensus_RHC_one_column.tex:458-464`),
    and Theorem 3 (`Consensus_RHC_one_column.tex:406-414`).
  - Section 4.3: Corollary 1 (`Consensus_RHC_one_column.tex:515-525`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for Sections 4.2–4.3 (Lemma 3, Lemma 4, Lemma 5,
Theorem 3, and Corollary 1).
-/

public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_1406_6167

/-! ### Private Matrix, Quadratic, and Operator-Norm Helpers -/

section Helpers

private lemma map_ofReal_conjTranspose {m n : Type*} (M : Matrix m n ℝ) :
    (M.map Complex.ofRealHom)ᴴ = Mᵀ.map Complex.ofRealHom := by
  ext i j
  simp [Matrix.conjTranspose_apply]

private lemma isHermitian_map_ofReal {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (M.map Complex.ofRealHom).IsHermitian := by
  rw [Matrix.IsHermitian, map_ofReal_conjTranspose, hM.eq]

private lemma complex_dotProduct_map_ofReal {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (z : n → ℂ) :
    star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z) =
      (((fun i ↦ (z i).re) ⬝ᵥ (M *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (M *ᵥ fun i ↦ (z i).im) : ℝ) : ℂ) := by
  let x : n → ℝ := fun i ↦ (z i).re
  let y : n → ℝ := fun i ↦ (z i).im
  have hre : (star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z)).re =
      x ⬝ᵥ (M *ᵥ x) + y ⬝ᵥ (M *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Pi.star_apply, RCLike.star_def,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im]
    dsimp only [x, y]
    ring
  have him_swap : ∑ i : n, ∑ j : n, M i j * (x i * y j - y i * x j) = 0 := by
    have hneg : ∑ i : n, ∑ j : n, M i j * (x i * y j - y i * x j) =
        -(∑ i : n, ∑ j : n, M i j * (x i * y j - y i * x j)) := by
      rw [← Finset.sum_neg_distrib]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hM.apply i j]
      ring
    linarith
  have him : (star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z)).im = 0 := by
    have hexp : (star z ⬝ᵥ ((M.map Complex.ofRealHom) *ᵥ z)).im =
        ∑ i : n, ∑ j : n, M i j * (x i * y j - y i * x j) := by
      simp only [dotProduct, Matrix.mulVec, Complex.im_sum, Pi.star_apply, RCLike.star_def,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      dsimp only [x, y]
      ring
    exact hexp.trans him_swap
  exact Complex.ext hre (by simpa using him)

private lemma posSemidef_map_ofReal {n : Type*} [Finite n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : (M.map Complex.ofRealHom).PosSemidef := by
  have := Fintype.ofFinite n
  have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_map_ofReal hMsymm) fun z ↦ ?_
  rw [complex_dotProduct_map_ofReal hMsymm z, Complex.zero_le_real]
  exact add_nonneg (by simpa using hM.dotProduct_mulVec_nonneg (fun i ↦ (z i).re))
    (by simpa using hM.dotProduct_mulVec_nonneg (fun i ↦ (z i).im))

private lemma posDef_map_ofReal {n : Type*} [Finite n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : (M.map Complex.ofRealHom).PosDef := by
  have := Fintype.ofFinite n
  have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_map_ofReal hMsymm) fun z hz ↦ ?_
  rw [complex_dotProduct_map_ofReal hMsymm z, Complex.zero_lt_real]
  let x : n → ℝ := fun i ↦ (z i).re
  let y : n → ℝ := fun i ↦ (z i).im
  have hxnn : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg x
  have hynn : 0 ≤ y ⬝ᵥ (M *ᵥ y) := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg y
  by_cases hx0 : x = 0
  · have hy0 : y ≠ 0 :=
      fun hy ↦ hz (funext fun i ↦ Complex.ext (congrFun hx0 i) (congrFun hy i))
    exact add_pos_of_nonneg_of_pos hxnn (by simpa using hM.dotProduct_mulVec_pos hy0)
  · exact add_pos_of_pos_of_nonneg (by simpa using hM.dotProduct_mulVec_pos hx0) hynn

private lemma l2_opNorm_quad_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ * (v ⬝ᵥ v) := by
  let ve : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hv_norm : ‖ve‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq ve]
    simp [ve, dotProduct, sq]
  have hinner : v ⬝ᵥ (M *ᵥ v) = @inner ℝ (EuclideanSpace ℝ n) _ ve (WithLp.toLp 2 (M *ᵥ v)) := by
    simp [ve, PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
  rw [hinner, ← hv_norm]
  calc @inner ℝ (EuclideanSpace ℝ n) _ ve (WithLp.toLp 2 (M *ᵥ v))
      ≤ ‖ve‖ * ‖WithLp.toLp 2 (M *ᵥ v)‖ := real_inner_le_norm _ _
    _ ≤ ‖ve‖ * (‖M‖ * ‖ve‖) := by
        gcongr
        exact Matrix.l2_opNorm_mulVec M ve
    _ = ‖M‖ * ‖ve‖ ^ 2 := by ring

private lemma l2_opNorm_transpose_mul_self_quad_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (M : Matrix m n ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((Mᵀ * M) *ᵥ v) ≤ ‖M‖ ^ 2 * (v ⬝ᵥ v) := by
  let ve : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hv_norm : ‖ve‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq ve]
    simp [ve, dotProduct, sq]
  have hquad : v ⬝ᵥ ((Mᵀ * M) *ᵥ v) = ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 := by
    have h1 : v ⬝ᵥ ((Mᵀ * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1, EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (M *ᵥ v))]
    simp [dotProduct, sq]
  rw [hquad, ← hv_norm]
  calc ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2
      ≤ (‖M‖ * ‖ve‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec M ve) 2
    _ = ‖M‖ ^ 2 * ‖ve‖ ^ 2 := by ring

private lemma smul_one_finOne_eq_of (c : ℝ) :
    c • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ : Fin 1 ↦ c := by
  ext i j
  fin_cases i
  fin_cases j
  simp

private lemma complex_coe_smul_matrix {a b : Type*} (c : ℝ) (M : Matrix a b ℂ) :
    (c : ℂ) • M = c • M := by
  ext i j
  simp [Complex.real_smul]

end Helpers

/-! ### 1. Riccati Monotonicity and Closed-Loop Stability (Repaired Lemma 3) -/

section Lemma3Riccati

/-- Lemma 3 (`Consensus_RHC_one_column.tex:417-419`), nonstrict form:
for `s₁ ≤ s₂`,
`(Matrix.riccatiIter A B Q R QN s₁ - Matrix.riccatiIter A B Q R QN s₂).PosSemidef`. -/
theorem posSemidef_riccatiIter_sub_of_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    (hbase : (QN - Matrix.riccatiStep A B Q R QN).PosSemidef) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    (Matrix.riccatiIter A B Q R QN s₁ - Matrix.riccatiIter A B Q R QN s₂).PosSemidef := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simpa using Matrix.PosSemidef.zero
  | succ k ih =>
    have hstep := posSemidef_riccatiIter_sub_succ A B hQ hQN hR hbase (s₁ + k)
    have heq : Matrix.riccatiIter A B Q R QN s₁ - Matrix.riccatiIter A B Q R QN (s₁ + (k + 1)) =
        (Matrix.riccatiIter A B Q R QN s₁ - Matrix.riccatiIter A B Q R QN (s₁ + k)) +
          (Matrix.riccatiIter A B Q R QN (s₁ + k) -
            Matrix.riccatiIter A B Q R QN (s₁ + k + 1)) := by
      abel
    rw [heq]
    exact (ih (Nat.le_add_right s₁ k)).add hstep

/-- Closed-loop matrix factorization: for any `P.PosSemidef` and `R.PosDef`,
`(1 + B * R⁻¹ * Bᵀ * P) * (A - B * Matrix.lqrGain A B R P) = A`. Consequently, whenever
`IsUnit A`, the closed-loop LQR matrix `A - B * Matrix.lqrGain A B R P` is invertible. -/
theorem isUnit_lqrClosedLoop_of_isUnit {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hA : IsUnit A) (hR : R.PosDef) (hP : P.PosSemidef) :
    IsUnit (A - B * Matrix.lqrGain A B R P) := by
  let S := Matrix.lqrControlHessian B R P
  let K := Matrix.lqrGain A B R P
  have hS : IsUnit S := Matrix.isUnit_lqrControlHessian B hR hP
  have hSK : S * K = Bᵀ * P * A := Matrix.lqrControlHessian_mul_lqrGain A B hS
  have hR_unit : IsUnit R := hR.isUnit
  have hRR : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR_unit)
  have hS_eq : B * R⁻¹ * S = (1 + B * R⁻¹ * Bᵀ * P) * B := by
    dsimp only [S]
    rw [Matrix.lqrControlHessian_def, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_assoc B R⁻¹ R, hRR, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hfac : (1 + B * R⁻¹ * Bᵀ * P) * (A - B * K) = A := by
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (1 + B * R⁻¹ * Bᵀ * P) B K,
      ← hS_eq, Matrix.mul_assoc (B * R⁻¹) S K, hSK]
    simp only [Matrix.mul_assoc]
    abel
  have hdet : ((1 + B * R⁻¹ * Bᵀ * P) * (A - B * K)).det = A.det := congrArg Matrix.det hfac
  rw [Matrix.det_mul] at hdet
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAK_det : IsUnit (A - B * K).det :=
    isUnit_of_mul_isUnit_right (hdet.symm ▸ hA_det)
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hAK_det

/-- Lemma 3 (`Consensus_RHC_one_column.tex:417-419`), strict monotonicity:
when `Q.PosSemidef`, `QN.PosSemidef`, `R.PosDef`, `IsUnit A`, and
`(QN - Matrix.riccatiStep A B Q R QN).PosDef`, every step satisfies
`(Matrix.riccatiIter A B Q R QN s - Matrix.riccatiIter A B Q R QN (s + 1)).PosDef`. -/
theorem posDef_riccatiIter_sub_succ_of_isUnit {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    (hA : IsUnit A) (hbase : (QN - Matrix.riccatiStep A B Q R QN).PosDef) (s : ℕ) :
    (Matrix.riccatiIter A B Q R QN s - Matrix.riccatiIter A B Q R QN (s + 1)).PosDef := by
  induction s with
  | zero => simpa using hbase
  | succ s ih =>
    rw [Matrix.riccatiIter_succ, Matrix.riccatiIter_succ]
    set P₁ := Matrix.riccatiIter A B Q R QN (s + 1)
    set P₂ := Matrix.riccatiIter A B Q R QN s
    have hP₁ : P₁.PosSemidef := Matrix.posSemidef_riccatiIter A B hQ hR hQN (s + 1)
    have hP₂ : P₂.PosSemidef := Matrix.posSemidef_riccatiIter A B hQ hR hQN s
    set K₂ := Matrix.lqrGain A B R P₂
    set K₁ := Matrix.lqrGain A B R P₁
    set AK₂ := A - B * K₂
    have hj₂ := Matrix.riccatiStep_eq_joseph A B hQ hR hP₂
    have hj₁ := Matrix.lqr_matrix_joseph_completion_of_squares A B hQ hR hP₁ K₂
    have hdiff : Matrix.riccatiStep A B Q R P₂ - Matrix.riccatiStep A B Q R P₁ =
        AK₂ᵀ * (P₂ - P₁) * AK₂ +
          (K₂ - K₁)ᵀ * Matrix.lqrControlHessian B R P₁ * (K₂ - K₁) := by
      rw [Matrix.mul_sub AK₂ᵀ P₂ P₁, Matrix.sub_mul, hj₂, eq_sub_of_add_eq' hj₁.symm]
      dsimp only [AK₂, K₂]
      abel
    rw [hdiff]
    have hAK₂_unit : IsUnit AK₂ := isUnit_lqrClosedLoop_of_isUnit B hA hR hP₂
    have hsymm_main : (AK₂ᵀ * (P₂ - P₁) * AK₂).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ih.1.isSymm.eq, Matrix.mul_assoc]
    have hmain_pos : (AK₂ᵀ * (P₂ - P₁) * AK₂).PosDef := by
      refine (Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨hsymm_main, fun v hv ↦ ?_⟩
      have hAv_ne : AK₂ *ᵥ v ≠ 0 := by
        intro hz
        have hdet : IsUnit AK₂.det := (Matrix.isUnit_iff_isUnit_det AK₂).mp hAK₂_unit
        have hvinj : v = AK₂⁻¹ *ᵥ (AK₂ *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul AK₂ hdet, Matrix.one_mulVec]
        rw [hz, Matrix.mulVec_zero] at hvinj
        exact hv hvinj
      have hquad : v ⬝ᵥ ((AK₂ᵀ * (P₂ - P₁) * AK₂) *ᵥ v) =
          (AK₂ *ᵥ v) ⬝ᵥ ((P₂ - P₁) *ᵥ (AK₂ *ᵥ v)) := by
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      simpa only [star_trivial, hquad] using ih.dotProduct_mulVec_pos hAv_ne
    have hcorr_psd : ((K₂ - K₁)ᵀ * Matrix.lqrControlHessian B R P₁ * (K₂ - K₁)).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.posDef_lqrControlHessian B hR hP₁).posSemidef.conjTranspose_mul_mul_same
        (K₂ - K₁)
    exact hmain_pos.add_posSemidef hcorr_psd

/-- Lemma 3 (`Consensus_RHC_one_column.tex:417-419`), closed-loop stability:
when `Q.PosDef`, `QN.PosSemidef`, `R.PosDef`, and `(QN - Matrix.riccatiStep A B Q R QN).PosSemidef`,
every iterate yields a Schur-stable matrix `A - B * Matrix.lqrGain A B R (riccatiIter ... s)`. -/
theorem isSchurStable_lqrClosedLoop_of_riccatiIter_sub {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    (hbase : (QN - Matrix.riccatiStep A B Q R QN).PosSemidef) (s : ℕ) :
    (A - B * Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN s)).IsSchurStable := by
  let Ps := Matrix.riccatiIter A B Q R QN s
  let Ks := Matrix.lqrGain A B R Ps
  have hPs_psd : Ps.PosSemidef := Matrix.posSemidef_riccatiIter A B hQ.posSemidef hR hQN s
  have hPs_sub : (Ps - Matrix.riccatiStep A B Q R Ps).PosSemidef := by
    simpa [Ps, Matrix.riccatiIter_succ] using
      posSemidef_riccatiIter_sub_succ A B hQ.posSemidef hQN hR hbase s
  have hj := Matrix.riccatiStep_eq_joseph A B hQ.posSemidef hR hPs_psd
  have hPs_pos : Ps.PosDef := by
    have hstep_pos : (Matrix.riccatiStep A B Q R Ps).PosDef := by
      rw [hj]
      have hK_psd : (Ksᵀ * R * Ks).PosSemidef := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hR.posSemidef.conjTranspose_mul_mul_same Ks
      have hAK_psd : ((A - B * Ks)ᵀ * Ps * (A - B * Ks)).PosSemidef := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hPs_psd.conjTranspose_mul_mul_same (A - B * Ks)
      exact (hQ.add_posSemidef hK_psd).add_posSemidef hAK_psd
    have hsum : Ps = Matrix.riccatiStep A B Q R Ps + (Ps - Matrix.riccatiStep A B Q R Ps) := by
      abel
    rw [hsum]
    exact hstep_pos.add_posSemidef hPs_sub
  have hstein : Matrix.steinLinearMap (A - B * Ks) Ps =
      Q + (Ps - Matrix.riccatiStep A B Q R Ps) + Ksᵀ * R * Ks := by
    rw [Matrix.steinLinearMap_apply, hj]
    abel
  have hstein_pos : (Matrix.steinLinearMap (A - B * Ks) Ps).PosDef := by
    rw [hstein]
    have hK_psd : (Ksᵀ * R * Ks).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hR.posSemidef.conjTranspose_mul_mul_same Ks
    exact (hQ.add_posSemidef hPs_sub).add_posSemidef hK_psd
  exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨Ps, Matrix.steinLinearMap (A - B * Ks) Ps, hPs_pos, hstein_pos, rfl⟩

end Lemma3Riccati

/-! ### 2. Complex Hermitian Identity and Definiteness (Lemma 4) -/

section Lemma4Hermitian

/-- Lemma 4 (eq. (18), `Consensus_RHC_one_column.tex:421-428`):
complex Hermitian LQR identity expressed using `rhcGainKPos`. -/
theorem lemma_special_G_i_identity {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (N : ℕ) (lam : ℂ) :
    let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
    let P₀ := Matrix.riccatiStep A B Q R P₁
    let K := rhcGainKPos A B Q QN R N
    let P₁ℂ := P₁.map Complex.ofRealHom
    let P₀ℂ := P₀.map Complex.ofRealHom
    let Aℂ := A.map Complex.ofRealHom
    let Bℂ := B.map Complex.ofRealHom
    let Kℂ := K.map Complex.ofRealHom
    let Qℂ := Q.map Complex.ofRealHom
    let Rℂ := R.map Complex.ofRealHom
    let lamBar : ℝ := 1 - ‖lam - 1‖ ^ 2
    P₁ℂ - (Aℂ - lam • (Bℂ * Kℂ))ᴴ * P₁ℂ * (Aℂ - lam • (Bℂ * Kℂ)) =
      ((1 - lamBar : ℝ) : ℂ) • P₁ℂ + ((lamBar - 1 : ℝ) : ℂ) • (Aℂᴴ * P₁ℂ * Aℂ) +
        (lamBar : ℂ) • Qℂ + (lamBar : ℂ) • (P₁ℂ - P₀ℂ) +
        ((‖lam‖ ^ 2 : ℝ) : ℂ) • (Kℂᴴ * Rℂ * Kℂ) := by
  intro P₁ P₀ K P₁ℂ P₀ℂ Aℂ Bℂ Kℂ Qℂ Rℂ lamBar
  have hP₁ : P₁.PosSemidef := Matrix.posSemidef_riccatiIter A B hQ hR hQN (N - 1)
  have hid := hermitian_lyap_lqr_sub_eq A B Q hP₁ hR lam
  dsimp only at hid
  rw [← rhcGainKPos_def A B Q QN R N] at hid
  have hbar : 2 * lam.re - ‖lam‖ ^ 2 = lamBar := by
    rw [← lambdaBar_def]
    linarith [one_sub_lambdaBar_eq_norm_sq lam]
  have hBK : (B * K).map Complex.ofRealHom = Bℂ * Kℂ := by
    ext i j
    simp [Bℂ, Kℂ, Matrix.mul_apply]
  have hAPA : (Aᵀ * P₁ * A).map Complex.ofRealHom = Aℂᴴ * P₁ℂ * Aℂ := by
    ext i j
    simp [Aℂ, P₁ℂ, Matrix.conjTranspose_apply, Matrix.mul_apply]
  have hKRK : (Kᵀ * R * K).map Complex.ofRealHom = Kℂᴴ * Rℂ * Kℂ := by
    ext i j
    simp [Kℂ, Rℂ, Matrix.conjTranspose_apply, Matrix.mul_apply]
  have hPdiff : (P₁ - P₀).map Complex.ofRealHom = P₁ℂ - P₀ℂ := by
    ext i j
    simp [P₁ℂ, P₀ℂ]
  rw [hbar, hBK, hAPA, hKRK, hPdiff] at hid
  simpa only [P₁ℂ, P₀ℂ, Aℂ, Bℂ, Kℂ, Qℂ, Rℂ, complex_coe_smul_matrix] using hid

/-- Lemma 4 (`Consensus_RHC_one_column.tex:421-428`), strict form:
when `0 < 1 - ‖lam - 1‖ ^ 2`, `IsUnit A`, and `(QN - Matrix.riccatiStep A B Q R QN).PosDef`. -/
theorem lemma_special_G_i_posDef_of_isUnit {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (hA : IsUnit A)
    (hbase : (QN - Matrix.riccatiStep A B Q R QN).PosDef)
    (N : ℕ) {lam : ℂ} (hlam : 0 < 1 - ‖lam - 1‖ ^ 2) :
    let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
    let K := rhcGainKPos A B Q QN R N
    let P₁ℂ := P₁.map Complex.ofRealHom
    let Aℂ := A.map Complex.ofRealHom
    let Bℂ := B.map Complex.ofRealHom
    let Kℂ := K.map Complex.ofRealHom
    let Qℂ := Q.map Complex.ofRealHom
    let lamBar : ℝ := 1 - ‖lam - 1‖ ^ 2
    ((P₁ℂ - (Aℂ - lam • (Bℂ * Kℂ))ᴴ * P₁ℂ * (Aℂ - lam • (Bℂ * Kℂ))) -
      (((1 - lamBar : ℝ) : ℂ) • P₁ℂ + ((lamBar - 1 : ℝ) : ℂ) • (Aℂᴴ * P₁ℂ * Aℂ) +
        (lamBar : ℂ) • Qℂ)).PosDef := by
  intro P₁ K P₁ℂ Aℂ Bℂ Kℂ Qℂ lamBar
  have hP₁ : P₁.PosSemidef := Matrix.posSemidef_riccatiIter A B hQ hR hQN (N - 1)
  have hPsub : (P₁ - Matrix.riccatiStep A B Q R P₁).PosDef := by
    simpa [P₁, Matrix.riccatiIter_succ] using
      posDef_riccatiIter_sub_succ_of_isUnit B hQ hQN hR hA hbase (N - 1)
  have hμ : ‖lam - 1‖ < 1 := (lambdaBar_pos_iff lam).mp (by
    rw [lambdaBar_def]
    have h := one_sub_lambdaBar_eq_norm_sq lam
    rw [lambdaBar_def] at h
    linarith)
  have hpd := lemma_special_G_i_posDef A B Q hP₁ hR hPsub hμ
  dsimp only at hpd
  rw [← rhcGainKPos_def A B Q QN R N] at hpd
  have hbar : 2 * lam.re - ‖lam‖ ^ 2 = lamBar := by
    rw [← lambdaBar_def]
    linarith [one_sub_lambdaBar_eq_norm_sq lam]
  have hBK : (B * K).map Complex.ofRealHom = Bℂ * Kℂ := by
    ext i j
    simp [Bℂ, Kℂ, Matrix.mul_apply]
  have hAPA : (Aᵀ * P₁ * A).map Complex.ofRealHom = Aℂᴴ * P₁ℂ * Aℂ := by
    ext i j
    simp [Aℂ, P₁ℂ, Matrix.conjTranspose_apply, Matrix.mul_apply]
  rw [hbar, hBK, hAPA] at hpd
  simpa only [P₁ℂ, Aℂ, Bℂ, Kℂ, Qℂ, complex_coe_smul_matrix] using hpd

end Lemma4Hermitian

/-! ### 3. Auxiliary Matrix Norm Bound (Repaired Lemma 5) -/

section Lemma5NormBound

/-- Step propagation matrix `M(s) = Aᵀ (1 + P(s) B R⁻¹ Bᵀ)⁻¹` appearing in the `rhcDelta`
recurrence. -/
@[expose] noncomputable def rhcDeltaStepMatrix {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (s : ℕ) : Matrix n n ℝ :=
  Aᵀ * (1 + Matrix.riccatiIter A B Q R QN s * B * R⁻¹ * Bᵀ)⁻¹

/-- Definitional formula for `rhcDeltaStepMatrix`. -/
theorem rhcDeltaStepMatrix_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (s : ℕ) :
    rhcDeltaStepMatrix A B Q QN R s =
      Aᵀ * (1 + Matrix.riccatiIter A B Q R QN s * B * R⁻¹ * Bᵀ)⁻¹ := rfl

/-- Step recurrence for `rhcDelta A B Q QN R 1` in terms of `rhcDeltaStepMatrix`:
`rhcDelta A B Q QN R 1 (s + 1) = rhcDeltaStepMatrix A B Q QN R s * rhcDelta A B Q QN R 1 s - Q`. -/
theorem rhcDelta_succ_eq_stepMatrix {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (s : ℕ) :
    rhcDelta A B Q QN R 1 (s + 1) =
      rhcDeltaStepMatrix A B Q QN R s * rhcDelta A B Q QN R 1 s - Q := by
  have hPs : rhcP A B Q QN R 1 s = Matrix.riccatiIter A B Q R QN s := by
    simpa only [one_smul] using
      smul_rhcP_eq_riccatiIter A B (zero_le_one : (0 : ℝ) ≤ 1) hQ hQN hR s
  rw [rhcDelta_succ, hPs, one_smul, rhcDeltaStepMatrix_def]

/-- Lemma 5 (`Consensus_RHC_one_column.tex:458-464`, repaired):
`L²` operator-norm bound `‖rhcDelta A B Q QN R 1 s‖ ≤ ρ ^ s * ‖QN‖ + (∑ l < s, ρ ^ l) * ‖Q‖`. -/
theorem norm_rhcDelta_le_repaired {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (s : ℕ)
    (hstep : ∀ k < s, ‖rhcDeltaStepMatrix A B Q QN R k‖ ≤ ρ) :
    ‖rhcDelta A B Q QN R 1 s‖ ≤ ρ ^ s * ‖QN‖ + (∑ l ∈ Finset.range s, ρ ^ l) * ‖Q‖ := by
  induction s with
  | zero =>
    simp [rhcDelta_zero]
  | succ s ih =>
    have ih' := ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)
    have hM := hstep s (Nat.lt_succ_self s)
    rw [rhcDelta_succ_eq_stepMatrix A B hQ hQN hR s]
    calc ‖rhcDeltaStepMatrix A B Q QN R s * rhcDelta A B Q QN R 1 s - Q‖
        ≤ ‖rhcDeltaStepMatrix A B Q QN R s * rhcDelta A B Q QN R 1 s‖ + ‖Q‖ := norm_sub_le _ _
      _ ≤ ‖rhcDeltaStepMatrix A B Q QN R s‖ * ‖rhcDelta A B Q QN R 1 s‖ + ‖Q‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ρ * (ρ ^ s * ‖QN‖ + (∑ l ∈ Finset.range s, ρ ^ l) * ‖Q‖) + ‖Q‖ := by
          gcongr
      _ = ρ ^ (s + 1) * ‖QN‖ + (1 + ρ * ∑ l ∈ Finset.range s, ρ ^ l) * ‖Q‖ := by ring
      _ = ρ ^ (s + 1) * ‖QN‖ + (∑ l ∈ Finset.range (s + 1), ρ ^ l) * ‖Q‖ := by
          congr 2
          rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
          simp [pow_succ']

end Lemma5NormBound

/-! ### 4. Multi-Agent Bridges and Sufficient Consensus Criteria -/

section Theorem3AndCorollary1

/-- Identification between `rhcClosedLoopMode A B Q QN R N μ` and the consensus error eigenvalue
block `(A - B * rhcGainKPos ...).map ofReal + (μ - 1) • (B * rhcGainGPos ...).map ofReal`. -/
theorem rhcClosedLoopMode_eq_consensusMode {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (N : ℕ) (μ : ℂ) :
    rhcClosedLoopMode A B Q QN R N μ =
      (A - B * rhcGainKPos A B Q QN R N).map Complex.ofRealHom +
        (μ - 1) • (B * rhcGainGPos A B Q QN R N).map Complex.ofRealHom := by
  rw [rhcClosedLoopMode_def, rhcGainKPos_def, rhcGainGPos_def, Matrix.mul_neg, Matrix.mul_neg,
    ← sub_eq_add_neg]
  simp only [Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.neg_apply,
    Complex.ofRealHom_eq_coe, Complex.ofReal_neg, smul_eq_mul]
  ring

/-- Theorem 3 (`Consensus_RHC_one_column.tex:406-414`), direct
multi-agent consensus lifted from `SufficientConditions.col_sufficient_LTI_direct`. -/
theorem col_sufficient_LTI_direct_consensus {V n m : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {N : ℕ} (hN : 0 < N) (hmono : (QN - Matrix.riccatiIter A B Q R QN 1).PosSemidef)
    (hdeg : ∀ i, 0 < G.outDegree i) (hconn : G.reverse.IsQuasiStronglyConnected)
    (hcond : ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
      let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
      let Δ₁ := rhcDelta A B Q QN R 1 (N - 1)
      let K := Matrix.lqrGain A B R P₁
      let S := Matrix.lqrControlHessian B R P₁
      let Abar := A - B * K
      (Q - (2 * ‖μ - 1‖ ^ 2) • (Δ₁ᵀ * B * S⁻¹ * Bᵀ * Δ₁) -
        Abarᵀ * P₁ * B * S⁻¹ * Bᵀ * P₁ * Abar).PosDef) :
    AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N) := by
  refine thm_iff_sufficient G A B hQ.posSemidef hQN hR hN hdeg hconn fun μ hμ hμ0 ↦ ?_
  rw [← rhcClosedLoopMode_eq_consensusMode, isComplexSchurStable_iff]
  intro ν hν
  exact (col_sufficient_LTI_direct A B hQ hQN hR hN hmono μ (hcond μ hμ hμ0)).2 ν
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hν)

/-- Theorem 3 (`Consensus_RHC_one_column.tex:406-414`), norm
multi-agent consensus lifted from `SufficientConditions.col_sufficient_LTI_norm`. -/
theorem col_sufficient_LTI_norm_consensus {V n m : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Nonempty n]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {N : ℕ} (hN : 0 < N) (hmono : (QN - Matrix.riccatiIter A B Q R QN 1).PosSemidef)
    (hdeg : ∀ i, 0 < G.outDegree i) (hconn : G.reverse.IsQuasiStronglyConnected)
    {ρbar nQ nQN nSinv nXi : ℝ} (hρ_nn : 0 ≤ ρbar)
    (hρ : ∀ k < N - 1, euclidOpNormBound
      (Aᵀ * (1 + rhcP A B Q QN R 1 k * B * R⁻¹ * Bᵀ)⁻¹) ρbar)
    (hnQ : euclidOpNormBound Q nQ) (hnQN : euclidOpNormBound QN nQN)
    (hnSinv :
      let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
      let S := Matrix.lqrControlHessian B R P₁
      ∀ y : n → ℝ, y ⬝ᵥ ((B * S⁻¹ * Bᵀ) *ᵥ y) ≤ nSinv * (y ⬝ᵥ y))
    (hnXi :
      let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
      let K := Matrix.lqrGain A B R P₁
      let S := Matrix.lqrControlHessian B R P₁
      let Abar := A - B * K
      ∀ x : n → ℝ, x ⬝ᵥ ((Abarᵀ * P₁ * B * S⁻¹ * Bᵀ * P₁ * Abar) *ᵥ x) ≤ nXi * (x ⬝ᵥ x))
    (hcond : ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
      let D := ρbar ^ (N - 1) * nQN + ∑ l ∈ Finset.range (N - 1), ρbar ^ l * nQ
      (Q - (2 * ‖μ - 1‖ ^ 2 * nSinv * D ^ 2 + nXi) • (1 : Matrix n n ℝ)).PosDef) :
    AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N) := by
  refine thm_iff_sufficient G A B hQ.posSemidef hQN hR hN hdeg hconn fun μ hμ hμ0 ↦ ?_
  rw [← rhcClosedLoopMode_eq_consensusMode, isComplexSchurStable_iff]
  intro ν hν
  exact (col_sufficient_LTI_norm A B hQ hQN hR hN hmono hρ_nn hρ hnQ hnQN hnSinv hnXi μ
    (hcond μ hμ hμ0)).2 ν (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hν)

/-- Theorem 3 (`Consensus_RHC_one_column.tex:406-414`, repaired
matrix-Loewner Stein form): let `P₁ = riccatiIter A B Q R QN (N - 1)`,
`K = rhcGainKPos A B Q QN R N`, `Δ₁ = rhcDelta A B Q QN R 1 (N - 1)`,
`S = lqrControlHessian B R P₁`, `Abar = A - B * K`, `Z = B * S⁻¹ * Bᵀ * P₁ * Abar`, and
`PiMat = 1 + B * S⁻¹ * Bᵀ`. If `(Q - Zᵀ * Z - (‖μ - 1‖ ^ 2) • (Δ₁ᵀ * PiMat * Δ₁)).PosDef` for
every nonzero eigenvalue `μ` of `(normLaplacianMatrix G).map Complex.ofRealHom`, consensus holds. -/
theorem sufficient_matrix_LTI_repaired {V n m : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    (hbase : (QN - Matrix.riccatiStep A B Q R QN).PosSemidef)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, 0 < G.outDegree i)
    (hconn : G.reverse.IsQuasiStronglyConnected)
    (hcond : ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
      let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
      let S := Matrix.lqrControlHessian B R P₁
      let K := rhcGainKPos A B Q QN R N
      let Δ₁ := rhcDelta A B Q QN R 1 (N - 1)
      let Abar := A - B * K
      let Z := B * S⁻¹ * Bᵀ * P₁ * Abar
      let PiMat := (1 : Matrix n n ℝ) + B * S⁻¹ * Bᵀ
      (Q - Zᵀ * Z - (‖μ - 1‖ ^ 2) • (Δ₁ᵀ * PiMat * Δ₁)).PosDef) :
    AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N) := by
  refine thm_iff_sufficient G A B hQ hQN hR hN hdeg hconn fun μ hμ hμ0 ↦ ?_
  let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
  let P₀ := Matrix.riccatiStep A B Q R P₁
  let S := Matrix.lqrControlHessian B R P₁
  let K := rhcGainKPos A B Q QN R N
  let G_gain := rhcGainGPos A B Q QN R N
  let Δ₁ := rhcDelta A B Q QN R 1 (N - 1)
  let Abar := A - B * K
  let Z := B * S⁻¹ * Bᵀ * P₁ * Abar
  let PiMat := (1 : Matrix n n ℝ) + B * S⁻¹ * Bᵀ
  let P₁ℂ := P₁.map Complex.ofRealHom
  let Abarℂ := Abar.map Complex.ofRealHom
  let Bℂ := B.map Complex.ofRealHom
  let Gℂ := G_gain.map Complex.ofRealHom
  let Zℂ := Z.map Complex.ofRealHom
  let Δ₁ℂ := Δ₁.map Complex.ofRealHom
  let Qℂ := Q.map Complex.ofRealHom
  let PiMatℂ := PiMat.map Complex.ofRealHom
  let Mℂ := Abarℂ + (μ - 1) • (Bℂ * Gℂ)
  have hP₁ : P₁.PosSemidef := Matrix.posSemidef_riccatiIter A B hQ hR hQN (N - 1)
  have hP₁_symm : P₁.IsSymm := hP₁.isHermitian.isSymm
  have hS_pos : S.PosDef := Matrix.posDef_lqrControlHessian B hR hP₁
  have hS_inv_pos : (S⁻¹).PosDef := hS_pos.inv
  have hS_inv_symm : (S⁻¹).IsSymm := hS_inv_pos.1.isSymm
  have hPiMat_eq : PiMatℂ = 1 + Bℂ * (S⁻¹).map Complex.ofRealHom * Bℂᴴ := by
    ext i j
    by_cases hij : i = j <;>
      simp [PiMatℂ, PiMat, Bℂ, hij, Matrix.conjTranspose_apply, Matrix.map_apply,
        Matrix.mul_apply, Complex.ofRealHom_eq_coe, Complex.conj_ofReal]
  have hP₁_sub : (P₁ - P₀).PosSemidef := by
    simpa [P₁, P₀, Matrix.riccatiIter_succ] using
      posSemidef_riccatiIter_sub_succ A B hQ hQN hR hbase (N - 1)
  have hjoseph : P₁ - Abarᵀ * P₁ * Abar = (P₁ - P₀) + Q + Kᵀ * R * K := by
    have hj := Matrix.riccatiStep_eq_joseph A B hQ hR hP₁
    have hK_eq : K = Matrix.lqrGain A B R P₁ := rhcGainKPos_def A B Q QN R N
    change P₀ = Q + (Matrix.lqrGain A B R P₁)ᵀ * R * Matrix.lqrGain A B R P₁ +
      (A - B * Matrix.lqrGain A B R P₁)ᵀ * P₁ * (A - B * Matrix.lqrGain A B R P₁) at hj
    dsimp only [Abar]
    rw [← hK_eq] at hj
    rw [hj]
    abel
  have hP₁_bar_psd : (P₁ℂ - Abarℂᴴ * P₁ℂ * Abarℂ - Qℂ).PosSemidef := by
    have hdiff : P₁ - Abarᵀ * P₁ * Abar - Q = (P₁ - P₀) + Kᵀ * R * K := by
      rw [hjoseph]; abel
    have hpsd : (P₁ - Abarᵀ * P₁ * Abar - Q).PosSemidef := by
      rw [hdiff]
      have hKRK : (Kᵀ * R * K).PosSemidef := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hR.posSemidef.conjTranspose_mul_mul_same K
      exact hP₁_sub.add hKRK
    have hmap : P₁ℂ - Abarℂᴴ * P₁ℂ * Abarℂ - Qℂ =
        (P₁ - Abarᵀ * P₁ * Abar - Q).map Complex.ofRealHom := by
      ext i j
      simp [P₁ℂ, Abarℂ, Qℂ, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.mul_apply,
        Complex.ofRealHom_eq_coe, Complex.conj_ofReal]
    rw [hmap]
    exact posSemidef_map_ofReal hpsd
  have hZℂ_herm : Zℂᴴ = Abarℂᴴ * P₁ℂ * Bℂ * (S⁻¹).map Complex.ofRealHom * Bℂᴴ := by
    have hZ_tr : Zᵀ = Abarᵀ * P₁ * B * S⁻¹ * Bᵀ := by
      simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose, hS_inv_symm.eq, hP₁_symm.eq,
        Matrix.mul_assoc]
    ext i j
    have hij := congrArg (fun M : Matrix n n ℝ ↦ (M i j : ℂ)) hZ_tr
    simpa [Zℂ, Abarℂ, P₁ℂ, Bℂ, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.mul_apply,
      Complex.ofRealHom_eq_coe, Complex.conj_ofReal] using hij
  have hG_real : B * G_gain = B * S⁻¹ * Bᵀ * Δ₁ := by
    dsimp only [G_gain, S, P₁, Δ₁]
    rw [rhcGainGPos_def]
    simp only [Matrix.mul_assoc]
  have hBGℂ : Bℂ * Gℂ = Bℂ * (S⁻¹).map Complex.ofRealHom * Bℂᴴ * Δ₁ℂ := by
    ext i j
    have hij := congrArg (fun M : Matrix n n ℝ ↦ (M i j : ℂ)) hG_real
    simpa [Bℂ, Gℂ, Δ₁ℂ, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.mul_apply,
      Complex.ofRealHom_eq_coe, Complex.conj_ofReal] using hij
  have hS_bound : (B * S⁻¹ * Bᵀ - B * S⁻¹ * Bᵀ * P₁ * B * S⁻¹ * Bᵀ).PosSemidef := by
    have hS_diff : S⁻¹ - S⁻¹ * Bᵀ * P₁ * B * S⁻¹ = S⁻¹ * R * S⁻¹ := by
      have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pos.isUnit
      have hSS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
      have h1 : S⁻¹ * (S - Bᵀ * P₁ * B) * S⁻¹ = S⁻¹ * R * S⁻¹ := by
        have hsub : S - Bᵀ * P₁ * B = R := by
          dsimp only [S]
          rw [Matrix.lqrControlHessian_def]
          abel
        rw [hsub]
      rw [Matrix.mul_sub, Matrix.sub_mul, hSS, Matrix.one_mul] at h1
      simpa only [Matrix.mul_assoc] using h1
    have hfac : B * S⁻¹ * Bᵀ - B * S⁻¹ * Bᵀ * P₁ * B * S⁻¹ * Bᵀ =
        (B * S⁻¹) * R * (B * S⁻¹)ᵀ := by
      have htr : (B * S⁻¹)ᵀ = S⁻¹ * Bᵀ := by rw [Matrix.transpose_mul, hS_inv_symm.eq]
      rw [htr]
      calc B * S⁻¹ * Bᵀ - B * S⁻¹ * Bᵀ * P₁ * B * S⁻¹ * Bᵀ
          = B * (S⁻¹ - S⁻¹ * Bᵀ * P₁ * B * S⁻¹) * Bᵀ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = B * (S⁻¹ * R * S⁻¹) * Bᵀ := by rw [hS_diff]
        _ = B * S⁻¹ * R * (S⁻¹ * Bᵀ) := by simp only [Matrix.mul_assoc]
    rw [hfac, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR.posSemidef.conjTranspose_mul_mul_same (B * S⁻¹)ᴴ
  have hS_boundℂ :
      (Bℂ * (S⁻¹).map Complex.ofRealHom * Bℂᴴ -
        Bℂ * (S⁻¹).map Complex.ofRealHom * Bℂᴴ * P₁ℂ * Bℂ * (S⁻¹).map Complex.ofRealHom *
          Bℂᴴ).PosSemidef := by
    have hmap : Bℂ * (S⁻¹).map Complex.ofRealHom * Bℂᴴ -
        Bℂ * (S⁻¹).map Complex.ofRealHom * Bℂᴴ * P₁ℂ * Bℂ * (S⁻¹).map Complex.ofRealHom *
          Bℂᴴ =
        (B * S⁻¹ * Bᵀ - B * S⁻¹ * Bᵀ * P₁ * B * S⁻¹ * Bᵀ).map Complex.ofRealHom := by
      ext i j
      simp [Bℂ, P₁ℂ, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.mul_apply,
        Complex.ofRealHom_eq_coe, Complex.conj_ofReal]
    rw [hmap]
    exact posSemidef_map_ofReal hS_bound
  have hcross_sq : (Zℂᴴ * Zℂ + ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • (Δ₁ℂᴴ * Δ₁ℂ) -
      ((μ - 1) • (Zℂᴴ * Δ₁ℂ) + star (μ - 1) • (Δ₁ℂᴴ * Zℂ))).PosSemidef := by
    have hsq : Zℂᴴ * Zℂ + ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • (Δ₁ℂᴴ * Δ₁ℂ) -
        ((μ - 1) • (Zℂᴴ * Δ₁ℂ) + star (μ - 1) • (Δ₁ℂᴴ * Zℂ)) =
        (Zℂ - (μ - 1) • Δ₁ℂ)ᴴ * (Zℂ - (μ - 1) • Δ₁ℂ) := by
      have hmul_star : (μ - 1) * star (μ - 1) = ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj']; norm_cast
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul_star]
      abel
    rw [hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self (Zℂ - (μ - 1) • Δ₁ℂ)
  have hcond_pos : ((Q - Zᵀ * Z - (‖μ - 1‖ ^ 2) • (Δ₁ᵀ * PiMat * Δ₁)).map
      Complex.ofRealHom).PosDef :=
    posDef_map_ofReal (hcond μ hμ hμ0)
  have hQ_term : (Q - Zᵀ * Z - (‖μ - 1‖ ^ 2) • (Δ₁ᵀ * PiMat * Δ₁)).map Complex.ofRealHom =
      Qℂ - Zℂᴴ * Zℂ - ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • (Δ₁ℂᴴ * PiMatℂ * Δ₁ℂ) := by
    ext i j
    simp [Qℂ, Zℂ, Δ₁ℂ, PiMatℂ, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.mul_apply,
      Complex.ofRealHom_eq_coe, Complex.conj_ofReal]
  have hquad_bound : ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) •
      (Δ₁ℂᴴ * (Bℂ * (S⁻¹).map Complex.ofRealHom * Bℂᴴ -
        Bℂ * (S⁻¹).map Complex.ofRealHom * Bℂᴴ * P₁ℂ * Bℂ * (S⁻¹).map Complex.ofRealHom *
          Bℂᴴ) * Δ₁ℂ) =
      ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • (Δ₁ℂᴴ * (Bℂ * (S⁻¹).map Complex.ofRealHom * Bℂᴴ) * Δ₁ℂ -
        (Bℂ * Gℂ)ᴴ * P₁ℂ * (Bℂ * Gℂ)) := by
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    rw [hBGℂ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have hS_herm : ((S⁻¹).map Complex.ofRealHom)ᴴ = (S⁻¹).map Complex.ofRealHom := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Complex.conj_ofReal, hS_inv_symm.apply j i]
    rw [hS_herm]
    simp only [Matrix.mul_assoc]
  have hB_psd : (((‖μ - 1‖ ^ 2 : ℝ) : ℂ) •
      (Δ₁ℂᴴ * (Bℂ * (S⁻¹).map Complex.ofRealHom * Bℂᴴ) * Δ₁ℂ -
        (Bℂ * Gℂ)ᴴ * P₁ℂ * (Bℂ * Gℂ))).PosSemidef := by
    rw [← hquad_bound]
    exact (hS_boundℂ.conjTranspose_mul_mul_same Δ₁ℂ).smul
      (Complex.zero_le_real.mpr (sq_nonneg ‖μ - 1‖))
  have hM_expand : P₁ℂ - Mℂᴴ * P₁ℂ * Mℂ =
      (Qℂ - Zℂᴴ * Zℂ - ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • (Δ₁ℂᴴ * PiMatℂ * Δ₁ℂ)) +
        ((P₁ℂ - Abarℂᴴ * P₁ℂ * Abarℂ - Qℂ) +
          (Zℂᴴ * Zℂ + ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • (Δ₁ℂᴴ * Δ₁ℂ) -
            ((μ - 1) • (Zℂᴴ * Δ₁ℂ) + star (μ - 1) • (Δ₁ℂᴴ * Zℂ))) +
          ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • (Δ₁ℂᴴ * (Bℂ * (S⁻¹).map Complex.ofRealHom * Bℂᴴ) * Δ₁ℂ -
            (Bℂ * Gℂ)ᴴ * P₁ℂ * (Bℂ * Gℂ))) := by
    have hmul_star : (μ - 1) * star (μ - 1) = ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj']; norm_cast
    have hM_exp : Mℂᴴ * P₁ℂ * Mℂ =
        Abarℂᴴ * P₁ℂ * Abarℂ +
          ((μ - 1) • (Zℂᴴ * Δ₁ℂ) + star (μ - 1) • (Δ₁ℂᴴ * Zℂ)) +
          ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) • ((Bℂ * Gℂ)ᴴ * P₁ℂ * (Bℂ * Gℂ)) := by
      dsimp only [Mℂ]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, hmul_star]
      have hcross_L : Abarℂᴴ * P₁ℂ * (Bℂ * Gℂ) = Zℂᴴ * Δ₁ℂ := by
        rw [hBGℂ, hZℂ_herm]; simp only [Matrix.mul_assoc]
      have hcross_R : (Bℂ * Gℂ)ᴴ * P₁ℂ * Abarℂ = Δ₁ℂᴴ * Zℂ := by
        have hP₁ℂ_herm : P₁ℂᴴ = P₁ℂ := by
          ext i j; simp [P₁ℂ, Matrix.conjTranspose_apply, hP₁_symm.apply j i]
        have htr : (Abarℂᴴ * (P₁ℂ * (Bℂ * Gℂ)))ᴴ = (Bℂ * Gℂ)ᴴ * P₁ℂ * Abarℂ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP₁ℂ_herm,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← htr, ← Matrix.mul_assoc, hcross_L, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      rw [hcross_L, hcross_R]
      abel
    have hPiMat_split : Δ₁ℂᴴ * PiMatℂ * Δ₁ℂ =
        Δ₁ℂᴴ * Δ₁ℂ + Δ₁ℂᴴ * (Bℂ * (S⁻¹).map Complex.ofRealHom * Bℂᴴ) * Δ₁ℂ := by
      rw [hPiMat_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    rw [hM_exp, hPiMat_split, smul_add, smul_sub]
    abel
  have hstein : (P₁ℂ - Mℂᴴ * P₁ℂ * Mℂ).PosDef := by
    rw [hM_expand, ← hQ_term]
    exact hcond_pos.add_posSemidef ((hP₁_bar_psd.add hcross_sq).add hB_psd)
  have hP₁ℂ_pos : P₁ℂ.PosDef := by
    have hP₁_pos : P₁.PosDef := by
      have hQ_psd : (P₁ - Q).PosSemidef := by
        have hstep : P₁ - Q = (P₁ - P₀) + (P₀ - Q) := by abel
        rw [hstep]
        refine hP₁_sub.add ?_
        have hj := Matrix.riccatiStep_eq_joseph A B hQ hR hP₁
        have hKRK : ((Matrix.lqrGain A B R P₁)ᵀ * R * Matrix.lqrGain A B R P₁).PosSemidef := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact hR.posSemidef.conjTranspose_mul_mul_same _
        have hAK : ((A - B * Matrix.lqrGain A B R P₁)ᵀ * P₁ *
            (A - B * Matrix.lqrGain A B R P₁)).PosSemidef := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact hP₁.conjTranspose_mul_mul_same _
        change (Matrix.riccatiStep A B Q R P₁ - Q).PosSemidef
        have hsub_eq : Matrix.riccatiStep A B Q R P₁ - Q =
            (Matrix.lqrGain A B R P₁)ᵀ * R * Matrix.lqrGain A B R P₁ +
              (A - B * Matrix.lqrGain A B R P₁)ᵀ * P₁ * (A - B * Matrix.lqrGain A B R P₁) := by
          rw [hj]
          abel
        rw [hsub_eq]
        exact hKRK.add hAK
      have hQ_pos : Q.PosDef := by
        have hμ0_cond := hcond μ hμ hμ0
        have hsum_Q : Q = (Q - Zᵀ * Z - (‖μ - 1‖ ^ 2) • (Δ₁ᵀ * PiMat * Δ₁)) +
            (Zᵀ * Z + (‖μ - 1‖ ^ 2) • (Δ₁ᵀ * PiMat * Δ₁)) := by abel
        rw [hsum_Q]
        refine hμ0_cond.add_posSemidef ?_
        have hZ_psd : (Zᵀ * Z).PosSemidef := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact Matrix.posSemidef_conjTranspose_mul_self Z
        have hPiMat_psd : PiMat.PosSemidef := by
          dsimp only [PiMat]
          have hBSB : (B * S⁻¹ * Bᵀ).PosSemidef := by
            have htr : (B * S⁻¹ * Bᵀ) = (Bᵀ)ᵀ * S⁻¹ * Bᵀ := by rw [Matrix.transpose_transpose]
            rw [htr, ← Matrix.conjTranspose_eq_transpose_of_trivial]
            exact hS_inv_pos.posSemidef.conjTranspose_mul_mul_same Bᵀ
          exact Matrix.PosDef.one.posSemidef.add hBSB
        have hΔPiΔ : (Δ₁ᵀ * PiMat * Δ₁).PosSemidef := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact hPiMat_psd.conjTranspose_mul_mul_same Δ₁
        exact hZ_psd.add (hΔPiΔ.smul (sq_nonneg ‖μ - 1‖))
      have hsum : P₁ = Q + (P₁ - Q) := by abel
      rw [hsum]
      exact hQ_pos.add_posSemidef hQ_psd
    exact posDef_map_ofReal hP₁_pos
  have hM_eq : Mℂ = (A - B * rhcGainKPos A B Q QN R N).map Complex.ofRealHom +
      (μ - 1) • (B * rhcGainGPos A B Q QN R N).map Complex.ofRealHom := by
    ext i j
    simp [Mℂ, Abarℂ, Abar, Bℂ, Gℂ, K, G_gain, Matrix.mul_apply]
  rw [hM_eq] at hstein
  exact isComplexSchurStable_of_exists_posDef_complexStein hP₁ℂ_pos hstein

/-- Theorem 3 (`Consensus_RHC_one_column.tex:406-414`, operator-norm
Stein form): combining the matrix-Loewner Stein condition with the operator-norm bound
`‖Δ₁‖ ≤ δ_bound`. -/
theorem col_sufficient_LTI_norm_repaired {V n m : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    (hbase : (QN - Matrix.riccatiStep A B Q R QN).PosSemidef)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, 0 < G.outDegree i)
    (hconn : G.reverse.IsQuasiStronglyConnected)
    {lmin ρ : ℝ} (hQ_min : (Q - lmin • (1 : Matrix n n ℝ)).PosSemidef)
    (hρ0 : 0 ≤ ρ) (hstep : ∀ k < N - 1, ‖rhcDeltaStepMatrix A B Q QN R k‖ ≤ ρ)
    (hnorm : ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
      let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
      let S := Matrix.lqrControlHessian B R P₁
      let K := rhcGainKPos A B Q QN R N
      let Z := B * S⁻¹ * Bᵀ * P₁ * (A - B * K)
      let PiMat := (1 : Matrix n n ℝ) + B * S⁻¹ * Bᵀ
      let δ_bound := ρ ^ (N - 1) * ‖QN‖ + (∑ l ∈ Finset.range (N - 1), ρ ^ l) * ‖Q‖
      ‖Z‖ ^ 2 + ‖μ - 1‖ ^ 2 * ‖PiMat‖ * δ_bound ^ 2 < lmin) :
    AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N) := by
  refine sufficient_matrix_LTI_repaired G A B hQ hQN hR hbase hN hdeg hconn fun μ hμ hμ0 ↦ ?_
  let P₁ := Matrix.riccatiIter A B Q R QN (N - 1)
  let S := Matrix.lqrControlHessian B R P₁
  let K := rhcGainKPos A B Q QN R N
  let Δ₁ := rhcDelta A B Q QN R 1 (N - 1)
  let Z := B * S⁻¹ * Bᵀ * P₁ * (A - B * K)
  let PiMat := (1 : Matrix n n ℝ) + B * S⁻¹ * Bᵀ
  let δ_bound := ρ ^ (N - 1) * ‖QN‖ + (∑ l ∈ Finset.range (N - 1), ρ ^ l) * ‖Q‖
  have hP₁ : P₁.PosSemidef := Matrix.posSemidef_riccatiIter A B hQ hR hQN (N - 1)
  have hS_inv : (S⁻¹).PosDef := (Matrix.posDef_lqrControlHessian B hR hP₁).inv
  have hPiMat_symm : PiMat.IsSymm := by
    have hBSB : (B * S⁻¹ * Bᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hS_inv.1.isSymm.eq, Matrix.mul_assoc]
    exact Matrix.isSymm_one.add hBSB
  have hsymm : (Q - Zᵀ * Z - (‖μ - 1‖ ^ 2) • (Δ₁ᵀ * PiMat * Δ₁)).IsSymm := by
    have hZ : (Zᵀ * Z).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hΔ : (Δ₁ᵀ * PiMat * Δ₁).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hPiMat_symm.eq, Matrix.mul_assoc]
    exact (hQ.isHermitian.isSymm.sub hZ).sub (hΔ.smul _)
  have hΔ_le : ‖Δ₁‖ ≤ δ_bound := norm_rhcDelta_le_repaired A B hQ hQN hR hρ0 (N - 1) hstep
  have hgap := hnorm μ hμ hμ0
  refine (Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨hsymm, fun v hv ↦ ?_⟩
  have hvv : 0 < v ⬝ᵥ v := by
    have h1 : (1 : Matrix n n ℝ).PosDef := Matrix.PosDef.one
    simpa using h1.dotProduct_mulVec_pos hv
  have hQ_lo : lmin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v) := by
    have h0 : 0 ≤ v ⬝ᵥ ((Q - lmin • (1 : Matrix n n ℝ)) *ᵥ v) := by
      simpa only [star_trivial] using hQ_min.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul] at h0
    linarith
  have hZ_up : v ⬝ᵥ ((Zᵀ * Z) *ᵥ v) ≤ ‖Z‖ ^ 2 * (v ⬝ᵥ v) :=
    l2_opNorm_transpose_mul_self_quad_le Z v
  have hΔ_up : v ⬝ᵥ ((Δ₁ᵀ * PiMat * Δ₁) *ᵥ v) ≤ ‖PiMat‖ * δ_bound ^ 2 * (v ⬝ᵥ v) := by
    have hquad : v ⬝ᵥ ((Δ₁ᵀ * PiMat * Δ₁) *ᵥ v) = (Δ₁ *ᵥ v) ⬝ᵥ (PiMat *ᵥ (Δ₁ *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hΔv : (Δ₁ *ᵥ v) ⬝ᵥ (Δ₁ *ᵥ v) = v ⬝ᵥ ((Δ₁ᵀ * Δ₁) *ᵥ v) := by
      symm
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hΔv_le : (Δ₁ *ᵥ v) ⬝ᵥ (Δ₁ *ᵥ v) ≤ δ_bound ^ 2 * (v ⬝ᵥ v) := by
      rw [hΔv]
      calc v ⬝ᵥ ((Δ₁ᵀ * Δ₁) *ᵥ v)
          ≤ ‖Δ₁‖ ^ 2 * (v ⬝ᵥ v) := l2_opNorm_transpose_mul_self_quad_le Δ₁ v
        _ ≤ δ_bound ^ 2 * (v ⬝ᵥ v) := by
            gcongr
    calc v ⬝ᵥ ((Δ₁ᵀ * PiMat * Δ₁) *ᵥ v)
        = (Δ₁ *ᵥ v) ⬝ᵥ (PiMat *ᵥ (Δ₁ *ᵥ v)) := hquad
      _ ≤ ‖PiMat‖ * ((Δ₁ *ᵥ v) ⬝ᵥ (Δ₁ *ᵥ v)) := l2_opNorm_quad_le PiMat (Δ₁ *ᵥ v)
      _ ≤ ‖PiMat‖ * (δ_bound ^ 2 * (v ⬝ᵥ v)) := by gcongr
      _ = ‖PiMat‖ * δ_bound ^ 2 * (v ⬝ᵥ v) := by ring
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hcomb : (lmin - (‖Z‖ ^ 2 + ‖μ - 1‖ ^ 2 * ‖PiMat‖ * δ_bound ^ 2)) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (Q *ᵥ v) - v ⬝ᵥ ((Zᵀ * Z) *ᵥ v) - ‖μ - 1‖ ^ 2 * v ⬝ᵥ ((Δ₁ᵀ * PiMat * Δ₁) *ᵥ v) := by
    have hmul : ‖μ - 1‖ ^ 2 * v ⬝ᵥ ((Δ₁ᵀ * PiMat * Δ₁) *ᵥ v) ≤
        ‖μ - 1‖ ^ 2 * (‖PiMat‖ * δ_bound ^ 2 * (v ⬝ᵥ v)) :=
      mul_le_mul_of_nonneg_left hΔ_up (sq_nonneg _)
    linarith
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hgap) hvv) hcomb

private lemma lqr1D_acl_eq (a b q qN r : ℝ) (hq : 0 ≤ q) (hqN : 0 ≤ qN) (hr : 0 < r)
    (N : ℕ) (μ : ℂ) :
    let p1 := riccati1D a b q qN r (N - 1)
    let d1 := delta1D a b q qN r (N - 1)
    let acl : ℂ := ((a * r : ℂ) + (μ - 1) * ((b ^ 2 * d1 : ℝ) : ℂ)) /
      ((r + b ^ 2 * p1 : ℝ) : ℂ)
    ((a • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          rhcGainKPos (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (b • 1) (q • 1) (qN • 1) (r • 1) N).map Complex.ofRealHom +
      (μ - 1) • ((b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        rhcGainGPos (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (b • 1) (q • 1) (qN • 1) (r • 1) N).map Complex.ofRealHom) =
      acl • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro p1 d1 acl
  have hp1_nn : 0 ≤ p1 := riccati1D_nonneg hq hqN hr (N - 1)
  have hden_pos : 0 < r + b ^ 2 * p1 := by positivity
  let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hP₁ : Matrix.riccatiIter (a • I₁) (b • I₁) (q • I₁) (r • I₁) (qN • I₁) (N - 1) =
      p1 • I₁ := by
    rw [smul_one_finOne_eq_of a, smul_one_finOne_eq_of b, smul_one_finOne_eq_of q,
      smul_one_finOne_eq_of r, smul_one_finOne_eq_of qN,
      riccati1D_eq_riccatiIter a b hq hqN hr (N - 1), ← smul_one_finOne_eq_of p1]
  have hΔ₁ : rhcDelta (a • I₁) (b • I₁) (q • I₁) (qN • I₁) (r • I₁) 1 (N - 1) = d1 • I₁ := by
    rw [smul_one_finOne_eq_of a, smul_one_finOne_eq_of b, smul_one_finOne_eq_of q,
      smul_one_finOne_eq_of qN, smul_one_finOne_eq_of r,
      delta1D_eq_rhcDelta a b hq hqN hr (N - 1), ← smul_one_finOne_eq_of d1]
  have hHinv : (Matrix.lqrControlHessian (b • I₁) (r • I₁) (p1 • I₁))⁻¹ =
      (r + b ^ 2 * p1)⁻¹ • I₁ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.lqrControlHessian_def]
    ext i j; fin_cases i; fin_cases j
    simp [I₁, Matrix.mul_apply]
    field_simp [hden_pos.ne']
  have hK : rhcGainKPos (a • I₁) (b • I₁) (q • I₁) (qN • I₁) (r • I₁) N =
      (b * p1 * a / (r + b ^ 2 * p1)) • I₁ := by
    rw [rhcGainKPos_def, Matrix.lqrGain_def, hP₁, hHinv]
    ext i j; fin_cases i; fin_cases j
    simp [I₁, div_eq_inv_mul]
    ring
  have hG : rhcGainGPos (a • I₁) (b • I₁) (q • I₁) (qN • I₁) (r • I₁) N =
      (b * d1 / (r + b ^ 2 * p1)) • I₁ := by
    rw [rhcGainGPos_def, hP₁, hHinv, hΔ₁]
    ext i j; fin_cases i; fin_cases j
    simp [I₁, div_eq_inv_mul]
    ring
  change ((a • I₁ - (b • I₁) * rhcGainKPos (a • I₁) (b • I₁) (q • I₁) (qN • I₁) (r • I₁) N).map
        Complex.ofRealHom +
      (μ - 1) • ((b • I₁) * rhcGainGPos (a • I₁) (b • I₁) (q • I₁) (qN • I₁) (r • I₁) N).map
        Complex.ofRealHom) =
    acl • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  rw [hK, hG]
  ext i j; fin_cases i; fin_cases j
  simp only [I₁, acl, Algebra.mul_smul_comm, Fin.zero_eta, Fin.isValue, Matrix.add_apply,
    Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_pow, Matrix.one_apply_eq, mul_one]
  have hdenℂ : ((r : ℂ) + (b : ℂ) ^ 2 * (p1 : ℂ)) ≠ 0 := by exact_mod_cast hden_pos.ne'
  field_simp [hdenℂ]
  ring

/-- Corollary 1 (`Consensus_RHC_one_column.tex:515-525`), modulus
inequality: for 1D dynamics with `q > 0`, `qN > 0`, `r > 0`, `0 < N`, and
`riccati1D a b q qN r 1 ≤ qN`, consensus holds if
`‖μ - 1‖ * b^2 * tilde_delta < r + b^2 * p1 - |a * r|`. -/
theorem cor_consensus_1D_repaired {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (a b q qN r : ℝ)
    (hq : 0 < q) (hqN : 0 < qN) (hr : 0 < r)
    (hbase : riccati1D a b q qN r 1 ≤ qN)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, 0 < G.outDegree i)
    (hconn : G.reverse.IsQuasiStronglyConnected)
    (hcond : ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
      let p1 := riccati1D a b q qN r (N - 1)
      let α := a * r / (r + b ^ 2 * p1)
      let tilde_delta := |α| ^ (N - 1) * qN + ∑ l ∈ Finset.range (N - 1), |α| ^ l * q
      ‖μ - 1‖ * b ^ 2 * tilde_delta < r + b ^ 2 * p1 - |a * r|) :
    AchievesConsensus (rhcClosedLoopTraj G
        (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ q • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ qN • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun v ↦ (G.outDegree v : ℝ) • (r • (1 : Matrix (Fin 1) (Fin 1) ℝ))) N) := by
  refine thm_iff_sufficient G _ _ (Matrix.PosDef.one.posSemidef.smul hq.le)
    (Matrix.PosDef.one.posSemidef.smul hqN.le) (Matrix.PosDef.one.smul hr) hN hdeg hconn
    fun μ hμ hμ0 ↦ ?_
  let p1 := riccati1D a b q qN r (N - 1)
  let d1 := delta1D a b q qN r (N - 1)
  let α := a * r / (r + b ^ 2 * p1)
  let tilde_delta := |α| ^ (N - 1) * qN + ∑ l ∈ Finset.range (N - 1), |α| ^ l * q
  have hp1_nn : 0 ≤ p1 := riccati1D_nonneg hq.le hqN.le hr (N - 1)
  have hden_pos : 0 < r + b ^ 2 * p1 := by positivity
  let acl : ℂ :=
    ((a * r : ℂ) + (μ - 1) * ((b ^ 2 * d1 : ℝ) : ℂ)) / ((r + b ^ 2 * p1 : ℝ) : ℂ)
  rw [lqr1D_acl_eq a b q qN r hq.le hqN.le hr N μ, isComplexSchurStable_iff]
  intro ν hν
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hν
  obtain ⟨v, hv_ne, hMv⟩ := hν
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne (funext fun i ↦ by fin_cases i; exact h0)
  have hν_eq : ν = acl := by
    have h0 := congrFun hMv 0
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at h0
    exact mul_right_cancel₀ hv0 h0.symm
  rw [hν_eq]
  have hd_le : |d1| ≤ tilde_delta := abs_delta1D_le hq.le hqN.le hr hbase le_rfl
  have hlt := hcond μ hμ hμ0
  have hnorm_num : ‖(a * r : ℂ) + (μ - 1) * ((b ^ 2 * d1 : ℝ) : ℂ)‖ < r + b ^ 2 * p1 := by
    calc ‖(a * r : ℂ) + (μ - 1) * ((b ^ 2 * d1 : ℝ) : ℂ)‖
        = ‖((a * r : ℝ) : ℂ) + (μ - 1) * ((b ^ 2 * d1 : ℝ) : ℂ)‖ := by push_cast; rfl
      _ ≤ ‖((a * r : ℝ) : ℂ)‖ + ‖(μ - 1) * ((b ^ 2 * d1 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |a * r| + ‖μ - 1‖ * (b ^ 2 * |d1|) := by
            simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, abs_mul,
              abs_of_nonneg (sq_nonneg b)]
      _ ≤ |a * r| + ‖μ - 1‖ * (b ^ 2 * tilde_delta) := by gcongr
      _ = |a * r| + ‖μ - 1‖ * b ^ 2 * tilde_delta := by ring
      _ < r + b ^ 2 * p1 := by linarith
  calc ‖acl‖
      = ‖(a * r : ℂ) + (μ - 1) * ((b ^ 2 * d1 : ℝ) : ℂ)‖ /
          ‖((r + b ^ 2 * p1 : ℝ) : ℂ)‖ := by
          dsimp only [acl]; rw [norm_div]
    _ = ‖(a * r : ℂ) + (μ - 1) * ((b ^ 2 * d1 : ℝ) : ℂ)‖ / (r + b ^ 2 * p1) := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
    _ < 1 := (div_lt_one hden_pos).mpr hnorm_num

/-- Corollary 1 (`Consensus_RHC_one_column.tex:515-525`), split
real/imaginary quadratic form keeping the `|a r|` offset inside the squared real part and the
full `tilde_delta` bound. -/
theorem cor_consensus_1D_quadratic_repaired {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (a b q qN r : ℝ)
    (hq : 0 < q) (hqN : 0 < qN) (hr : 0 < r)
    (hbase : riccati1D a b q qN r 1 ≤ qN)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, 0 < G.outDegree i)
    (hconn : G.reverse.IsQuasiStronglyConnected)
    (hquad : ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
      let p1 := riccati1D a b q qN r (N - 1)
      let α := a * r / (r + b ^ 2 * p1)
      let tilde_delta := |α| ^ (N - 1) * qN + ∑ l ∈ Finset.range (N - 1), |α| ^ l * q
      (|a * r| + |μ.re - 1| * b ^ 2 * tilde_delta) ^ 2 + (μ.im * b ^ 2 * tilde_delta) ^ 2 <
        (r + b ^ 2 * p1) ^ 2) :
    AchievesConsensus (rhcClosedLoopTraj G
        (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ q • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ qN • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun v ↦ (G.outDegree v : ℝ) • (r • (1 : Matrix (Fin 1) (Fin 1) ℝ))) N) := by
  refine thm_iff_sufficient G _ _ (Matrix.PosDef.one.posSemidef.smul hq.le)
    (Matrix.PosDef.one.posSemidef.smul hqN.le) (Matrix.PosDef.one.smul hr) hN hdeg hconn
    fun μ hμ hμ0 ↦ ?_
  let p1 := riccati1D a b q qN r (N - 1)
  let d1 := delta1D a b q qN r (N - 1)
  let α := a * r / (r + b ^ 2 * p1)
  let tilde_delta := |α| ^ (N - 1) * qN + ∑ l ∈ Finset.range (N - 1), |α| ^ l * q
  have hp1_nn : 0 ≤ p1 := riccati1D_nonneg hq.le hqN.le hr (N - 1)
  have hden_pos : 0 < r + b ^ 2 * p1 := by positivity
  let acl : ℂ :=
    ((a * r : ℂ) + (μ - 1) * ((b ^ 2 * d1 : ℝ) : ℂ)) / ((r + b ^ 2 * p1 : ℝ) : ℂ)
  rw [lqr1D_acl_eq a b q qN r hq.le hqN.le hr N μ, isComplexSchurStable_iff]
  intro ν hν
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hν
  obtain ⟨v, hv_ne, hMv⟩ := hν
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne (funext fun i ↦ by fin_cases i; exact h0)
  have hν_eq : ν = acl := by
    have h0 := congrFun hMv 0
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at h0
    exact mul_right_cancel₀ hv0 h0.symm
  rw [hν_eq]
  have hd_le : |d1| ≤ tilde_delta := abs_delta1D_le hq.le hqN.le hr hbase le_rfl
  have hq_lt := hquad μ hμ hμ0
  let num : ℂ := ((a * r : ℝ) : ℂ) + (μ - 1) * ((b ^ 2 * d1 : ℝ) : ℂ)
  have hnum_eq : num = (a * r : ℂ) + (μ - 1) * ((b ^ 2 * d1 : ℝ) : ℂ) := by
    dsimp only [num]; push_cast; rfl
  have hre : |num.re| ≤ |a * r| + |μ.re - 1| * b ^ 2 * tilde_delta := by
    have hnum_re : num.re = a * r + (μ.re - 1) * (b ^ 2 * d1) := by
      dsimp only [num]
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.one_re]
      ring
    rw [hnum_re]
    calc |a * r + (μ.re - 1) * (b ^ 2 * d1)|
        ≤ |a * r| + |(μ.re - 1) * (b ^ 2 * d1)| := abs_add_le _ _
      _ = |a * r| + |μ.re - 1| * b ^ 2 * |d1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg b)]; ring
      _ ≤ |a * r| + |μ.re - 1| * b ^ 2 * tilde_delta := by gcongr
  have him : |num.im| ≤ |μ.im| * b ^ 2 * tilde_delta := by
    have hnum_im : num.im = μ.im * (b ^ 2 * d1) := by
      dsimp only [num]
      rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, Complex.one_im]
      ring
    rw [hnum_im, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg b)]
    have hle : |μ.im| * (b ^ 2 * |d1|) ≤ |μ.im| * (b ^ 2 * tilde_delta) := by gcongr
    linarith
  have hnum_sq : ‖num‖ ^ 2 < (r + b ^ 2 * p1) ^ 2 := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg num), Complex.normSq_apply]
    have h1 : num.re ^ 2 ≤ (|a * r| + |μ.re - 1| * b ^ 2 * tilde_delta) ^ 2 := by
      rw [← sq_abs num.re]
      refine sq_le_sq' ?_ hre
      have h0 : 0 ≤ |a * r| + |μ.re - 1| * b ^ 2 * tilde_delta :=
        add_nonneg (abs_nonneg _)
          (mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (le_trans (abs_nonneg _) hd_le))
      linarith [abs_nonneg num.re]
    have h2 : num.im ^ 2 ≤ (μ.im * b ^ 2 * tilde_delta) ^ 2 := by
      rw [← sq_abs num.im, ← sq_abs (μ.im * b ^ 2 * tilde_delta)]
      refine sq_le_sq' ?_ ?_
      · linarith [abs_nonneg num.im, abs_nonneg (μ.im * b ^ 2 * tilde_delta)]
      · calc |num.im| ≤ |μ.im| * b ^ 2 * tilde_delta := him
          _ ≤ |μ.im * b ^ 2 * tilde_delta| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg b),
                abs_of_nonneg (le_trans (abs_nonneg _) hd_le)]
    linarith
  have hnum_lt : ‖num‖ < r + b ^ 2 * p1 := by nlinarith [norm_nonneg num]
  calc ‖acl‖
      = ‖num‖ / ‖((r + b ^ 2 * p1 : ℝ) : ℂ)‖ := by
          dsimp only [acl]; rw [← hnum_eq, norm_div]
    _ = ‖num‖ / (r + b ^ 2 * p1) := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
    _ < 1 := (div_lt_one hden_pos).mpr hnum_lt

/-- Corollary 1 (`Consensus_RHC_one_column.tex:515-525`), `theta1D`
threshold form: lifts `SufficientConditions.finOne_closedLoop_isRoot_norm_lt_one` to consensus. -/
theorem cor_consensus_1D_theta_repaired {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (a b q qN r : ℝ)
    (hq : 0 < q) (hqN : 0 < qN) (hr : 0 < r)
    (hmono : riccati1D a b q qN r 1 < qN)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, 0 < G.outDegree i)
    (hconn : G.reverse.IsQuasiStronglyConnected)
    (hcond : ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
      let p₁ := riccati1D a b q qN r (N - 1)
      let ac := a * r / (r + b ^ 2 * p₁)
      let D := |ac| ^ (N - 1) * qN + ∑ l ∈ Finset.range (N - 1), |ac| ^ l * q
      μ = 1 ∨ (μ ≠ 1 ∧ b ^ 2 * D / (r + b ^ 2 * p₁) < theta1D ac μ)) :
    AchievesConsensus (rhcClosedLoopTraj G
        (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ q • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ qN • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun v ↦ (G.outDegree v : ℝ) • (r • (1 : Matrix (Fin 1) (Fin 1) ℝ))) N) := by
  refine thm_iff_sufficient G _ _ (Matrix.PosDef.one.posSemidef.smul hq.le)
    (Matrix.PosDef.one.posSemidef.smul hqN.le) (Matrix.PosDef.one.smul hr) hN hdeg hconn
    fun μ hμ hμ0 ↦ ?_
  rw [smul_one_finOne_eq_of a, smul_one_finOne_eq_of b, smul_one_finOne_eq_of q,
    smul_one_finOne_eq_of qN, smul_one_finOne_eq_of r, ← rhcClosedLoopMode_eq_consensusMode,
    isComplexSchurStable_iff]
  intro ζ hζ
  exact finOne_closedLoop_isRoot_norm_lt_one a b hq hqN hr hN hmono μ (hcond μ hμ hμ0) ζ
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hζ)

end Theorem3AndCorollary1

/-! ### 5. Non-Vacuity Benchmark Witness -/

section BenchmarkWitness

/-- Non-vacuity witness for `cor_consensus_1D_repaired` on `threeAgentBenchmarkDigraph` (`Fin 3`)
with `a = 1`, `b = 1`, `q = 1`, `qN = 2`, `r = 1`, `N = 2` (so `p(1) = 1 + 2/3 = 5/3 ≤ 2 = qN`,
`α = 3/8`, `tilde_delta = 3/8 * 2 + 1 = 7/4`, and `‖3/2 - 1‖ * 7/4 = 7/8 < 5/3 = 1 + 5/3 - 1`):
verifies joint satisfiability of all hypotheses of `cor_consensus_1D_repaired` and consensus. -/
theorem threeAgentBenchmark_sufficient_witness :
    AchievesConsensus (rhcClosedLoopTraj threeAgentBenchmarkDigraph
        ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun v ↦ (threeAgentBenchmarkDigraph.outDegree v : ℝ) •
          ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 2) := by
  have hprop := threeAgentBenchmarkDigraph_properties
  have hdeg := hprop.2.1
  have hconn := hprop.2.2.1
  refine cor_consensus_1D_repaired threeAgentBenchmarkDigraph 1 1 1 2 1 zero_lt_one
    (by norm_num) zero_lt_one (by norm_num [riccati1D_succ, riccati1D_zero])
    (by decide : 0 < 2) hdeg hconn ?_
  intro μ hμ hμ0
  have hdeg0 : threeAgentBenchmarkDigraph.outDegree 0 = 2 := by
    rw [Digraph.outDegree_eq_card_filter]; decide
  have hdeg1 : threeAgentBenchmarkDigraph.outDegree 1 = 1 := by
    rw [Digraph.outDegree_eq_card_filter]; decide
  have hdeg2 : threeAgentBenchmarkDigraph.outDegree 2 = 2 := by
    rw [Digraph.outDegree_eq_card_filter]; decide
  have hL_char : (normLaplacianMatrix threeAgentBenchmarkDigraph).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (3 / 2 : ℝ)) ^ 2 := by
    have h00 : normLaplacianMatrix threeAgentBenchmarkDigraph 0 0 = 1 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]; simp [hdeg0]
    have h01 : normLaplacianMatrix threeAgentBenchmarkDigraph 0 1 = -1 / 2 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]; simp [hdeg0]; norm_num
    have h02 : normLaplacianMatrix threeAgentBenchmarkDigraph 0 2 = -1 / 2 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]; simp [hdeg0]; norm_num
    have h10 : normLaplacianMatrix threeAgentBenchmarkDigraph 1 0 = 0 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]; simp
    have h11 : normLaplacianMatrix threeAgentBenchmarkDigraph 1 1 = 1 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]; simp [hdeg1]
    have h12 : normLaplacianMatrix threeAgentBenchmarkDigraph 1 2 = -1 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]; simp [hdeg1]
    have h20 : normLaplacianMatrix threeAgentBenchmarkDigraph 2 0 = -1 / 2 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]; simp [hdeg2]; norm_num
    have h21 : normLaplacianMatrix threeAgentBenchmarkDigraph 2 1 = -1 / 2 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]; simp [hdeg2]; norm_num
    have h22 : normLaplacianMatrix threeAgentBenchmarkDigraph 2 2 = 1 := by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply]; simp [hdeg2]
    have hc : (2 : Polynomial ℝ) * Polynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
    have hcm : Polynomial.C (-1 / 2 : ℝ) = -Polynomial.C (1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, map_neg]
    have hc3 : Polynomial.C (3 / 2 : ℝ) = 3 * Polynomial.C (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 3 * (1 / 2 : ℝ) by norm_num, map_mul, Polynomial.C_ofNat]
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Ne, Fin.reduceEq,
      not_false_eq_true, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    simp only [map_neg, map_one, map_zero, neg_zero, neg_neg, hcm, hc3]
    linear_combination
      (Polynomial.C (1 / 2 : ℝ) + 1 - (5 * Polynomial.C (1 / 2 : ℝ) + 3) * Polynomial.X +
        3 * Polynomial.X ^ 2) * hc
  have hchar_L : ((normLaplacianMatrix threeAgentBenchmarkDigraph).map Complex.ofRealHom).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (3 / 2 : ℂ)) ^ 2 := by
    rw [Matrix.charpoly_map, hL_char]
    simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
  have hroot := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
  rw [hchar_L, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_X, mul_eq_zero,
    or_iff_right hμ0] at hroot
  have hμ32 : μ = 3 / 2 := by
    have hpow : (μ - (3 / 2 : ℂ)) ^ 2 = 0 := by simpa using hroot
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
  subst hμ32
  have hp1 : riccati1D 1 1 1 2 1 (2 - 1) = 5 / 3 := by
    norm_num [riccati1D_succ, riccati1D_zero]
  rw [hp1]
  norm_num [Finset.sum_range_one]

end BenchmarkWitness

end Papers.arxiv_1406_6167
