module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya,
   "Optimal Sensor Precision for Multi-Rate Sensing for Bounded Estimation Error",
   arXiv:2106.06906 (v1), https://arxiv.org/abs/2106.06906. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06906.MultiRateLifting
public import Papers.arxiv_2106_06906.MatrixInequalities
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# One-Step Multi-Rate Sensor Precision LMI and Reweighted $l_1$ Minimization

Formalization under standard Lean axioms of the one-step multi-rate sensor precision linear
matrix inequality (LMI), Kalman gain optimality equivalence, zero-precision sensor pruning,
block-row dimension analysis, and iteratively reweighted $l_1$ log-det majorization from Section 3.3
of Das and Bhattacharya, *Optimal Sensor Precision for Multi-Rate Sensing for Bounded Estimation
Error* (arXiv:2106.06906v1).

## Main declarations

- `Papers.arxiv_2106_06906.oneStepLMI`, `Papers.arxiv_2106_06906.oneStepLMI_def`,
  `Papers.arxiv_2106_06906.oneStepLMI_apply`,
  `Papers.arxiv_2106_06906.oneStepLMI_iff_terminalJosephCov_le`: 3×3 block LMI for a single
  multi-rate measurement update and its Schur-complement equivalence with the Joseph-stabilized
  terminal posterior covariance bound.
- `Papers.arxiv_2106_06906.oneStepLMI_feasible_trace_le`,
  `Papers.arxiv_2106_06906.exists_oneStepLMI_feasible_iff_kalman_trace_le`,
  `Papers.arxiv_2106_06906.oneStepLMI_feasibleObjectives_eq`,
  `Papers.arxiv_2106_06906.oneStepLMI_sInf_eq`,
  `Papers.arxiv_2106_06906.oneStepLMI_pruned_of_nonneg`: soundness, exact Kalman-filter
  optimality equivalence, infimum objective equivalence, and zero-precision gain-column pruning
  for nonnegative sensor precisions.
- `Papers.arxiv_2106_06906.terminalStateMask_one_eq_cast`,
  `Papers.arxiv_2106_06906.card_liftedState_gt_of_two_le`: single-rate identification
  `(Fin 1 × Fin nx) ≃ Fin nx` and multi-rate row-dimension comparison `nx < m * nx` for `m ≥ 2`
  and `nx ≥ 1`.
- `Papers.arxiv_2106_06906.reweightedL1Objective`,
  `Papers.arxiv_2106_06906.reweightedL1Objective_def`,
  `Papers.arxiv_2106_06906.reweightedL1Objective_eq_sum`,
  `Papers.arxiv_2106_06906.nextPrecisionWeights`,
  `Papers.arxiv_2106_06906.nextPrecisionWeights_def`,
  `Papers.arxiv_2106_06906.nextPrecisionWeights_apply`,
  `Papers.arxiv_2106_06906.reweightedL1_logDet_majorization`: weighted $l_1$ precision
  objective, iterative weight matrix `W_{j+1} = (S^*_{k,j} + ε I)⁻¹`, and log-det surrogate
  descent guarantee.

## Source correspondence

- `\label{eqn:thm1}`: 3×3 block LMI (`oneStepLMI`, `oneStepLMI_iff_terminalJosephCov_le`).
- `\label{thm:1}`: soundness, Kalman gain optimality, objective equivalence, and zero-precision
  sensor pruning (`oneStepLMI_feasible_trace_le`,
  `exists_oneStepLMI_feasible_iff_kalman_trace_le`, `oneStepLMI_feasibleObjectives_eq`,
  `oneStepLMI_sInf_eq`, `oneStepLMI_pruned_of_nonneg`).
- `\label{rem:improveSparseness}`: iteratively reweighted $l_1$ objective, weight update, and
  concave log-det majorization (`reweightedL1Objective`, `nextPrecisionWeights`,
  `reweightedL1Objective_eq_sum`, `reweightedL1_logDet_majorization`).

## Formalization Notes

- In `\label{eqn:thm1}` of `double.tex` (`arXiv:2106.06906v1`), the
  `(1,3)` block is written as unmasked `K_k` (which has `m * nx` rows rather than the `nx` rows of
  `F`), whereas the proof of `\label{thm:1}` uses `M_m K_k` (which has `nx` rows).
  `terminalStateMask_one_eq_cast` and `card_liftedState_gt_of_two_le` formalize why `M_1` reduces
  to the canonical equivalence `(Fin 1 × Fin nx) ≃ Fin nx` when `m = 1` while `nx < m * nx`
  whenever `m ≥ 2` and `nx ≥ 1`.
- In `\label{thm:1}`, the constraint `0 ≤ s_k ≤ s_k^{max}` permits zero precision entries
  `s_{k,i} = 0`, at which `S_k` is singular and `R_k = S_k⁻¹` is undefined; exact equivalence with
  `R_k = S_k⁻¹` holds on `0 < s_{k,i}` (`exists_oneStepLMI_feasible_iff_kalman_trace_le`,
  `oneStepLMI_sInf_eq`), while `0 ≤ s_{k,i}` remains sound under Moore–Penrose pseudoinverse
  pruning (`oneStepLMI_pruned_of_nonneg`).
-/

@[expose] public section

namespace Papers.arxiv_2106_06906

open Matrix
open scoped MatrixOrder

section OneStepLMI

/-- Three-by-three block LMI for single-update multi-rate optimal sensor precision selection,
with `(1,1)` block `F`, `(1,2)` block `M_m (I - K C) (P⁻)^{1/2}`, `(1,3)` block `M_m K`,
and lower-right diagonal blocks `I` and `diag(s)`. -/
noncomputable def oneStepLMI (nx m : ℕ) (hm : 0 < m) {ny : ℕ → ℕ} {k : ℕ}
    (Pminus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ)
    (C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ)
    (s : LiftedMeasIdx ny k m → ℝ)
    (K : Matrix (Fin m × Fin nx) (LiftedMeasIdx ny k m) ℝ)
    (F : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nx ⊕ ((Fin m × Fin nx) ⊕ LiftedMeasIdx ny k m))
      (Fin nx ⊕ ((Fin m × Fin nx) ⊕ LiftedMeasIdx ny k m)) ℝ :=
  let Mm := terminalStateMask nx m hm
  let M12 := Mm * (1 - K * C) * CFC.sqrt Pminus
  let M13 := Mm * K
  Matrix.fromBlocks F (Matrix.fromCols M12 M13) (Matrix.fromRows M12ᵀ M13ᵀ)
    (Matrix.fromBlocks 1 0 0 (precisionDiag s))

/-- Definitional unfolding of `oneStepLMI`. -/
lemma oneStepLMI_def (nx m : ℕ) (hm : 0 < m) {ny : ℕ → ℕ} {k : ℕ}
    (Pminus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ)
    (C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ)
    (s : LiftedMeasIdx ny k m → ℝ)
    (K : Matrix (Fin m × Fin nx) (LiftedMeasIdx ny k m) ℝ)
    (F : Matrix (Fin nx) (Fin nx) ℝ) :
    oneStepLMI nx m hm Pminus C s K F =
      Matrix.fromBlocks F
        (Matrix.fromCols (terminalStateMask nx m hm * (1 - K * C) * CFC.sqrt Pminus)
          (terminalStateMask nx m hm * K))
        (Matrix.fromRows (terminalStateMask nx m hm * (1 - K * C) * CFC.sqrt Pminus)ᵀ
          (terminalStateMask nx m hm * K)ᵀ)
        (Matrix.fromBlocks 1 0 0 (precisionDiag s)) :=
  rfl

/-- Entry `(i, j)` of `oneStepLMI nx m hm Pminus C s K F`. -/
@[simp, grind =] lemma oneStepLMI_apply (nx m : ℕ) (hm : 0 < m) {ny : ℕ → ℕ} {k : ℕ}
    (Pminus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ)
    (C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ)
    (s : LiftedMeasIdx ny k m → ℝ)
    (K : Matrix (Fin m × Fin nx) (LiftedMeasIdx ny k m) ℝ)
    (F : Matrix (Fin nx) (Fin nx) ℝ)
    (i j : Fin nx ⊕ ((Fin m × Fin nx) ⊕ LiftedMeasIdx ny k m)) :
    oneStepLMI nx m hm Pminus C s K F i j =
      Matrix.fromBlocks F
        (Matrix.fromCols (terminalStateMask nx m hm * (1 - K * C) * CFC.sqrt Pminus)
          (terminalStateMask nx m hm * K))
        (Matrix.fromRows (terminalStateMask nx m hm * (1 - K * C) * CFC.sqrt Pminus)ᵀ
          (terminalStateMask nx m hm * K)ᵀ)
        (Matrix.fromBlocks 1 0 0 (precisionDiag s)) i j :=
  rfl

private lemma oneStepLMI_schur_identity (nx m : ℕ) (hm : 0 < m) {ny : ℕ → ℕ} {k : ℕ}
    {Pminus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ} (hP : Pminus.PosSemidef)
    (C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ)
    (R : Matrix (LiftedMeasIdx ny k m) (LiftedMeasIdx ny k m) ℝ)
    (K : Matrix (Fin m × Fin nx) (LiftedMeasIdx ny k m) ℝ)
    (F : Matrix (Fin nx) (Fin nx) ℝ) :
    F - (terminalStateMask nx m hm * (1 - K * C) * CFC.sqrt Pminus) *
        (1 : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ)⁻¹ *
        (terminalStateMask nx m hm * (1 - K * C) * CFC.sqrt Pminus)ᵀ -
        (terminalStateMask nx m hm * K) * R * (terminalStateMask nx m hm * K)ᵀ =
      F - terminalPosteriorCov nx m hm ((1 - K * C) * Pminus * (1 - K * C)ᵀ + K * R * Kᵀ) := by
  set Mm := terminalStateMask nx m hm
  set Q := CFC.sqrt Pminus
  have hQsymm : Qᵀ = Q := (CFC.sqrt_nonneg Pminus).posSemidef.isHermitian.isSymm
  have hQQ : Q * Q = Pminus := CFC.sqrt_mul_sqrt_self Pminus hP.nonneg
  have hterm1 : (Mm * (1 - K * C) * Q) *
      (1 : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ)⁻¹ *
      (Mm * (1 - K * C) * Q)ᵀ =
      Mm * ((1 - K * C) * Pminus * (1 - K * C)ᵀ) * Mmᵀ := by
    rw [inv_one, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_mul, hQsymm]
    calc
      (Mm * (1 - K * C) * Q) * (Q * ((1 - K * C)ᵀ * Mmᵀ))
        = Mm * ((1 - K * C) * (Q * Q) * (1 - K * C)ᵀ) * Mmᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Mm * ((1 - K * C) * Pminus * (1 - K * C)ᵀ) * Mmᵀ := by rw [hQQ]
  have hterm2 : (Mm * K) * R * (Mm * K)ᵀ = Mm * (K * R * Kᵀ) * Mmᵀ := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hterm1, hterm2, sub_sub, ← Matrix.add_mul, ← Matrix.mul_add, terminalPosteriorCov_def]

/-- Schur-complement equivalence for the one-step sensor precision LMI: for symmetric `F`,
positive semidefinite `P⁻`, and strictly positive sensor precisions `s > 0`, `oneStepLMI` is
positive semidefinite if and only if `F - M_m P^+(K) M_mᵀ` is positive semidefinite, where
`P^+(K)` is the Joseph-stabilized posterior covariance with `R = diag(s⁻¹)`. -/
theorem oneStepLMI_iff_terminalJosephCov_le (nx m : ℕ) (hm : 0 < m) {ny : ℕ → ℕ} {k : ℕ}
    {Pminus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ}
    (C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ)
    {s : LiftedMeasIdx ny k m → ℝ}
    (K : Matrix (Fin m × Fin nx) (LiftedMeasIdx ny k m) ℝ)
    {F : Matrix (Fin nx) (Fin nx) ℝ}
    (hF : F.IsSymm) (hP : Pminus.PosSemidef) (hs : ∀ i, 0 < s i) :
    (oneStepLMI nx m hm Pminus C s K F).PosSemidef ↔
      (F - terminalPosteriorCov nx m hm
        (josephPosteriorCov C (noiseCovOfPrecision s) Pminus K)).PosSemidef := by
  have hD₁ : (1 : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ).PosDef := Matrix.PosDef.one
  have hD₂ : (precisionDiag s).PosDef := posDef_precisionDiag hs
  rw [oneStepLMI_def, posSemidef_fromBlocks_three_iff_of_posDef hF _ _ hD₁ hD₂]
  have hinv : (precisionDiag s)⁻¹ = noiseCovOfPrecision s :=
    Matrix.inv_eq_right_inv (precisionDiag_mul_noiseCovOfPrecision fun i ↦ (hs i).ne')
  rw [hinv, oneStepLMI_schur_identity nx m hm hP C (noiseCovOfPrecision s) K F,
    ← josephPosteriorCov_def]

/-- Soundness of the one-step sensor precision LMI: any feasible `(s, K, F)` with `s > 0`
and `tr(F) ≤ γ_d` dominates the terminal Kalman measurement-update covariance in the Loewner
order and satisfies `tr(M_m P^+_{Kalman} M_mᵀ) ≤ γ_d`. -/
theorem oneStepLMI_feasible_trace_le (nx m : ℕ) (hm : 0 < m) {ny : ℕ → ℕ} {k : ℕ}
    {Pminus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ}
    {C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ}
    {s : LiftedMeasIdx ny k m → ℝ}
    {K : Matrix (Fin m × Fin nx) (LiftedMeasIdx ny k m) ℝ}
    {F : Matrix (Fin nx) (Fin nx) ℝ} {γd : ℝ}
    (hP : Pminus.PosSemidef) (hs : ∀ i, 0 < s i) (hFtr : F.trace ≤ γd)
    (hlmi : (oneStepLMI nx m hm Pminus C s K F).PosSemidef) :
    (F - terminalPosteriorCov nx m hm
      (ProbabilityTheory.kalmanMeasUpdateCov C (noiseCovOfPrecision s) Pminus)).PosSemidef ∧
      (terminalPosteriorCov nx m hm
        (ProbabilityTheory.kalmanMeasUpdateCov C (noiseCovOfPrecision s) Pminus)).trace ≤ γd := by
  have hlmi_blk : (Matrix.fromBlocks F
      (Matrix.fromCols (terminalStateMask nx m hm * (1 - K * C) * CFC.sqrt Pminus)
        (terminalStateMask nx m hm * K))
      (Matrix.fromRows (terminalStateMask nx m hm * (1 - K * C) * CFC.sqrt Pminus)ᵀ
        (terminalStateMask nx m hm * K)ᵀ)
      (Matrix.fromBlocks 1 0 0 (precisionDiag s))).PosSemidef := by
    rwa [← oneStepLMI_def]
  have hF : F.IsSymm := (Matrix.isHermitian_fromBlocks_iff.1 hlmi_blk.1).1
  have hJ : (F - terminalPosteriorCov nx m hm
      (josephPosteriorCov C (noiseCovOfPrecision s) Pminus K)).PosSemidef :=
    (oneStepLMI_iff_terminalJosephCov_le nx m hm C K hF hP hs).1 hlmi
  have hR : (noiseCovOfPrecision s).PosDef := posDef_noiseCovOfPrecision hs
  have hK : (josephPosteriorCov C (noiseCovOfPrecision s) Pminus K -
      ProbabilityTheory.kalmanMeasUpdateCov C (noiseCovOfPrecision s) Pminus).PosSemidef :=
    kalmanMeasUpdateCov_le_josephPosteriorCov C hP hR K
  have hT : (terminalPosteriorCov nx m hm
      (josephPosteriorCov C (noiseCovOfPrecision s) Pminus K) -
      terminalPosteriorCov nx m hm
        (ProbabilityTheory.kalmanMeasUpdateCov C (noiseCovOfPrecision s) Pminus)).PosSemidef := by
    have hconj : terminalPosteriorCov nx m hm
        (josephPosteriorCov C (noiseCovOfPrecision s) Pminus K) -
        terminalPosteriorCov nx m hm
          (ProbabilityTheory.kalmanMeasUpdateCov C (noiseCovOfPrecision s) Pminus) =
        terminalStateMask nx m hm *
          (josephPosteriorCov C (noiseCovOfPrecision s) Pminus K -
            ProbabilityTheory.kalmanMeasUpdateCov C (noiseCovOfPrecision s) Pminus) *
          (terminalStateMask nx m hm)ᴴ := by
      rw [terminalPosteriorCov_def, terminalPosteriorCov_def]
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hconj]
    exact hK.mul_mul_conjTranspose_same (terminalStateMask nx m hm)
  have hFY : (F - terminalPosteriorCov nx m hm
      (ProbabilityTheory.kalmanMeasUpdateCov C (noiseCovOfPrecision s) Pminus)).PosSemidef := by
    simpa only [sub_add_sub_cancel] using hJ.add hT
  exact ⟨hFY, (trace_le_of_posSemidef_sub hFY).trans hFtr⟩

/-- Exact feasibility equivalence for the one-step sensor precision LMI: for `P⁻ succeq 0`
and strictly positive precisions `s > 0`, there exist a gain `K` and upper bound `F` with
`tr(F) ≤ γ_d` satisfying `oneStepLMI` if and only if the terminal Kalman posterior covariance
satisfies `tr(M_m P^+_{Kalman} M_mᵀ) ≤ γ_d`. -/
theorem exists_oneStepLMI_feasible_iff_kalman_trace_le (nx m : ℕ) (hm : 0 < m)
    {ny : ℕ → ℕ} {k : ℕ}
    {Pminus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ}
    (C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ)
    {s : LiftedMeasIdx ny k m → ℝ} (γd : ℝ)
    (hP : Pminus.PosSemidef) (hs : ∀ i, 0 < s i) :
    (∃ K F, F.trace ≤ γd ∧ (oneStepLMI nx m hm Pminus C s K F).PosSemidef) ↔
      (terminalPosteriorCov nx m hm
        (ProbabilityTheory.kalmanMeasUpdateCov C (noiseCovOfPrecision s) Pminus)).trace ≤ γd := by
  constructor
  · rintro ⟨K, F, hFtr, hlmi⟩
    exact (oneStepLMI_feasible_trace_le nx m hm hP hs hFtr hlmi).2
  · intro htr
    let K := ProbabilityTheory.kalmanFilterGain C (noiseCovOfPrecision s) Pminus
    let F := terminalPosteriorCov nx m hm
      (ProbabilityTheory.kalmanMeasUpdateCov C (noiseCovOfPrecision s) Pminus)
    have hR : (noiseCovOfPrecision s).PosDef := posDef_noiseCovOfPrecision hs
    have hKalPSD : (ProbabilityTheory.kalmanMeasUpdateCov C
        (noiseCovOfPrecision s) Pminus).PosSemidef :=
      ProbabilityTheory.posSemidef_kalmanMeasUpdateCov C hP hR
    have hFPSD : F.PosSemidef := posSemidef_terminalPosteriorCov nx m hm hKalPSD
    have hF : F.IsSymm := hFPSD.isHermitian.isSymm
    have hJeq : josephPosteriorCov C (noiseCovOfPrecision s) Pminus K =
        ProbabilityTheory.kalmanMeasUpdateCov C (noiseCovOfPrecision s) Pminus :=
      josephPosteriorCov_kalmanGain_eq C hP hR
    have hdiff : (F - terminalPosteriorCov nx m hm
        (josephPosteriorCov C (noiseCovOfPrecision s) Pminus K)).PosSemidef := by
      rw [hJeq, sub_self]
      exact Matrix.PosSemidef.zero
    exact ⟨K, F, htr, (oneStepLMI_iff_terminalJosephCov_le nx m hm C K hF hP hs).2 hdiff⟩

/-- Set equivalence of weighted precision objectives between the 3×3 block LMI formulation and
the Kalman posterior trace constraint over `0 < s ≤ smax`. -/
theorem oneStepLMI_feasibleObjectives_eq (nx m : ℕ) (hm : 0 < m) {ny : ℕ → ℕ} {k : ℕ}
    {Pminus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ} (hP : Pminus.PosSemidef)
    (C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ)
    (w smax : LiftedMeasIdx ny k m → ℝ) (γd : ℝ) :
    { obj : ℝ | ∃ s K F, (∀ i, 0 < s i) ∧ (∀ i, s i ≤ smax i) ∧ F.trace ≤ γd ∧
        (oneStepLMI nx m hm Pminus C s K F).PosSemidef ∧
        obj = (precisionDiag w * precisionDiag s).trace } =
      { obj : ℝ | ∃ s, (∀ i, 0 < s i) ∧ (∀ i, s i ≤ smax i) ∧
        (terminalPosteriorCov nx m hm
          (ProbabilityTheory.kalmanMeasUpdateCov C
            (noiseCovOfPrecision s) Pminus)).trace ≤ γd ∧
        obj = (precisionDiag w * precisionDiag s).trace } := by
  ext obj
  constructor
  · rintro ⟨s, K, F, hs, hsmax, hFtr, hlmi, rfl⟩
    exact ⟨s, hs, hsmax, (oneStepLMI_feasible_trace_le nx m hm hP hs hFtr hlmi).2, rfl⟩
  · rintro ⟨s, hs, hsmax, htr, rfl⟩
    obtain ⟨K, F, hFtr, hlmi⟩ :=
      (exists_oneStepLMI_feasible_iff_kalman_trace_le nx m hm C γd hP hs).2 htr
    exact ⟨s, K, F, hs, hsmax, hFtr, hlmi, rfl⟩

/-- Infimum objective equivalence for Theorem 1: over strictly positive bounded sensor precisions
`0 < s ≤ smax`, the infimum of `tr(diag(w) diag(s))` subject to `oneStepLMI` and `tr(F) ≤ γ_d`
equals the infimum subject to the terminal Kalman posterior trace bound
`tr(M_m P^+_{Kalman} M_mᵀ) ≤ γ_d`. -/
theorem oneStepLMI_sInf_eq (nx m : ℕ) (hm : 0 < m) {ny : ℕ → ℕ} {k : ℕ}
    {Pminus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ} (hP : Pminus.PosSemidef)
    (C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ)
    (w smax : LiftedMeasIdx ny k m → ℝ) (γd : ℝ) :
    sInf { obj : ℝ | ∃ s K F, (∀ i, 0 < s i) ∧ (∀ i, s i ≤ smax i) ∧ F.trace ≤ γd ∧
        (oneStepLMI nx m hm Pminus C s K F).PosSemidef ∧
        obj = (precisionDiag w * precisionDiag s).trace } =
      sInf { obj : ℝ | ∃ s, (∀ i, 0 < s i) ∧ (∀ i, s i ≤ smax i) ∧
        (terminalPosteriorCov nx m hm
          (ProbabilityTheory.kalmanMeasUpdateCov C
            (noiseCovOfPrecision s) Pminus)).trace ≤ γd ∧
        obj = (precisionDiag w * precisionDiag s).trace } :=
  congrArg sInf (oneStepLMI_feasibleObjectives_eq nx m hm hP C w smax γd)

/-- Zero-precision sensor pruning for nonnegative precisions `0 ≤ s`: if `(s, K, F)` is
feasible for `oneStepLMI` with `tr(F) ≤ γ_d`, then every zero-precision sensor `s i = 0`
receives zero weight `(M_m K)_{a, i} = 0` in the terminal state estimate, and the generalized
Joseph posterior covariance using `diagPseudoInv s` satisfies the trace bound `≤ γ_d`. -/
theorem oneStepLMI_pruned_of_nonneg (nx m : ℕ) (hm : 0 < m) {ny : ℕ → ℕ} {k : ℕ}
    {Pminus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ}
    {C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ}
    {s : LiftedMeasIdx ny k m → ℝ}
    {K : Matrix (Fin m × Fin nx) (LiftedMeasIdx ny k m) ℝ}
    {F : Matrix (Fin nx) (Fin nx) ℝ} {γd : ℝ}
    (hP : Pminus.PosSemidef) (hs : ∀ i, 0 ≤ s i) (hFtr : F.trace ≤ γd)
    (hlmi : (oneStepLMI nx m hm Pminus C s K F).PosSemidef) :
    (∀ (a : Fin nx) (i : LiftedMeasIdx ny k m), s i = 0 →
        (terminalStateMask nx m hm * K) a i = 0) ∧
      (terminalPosteriorCov nx m hm
        ((1 - K * C) * Pminus * (1 - K * C)ᵀ + K * diagPseudoInv s * Kᵀ)).trace ≤ γd := by
  have hlmi' : (Matrix.fromBlocks F
      (Matrix.fromCols (terminalStateMask nx m hm * (1 - K * C) * CFC.sqrt Pminus)
        (terminalStateMask nx m hm * K))
      (Matrix.fromRows (terminalStateMask nx m hm * (1 - K * C) * CFC.sqrt Pminus)ᵀ
        (terminalStateMask nx m hm * K)ᵀ)
      (Matrix.fromBlocks 1 0 0 (Matrix.diagonal s))).PosSemidef := by
    rwa [oneStepLMI_def, precisionDiag_def] at hlmi
  obtain ⟨hzero, hschur⟩ :=
    posSemidef_sub_of_fromBlocks_three_diag_posSemidef
      (Matrix.PosDef.one : (1 : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ).PosDef) hs hlmi'
  rw [oneStepLMI_schur_identity nx m hm hP C (diagPseudoInv s) K F] at hschur
  exact ⟨hzero, (trace_le_of_posSemidef_sub hschur).trans hFtr⟩

end OneStepLMI

section DimensionAnalysis

/-- In the single-rate case `m = 1`, `terminalStateMask nx 1 hm` has the exact same vector action
as pushing forward along the canonical equivalence `(Fin 1 × Fin nx) ≃ Fin nx`, and the row
dimensions coincide: `Fintype.card (Fin 1 × Fin nx) = Fintype.card (Fin nx)`. -/
theorem terminalStateMask_one_eq_cast (nx : ℕ) (hm : 0 < 1) :
    (∀ v : Fin 1 × Fin nx → ℝ,
      terminalStateMask nx 1 hm *ᵥ v = v ∘ (Equiv.uniqueProd (Fin nx) (Fin 1)).symm) ∧
      Fintype.card (Fin 1 × Fin nx) = Fintype.card (Fin nx) := by
  refine ⟨fun v ↦ ?_, Fintype.card_congr (Equiv.uniqueProd (Fin nx) (Fin 1))⟩
  rw [terminalStateMask_one nx hm v]
  rfl

/-- Whenever `m ≥ 2` and `nx ≥ 1`, the lifted state space `Fin m × Fin nx` has strictly greater
cardinality than `Fin nx`, showing why the unmasked `(1,3)` block `K` in `\label{eqn:thm1}`
has strictly more rows than `F` whereas `M_m K` has `Fin nx` rows matching `F`. -/
theorem card_liftedState_gt_of_two_le (nx m : ℕ) (hm : 2 ≤ m) (hnx : 1 ≤ nx) :
    Fintype.card (Fin nx) < Fintype.card (Fin m × Fin nx) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact lt_mul_of_one_lt_left hnx hm

end DimensionAnalysis

section ReweightedL1

/-- Weighted $l_1$ sensor precision objective `tr(diag(w) diag(s))`. -/
def reweightedL1Objective {ι : Type*} [Fintype ι] [DecidableEq ι] (w s : ι → ℝ) : ℝ :=
  (precisionDiag w * precisionDiag s).trace

/-- Definitional unfolding of `reweightedL1Objective`. -/
lemma reweightedL1Objective_def {ι : Type*} [Fintype ι] [DecidableEq ι] (w s : ι → ℝ) :
    reweightedL1Objective w s = (precisionDiag w * precisionDiag s).trace :=
  rfl

/-- Expansion of `reweightedL1Objective w s` as the finite sum `∑ i, w i * s i`. -/
@[simp, grind =] lemma reweightedL1Objective_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w s : ι → ℝ) :
    reweightedL1Objective w s = ∑ i, w i * s i := by
  rw [reweightedL1Objective_def, precisionDiag_def, precisionDiag_def,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

/-- Next-iteration diagonal weight matrix `W_{j+1} = (S^*_{k,j} + ε I)⁻¹` for iteratively
reweighted $l_1$ sensor precision minimization. -/
noncomputable def nextPrecisionWeights {ι : Type*} [DecidableEq ι] (s : ι → ℝ) (ε : ℝ) :
    Matrix ι ι ℝ :=
  reweightedPrecisionDiag s ε

/-- Definitional unfolding of `nextPrecisionWeights`. -/
lemma nextPrecisionWeights_def {ι : Type*} [DecidableEq ι] (s : ι → ℝ) (ε : ℝ) :
    nextPrecisionWeights s ε = reweightedPrecisionDiag s ε :=
  rfl

/-- Entry `(i, j)` of `nextPrecisionWeights s ε`. -/
@[simp, grind =] lemma nextPrecisionWeights_apply {ι : Type*} [DecidableEq ι]
    (s : ι → ℝ) (ε : ℝ) (i j : ι) :
    nextPrecisionWeights s ε i j = if i = j then (s i + ε)⁻¹ else 0 := by
  rw [nextPrecisionWeights_def, reweightedPrecisionDiag_apply]

/-- Log-det sparsity surrogate majorization: for nonnegative precisions `s, s' ≥ 0` and
regularization `ε > 0`, decreasing the reweighted trace objective
`tr((diag(s) + ε I)⁻¹ diag(s')) ≤ tr((diag(s) + ε I)⁻¹ diag(s))` decreases the concave
log-det sparsity surrogate `∑ i, log (s' i + ε) ≤ ∑ i, log (s i + ε)`. -/
theorem reweightedL1_logDet_majorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i) {ε : ℝ} (hε : 0 < ε)
    (hle : (reweightedPrecisionDiag s ε * precisionDiag s').trace ≤
      (reweightedPrecisionDiag s ε * precisionDiag s).trace) :
    ∑ i, Real.log (s' i + ε) ≤ ∑ i, Real.log (s i + ε) := by
  have hmaj := sum_log_add_le_add_trace_reweighted hs hs' hε
  have htr : (reweightedPrecisionDiag s ε * (Matrix.diagonal s' - Matrix.diagonal s)).trace =
      (reweightedPrecisionDiag s ε * precisionDiag s').trace -
        (reweightedPrecisionDiag s ε * precisionDiag s).trace := by
    rw [← precisionDiag_def s', ← precisionDiag_def s, Matrix.mul_sub, Matrix.trace_sub]
  linarith

end ReweightedL1

end Papers.arxiv_2106_06906
