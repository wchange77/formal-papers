module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Vlachos, Anastasios Tsiamis,
   Aren Karapetyan, Efe C. Balta, John Lygeros, "Online Residual Learning from Offline Experts
   for Pedestrian Tracking", arXiv:2409.04069 (v1), https://arxiv.org/abs/2409.04069. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04069.Defs

/-!
# `k`-Step-Ahead Delayed-Feedback RLS (`Appendix B`)

This module formalizes `Appendix B` (`app:k-steps ahead RLS`, `Algorithm 3`, `Equation (13)`,
`Equation (14)`) of Vlachos, Tsiamis, Karapetyan, Balta, and Lygeros (*Online Residual Learning
from Offline Experts for Pedestrian Tracking*, `arXiv:2409.04069v1`):

- **Gram-matrix recursion & positive definiteness** (`Algorithm 3`, lines 2 & 7):
  `kStepGramMatrix_init`, `kStepGramMatrix_step`, and `kStepGramMatrix_posDef`.
- **Existence of `Algorithm 3` iterates**: `exists_kStepRLSIterateSeq`.
- **Exact equivalence between `Algorithm 3` and minimizing `regKStepRLSCost`** (`Equation (13)`):
  `kStepOneStep_surrogate_eq`, `isWeightedFrobeniusProj_kStep_iff`, `regKStepRLSCost_step`,
  `regKStepRLSCost_eq_add_weightedFrobeniusNormSq`, and
  `isWeightedFrobeniusProj_kStep_iff_isMinOn_regKStepRLSCost`.
- **Residue-class decomposition & delayed-feedback dynamic regret bound** (`Appendix B`,
  `Joulani et al. 2013` reduction): `sum_Icc_eq_sum_residue_classes`,
  `kStepPathLength_eq_sum_residue_classes`, and `kStepRLS_dynamic_regret_bound`.
-/

public section

namespace Papers.arxiv_2409_04069

open scoped Matrix

/-! ### Gram-Matrix Recursion and Positive Definiteness (`Algorithm 3`) -/

/-- Initial covariance matrix `P_{j,i} = ε I_{np}` for `0 ≤ j < k` (`Algorithm 3`, line 2). -/
theorem kStepGramMatrix_init (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) {j k : ℕ} (hj : j < k) :
    kStepGramMatrix n p k r rOff_i γ ε j =
      ε • (1 : Matrix (Fin (n * p)) (Fin (n * p)) ℝ) := by
  rw [kStepGramMatrix_def, Nat.div_eq_of_lt hj, Matrix.discountedGramSeq_zero]

/-- Covariance recursion `P_{t,i} = γ P_{t-k,i} + z_{t-k,i} z_{t-k,i}ᵀ` for `k ≤ t`
(`Algorithm 3`, line 7). -/
theorem kStepGramMatrix_step (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) {t k : ℕ} (hk : 0 < k) (ht : k ≤ t) :
    kStepGramMatrix n p k r rOff_i γ ε t =
      γ • kStepGramMatrix n p k r rOff_i γ ε (t - k) +
        Matrix.vecMulVec (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ)).ofLp
          (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ)).ofLp := by
  have hmod : (t - k) % k = t % k := (Nat.mod_eq_sub_mod ht).symm
  have hdiv : t / k = (t - k) / k + 1 := Nat.div_eq_sub_div hk ht
  have hidx : t % k + ((t - k) / k) * k = t - k := by
    rw [← hmod, mul_comm, Nat.mod_add_div]
  rw [kStepGramMatrix_def, kStepGramMatrix_def, hmod, hdiv, Matrix.discountedGramSeq_succ, hidx]

/-- Positive definiteness of `kStepGramMatrix` for `0 < ε` and `0 < γ`. -/
theorem kStepGramMatrix_posDef (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {γ ε : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (t : ℕ) :
    (kStepGramMatrix n p k r rOff_i γ ε t).PosDef := by
  rw [kStepGramMatrix_def]
  exact Matrix.discountedGramSeq_posDef hε hγ _ (t / k)

/-! ### Existence of `Algorithm 3` Iterate Sequences -/

private noncomputable def kStepProjStep (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε D : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) (hγ : 0 < γ) (t : ℕ)
    (Mprev : Matrix (Fin n) (Fin (n * p)) ℝ) : Matrix (Fin n) (Fin (n * p)) ℝ :=
  let z := residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ)
  let err := (residualError r rOff_i (t : ℤ) - matMulVecEuc Mprev z).ofLp
  let Mstar := Mprev +
    Matrix.vecMulVec err z.ofLp * (kStepGramMatrix n p k r rOff_i γ ε t)⁻¹
  Classical.choose (Matrix.exists_isMinOn_colWeightedFrobeniusNormSq
    (kStepGramMatrix_posDef n p k r rOff_i hε hγ t)
    ⟨0, zero_mem_predictorConstraintSet n p hD⟩ (isClosed_predictorConstraintSet n p D) Mstar)

private lemma kStepProjStep_isProj (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {γ ε D : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) (hγ : 0 < γ) (t : ℕ)
    (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) :
    IsWeightedFrobeniusProj (kStepGramMatrix n p k r rOff_i γ ε t)
      (predictorConstraintSet n p D) (kStepRLSUnconstrainedStep n p k r rOff_i γ ε t Mhat)
      (kStepProjStep n p k r rOff_i γ ε D hD hε hγ t (Mhat t)) := by
  rw [isWeightedFrobeniusProj_iff, kStepRLSUnconstrainedStep_def]
  simp_rw [weightedFrobeniusNormSq_def]
  exact Classical.choose_spec (Matrix.exists_isMinOn_colWeightedFrobeniusNormSq
    (kStepGramMatrix_posDef n p k r rOff_i hε hγ t)
    ⟨0, zero_mem_predictorConstraintSet n p hD⟩ (isClosed_predictorConstraintSet n p D) _)

private noncomputable def kStepConstructedSeq (n p k : ℕ)
    (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n)) (hk : 0 < k)
    (γ ε D : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) (hγ : 0 < γ) :
    ℕ → Matrix (Fin n) (Fin (n * p)) ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun s rec ↦
    if hs : s < k + k then 0
    else
      have hs0 : 0 < s := by omega
      kStepProjStep n p k r rOff_i γ ε D hD hε hγ (s - k) (rec (s - k) (Nat.sub_lt hs0 hk))

/-- Existence of a valid iterate sequence `M̂_{t,i}` generated by `Algorithm 3` (`k`-step-ahead
RLS with weighted Frobenius projections onto `𝒮`). -/
theorem exists_kStepRLSIterateSeq (n p : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : 0 < k) {γ ε D : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ,
      IsKStepRLSIterateSeq n p k r rOff_i γ ε D Mhat := by
  refine ⟨kStepConstructedSeq n p k r rOff_i hk γ ε D hD hε hγ,
    (isKStepRLSIterateSeq_iff).mpr ⟨fun j hj ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have hval : kStepConstructedSeq n p k r rOff_i hk γ ε D hD hε hγ (j + k) = 0 := by
      rw [kStepConstructedSeq, WellFounded.fix_eq]
      split_ifs
      · rfl
      · omega
    rw [hval]; exact zero_mem_predictorConstraintSet n p hD
  · have hval : kStepConstructedSeq n p k r rOff_i hk γ ε D hD hε hγ (t + k) =
        kStepProjStep n p k r rOff_i γ ε D hD hε hγ t
          (kStepConstructedSeq n p k r rOff_i hk γ ε D hD hε hγ t) := by
      rw [kStepConstructedSeq, WellFounded.fix_eq]
      split_ifs
      · omega
      · change kStepProjStep n p k r rOff_i γ ε D hD hε hγ (t + k - k)
            (kStepConstructedSeq n p k r rOff_i hk γ ε D hD hε hγ (t + k - k)) =
          kStepProjStep n p k r rOff_i γ ε D hD hε hγ t
            (kStepConstructedSeq n p k r rOff_i hk γ ε D hD hε hγ t)
        rw [Nat.add_sub_cancel]
    rw [hval]; exact kStepProjStep_isProj n p k r rOff_i hD hε hγ t _

/-! ### Exact Equivalence with Regularized `k`-Step Least-Squares (`Equation (13)`) -/

private lemma norm_sub_sq_euclidean {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (∑ i : Fin n, u.ofLp i * v.ofLp i) + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sub_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]

private lemma norm_sq_matMulVecEuc_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    ‖matMulVecEuc A z‖ ^ 2 = weightedFrobeniusNormSq (Matrix.vecMulVec z.ofLp z.ofLp) A := by
  rw [weightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_vecMulVec,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [matMulVecEuc_apply, Real.norm_eq_abs, sq_abs]

private lemma weightedFrobeniusNormSq_smul_one {n m : ℕ} (ε : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    weightedFrobeniusNormSq (ε • (1 : Matrix (Fin m) (Fin m) ℝ)) A = ε * frobeniusNormSq A := by
  rw [weightedFrobeniusNormSq_def, frobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_def,
    Matrix.colWeightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusInner_def,
    Matrix.colWeightedFrobeniusInner_def]
  simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]

private lemma weightedFrobeniusNormSq_sub_rankOne {n m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hPsymm : P.IsSymm) (A K : Matrix (Fin n) (Fin m) ℝ) :
    weightedFrobeniusNormSq P (A - K) =
      weightedFrobeniusNormSq P A - 2 * Matrix.colWeightedFrobeniusInner P A K +
        weightedFrobeniusNormSq P K := by
  rw [sub_eq_add_neg, weightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_add hPsymm,
    Matrix.colWeightedFrobeniusInner_neg_right, Matrix.colWeightedFrobeniusNormSq_neg,
    weightedFrobeniusNormSq_def, weightedFrobeniusNormSq_def]
  ring

private lemma weightedFrobeniusNormSq_sub_eq_inner {n m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hPsymm : P.IsSymm) (B A : Matrix (Fin n) (Fin m) ℝ) :
    weightedFrobeniusNormSq P B - weightedFrobeniusNormSq P A =
      Matrix.colWeightedFrobeniusInner P (B + A) (B - A) := by
  rw [weightedFrobeniusNormSq_def, weightedFrobeniusNormSq_def,
    Matrix.colWeightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_def,
    Matrix.colWeightedFrobeniusInner_add_left, Matrix.colWeightedFrobeniusInner_sub_right,
    Matrix.colWeightedFrobeniusInner_sub_right, Matrix.colWeightedFrobeniusInner_symm hPsymm A B]
  ring

/-- Completing-the-square identity relating the one-step surrogate objective of `Algorithm 3` at
time `t ≥ k` to the `P_{t,i}`-weighted squared Frobenius distance from `M̂⋆_{t+k,i}`. -/
theorem kStepOneStep_surrogate_eq (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {γ ε : ℝ} (hε : 0 < ε) (hγ : 0 < γ) {t : ℕ} (hk : 0 < k) (ht : k ≤ t)
    (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) (M : Matrix (Fin n) (Fin (n * p)) ℝ) :
    γ * weightedFrobeniusNormSq (kStepGramMatrix n p k r rOff_i γ ε (t - k)) (M - Mhat t) +
      sqLoss (residualError r rOff_i (t : ℤ))
        (matMulVecEuc M (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ))) =
    weightedFrobeniusNormSq (kStepGramMatrix n p k r rOff_i γ ε t)
      (M - kStepRLSUnconstrainedStep n p k r rOff_i γ ε t Mhat) +
    (sqLoss (residualError r rOff_i (t : ℤ))
        (matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ))) -
      weightedFrobeniusNormSq (kStepGramMatrix n p k r rOff_i γ ε t)
        (kStepRLSUnconstrainedStep n p k r rOff_i γ ε t Mhat - Mhat t)) := by
  set P := kStepGramMatrix n p k r rOff_i γ ε t
  set z := residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ)
  set e := residualError r rOff_i (t : ℤ)
  set u := e - matMulVecEuc (Mhat t) z
  set v := matMulVecEuc (M - Mhat t) z
  set K := Matrix.vecMulVec u.ofLp z.ofLp * P⁻¹
  have hP : P.PosDef := kStepGramMatrix_posDef n p k r rOff_i hε hγ t
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hPdet : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have huv : e - matMulVecEuc M z = u - v := by dsimp [u, v]; rw [matMulVecEuc_sub_left]; abel
  have hsq : sqLoss e (matMulVecEuc M z) =
      sqLoss e (matMulVecEuc (Mhat t) z) -
        2 * Matrix.colWeightedFrobeniusInner P (M - Mhat t) K +
        weightedFrobeniusNormSq (Matrix.vecMulVec z.ofLp z.ofLp) (M - Mhat t) := by
    rw [sqLoss_def, huv, norm_sub_sq_euclidean, sqLoss_def, norm_sq_matMulVecEuc_eq]
    have hinner : Matrix.colWeightedFrobeniusInner P (M - Mhat t) K =
        ∑ i : Fin n, u.ofLp i * v.ofLp i := by
      dsimp [K, v]; rw [Matrix.colWeightedFrobeniusInner_vecMulVec_inv hPsymm hPdet]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [matMulVecEuc_apply]
    rw [hinner]
  have hPstep :
      γ * weightedFrobeniusNormSq (kStepGramMatrix n p k r rOff_i γ ε (t - k)) (M - Mhat t) +
        weightedFrobeniusNormSq (Matrix.vecMulVec z.ofLp z.ofLp) (M - Mhat t) =
      weightedFrobeniusNormSq P (M - Mhat t) := by
    dsimp [P]; rw [kStepGramMatrix_step n p r rOff_i γ ε hk ht, weightedFrobeniusNormSq_def,
      weightedFrobeniusNormSq_def, weightedFrobeniusNormSq_def,
      Matrix.colWeightedFrobeniusNormSq_add_smul]
  have hstar_sub : M - kStepRLSUnconstrainedStep n p k r rOff_i γ ε t Mhat = (M - Mhat t) - K := by
    rw [kStepRLSUnconstrainedStep_def]; dsimp [K, P, u, z, e]; abel
  have hstar_diff : kStepRLSUnconstrainedStep n p k r rOff_i γ ε t Mhat - Mhat t = K := by
    rw [kStepRLSUnconstrainedStep_def]; dsimp [K, P, u, z, e]; abel
  rw [hstar_sub, hstar_diff, weightedFrobeniusNormSq_sub_rankOne hPsymm, hsq]
  linarith [hPstep]

/-- Constrained minimization of the one-step surrogate objective on `𝒮` is equivalent to
`IsWeightedFrobeniusProj` of the unconstrained `Algorithm 3` update `M̂⋆_{t+k,i}`. -/
theorem isWeightedFrobeniusProj_kStep_iff (n p k : ℕ)
    (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n)) {γ ε D : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    {t : ℕ} (hk : 0 < k) (ht : k ≤ t)
    (Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) (Mproj : Matrix (Fin n) (Fin (n * p)) ℝ) :
    IsWeightedFrobeniusProj (kStepGramMatrix n p k r rOff_i γ ε t)
        (predictorConstraintSet n p D)
        (kStepRLSUnconstrainedStep n p k r rOff_i γ ε t Mhat) Mproj ↔
      Mproj ∈ predictorConstraintSet n p D ∧
        ∀ M ∈ predictorConstraintSet n p D,
          γ * weightedFrobeniusNormSq (kStepGramMatrix n p k r rOff_i γ ε (t - k))
              (Mproj - Mhat t) +
            sqLoss (residualError r rOff_i (t : ℤ))
              (matMulVecEuc Mproj (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ))) ≤
          γ * weightedFrobeniusNormSq (kStepGramMatrix n p k r rOff_i γ ε (t - k))
              (M - Mhat t) +
            sqLoss (residualError r rOff_i (t : ℤ))
              (matMulVecEuc M (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ))) := by
  rw [isWeightedFrobeniusProj_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun M _ ↦ ?_
  rw [kStepOneStep_surrogate_eq n p k r rOff_i hε hγ hk ht Mhat Mproj,
    kStepOneStep_surrogate_eq n p k r rOff_i hε hγ hk ht Mhat M]
  constructor <;> intro h <;> linarith

/-- Recursive decomposition of `regKStepRLSCost` along residue-class step `t - k → t`. -/
theorem regKStepRLSCost_step (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    (γ ε : ℝ) {t : ℕ} (hk : 0 < k) (ht : k ≤ t) (M : Matrix (Fin n) (Fin (n * p)) ℝ) :
    regKStepRLSCost n p k r rOff_i γ ε t M =
      γ * regKStepRLSCost n p k r rOff_i γ ε (t - k) M +
        sqLoss (residualError r rOff_i (t : ℤ))
          (matMulVecEuc M (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ))) := by
  have hdiv : t / k = (t - k) / k + 1 := Nat.div_eq_sub_div hk ht
  rw [regKStepRLSCost_def, regKStepRLSCost_def, kStepRLSCost_def, kStepRLSCost_def, hdiv,
    Finset.sum_range_succ']
  have hsum :
      (∑ τ ∈ Finset.range ((t - k) / k),
        γ ^ (τ + 1) *
          sqLoss (residualError r rOff_i ((t - (τ + 1) * k : ℕ) : ℤ))
            (matMulVecEuc M
              (residualRegressor n p r rOff_i ((t - (τ + 1 + 1) * k : ℕ) : ℤ)))) =
      γ * ∑ τ ∈ Finset.range ((t - k) / k),
        γ ^ τ *
          sqLoss (residualError r rOff_i ((t - k - τ * k : ℕ) : ℤ))
            (matMulVecEuc M
              (residualRegressor n p r rOff_i ((t - k - (τ + 1) * k : ℕ) : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have h1 : t - (τ + 1) * k = t - k - τ * k := by
      have : (τ + 1) * k = k + τ * k := by ring
      omega
    have h2 : t - (τ + 1 + 1) * k = t - k - (τ + 1) * k := by
      have : (τ + 1 + 1) * k = k + (τ + 1) * k := by ring
      omega
    rw [h1, h2, pow_succ']; ring
  rw [hsum]
  simp only [pow_zero, one_mul, zero_mul, Nat.sub_zero, Nat.zero_add, pow_succ']
  have hreg : γ * γ ^ ((t - k) / k) * ε * frobeniusNormSq M =
      γ * (γ ^ ((t - k) / k) * ε * frobeniusNormSq M) := by ring
  have hsum_eq :
      (∑ τ ∈ Finset.range ((t - k) / k),
        γ ^ τ *
          sqLoss (residualError r rOff_i ((t - k - τ * k : ℕ) : ℤ))
            (matMulVecEuc M
              (residualRegressor n p r rOff_i ((t - k - (τ + 1) * k : ℕ) : ℤ)))) =
      ∑ τ ∈ Finset.range ((t - k) / k),
        γ ^ τ *
          sqLoss (residualError r rOff_i ((t - k - k * τ : ℕ) : ℤ))
            (matMulVecEuc M
              (residualRegressor n p r rOff_i ((t - k - (k + k * τ) : ℕ) : ℤ))) := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have h1 : τ * k = k * τ := by ring
    have h2 : (τ + 1) * k = k + k * τ := by ring
    rw [h1, h2]
  rw [hsum_eq]; linarith

/-- Exact quadratic expansion of `regKStepRLSCost` around the unconstrained `k`-step RLS
iterates `M̂_{t+k,i}` initialized at `0`. -/
theorem regKStepRLSCost_eq_add_weightedFrobeniusNormSq (n p : ℕ)
    (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 0 < k) {γ ε : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) {Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ}
    (hinit : ∀ j : ℕ, j < k → Mhat (j + k) = 0)
    (hstep : ∀ t : ℕ, k ≤ t → Mhat (t + k) = kStepRLSUnconstrainedStep n p k r rOff_i γ ε t Mhat)
    (t : ℕ) (M : Matrix (Fin n) (Fin (n * p)) ℝ) :
    regKStepRLSCost n p k r rOff_i γ ε t M =
      regKStepRLSCost n p k r rOff_i γ ε t (Mhat (t + k)) +
        weightedFrobeniusNormSq (kStepGramMatrix n p k r rOff_i γ ε t) (M - Mhat (t + k)) := by
  revert M
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro M
    by_cases htk : t < k
    · have hM0 : Mhat (t + k) = 0 := hinit t htk
      rw [hM0, sub_zero, regKStepRLSCost_def, regKStepRLSCost_def, kStepRLSCost_def,
        kStepRLSCost_def, Nat.div_eq_of_lt htk, kStepGramMatrix_init n p r rOff_i γ ε htk,
        weightedFrobeniusNormSq_smul_one]
      simp [frobeniusNormSq_def]
    · have hge : k ≤ t := Nat.le_of_not_lt htk
      have hsub_add : t - k + k = t := Nat.sub_add_cancel hge
      have hMtk : Mhat (t + k) = kStepRLSUnconstrainedStep n p k r rOff_i γ ε t Mhat := hstep t hge
      have key (X : Matrix (Fin n) (Fin (n * p)) ℝ) :
          regKStepRLSCost n p k r rOff_i γ ε t X =
            γ * regKStepRLSCost n p k r rOff_i γ ε (t - k) (Mhat t) +
              weightedFrobeniusNormSq (kStepGramMatrix n p k r rOff_i γ ε t) (X - Mhat (t + k)) +
              (sqLoss (residualError r rOff_i (t : ℤ))
                  (matMulVecEuc (Mhat t) (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ))) -
                weightedFrobeniusNormSq (kStepGramMatrix n p k r rOff_i γ ε t)
                  (Mhat (t + k) - Mhat t)) := by
        rw [regKStepRLSCost_step n p k r rOff_i γ ε hk hge X, ih (t - k) (by omega) X, hsub_add,
          mul_add, add_assoc, kStepOneStep_surrogate_eq n p k r rOff_i hε hγ hk hge Mhat X, ← hMtk]
        ring
      have h0 := key (Mhat (t + k))
      rw [sub_self, weightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_zero,
        add_zero] at h0
      linarith [key M]

/-- Equivalence between `P_{t,i}`-weighted Frobenius projection of the unconstrained `k`-step RLS
iterate `M̂_{t+k,i}` onto `𝒮` and constrained minimization of `regKStepRLSCost`
(`Equation (13)`). -/
theorem isWeightedFrobeniusProj_kStep_iff_isMinOn_regKStepRLSCost (n p : ℕ)
    (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 0 < k) {γ ε D : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) {Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ}
    (hinit : ∀ j : ℕ, j < k → Mhat (j + k) = 0)
    (hstep : ∀ t : ℕ, k ≤ t → Mhat (t + k) = kStepRLSUnconstrainedStep n p k r rOff_i γ ε t Mhat)
    (t : ℕ) (Mproj : Matrix (Fin n) (Fin (n * p)) ℝ) :
    IsWeightedFrobeniusProj (kStepGramMatrix n p k r rOff_i γ ε t)
        (predictorConstraintSet n p D) (Mhat (t + k)) Mproj ↔
      Mproj ∈ predictorConstraintSet n p D ∧
        ∀ M ∈ predictorConstraintSet n p D,
          regKStepRLSCost n p k r rOff_i γ ε t Mproj ≤ regKStepRLSCost n p k r rOff_i γ ε t M := by
  rw [isWeightedFrobeniusProj_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun M _ ↦ ?_
  rw [regKStepRLSCost_eq_add_weightedFrobeniusNormSq n p r rOff_i hk hε hγ hinit hstep t Mproj,
    regKStepRLSCost_eq_add_weightedFrobeniusNormSq n p r rOff_i hk hε hγ hinit hstep t M]
  constructor <;> intro h <;> linarith

/-! ### Residue-Class Decomposition and `k`-Step Dynamic Regret Bound (`Appendix B`) -/

/-- Decomposing `∑_{t=k}^T f(t)` into `k` independent residue-class streams `j = t % k < k`. -/
theorem sum_Icc_eq_sum_residue_classes {k : ℕ} (hk : 0 < k) (T : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc k T, f t =
      ∑ j ∈ Finset.range k, ∑ m ∈ Finset.range ((T - j) / k), f (j + (m + 1) * k) := by
  have hlinv : ∀ t : ℕ, k ≤ t → t % k + (t / k - 1 + 1) * k = t := fun t ht ↦ by
    have hdiv1 : 1 ≤ t / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    rw [Nat.sub_add_cancel hdiv1, mul_comm, Nat.mod_add_div]
  rw [← Finset.sum_sigma (Finset.range k) (fun j ↦ Finset.range ((T - j) / k))
    (fun p ↦ f (p.1 + (p.2 + 1) * k))]
  refine Finset.sum_nbij' (fun t ↦ (⟨t % k, t / k - 1⟩ : Σ _j : ℕ, ℕ))
    (fun p ↦ p.1 + (p.2 + 1) * k) ?_ ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_Icc] at ht
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
    dsimp only
    refine ⟨Nat.mod_lt t hk, ?_⟩
    have hdiv1 : 1 ≤ t / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    have ht_eq := hlinv t ht.1
    have hle_div : t / k - 1 + 1 ≤ (T - t % k) / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    omega
  · intro p hp; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_Icc]
    have hmul : (p.2 + 1) * k ≤ T - p.1 := (Nat.le_div_iff_mul_le hk).mp hp.2
    have h1k : 1 * k ≤ (p.2 + 1) * k := Nat.mul_le_mul_right k (by omega)
    omega
  · intro t ht; rw [Finset.mem_Icc] at ht; exact hlinv t ht.1
  · intro p hp; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
    have hmod : (p.1 + (p.2 + 1) * k) % k = p.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.1]
    have hdiv : (p.1 + (p.2 + 1) * k) / k - 1 = p.2 := by
      rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hp.1]; omega
    exact Sigma.ext hmod (heq_of_eq hdiv)
  · intro t ht; rw [Finset.mem_Icc] at ht; exact congrArg f (hlinv t ht.1).symm

/-- `k`-step-ahead path length `V^k_{T,i}` equals the sum of 1-step path lengths across the `k`
residue classes modulo `k`. -/
theorem kStepPathLength_eq_sum_residue_classes {n m k : ℕ} (hk : 0 < k)
    (Mseq : ℕ → Matrix (Fin n) (Fin m) ℝ) (T : ℕ) :
    kStepPathLength k Mseq T =
      ∑ j ∈ Finset.range k, ∑ m ∈ Finset.range ((T - j) / k - 1),
        frobeniusNorm (Mseq (j + (m + 2) * k) - Mseq (j + (m + 1) * k)) := by
  rw [kStepPathLength_def, sum_Icc_eq_sum_residue_classes hk (T - k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlen : (T - k - j) / k = (T - j) / k - 1 := by
    by_cases hkj : k ≤ T - j
    · have hsub : T - k - j = T - j - k := by omega
      rw [hsub, Nat.div_eq_sub_div hk hkj, Nat.add_sub_cancel]
    · have hkj' : T - j < k := Nat.lt_of_not_ge hkj
      have h1 : T - k - j = 0 := by omega
      have h2 : (T - j) / k = 0 := Nat.div_eq_of_lt hkj'
      rw [h1, h2, Nat.zero_div]
  rw [hlen]
  exact Finset.sum_congr rfl fun m _ ↦ by
    have hidx : j + (m + 1) * k + k = j + (m + 2) * k := by ring
    rw [hidx]

private lemma frobeniusNormSq_le_mul_spectralNorm_sq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNormSq A ≤ (n : ℝ) * spectralNorm A ^ 2 := by
  rw [frobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_one]
  calc ∑ i : Fin n, ∑ j : Fin m, A i j ^ 2
      ≤ ∑ _i : Fin n, spectralNorm A ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A i)
        have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin m, A i j ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [v, Real.norm_eq_abs, sq_abs]
        have hdot : (matMulVecEuc A v).ofLp i = ‖v‖ ^ 2 := by
          rw [hv_sq, matMulVecEuc_apply, Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [v, sq]
        have hle1 : ‖v‖ ^ 2 ≤ ‖matMulVecEuc A v‖ := by
          rw [← hdot]; exact le_trans (le_abs_self _) (PiLp.norm_apply_le (matMulVecEuc A v) i)
        have hle2 : ‖matMulVecEuc A v‖ ≤ spectralNorm A * ‖v‖ := norm_matMulVecEuc_le A v
        by_cases hv0 : ‖v‖ = 0
        · rw [← hv_sq, hv0]; simp [sq_nonneg]
        · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
          have hnorm_le : ‖v‖ ≤ spectralNorm A := by nlinarith
          rw [← hv_sq]; nlinarith [spectralNorm_nonneg A]
    _ = (n : ℝ) * spectralNorm A ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma frobeniusNormSq_sub_le_four_mul {n p : ℕ} {D : ℝ}
    {A B : Matrix (Fin n) (Fin (n * p)) ℝ}
    (hA : A ∈ predictorConstraintSet n p D) (hB : B ∈ predictorConstraintSet n p D) :
    frobeniusNormSq (A - B) ≤ 4 * (n : ℝ) * D ^ 2 := by
  rw [mem_predictorConstraintSet_iff] at hA hB
  have hspec : spectralNorm (A - B) ≤ 2 * D := by
    rw [spectralNorm_def] at hA hB ⊢
    have hmap : (Matrix.toEuclideanLin (A - B)).toContinuousLinearMap =
        (Matrix.toEuclideanLin A).toContinuousLinearMap -
          (Matrix.toEuclideanLin B).toContinuousLinearMap := by ext x; simp
    rw [hmap]; linarith [norm_sub_le (Matrix.toEuclideanLin A).toContinuousLinearMap
      (Matrix.toEuclideanLin B).toContinuousLinearMap]
  have h1 := frobeniusNormSq_le_mul_spectralNorm_sq (A - B)
  have h2 : spectralNorm (A - B) ^ 2 ≤ (2 * D) ^ 2 := by nlinarith [spectralNorm_nonneg (A - B)]
  calc frobeniusNormSq (A - B) ≤ (n : ℝ) * spectralNorm (A - B) ^ 2 := h1
    _ ≤ (n : ℝ) * (2 * D) ^ 2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
    _ = 4 * (n : ℝ) * D ^ 2 := by ring

private lemma frobeniusNorm_sub_le_two_sqrt_mul {n p : ℕ} {D : ℝ} (hD : 0 ≤ D)
    {A B : Matrix (Fin n) (Fin (n * p)) ℝ}
    (hA : A ∈ predictorConstraintSet n p D) (hB : B ∈ predictorConstraintSet n p D) :
    frobeniusNorm (A - B) ≤ 2 * Real.sqrt n * D := by
  have hsq : frobeniusNormSq (A - B) ≤ (2 * Real.sqrt n * D) ^ 2 := by
    calc frobeniusNormSq (A - B) ≤ 4 * (n : ℝ) * D ^ 2 := frobeniusNormSq_sub_le_four_mul hA hB
      _ = 4 * Real.sqrt n ^ 2 * D ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = (2 * Real.sqrt n * D) ^ 2 := by ring
  rw [frobeniusNorm_def, Matrix.colWeightedFrobeniusNorm_def, ← frobeniusNormSq_def]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma weightedFrobeniusNorm_le_sqrt_mul_frobeniusNorm {n m : ℕ}
    {P : Matrix (Fin m) (Fin m) ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ v : Fin m → ℝ, dotProduct v (P *ᵥ v) ≤ C * dotProduct v v)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    weightedFrobeniusNorm P A ≤ Real.sqrt C * frobeniusNorm A := by
  rw [weightedFrobeniusNorm_def, frobeniusNorm_def, Matrix.colWeightedFrobeniusNorm_def,
    Matrix.colWeightedFrobeniusNorm_def, ← Real.sqrt_mul hC0]
  exact Real.sqrt_le_sqrt (Matrix.colWeightedFrobeniusNormSq_le_of_quad_le hC A)

private lemma weightedFrobeniusNormSq_vecMulVec_inv {n m : ℕ}
    {P : Matrix (Fin m) (Fin m) ℝ} (hPsymm : P.IsSymm) (hPdet : IsUnit P.det)
    (d : Fin n → ℝ) (z : Fin m → ℝ) :
    weightedFrobeniusNormSq P (Matrix.vecMulVec d z * P⁻¹) =
      (∑ i : Fin n, d i ^ 2) * dotProduct z (P⁻¹ *ᵥ z) := by
  rw [weightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_def,
    Matrix.colWeightedFrobeniusInner_vecMulVec_inv hPsymm hPdet]
  have hmul : (Matrix.vecMulVec d z * P⁻¹).mulVec z = fun i ↦ d i * dotProduct z (P⁻¹ *ᵥ z) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ j : Fin m, (∑ k : Fin m, d i * z k * P⁻¹ k j) * z j
        = ∑ j : Fin m, ∑ k : Fin m, d i * (z k * (P⁻¹ k j * z j)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin m, ∑ j : Fin m, d i * (z k * (P⁻¹ k j * z j)) := Finset.sum_comm
      _ = d i * ∑ k : Fin m, z k * ∑ j : Fin m, P⁻¹ k j * z j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp only [hmul]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma rlsStream_oneStep_bound {n m : ℕ}
    {P Pnext : Matrix (Fin m) (Fin m) ℝ} (hPnext : Pnext.PosDef)
    {γ : ℝ} {x : Fin m → ℝ} (hPstep : Pnext = γ • P + Matrix.vecMulVec x x)
    (y : EuclideanSpace ℝ (Fin n)) (xEuc : EuclideanSpace ℝ (Fin m)) (hx : xEuc.ofLp = x)
    {S : Set (Matrix (Fin n) (Fin m) ℝ)} (hSconv : Convex ℝ S)
    {U Unext W : Matrix (Fin n) (Fin m) ℝ} (hW : W ∈ S)
    (hproj : IsWeightedFrobeniusProj Pnext S
      (U + Matrix.vecMulVec (y - matMulVecEuc U xEuc).ofLp x * Pnext⁻¹) Unext) :
    sqLoss y (matMulVecEuc U xEuc) - sqLoss y (matMulVecEuc W xEuc) ≤
      γ * weightedFrobeniusNormSq P (W - U) -
        weightedFrobeniusNormSq Pnext (W - Unext) +
        sqLoss y (matMulVecEuc U xEuc) * dotProduct x (Pnext⁻¹ *ᵥ x) := by
  have hPsymm : Pnext.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPnext.isHermitian
  have hPdet : IsUnit Pnext.det := isUnit_iff_ne_zero.mpr hPnext.det_pos.ne'
  rw [isWeightedFrobeniusProj_iff] at hproj
  simp_rw [weightedFrobeniusNormSq_def] at hproj
  have hpyth := Matrix.colWeightedFrobeniusNormSq_sub_le_of_isMinOn hPnext hSconv
    hproj.1 _ hproj.2 hW
  have hnonneg : 0 ≤ Pnext.colWeightedFrobeniusNormSq
      (Unext - (U + Matrix.vecMulVec (y - matMulVecEuc U xEuc).ofLp x * Pnext⁻¹)) :=
    Matrix.colWeightedFrobeniusNormSq_nonneg hPnext.posSemidef _
  set err := (y - matMulVecEuc U xEuc).ofLp
  set cerr := (y - matMulVecEuc W xEuc).ofLp
  set K := Matrix.vecMulVec err x * Pnext⁻¹
  have hdiff_coord : ∀ i : Fin n, ((W - U).mulVec x) i = err i - cerr i := fun i ↦ by
    have hvec : matMulVecEuc (W - U) xEuc =
        (y - matMulVecEuc U xEuc) - (y - matMulVecEuc W xEuc) := by
      rw [matMulVecEuc_sub_left]; abel
    simpa [matMulVecEuc_apply, hx, err, cerr] using
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hvec
  have hPnorm : weightedFrobeniusNormSq Pnext (W - U) =
      γ * weightedFrobeniusNormSq P (W - U) + ∑ i : Fin n, (err i - cerr i) ^ 2 := by
    rw [hPstep, weightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusNormSq_add_smul,
      Matrix.colWeightedFrobeniusNormSq_vecMulVec, weightedFrobeniusNormSq_def]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiff_coord i]
  have hinner : Matrix.colWeightedFrobeniusInner Pnext (W - U) K =
      ∑ i : Fin n, err i * (err i - cerr i) := by
    dsimp [K]; rw [Matrix.colWeightedFrobeniusInner_vecMulVec_inv hPsymm hPdet]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiff_coord i]
  have hKnorm : weightedFrobeniusNormSq Pnext K =
      sqLoss y (matMulVecEuc U xEuc) * dotProduct x (Pnext⁻¹ *ᵥ x) := by
    dsimp [K]
    rw [weightedFrobeniusNormSq_vecMulVec_inv hPsymm hPdet, sqLoss_def, EuclideanSpace.norm_sq_eq]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [err, Real.norm_eq_abs, sq_abs]
  have hlossU : sqLoss y (matMulVecEuc U xEuc) = ∑ i : Fin n, err i ^ 2 := by
    rw [sqLoss_def, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [err, Real.norm_eq_abs, sq_abs]
  have hlossW : sqLoss y (matMulVecEuc W xEuc) = ∑ i : Fin n, cerr i ^ 2 := by
    rw [sqLoss_def, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [cerr, Real.norm_eq_abs, sq_abs]
  have hsplit : W - (U + K) = (W - U) - K := by abel
  rw [hsplit] at hpyth
  have hpyth' : weightedFrobeniusNormSq Pnext (W - Unext) ≤
      weightedFrobeniusNormSq Pnext ((W - U) - K) := by
    rw [weightedFrobeniusNormSq_def, weightedFrobeniusNormSq_def]; linarith [hnonneg]
  rw [weightedFrobeniusNormSq_sub_rankOne hPsymm (W - U) K, hPnorm, hinner, hKnorm] at hpyth'
  have hsum_alg :
      (∑ i : Fin n, (err i - cerr i) ^ 2) - 2 * (∑ i : Fin n, err i * (err i - cerr i)) =
        ∑ i : Fin n, cerr i ^ 2 - ∑ i : Fin n, err i ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hlossU, hlossW, hsum_alg]

private lemma rlsStream_potential_bound {n p : ℕ} {γ ε D Dr : ℝ}
    (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hD : 0 ≤ D) (hDr : 0 < Dr)
    (x : ℕ → EuclideanSpace ℝ (Fin (n * p)))
    (hx_dot : ∀ m : ℕ, dotProduct (x m).ofLp (x m).ofLp ≤ (p : ℝ) * Dr ^ 2)
    (U W : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ)
    (hU : ∀ m : ℕ, U m ∈ predictorConstraintSet n p D)
    (hW : ∀ m : ℕ, W m ∈ predictorConstraintSet n p D) (L : ℕ) :
    (∑ m ∈ Finset.range L,
      (γ * weightedFrobeniusNormSq (Matrix.discountedGramSeq γ ε (fun s ↦ (x s).ofLp) m)
          (W m - U m) -
        weightedFrobeniusNormSq (Matrix.discountedGramSeq γ ε (fun s ↦ (x s).ofLp) (m + 1))
          (W m - U (m + 1)))) ≤
    4 * γ * ε * (n : ℝ) * D ^ 2 +
    4 * Real.sqrt n * D * (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) *
      (∑ m ∈ Finset.range (L - 1), frobeniusNorm (W (m + 1) - W m)) := by
  set P := Matrix.discountedGramSeq γ ε (fun s ↦ (x s).ofLp)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hB_pos : 0 ≤ ε + (p : ℝ) * Dr ^ 2 / (1 - γ) := by
    have : 0 ≤ (p : ℝ) * Dr ^ 2 / (1 - γ) := by positivity
    linarith
  cases L with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_sub, mul_zero, add_zero]
    positivity
  | succ L' =>
    have htel :
        (∑ m ∈ Finset.range (L' + 1),
          (γ * weightedFrobeniusNormSq (P m) (W m - U m) -
            weightedFrobeniusNormSq (P (m + 1)) (W m - U (m + 1)))) =
        γ * weightedFrobeniusNormSq (P 0) (W 0 - U 0) -
          weightedFrobeniusNormSq (P (L' + 1)) (W L' - U (L' + 1)) +
          ∑ m ∈ Finset.range L',
            (γ * weightedFrobeniusNormSq (P (m + 1)) (W (m + 1) - U (m + 1)) -
              weightedFrobeniusNormSq (P (m + 1)) (W m - U (m + 1))) := by
      induction L' with
      | zero => simp
      | succ k ih =>
        calc (∑ m ∈ Finset.range (k + 1 + 1),
                (γ * weightedFrobeniusNormSq (P m) (W m - U m) -
                  weightedFrobeniusNormSq (P (m + 1)) (W m - U (m + 1))))
            = (∑ m ∈ Finset.range (k + 1),
                (γ * weightedFrobeniusNormSq (P m) (W m - U m) -
                  weightedFrobeniusNormSq (P (m + 1)) (W m - U (m + 1)))) +
              (γ * weightedFrobeniusNormSq (P (k + 1)) (W (k + 1) - U (k + 1)) -
                weightedFrobeniusNormSq (P (k + 1 + 1)) (W (k + 1) - U (k + 1 + 1))) :=
              Finset.sum_range_succ _ (k + 1)
          _ = γ * weightedFrobeniusNormSq (P 0) (W 0 - U 0) -
                weightedFrobeniusNormSq (P (k + 1 + 1)) (W (k + 1) - U (k + 1 + 1)) +
                ((∑ m ∈ Finset.range k,
                    (γ * weightedFrobeniusNormSq (P (m + 1)) (W (m + 1) - U (m + 1)) -
                      weightedFrobeniusNormSq (P (m + 1)) (W m - U (m + 1)))) +
                  (γ * weightedFrobeniusNormSq (P (k + 1)) (W (k + 1) - U (k + 1)) -
                    weightedFrobeniusNormSq (P (k + 1)) (W k - U (k + 1)))) := by
              rw [ih]; ring
          _ = _ := by rw [← Finset.sum_range_succ]
    have hinit_le : γ * weightedFrobeniusNormSq (P 0) (W 0 - U 0) ≤
        4 * γ * ε * (n : ℝ) * D ^ 2 := by
      have hP0 : weightedFrobeniusNormSq (P 0) (W 0 - U 0) = ε * frobeniusNormSq (W 0 - U 0) := by
        dsimp [P]; rw [Matrix.discountedGramSeq_zero, weightedFrobeniusNormSq_smul_one]
      have hfn3 := frobeniusNormSq_sub_le_four_mul (hW 0) (hU 0)
      rw [hP0]; nlinarith [mul_pos hγ0 hε]
    have hlast_nonneg : 0 ≤ weightedFrobeniusNormSq (P (L' + 1)) (W L' - U (L' + 1)) := by
      rw [weightedFrobeniusNormSq_def]
      exact Matrix.colWeightedFrobeniusNormSq_nonneg
        (Matrix.discountedGramSeq_posDef hε hγ0 _ (L' + 1)).posSemidef _
    have hdrift :
        (∑ m ∈ Finset.range L',
          (γ * weightedFrobeniusNormSq (P (m + 1)) (W (m + 1) - U (m + 1)) -
            weightedFrobeniusNormSq (P (m + 1)) (W m - U (m + 1)))) ≤
        4 * Real.sqrt n * D * (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) *
          (∑ m ∈ Finset.range L', frobeniusNorm (W (m + 1) - W m)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
      set Pm1 := P (m + 1)
      have hPm1 : Pm1.PosDef := Matrix.discountedGramSeq_posDef hε hγ0 _ (m + 1)
      have hPsymm1 : Pm1.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPm1.isHermitian
      set B := W (m + 1) - U (m + 1)
      set A := W m - U (m + 1)
      have hγ_drop : γ * weightedFrobeniusNormSq Pm1 B ≤ weightedFrobeniusNormSq Pm1 B := by
        have hB0 : 0 ≤ weightedFrobeniusNormSq Pm1 B := by
          rw [weightedFrobeniusNormSq_def]
          exact Matrix.colWeightedFrobeniusNormSq_nonneg hPm1.posSemidef B
        nlinarith
      have hdiff_id := weightedFrobeniusNormSq_sub_eq_inner hPsymm1 B A
      have hcs := le_trans (le_abs_self _)
        (Matrix.colWeightedFrobeniusInner_le_cauchySchwarz hPm1.posSemidef (B + A) (B - A))
      have hquad1 := Matrix.discountedGramSeq_quad_le (B := Real.sqrt ((p : ℝ) * Dr ^ 2))
        hε hγ0.le hγ1 (fun s _ ↦ by rw [Real.sq_sqrt (by positivity)]; exact hx_dot s) (t := m + 1)
      rw [Real.sq_sqrt (by positivity)] at hquad1
      have hwB := weightedFrobeniusNorm_le_sqrt_mul_frobeniusNorm hB_pos hquad1 (B + A)
      have hwD := weightedFrobeniusNorm_le_sqrt_mul_frobeniusNorm hB_pos hquad1 (B - A)
      have hBA_frob : frobeniusNorm (B + A) ≤ 4 * Real.sqrt n * D := by
        have htri : frobeniusNorm (B + A) ≤ frobeniusNorm B + frobeniusNorm A := by
          rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusNorm_def]
          exact Matrix.colWeightedFrobeniusNorm_add_le_of_posSemidef Matrix.PosSemidef.one B A
        linarith [frobeniusNorm_sub_le_two_sqrt_mul hD (hW (m + 1)) (hU (m + 1)),
          frobeniusNorm_sub_le_two_sqrt_mul hD (hW m) (hU (m + 1))]
      have hBA_eq : B - A = W (m + 1) - W m := by dsimp [B, A]; abel
      rw [hBA_eq] at hdiff_id hwD hcs
      have hprod : Pm1.colWeightedFrobeniusNorm (B + A) *
          Pm1.colWeightedFrobeniusNorm (W (m + 1) - W m) ≤
          (Real.sqrt (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) * (4 * Real.sqrt n * D)) *
            (Real.sqrt (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) *
              frobeniusNorm (W (m + 1) - W m)) := by
        rw [← weightedFrobeniusNorm_def, ← weightedFrobeniusNorm_def]
        exact mul_le_mul (le_trans hwB (mul_le_mul_of_nonneg_left hBA_frob (Real.sqrt_nonneg _)))
          hwD (by rw [weightedFrobeniusNorm_def]; exact Matrix.colWeightedFrobeniusNorm_nonneg _ _)
          (by positivity)
      have hsq_rt :
          (Real.sqrt (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) * (4 * Real.sqrt n * D)) *
            (Real.sqrt (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) *
              frobeniusNorm (W (m + 1) - W m)) =
          4 * Real.sqrt n * D * (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) *
            frobeniusNorm (W (m + 1) - W m) := by
        calc _ = (Real.sqrt (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) ^ 2) *
                (4 * Real.sqrt n * D * frobeniusNorm (W (m + 1) - W m)) := by ring
          _ = 4 * Real.sqrt n * D * (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) *
                frobeniusNorm (W (m + 1) - W m) := by rw [Real.sq_sqrt hB_pos]; ring
      change γ * weightedFrobeniusNormSq Pm1 B - weightedFrobeniusNormSq Pm1 A ≤ _
      linarith
    simp only [Nat.add_sub_cancel]; linarith

private lemma rlsStream_elliptic_bound {n p : ℕ} {γ ε D Dr : ℝ}
    (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hDr : 0 < Dr)
    (x : ℕ → EuclideanSpace ℝ (Fin (n * p))) (y : ℕ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ m : ℕ, ‖x m‖ ^ 2 ≤ (p : ℝ) * Dr ^ 2)
    (hx_dot : ∀ m : ℕ, dotProduct (x m).ofLp (x m).ofLp ≤ (p : ℝ) * Dr ^ 2)
    (hy : ∀ m : ℕ, ‖y m‖ ≤ Dr) (U : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ)
    (hU : ∀ m : ℕ, U m ∈ predictorConstraintSet n p D) (L : ℕ) :
    (∑ m ∈ Finset.range L,
      sqLoss (y m) (matMulVecEuc (U m) (x m)) *
        dotProduct (x m).ofLp
          ((Matrix.discountedGramSeq γ ε (fun s ↦ (x s).ofLp) (m + 1))⁻¹ *ᵥ (x m).ofLp)) ≤
    2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) * ((n * p : ℕ) : ℝ) *
      (Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) + ((1 - γ) / γ) * (L : ℝ)) := by
  set P := Matrix.discountedGramSeq γ ε (fun s ↦ (x s).ofLp)
  have hloss_le : ∀ m : ℕ,
      sqLoss (y m) (matMulVecEuc (U m) (x m)) ≤ 2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) := by
    intro m
    have hy_sq : ‖y m‖ ^ 2 ≤ Dr ^ 2 := by nlinarith [hy m, norm_nonneg (y m)]
    have hUm : spectralNorm (U m) ≤ D := (mem_predictorConstraintSet_iff).mp (hU m)
    have hUx_le : ‖matMulVecEuc (U m) (x m)‖ ≤ D * ‖x m‖ :=
      le_trans (norm_matMulVecEuc_le (U m) (x m))
        (mul_le_mul_of_nonneg_right hUm (norm_nonneg _))
    have hUx_sq : ‖matMulVecEuc (U m) (x m)‖ ^ 2 ≤ (p : ℝ) * D ^ 2 * Dr ^ 2 := by
      have h1 : ‖matMulVecEuc (U m) (x m)‖ ^ 2 ≤ (D * ‖x m‖) ^ 2 := by
        nlinarith [norm_nonneg (matMulVecEuc (U m) (x m)), norm_nonneg (x m)]
      calc ‖matMulVecEuc (U m) (x m)‖ ^ 2 ≤ D ^ 2 * ‖x m‖ ^ 2 := by
            linarith [show (D * ‖x m‖) ^ 2 = D ^ 2 * ‖x m‖ ^ 2 by ring]
        _ ≤ D ^ 2 * ((p : ℝ) * Dr ^ 2) := mul_le_mul_of_nonneg_left (hx m) (sq_nonneg D)
        _ = (p : ℝ) * D ^ 2 * Dr ^ 2 := by ring
    have h1 : ‖y m - matMulVecEuc (U m) (x m)‖ ≤ ‖y m‖ + ‖matMulVecEuc (U m) (x m)‖ :=
      norm_sub_le _ _
    have h2 : ‖y m - matMulVecEuc (U m) (x m)‖ ^ 2 ≤
        (‖y m‖ + ‖matMulVecEuc (U m) (x m)‖) ^ 2 := by
      nlinarith [norm_nonneg (y m - matMulVecEuc (U m) (x m)),
        norm_nonneg (y m), norm_nonneg (matMulVecEuc (U m) (x m))]
    rw [sqLoss_def]; nlinarith [sq_nonneg (‖y m‖ - ‖matMulVecEuc (U m) (x m)‖)]
  have hlev_nonneg : ∀ m : ℕ, 0 ≤ dotProduct (x m).ofLp ((P (m + 1))⁻¹ *ᵥ (x m).ofLp) := by
    intro m
    have hPm1 : (P (m + 1)).PosDef := Matrix.discountedGramSeq_posDef hε hγ0 _ (m + 1)
    have hdet1 : IsUnit (P (m + 1)).det := isUnit_iff_ne_zero.mpr hPm1.det_pos.ne'
    have hz : P (m + 1) *ᵥ ((P (m + 1))⁻¹ *ᵥ (x m).ofLp) = (x m).ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet1, Matrix.one_mulVec]
    have hsym : dotProduct (x m).ofLp ((P (m + 1))⁻¹ *ᵥ (x m).ofLp) =
        dotProduct ((P (m + 1))⁻¹ *ᵥ (x m).ofLp)
          (P (m + 1) *ᵥ ((P (m + 1))⁻¹ *ᵥ (x m).ofLp)) := by
      calc dotProduct (x m).ofLp ((P (m + 1))⁻¹ *ᵥ (x m).ofLp)
          = dotProduct (P (m + 1) *ᵥ ((P (m + 1))⁻¹ *ᵥ (x m).ofLp))
              ((P (m + 1))⁻¹ *ᵥ (x m).ofLp) := by rw [hz]
        _ = _ := dotProduct_comm _ _
    rw [hsym]
    simpa only [star_trivial] using
      hPm1.posSemidef.dotProduct_mulVec_nonneg ((P (m + 1))⁻¹ *ᵥ (x m).ofLp)
  have hpot_el := Matrix.elliptic_potential_discountedGramSeq_le (n := Fin (n * p))
    (B := Real.sqrt ((p : ℝ) * Dr ^ 2)) hε hγ0 hγ1
    (fun s _ ↦ by rw [Real.sq_sqrt (by positivity)]; exact hx_dot s) (T := L)
  simp only [Fintype.card_fin] at hpot_el; rw [Real.sq_sqrt (by positivity)] at hpot_el
  have hlog_inv : -Real.log γ ≤ (1 - γ) / γ := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hγ0); rw [Real.log_inv] at h1
    have h2 : γ⁻¹ - 1 = (1 - γ) / γ := by field_simp [hγ0.ne']
    linarith
  have hmul_log : -((n * p : ℕ) : ℝ) * (L : ℝ) * Real.log γ ≤
      ((n * p : ℕ) : ℝ) * (((1 - γ) / γ) * (L : ℝ)) := by
    have hcalc : -((n * p : ℕ) : ℝ) * (L : ℝ) * Real.log γ =
        (((n * p : ℕ) : ℝ) * (L : ℝ)) * (-Real.log γ) := by ring
    rw [hcalc]; nlinarith [show (0 : ℝ) ≤ ((n * p : ℕ) : ℝ) * (L : ℝ) by positivity]
  calc ∑ m ∈ Finset.range L,
        sqLoss (y m) (matMulVecEuc (U m) (x m)) *
          dotProduct (x m).ofLp ((P (m + 1))⁻¹ *ᵥ (x m).ofLp)
      ≤ ∑ m ∈ Finset.range L,
          (2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2)) *
            dotProduct (x m).ofLp ((P (m + 1))⁻¹ *ᵥ (x m).ofLp) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hloss_le m) (hlev_nonneg m)
    _ = (2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2)) *
          ∑ m ∈ Finset.range L, dotProduct (x m).ofLp ((P (m + 1))⁻¹ *ᵥ (x m).ofLp) :=
        (Finset.mul_sum ..).symm
    _ ≤ (2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2)) *
          (((n * p : ℕ) : ℝ) *
            (Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) + ((1 - γ) / γ) * (L : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) * ((n * p : ℕ) : ℝ) *
          (Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) + ((1 - γ) / γ) * (L : ℝ)) := by ring

private lemma rlsStream_regret_bound {n p : ℕ} {γ ε D Dr : ℝ}
    (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hD : 0 ≤ D) (hDr : 0 < Dr)
    (x : ℕ → EuclideanSpace ℝ (Fin (n * p))) (y : ℕ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ m : ℕ, ‖x m‖ ^ 2 ≤ (p : ℝ) * Dr ^ 2) (hy : ∀ m : ℕ, ‖y m‖ ≤ Dr)
    (U W : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ)
    (hU : ∀ m : ℕ, U m ∈ predictorConstraintSet n p D)
    (hW : ∀ m : ℕ, W m ∈ predictorConstraintSet n p D)
    (hproj : ∀ m : ℕ, IsWeightedFrobeniusProj
      (Matrix.discountedGramSeq γ ε (fun s ↦ (x s).ofLp) (m + 1))
      (predictorConstraintSet n p D)
      (U m + Matrix.vecMulVec (y m - matMulVecEuc (U m) (x m)).ofLp (x m).ofLp *
        (Matrix.discountedGramSeq γ ε (fun s ↦ (x s).ofLp) (m + 1))⁻¹)
      (U (m + 1))) (L : ℕ) :
    ∑ m ∈ Finset.range L, sqLoss (y m) (matMulVecEuc (U m) (x m)) -
      ∑ m ∈ Finset.range L, sqLoss (y m) (matMulVecEuc (W m) (x m)) ≤
    4 * γ * ε * (n : ℝ) * D ^ 2 +
    4 * Real.sqrt n * D * (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) *
      (∑ m ∈ Finset.range (L - 1), frobeniusNorm (W (m + 1) - W m)) +
    2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) * ((n * p : ℕ) : ℝ) *
      (Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) + ((1 - γ) / γ) * (L : ℝ)) := by
  have hx_dot : ∀ m : ℕ, dotProduct (x m).ofLp (x m).ofLp ≤ (p : ℝ) * Dr ^ 2 := fun m ↦ by
    have hdot : dotProduct (x m).ofLp (x m).ofLp = ‖x m‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hdot]; exact hx m
  have hsum1 :
      ∑ m ∈ Finset.range L, sqLoss (y m) (matMulVecEuc (U m) (x m)) -
        ∑ m ∈ Finset.range L, sqLoss (y m) (matMulVecEuc (W m) (x m)) ≤
      (∑ m ∈ Finset.range L,
        (γ * weightedFrobeniusNormSq (Matrix.discountedGramSeq γ ε (fun s ↦ (x s).ofLp) m)
            (W m - U m) -
          weightedFrobeniusNormSq (Matrix.discountedGramSeq γ ε (fun s ↦ (x s).ofLp) (m + 1))
            (W m - U (m + 1)))) +
      ∑ m ∈ Finset.range L,
        sqLoss (y m) (matMulVecEuc (U m) (x m)) *
          dotProduct (x m).ofLp
            ((Matrix.discountedGramSeq γ ε (fun s ↦ (x s).ofLp) (m + 1))⁻¹ *ᵥ (x m).ofLp) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ ↦
      rlsStream_oneStep_bound (Matrix.discountedGramSeq_posDef hε hγ0 _ (m + 1))
        (Matrix.discountedGramSeq_succ γ ε _ m) (y m) (x m) rfl
        (convex_predictorConstraintSet n p D) (hW m) (hproj m)
  linarith [rlsStream_potential_bound hε hγ0 hγ1 hD hDr x hx_dot U W hU hW L,
    rlsStream_elliptic_bound hε hγ0 hγ1 hDr x y hx hx_dot hy U hU L]

/-- **`k`-step-ahead delayed-feedback dynamic regret bound (`Appendix B`)**:
partitioning `t ∈ Finset.Icc k T` into `k` independent residue classes modulo `k` yields the
`𝒪(k log T + √(k T V^k_{T,i}))` dynamic regret structure in terms of `V^k_{T,i}`. -/
theorem kStepRLS_dynamic_regret_bound (n p k : ℕ) (r rOff_i : ℤ → EuclideanSpace ℝ (Fin n))
    {γ ε D Dr VT : ℝ} (hk : 0 < k) (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hD : 0 ≤ D) (hDr : 0 < Dr) (hres : ∀ t : ℤ, ‖r t - rOff_i t‖ ≤ Dr)
    {Mhat : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ}
    (hMhat : IsKStepRLSIterateSeq n p k r rOff_i γ ε D Mhat)
    {Mseq : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ} (T : ℕ)
    (hMseq_mem : ∀ t ∈ Finset.Icc k T, Mseq t ∈ predictorConstraintSet n p D)
    (hVT : kStepPathLength k Mseq T ≤ VT) :
    ∑ t ∈ Finset.Icc k T,
        sqLoss (r (t : ℤ)) (kStepRLSResidualPred n p k r rOff_i Mhat t + rOff_i (t : ℤ)) -
      ∑ t ∈ Finset.Icc k T,
        sqLoss (r (t : ℤ))
          (matMulVecEuc (Mseq t) (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ)) +
            rOff_i (t : ℤ)) ≤
      4 * γ * ε * (k : ℝ) * (n : ℝ) * D ^ 2 +
      4 * Real.sqrt n * D * (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) * VT +
      2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) * ((n * p : ℕ) : ℝ) *
        ((k : ℝ) * Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) +
          ((1 - γ) / γ) * (T : ℝ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hB_pos : 0 ≤ ε + (p : ℝ) * Dr ^ 2 / (1 - γ) := by
    have : 0 ≤ (p : ℝ) * Dr ^ 2 / (1 - γ) := by positivity
    linarith
  have hreg_sq : ∀ s : ℤ, ‖residualRegressor n p r rOff_i s‖ ^ 2 ≤ (p : ℝ) * Dr ^ 2 := fun s ↦ by
    rw [residualRegressor_def]
    exact norm_sq_stackPast_le n p hDr.le s fun a ↦ by rw [residualError_def]; exact hres _
  have hres_norm : ∀ s : ℤ, ‖residualError r rOff_i s‖ ≤ Dr := fun s ↦ by
    rw [residualError_def]; exact hres s
  have hU_mem : ∀ j : ℕ, j < k → ∀ m : ℕ,
      Mhat (j + (m + 1) * k) ∈ predictorConstraintSet n p D := by
    intro j hj m; rcases isKStepRLSIterateSeq_iff.mp hMhat with ⟨hinit, hstep⟩
    cases m with
    | zero => simpa using hinit j hj
    | succ m' =>
      have hge : k ≤ j + (m' + 1) * k := by
        have : 1 * k ≤ (m' + 1) * k := Nat.mul_le_mul_right k (by omega)
        omega
      have hidx : j + (m' + 1) * k + k = j + (m' + 1 + 1) * k := by ring
      rw [← hidx]; exact (isWeightedFrobeniusProj_iff.mp (hstep (j + (m' + 1) * k) hge)).1
  have hloss_eq : ∀ (M : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ) (t : ℕ),
      sqLoss (r (t : ℤ))
        (matMulVecEuc (M t) (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ)) + rOff_i (t : ℤ)) =
      sqLoss (residualError r rOff_i (t : ℤ))
        (matMulVecEuc (M t) (residualRegressor n p r rOff_i ((t - k : ℕ) : ℤ))) := by
    intro M t; rw [sqLoss_def, sqLoss_def, residualError_def]; congr 1; abel
  simp_rw [kStepRLSResidualPred_def, hloss_eq]
  rw [sum_Icc_eq_sum_residue_classes hk T, sum_Icc_eq_sum_residue_classes hk T,
    ← Finset.sum_sub_distrib]
  have hclass_le : ∀ j ∈ Finset.range k,
      (∑ m ∈ Finset.range ((T - j) / k),
        sqLoss (residualError r rOff_i ((j + (m + 1) * k : ℕ) : ℤ))
          (matMulVecEuc (Mhat (j + (m + 1) * k))
            (residualRegressor n p r rOff_i ((j + (m + 1) * k - k : ℕ) : ℤ)))) -
      (∑ m ∈ Finset.range ((T - j) / k),
        sqLoss (residualError r rOff_i ((j + (m + 1) * k : ℕ) : ℤ))
          (matMulVecEuc (Mseq (j + (m + 1) * k))
            (residualRegressor n p r rOff_i ((j + (m + 1) * k - k : ℕ) : ℤ)))) ≤
      4 * γ * ε * (n : ℝ) * D ^ 2 +
      4 * Real.sqrt n * D * (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) *
        (∑ m ∈ Finset.range ((T - j) / k - 1),
          frobeniusNorm (Mseq (j + (m + 2) * k) - Mseq (j + (m + 1) * k))) +
      2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) * ((n * p : ℕ) : ℝ) *
        (Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) +
          ((1 - γ) / γ) * (((T - j) / k : ℕ) : ℝ)) := by
    intro j hj; rw [Finset.mem_range] at hj
    have hsub_idx : ∀ m : ℕ, j + (m + 1) * k - k = j + m * k := fun m ↦ by
      have : j + (m + 1) * k = j + m * k + k := by ring
      omega
    simp_rw [hsub_idx]
    let Wj : ℕ → Matrix (Fin n) (Fin (n * p)) ℝ := fun m ↦
      if j + (m + 1) * k ≤ T then Mseq (j + (m + 1) * k) else 0
    have hWj_eq : ∀ m ∈ Finset.range ((T - j) / k), Wj m = Mseq (j + (m + 1) * k) := by
      intro m hm; rw [Finset.mem_range] at hm
      have hmul : (m + 1) * k ≤ T - j := (Nat.le_div_iff_mul_le hk).mp (by omega)
      have hpos : 1 ≤ (m + 1) * k := Nat.mul_pos (by omega) hk
      simp [Wj, show j + (m + 1) * k ≤ T by omega]
    have hWj_mem : ∀ m : ℕ, Wj m ∈ predictorConstraintSet n p D := by
      intro m; dsimp [Wj]; split_ifs with hle
      · refine hMseq_mem _ (Finset.mem_Icc.mpr ⟨?_, hle⟩)
        have : 1 * k ≤ (m + 1) * k := Nat.mul_le_mul_right k (by omega)
        omega
      · exact zero_mem_predictorConstraintSet n p hD
    have hsum_W :
        (∑ m ∈ Finset.range ((T - j) / k),
          sqLoss (residualError r rOff_i ((j + (m + 1) * k : ℕ) : ℤ))
            (matMulVecEuc (Mseq (j + (m + 1) * k))
              (residualRegressor n p r rOff_i ((j + m * k : ℕ) : ℤ)))) =
        ∑ m ∈ Finset.range ((T - j) / k),
          sqLoss (residualError r rOff_i ((j + (m + 1) * k : ℕ) : ℤ))
            (matMulVecEuc (Wj m) (residualRegressor n p r rOff_i ((j + m * k : ℕ) : ℤ))) :=
      Finset.sum_congr rfl fun m hm ↦ by rw [hWj_eq m hm]
    have hpath_W :
        (∑ m ∈ Finset.range ((T - j) / k - 1), frobeniusNorm (Wj (m + 1) - Wj m)) =
        ∑ m ∈ Finset.range ((T - j) / k - 1),
          frobeniusNorm (Mseq (j + (m + 2) * k) - Mseq (j + (m + 1) * k)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [hWj_eq (m + 1) (Finset.mem_range.mpr (by omega)),
        hWj_eq m (Finset.mem_range.mpr (by omega))]
    rw [hsum_W, ← hpath_W]
    refine rlsStream_regret_bound hε hγ0 hγ1 hD hDr
      (fun m ↦ residualRegressor n p r rOff_i ((j + m * k : ℕ) : ℤ))
      (fun m ↦ residualError r rOff_i ((j + (m + 1) * k : ℕ) : ℤ))
      (fun m ↦ hreg_sq _) (fun m ↦ hres_norm _)
      (fun m ↦ Mhat (j + (m + 1) * k)) Wj (hU_mem j hj) hWj_mem (fun m ↦ ?_) ((T - j) / k)
    have hge : k ≤ j + (m + 1) * k := by
      have : 1 * k ≤ (m + 1) * k := Nat.mul_le_mul_right k (by omega)
      omega
    have hproj_m := (isKStepRLSIterateSeq_iff.mp hMhat).2 (j + (m + 1) * k) hge
    have hgram_eq : kStepGramMatrix n p k r rOff_i γ ε (j + (m + 1) * k) =
        Matrix.discountedGramSeq γ ε
          (fun s ↦ (residualRegressor n p r rOff_i ((j + s * k : ℕ) : ℤ)).ofLp) (m + 1) := by
      rw [kStepGramMatrix_def, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj,
        Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hstep_eq :
        kStepRLSUnconstrainedStep n p k r rOff_i γ ε (j + (m + 1) * k) Mhat =
        Mhat (j + (m + 1) * k) +
          Matrix.vecMulVec
            (residualError r rOff_i ((j + (m + 1) * k : ℕ) : ℤ) -
              matMulVecEuc (Mhat (j + (m + 1) * k))
                (residualRegressor n p r rOff_i ((j + m * k : ℕ) : ℤ))).ofLp
            (residualRegressor n p r rOff_i ((j + m * k : ℕ) : ℤ)).ofLp *
            (Matrix.discountedGramSeq γ ε
              (fun s ↦ (residualRegressor n p r rOff_i ((j + s * k : ℕ) : ℤ)).ofLp)
              (m + 1))⁻¹ := by
      rw [kStepRLSUnconstrainedStep_def, hsub_idx m, hgram_eq]
    have hnext_idx : j + (m + 1) * k + k = j + (m + 1 + 1) * k := by ring
    rw [hgram_eq, hstep_eq, hnext_idx] at hproj_m
    exact hproj_m
  have hsum_L : ∑ j ∈ Finset.range k, (((T - j) / k : ℕ) : ℝ) ≤ (T : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hmul_le :
        (k : ℝ) * ∑ j ∈ Finset.range k, (((T - j) / k : ℕ) : ℝ) ≤ (k : ℝ) * (T : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range k, (k : ℝ) * (((T - j) / k : ℕ) : ℝ)
          ≤ ∑ _j ∈ Finset.range k, (T : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            exact_mod_cast le_trans (Nat.mul_div_le (T - j) k) (Nat.sub_le T j)
        _ = (k : ℝ) * (T : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_left hmul_le hk_pos
  have hpath_sum :
      ∑ j ∈ Finset.range k, ∑ m ∈ Finset.range ((T - j) / k - 1),
        frobeniusNorm (Mseq (j + (m + 2) * k) - Mseq (j + (m + 1) * k)) ≤ VT := by
    rw [← kStepPathLength_eq_sum_residue_classes hk Mseq T]; exact hVT
  have h1 : 4 * Real.sqrt n * D * (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) *
      (∑ j ∈ Finset.range k, ∑ m ∈ Finset.range ((T - j) / k - 1),
        frobeniusNorm (Mseq (j + (m + 2) * k) - Mseq (j + (m + 1) * k))) ≤
      4 * Real.sqrt n * D * (ε + (p : ℝ) * Dr ^ 2 / (1 - γ)) * VT :=
    mul_le_mul_of_nonneg_left hpath_sum (by positivity)
  have h2 : 2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) * ((n * p : ℕ) : ℝ) *
      ((k : ℝ) * Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) +
        ((1 - γ) / γ) * ∑ j ∈ Finset.range k, (((T - j) / k : ℕ) : ℝ)) ≤
      2 * (Dr ^ 2 + (p : ℝ) * D ^ 2 * Dr ^ 2) * ((n * p : ℕ) : ℝ) *
        ((k : ℝ) * Real.log (1 + (p : ℝ) * Dr ^ 2 / (ε * (1 - γ))) +
          ((1 - γ) / γ) * (T : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hγ_ratio : 0 ≤ (1 - γ) / γ := div_nonneg h1γ.le hγ0.le
    nlinarith
  have hsum_all := Finset.sum_le_sum hclass_le
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum_all
  linarith

end Papers.arxiv_2409_04069

end
