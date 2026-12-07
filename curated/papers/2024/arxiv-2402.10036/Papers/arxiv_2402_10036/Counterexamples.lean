module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Tsiamis, Aren Karapetyan,
   Yueshan Li, Efe C. Balta, John Lygeros, "Predictive Linear Online Tracking for Unknown
   Targets", arXiv:2402.10036 (v1), https://arxiv.org/abs/2402.10036. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10036.Autoregressive
public import Papers.arxiv_2402_10036.LQTProperties
public import Papers.arxiv_2402_10036.PredictionRegret

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Counterexamples for Source Discrepancies (`arXiv:2402.10036v1`)

Genuine-carrier counterexamples on canonical `Matrix` / `Fin` types under all standing and local
assumptions of `arXiv:2402.10036v1` (proved under standard Lean axioms), witnessing every item in
`README.md#formalization-notes`: Prop. B.1 (`counterexample_propRho_not_pos`), App. B.2
(`counterexample_disturbedLQR_converse_sign`), Lem. 4.4 (`counterexample_pdl_sign_and_truncation`),
Lem. D.2 (`counterexample_lemmaD2_sqrt_p`), Thm. D.1 at $T=0$ (`counterexample_thmD1_T_zero`),
Thm. 4.5 (`counterexample_thm45_beta4_unnormalized`), Lem. C.3 / Thm. 4.1
(`counterexample_perturbation_without_max_one`, `counterexample_lemmaC3_proof_missing_j1`), and
Cor. 4.2 (`counterexample_corollary_forgetting_nonpositive`,
`counterexample_corollary_forgetting_neg`, `counterexample_corollary_min_vs_max`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10036

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 1. Shared Canonical Matrix & Scalar RLS Helpers -/

section Helpers

private def eyeAR (n : Type*) [DecidableEq n] : Matrix n (Fin 1 × n) ℝ :=
  Matrix.of fun i j ↦ if i = j.2 then 1 else 0

@[simp] private lemma eyeAR_apply {n : Type*} [DecidableEq n] (i : n) (j : Fin 1 × n) :
    eyeAR n i j = if i = j.2 then 1 else 0 := rfl

private lemma eyeAR_mulVec {n : Type*} [Fintype n] [DecidableEq n] (x : Fin 1 × n → ℝ) (i : n) :
    (eyeAR n *ᵥ x) i = x (0, i) := by simp [mulVec, dotProduct, Fintype.sum_prod_type]

private lemma smul_eyeAR_opNorm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (c : ℝ) :
    ‖c • eyeAR n‖ = |c| := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg c) (norm_nonneg x))).mp ?_
    rw [mul_pow, sq_abs, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hx : (toEuclideanLin (c • eyeAR n) x).ofLp = (c • eyeAR n) *ᵥ x.ofLp := rfl
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', hx,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, eyeAR_mulVec, Real.norm_eq_abs, sq_abs,
      mul_pow, ← Finset.mul_sum, Fintype.sum_prod_type, Fin.sum_univ_one]; exact le_rfl
  · obtain ⟨i₀⟩ := ‹Nonempty n›
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm (c • eyeAR n) i₀ (0, i₀)

private lemma smul_eyeAR_mem_boundedOpBall_iff {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {c M : ℝ} : c • eyeAR n ∈ boundedOpBall M ↔ |c| ≤ M := by
  rw [mem_boundedOpBall_iff, smul_eyeAR_opNorm]

private lemma smul_eyeAR_frobNorm {n : Type*} [Fintype n] [DecidableEq n] (c : ℝ) :
    frobNorm (c • eyeAR n) = |c| * Real.sqrt (Fintype.card n : ℝ) := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg _))).mp ?_
  rw [frobNorm_sq_eq_sum, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp [Matrix.smul_apply, smul_eq_mul, eyeAR_apply, Fintype.sum_prod_type, mul_comm]

private lemma weightedFrobNormSq_smul_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : ℝ) (A : Matrix α β ℝ) :
    weightedFrobNormSq (p • (1 : Matrix β β ℝ)) A = p * frobNorm A ^ 2 := by
  rw [weightedFrobNormSq_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul, frobNorm_sq]

private lemma weightedFrobProj_smul_one_eq_self {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {p M : ℝ} (hp : 0 < p) {Y : Matrix α β ℝ} (hY : Y ∈ boundedOpBall M) :
    weightedFrobProj (p • (1 : Matrix β β ℝ)) (boundedOpBall M) Y = Y := by
  have hle := weightedFrobNorm_weightedFrobProj_sub_le (Matrix.PosDef.one.smul hp) hY Y
  simp only [sub_self, weightedFrobNorm_def, ← weightedFrobNormSq_def, weightedFrobNormSq_smul_one,
    frobNorm_zero, zero_pow two_ne_zero, mul_zero, Real.sqrt_zero] at hle
  have h0 := (Real.sqrt_eq_zero (by positivity)).mp (le_antisymm hle (Real.sqrt_nonneg _))
  have hsq := (mul_eq_zero.mp h0).resolve_left hp.ne'
  rw [frobNorm_sq_eq_sum] at hsq
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsq
  ext i j; exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ sq_nonneg _)).mp (hsum i (Finset.mem_univ i)) j (Finset.mem_univ j)))

private lemma arStateMatrix_smul_eyeAR {n : Type*} [DecidableEq n] (c : ℝ) :
    arStateMatrix (c • eyeAR n) = c • (1 : Matrix (Fin 1 × n) (Fin 1 × n) ℝ) := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; fin_cases j₁; fin_cases j₂; simp [arStateMatrix_apply, Matrix.one_apply]

private lemma multiStepMatrix_smul_eyeAR {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℕ → ℝ) (t : ℤ) (k : ℕ) :
    multiStepMatrix 1 (fun m ↦ c m • eyeAR n) t k =
      (∏ j ∈ Finset.range k, c (t + (j : ℤ) + 1).toNat) • eyeAR n := by
  have htr : arTransition 1 (fun m ↦ c m • eyeAR n) t k =
      (∏ j ∈ Finset.range k, c (t + (j : ℤ) + 1).toNat) •
        (1 : Matrix (Fin 1 × n) (Fin 1 × n) ℝ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [arTransition_succ, ih, arStateMatrix_smul_eyeAR, smul_mul_smul_comm,
        Matrix.mul_one, Finset.prod_range_succ, mul_comm]
  have hout : (arOutputMatrix 1 n)ᵀ = eyeAR n := by
    ext i ⟨j, i'⟩; fin_cases j; simp [arOutputMatrix_apply, eq_comm]
  rw [multiStepMatrix_def, htr, Matrix.mul_smul, Matrix.mul_one, hout]

private lemma hasBoundedMultiStep_smul_eyeAR {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {c : ℕ → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hc : ∀ m, |c m| ≤ M) (T : ℕ) :
    HasBoundedMultiStep 1 M T (fun m ↦ c m • eyeAR n) := by
  refine hasBoundedMultiStep_iff.mpr ⟨hM0, fun t _ _ k hk _ ↦ ?_⟩
  rw [multiStepMatrix_smul_eyeAR, smul_eyeAR_mem_boundedOpBall_iff, Finset.abs_prod,
    ← Finset.insert_erase (Finset.mem_range.mpr hk), Finset.prod_insert (Finset.notMem_erase _ _)]
  have hrest : ∏ j ∈ (Finset.range k).erase 0, |c (t + (j : ℤ) + 1).toNat| ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ (hc _).trans hM1)
  exact (mul_le_mul (hc _) hrest (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hM0).trans_eq
    (mul_one _)

private lemma hasBoundedTarget_const_fin1 (T : ℕ) :
    HasBoundedTarget 1 1 T (fun (_ : ℤ) (_ : Fin 1) ↦ (1 : ℝ)) :=
  hasBoundedTarget_iff.mpr ⟨zero_le_one, fun _ _ _ ↦ by
    rw [← Real.sqrt_sq (euclidNorm_nonneg _), euclidNorm_sq, dotProduct]; simp⟩

private lemma alternating_eyeAR_props (k : ℕ) [NeZero k] (T : ℕ) :
    let S : ℕ → Matrix (Fin k) (Fin 1 × Fin k) ℝ := fun t ↦ ((-1 : ℝ) ^ t) • eyeAR (Fin k)
    HasBoundedMultiStep 1 1 T S ∧
      dynamicsPathLength T S = 2 * Real.sqrt (k : ℝ) * (T : ℝ) := by
  intro S; refine ⟨hasBoundedMultiStep_smul_eyeAR zero_le_one le_rfl (fun _ ↦ by simp) T, ?_⟩
  rw [dynamicsPathLength_def]
  simp_rw [show ∀ t : ℕ, frobNorm (S (t + 1) - S t) = 2 * Real.sqrt (k : ℝ) from fun t ↦ by
    rw [show S (t + 1) - S t = (-2 * (-1 : ℝ) ^ t) • eyeAR (Fin k) by
      simp only [S, pow_succ, ← sub_smul]; congr 1; ring, smul_eyeAR_frobNorm]
    simp [abs_mul, abs_pow], Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

private lemma min_max_eigenvalue_one_fin1 :
    minEigenvalue (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).isHermitian = 1 ∧
      maxEigenvalue (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).isHermitian = 1 := by
  have hmax : maxEigenvalue (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).isHermitian ≤ 1 := by
    rw [maxEigenvalue_def]; simpa only [Matrix.diagonal_one] using
      Matrix.eigenvalues₀_zero_diagonal_le (d := fun _ : Fin 1 ↦ (1 : ℝ)) (C := 1)
        (fun _ ↦ le_rfl)
  have hmin : 1 ≤ minEigenvalue (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).isHermitian := by
    rw [minEigenvalue_def]; simpa only [Matrix.diagonal_one] using
      Matrix.le_eigenvalues₀_last_diagonal (d := fun _ : Fin 1 ↦ (1 : ℝ)) (c := 1)
        (fun _ ↦ le_rfl)
  exact ⟨le_antisymm ((minEigenvalue_le_maxEigenvalue _).trans hmax) hmin,
    le_antisymm hmax (hmin.trans (minEigenvalue_le_maxEigenvalue _))⟩

end Helpers

/-! ### 2. Errata 1–3: Proposition B.1, Appendix B.2, and Lemma 4.4 -/

section ControlCounterexamples

/-- **Erratum 1** (`prop:exp-stable`, `extra_information.tex:73`): under `IsWellPosedLQT` with
$A = 0, B = Q = R = X = I_1$, `propRho` vanishes ($\rho = 0 \notin (0, 1)$). -/
theorem counterexample_propRho_not_pos :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hQ : Q.IsHermitian := Matrix.PosDef.one.isHermitian
    let hX : X.IsHermitian := Matrix.PosDef.one.isHermitian
    IsWellPosedLQT A B Q R ∧ Matrix.IsStabilizingDARE A B Q R X ∧
      propRho hQ hX = 0 ∧ propRho hQ hX ∉ Set.Ioo (0 : ℝ) 1 := by
  intro A B Q R X hQ hX
  have hwp : IsWellPosedLQT A B Q R := isWellPosedLQT_iff.mpr
    ⟨Matrix.isSchurStable_zero.isStabilizable B, Matrix.PosDef.one, Matrix.PosDef.one⟩
  have hX_dare : Matrix.IsStabilizingDARE A B Q R X := Matrix.isStabilizingDARE_iff.mpr
    ⟨Matrix.PosDef.one.posSemidef, by rw [Matrix.riccatiStep_def]; simp [A, Q, X], by
      rw [show Matrix.lqrGain A B R X = 0 by rw [Matrix.lqrGain_def]; simp [A],
        Matrix.mul_zero, sub_zero]; exact Matrix.isSchurStable_zero⟩
  have hrho : propRho hQ hX = 0 := by
    rw [propRho_def, min_max_eigenvalue_one_fin1.1, min_max_eigenvalue_one_fin1.2]; norm_num
  exact ⟨hwp, hX_dare, hrho, by simp [hrho]⟩

/-- **Erratum 2** (`extra_information.tex:102`): the paper's converse recursion
$r_0 = 0, r_{t+1} = w_t - A r_t$ produces $A r_0 - r_1 = -w_0 \neq w_0$ and alters the LQT
tracking cost relative to `disturbedLQRCost`. -/
theorem counterexample_disturbedLQR_converse_sign :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let w : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let r_nat : ℕ → Fin 1 → ℝ := Nat.rec 0 (fun t rt ↦ w t - A *ᵥ rt)
    let r : ℤ → Fin 1 → ℝ := fun z ↦ match z with | Int.ofNat t => r_nat t | Int.negSucc _ => 0
    r_nat 0 = 0 ∧ (∀ t, r_nat (t + 1) = w t - A *ᵥ r_nat t) ∧
      A *ᵥ r_nat 0 - r_nat 1 = -w 0 ∧ A *ᵥ r_nat 0 - r_nat 1 ≠ w 0 ∧
      lqtCost A 1 1 1 1 1 (fun _ ↦ 1) r (0 : ℕ → Fin 1 → ℝ) ≠
        disturbedLQRCost A 1 1 1 1 1 (fun _ ↦ 1) w (0 : ℕ → Fin 1 → ℝ) := by
  intro A w r_nat r
  have hr1 : r_nat 1 = w 0 := by simp [r_nat, A]
  have hne : A *ᵥ r_nat 0 - r_nat 1 ≠ w 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [show r_nat 0 = 0 from rfl, hr1, w] at h0; linarith
  have hl : lqtCost A 1 1 1 1 1 (fun _ ↦ 1) r (0 : ℕ → Fin 1 → ℝ) = 1 := by
    rw [lqtCost_def, Finset.sum_range_one, Matrix.controlTrajectory_succ,
      Matrix.controlTrajectory_zero]; simp [dotProduct, A, r, r_nat, w]
  have hd : disturbedLQRCost A 1 1 1 1 1 (fun _ ↦ 1) w (0 : ℕ → Fin 1 → ℝ) = 5 := by
    rw [disturbedLQRCost_def, Finset.sum_range_one, disturbedTrajectory_succ,
      disturbedTrajectory_zero]; simp [dotProduct, A, w]; norm_num
  exact ⟨rfl, fun _ ↦ rfl, by simp [show r_nat 0 = 0 from rfl, hr1], hne, by rw [hl, hd]; norm_num⟩

/-- **Erratum 3** (`lemma:mpc regret`, `regret_analysis.tex:40-44`):
(a) A causal policy using $+\hat{q}_t$ (`-K(x_t - r_t) + q_t(r_{t:T})`) yields `dynamicRegret = 4`;
(b) The truncated feedforward `q_0(r_{0:1}) = 0` differs from `q_0(r_{0:2}) = -2/9` ($W=1,T=2$).
-/
theorem counterexample_pdl_sign_and_truncation :
    (let A : Matrix (Fin 1) (Fin 1) ℝ := 0
     let B : Matrix (Fin 1) (Fin 1) ℝ := 1
     let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
     let R : Matrix (Fin 1) (Fin 1) ℝ := 1
     let X : Matrix (Fin 1) (Fin 1) ℝ := 1
     let r : ℤ → Fin 1 → ℝ := fun _ _ ↦ 1
     let q_hat : (ℤ → Fin 1 → ℝ) → ℕ → Fin 1 → ℝ := fun _ _ _ ↦ -(1 / 2 : ℝ)
     let π : CausalPolicy (Fin 1) (Fin 1) :=
       { act := fun r' t x ↦ -(Matrix.lqrGain A B R X *ᵥ (x - r' (t : ℤ))) + q_hat r' t
         causal := fun _ _ _ hr x ↦ by rw [hr _ le_rfl] }
     IsWellPosedLQT A B Q R ∧ Matrix.IsStabilizingDARE A B Q R X ∧
       (∀ t < 2, q_hat r t = optimalFeedforward A B R X 2 r t) ∧
       dynamicRegret A B Q R X 2 0 r π = 4 ∧
       ∑ t ∈ Finset.range 2, quadForm (Matrix.lqrControlHessian B R X)
         (q_hat r t - optimalFeedforward A B R X 2 r t) = 0) ∧
    (let A : Matrix (Fin 1) (Fin 1) ℝ := 1
     let B : Matrix (Fin 1) (Fin 1) ℝ := 1
     let Q : Matrix (Fin 1) (Fin 1) ℝ := (4 / 3 : ℝ) • 1
     let R : Matrix (Fin 1) (Fin 1) ℝ := 1
     let X : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
     let r : ℤ → Fin 1 → ℝ := fun t _ ↦ if t = 2 then 1 else 0
     IsWellPosedLQT A B Q R ∧ Matrix.IsStabilizingDARE A B Q R X ∧
       truncatedFeedforward A B R X 1 2 0 (fun j ↦ r (j : ℤ)) = 0 ∧
       optimalFeedforward A B R X 2 r 0 = (fun _ ↦ -(2 / 9 : ℝ)) ∧
       truncatedFeedforward A B R X 1 2 0 (fun j ↦ r (j : ℤ)) ≠
         optimalFeedforward A B R X 2 r 0) := by
  refine ⟨?_, ?_⟩
  · intro A B Q R X r q_hat π
    have hK : Matrix.lqrGain A B R X = 0 := by rw [Matrix.lqrGain_def]; simp [A]
    have hdare : Matrix.riccatiStep A B Q R X = X := by rw [Matrix.riccatiStep_def]; simp [A, Q, X]
    have hwp : IsWellPosedLQT A B Q R := isWellPosedLQT_iff.mpr
      ⟨Matrix.isSchurStable_zero.isStabilizable B, Matrix.PosDef.one, Matrix.PosDef.one⟩
    have hX_dare : Matrix.IsStabilizingDARE A B Q R X := Matrix.isStabilizingDARE_iff.mpr
      ⟨Matrix.PosDef.one.posSemidef, hdare,
        by rw [hK, Matrix.mul_zero, sub_zero]; exact Matrix.isSchurStable_zero⟩
    have hSig : Matrix.lqrControlHessian B R X = (2 : ℝ) • 1 := by
      rw [Matrix.lqrControlHessian_def]; ext i j; fin_cases i; fin_cases j; simp [B, R, X]; norm_num
    have hSig_inv : (Matrix.lqrControlHessian B R X)⁻¹ = (1 / 2 : ℝ) • 1 := by
      rw [hSig]; exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp)
    have hff0 : lqtFeedforwardGain A B R X 0 = (1 / 2 : ℝ) • 1 := by
      rw [lqtFeedforwardGain_def, pow_zero, hSig_inv]
      ext i j; fin_cases i; fin_cases j; simp [B, X]
    have hff1 : lqtFeedforwardGain A B R X 1 = 0 := by
      rw [lqtFeedforwardGain_def, hK, Matrix.mul_zero, sub_zero, transpose_zero, pow_one]; simp
    have hopt : ∀ t < 2, optimalFeedforward A B R X 2 r t = fun _ ↦ -(1 / 2 : ℝ) := fun t ht ↦ by
      rw [optimalFeedforward_def]; interval_cases t
      · rw [Finset.sum_Ico_succ_top (by norm_num), Finset.sum_Ico_succ_top (by norm_num)]
        ext i; fin_cases i; simp [hff0, hff1, A, r, mulVec, dotProduct]
      · rw [Finset.sum_Ico_succ_top (by norm_num)]; ext i; fin_cases i
        simp [hff0, A, r, mulVec, dotProduct]
    have hpdl := performance_difference_lemma Matrix.PosDef.one Matrix.PosDef.one.posSemidef
      hdare 2 0 r π (fun r' t ↦ -q_hat r' t) (fun t _ x ↦ by dsimp only [π]; rw [sub_neg_eq_add])
    have hreg : dynamicRegret A B Q R X 2 0 r π = 4 := by
      rw [hpdl, Finset.sum_range_succ, Finset.sum_range_one, hopt 0 (by norm_num),
        hopt 1 (by norm_num), hSig]; simp [q_hat, mulVec, dotProduct]; norm_num
    have hzero : ∑ t ∈ Finset.range 2, quadForm (Matrix.lqrControlHessian B R X)
        (q_hat r t - optimalFeedforward A B R X 2 r t) = 0 := Finset.sum_eq_zero fun t ht ↦ by
      rw [hopt t (Finset.mem_range.mp ht), show q_hat r t = fun _ ↦ -(1 / 2 : ℝ) from rfl,
        sub_self, quadForm_def, Matrix.mulVec_zero, dotProduct_zero]
    exact ⟨hwp, hX_dare, fun t ht ↦ by rw [hopt t ht], hreg, hzero⟩
  · intro A B Q R X r
    have hwp : IsWellPosedLQT A B Q R := isWellPosedLQT_iff.mpr ⟨Matrix.isStabilizable_iff.mpr ⟨1,
      by rw [show A - B * (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 by simp [A, B]]
         exact Matrix.isSchurStable_zero⟩, Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one⟩
    have hSig : Matrix.lqrControlHessian B R X = (3 : ℝ) • 1 := by
      rw [Matrix.lqrControlHessian_def]; ext i j; fin_cases i; fin_cases j; simp [B, R, X]; norm_num
    have hSig_inv : (Matrix.lqrControlHessian B R X)⁻¹ = (1 / 3 : ℝ) • 1 := by
      rw [hSig]; exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp)
    have hK : Matrix.lqrGain A B R X = (2 / 3 : ℝ) • 1 := by
      rw [Matrix.lqrGain_def, hSig_inv]; ext i j; fin_cases i; fin_cases j; simp [A, B, X]; norm_num
    have hdare : Matrix.riccatiStep A B Q R X = X := by
      rw [Matrix.riccatiStep_def, hSig_inv]
      ext i j; fin_cases i; fin_cases j; simp [A, B, Q, X]; norm_num
    have hX_dare : Matrix.IsStabilizingDARE A B Q R X := Matrix.isStabilizingDARE_iff.mpr
      ⟨(Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).posSemidef, hdare, by
        rw [hK, show A - B * ((2 / 3 : ℝ) • 1) = (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
          ext i j; fin_cases i; fin_cases j; simp [A, B]; norm_num]
        exact Matrix.isSchurStable_smul_one (by norm_num)⟩
    have hff0 : lqtFeedforwardGain A B R X 0 = (2 / 3 : ℝ) • 1 := by
      rw [lqtFeedforwardGain_def, hSig_inv, pow_zero]
      ext i j; fin_cases i; fin_cases j; simp [B, X]; norm_num
    have hff1 : lqtFeedforwardGain A B R X 1 = (2 / 9 : ℝ) • 1 := by
      rw [lqtFeedforwardGain_def, hSig_inv, hK, pow_one]
      ext i j; fin_cases i; fin_cases j; simp [A, B, X]; norm_num
    have htrunc : truncatedFeedforward A B R X 1 2 0 (fun j ↦ r (j : ℤ)) = 0 := by
      rw [truncatedFeedforward_def]; simp [r, A]
    have hopt : optimalFeedforward A B R X 2 r 0 = fun _ ↦ -(2 / 9 : ℝ) := by
      rw [optimalFeedforward_def, Finset.sum_Ico_succ_top (by norm_num),
        Finset.sum_Ico_succ_top (by norm_num)]
      ext i; fin_cases i; simp [hff0, hff1, A, r, mulVec, dotProduct]
    exact ⟨hwp, hX_dare, htrunc, hopt, fun h ↦ by
      have h0 := congrFun (htrunc ▸ hopt ▸ h) 0; norm_num at h0⟩

end ControlCounterexamples

/-! ### 3. Errata 4–5: Lemma D.2 ($\sqrt{p}$ vs. $\sqrt{n}$), Theorem D.1 ($T = 0$), Theorem 4.5 -/

section PredictionCounterexamples

/-- **Erratum 4** (`app_lem:gradient_upper_bound`, `proofs.tex:226`): at $n = 16, p = 1, T = 1,
M = 1, D_r = 1, \varepsilon = 10, \gamma = 3 / 4$ with $S_{\mathrm{init}} = S_0 = I, S_1 = -I$,
and $r_{-1} = r_0 = 0, r_1 = e_0$, all hypotheses hold yet the literal $4\sqrt{p}$ RHS is
$-32 < 0$ whereas the LHS trace term is $0$. -/
theorem counterexample_lemmaD2_sqrt_p :
    let γ : ℝ := 3 / 4
    let ε : ℝ := 10
    let M : ℝ := 1
    let D_r : ℝ := 1
    let r : ℤ → Fin 16 → ℝ := fun t ↦ if t = 1 then fun i ↦ if i = 0 then 1 else 0 else 0
    let S_I : Matrix (Fin 16) (Fin 1 × Fin 16) ℝ :=
      Matrix.of fun i j ↦ if i = j.2 then 1 else 0
    let S_init : Matrix (Fin 16) (Fin 1 × Fin 16) ℝ := S_I
    let S_0 : Matrix (Fin 16) (Fin 1 × Fin 16) ℝ := S_I
    let S_1 : Matrix (Fin 16) (Fin 1 × Fin 16) ℝ := -S_I
    let z : Fin 1 × Fin 16 → ℝ := arRegressor 1 r ((0 : ℤ) - 1)
    let P_0 : Matrix (Fin 1 × Fin 16) (Fin 1 × Fin 16) ℝ := rlsOneStepCov γ ε 1 r 0
    let S_hat0 : Matrix (Fin 16) (Fin 1 × Fin 16) ℝ := rlsOneStepEst γ ε M 1 S_init r 0
    let S_hat1 : Matrix (Fin 16) (Fin 1 × Fin 16) ℝ := rlsOneStepEst γ ε M 1 S_init r 1
    let lhs_trace : ℝ := -2 * (Matrix.replicateCol Unit z *
      (Matrix.replicateCol Unit (r 0 - S_hat0 *ᵥ z))ᵀ * (S_hat0 - S_0)).trace
    HasBoundedTarget D_r 1 1 r ∧ S_init ∈ boundedOpBall M ∧
      S_0 ∈ boundedOpBall M ∧ S_1 ∈ boundedOpBall M ∧
      lhs_trace = 0 ∧ (-2) * ((r 0 - S_hat0 *ᵥ z) ⬝ᵥ ((S_hat0 - S_0) *ᵥ z)) = 0 ∧
      weightedFrobNormSq P_0 (S_hat0 - S_0) - weightedFrobNormSq P_0 (S_hat1 - S_1) +
          euclidNorm (r 0 - S_hat0 *ᵥ z) ^ 2 * quadForm P_0⁻¹ z +
          4 * Real.sqrt (1 : ℝ) * M * (ε + (1 : ℝ) * D_r ^ 2 / (1 - γ)) *
            frobNorm (S_1 - S_0) < lhs_trace := by
  intro γ ε M D_r r S_I S_init S_0 S_1 z P_0 S_hat0 S_hat1 lhs_trace
  have hSI : S_I = eyeAR (Fin 16) := rfl
  have hr : HasBoundedTarget D_r 1 1 r := by
    refine hasBoundedTarget_iff.mpr ⟨by norm_num [D_r], fun t _ _ ↦ ?_⟩
    by_cases ht : t = 1
    · subst ht; rw [← Real.sqrt_sq (euclidNorm_nonneg _), euclidNorm_sq, dotProduct]; simp [r, D_r]
    · rw [show r t = 0 by simp [r, ht], euclidNorm_zero]; norm_num [D_r]
  have hSI_mem : S_I ∈ boundedOpBall M := by
    rw [hSI, ← one_smul ℝ (eyeAR (Fin 16)), smul_eyeAR_mem_boundedOpBall_iff]; norm_num [M]
  have hS1_mem : S_1 ∈ boundedOpBall M := by
    rw [show S_1 = (-1 : ℝ) • eyeAR (Fin 16) by simp [S_1, hSI],
      smul_eyeAR_mem_boundedOpBall_iff]; norm_num [M]
  have hz : z = 0 := by ext ⟨j, i⟩; fin_cases j; simp [z, r]
  have hP0 : P_0 = (15 / 2 : ℝ) • (1 : Matrix (Fin 1 × Fin 16) (Fin 1 × Fin 16) ℝ) := by
    change rlsOneStepCov γ ε 1 r 0 = _
    rw [rlsOneStepCov_zero, show arRegressor 1 r (-1) = 0 from hz, vecMulVec_zero, add_zero,
      smul_smul]; norm_num [γ, ε]
  have hShat1 : S_hat1 = S_I := by
    change rlsOneStepEst γ ε M 1 S_init r 1 = S_I
    rw [rlsOneStepEst_succ, rlsOneStepEst_zero]; dsimp only
    rw [show arRegressor 1 r (((0 : ℕ) : ℤ) - 1) = 0 from hz, mulVec_zero,
      show ∀ v : Fin 16 → ℝ, vecMulVec v (0 : Fin 1 × Fin 16 → ℝ) = 0 from
        fun _ ↦ by ext i j; simp [vecMulVec_apply], Matrix.zero_mul, add_zero]
    change weightedFrobProj P_0 (boundedOpBall M) S_I = S_I
    rw [hP0]; exact weightedFrobProj_smul_one_eq_self (by norm_num) hSI_mem
  have hsqrt16 : Real.sqrt 16 = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; simp
  have hwf0 : weightedFrobNormSq P_0 (S_hat0 - S_0) = 0 := by
    rw [show S_hat0 = S_I from rlsOneStepEst_zero _ _ _ _ _ _,
      show S_I - S_0 = 0 from sub_self S_I]; simp [weightedFrobNormSq_apply]
  have hwf1 : weightedFrobNormSq P_0 (S_hat1 - S_1) = 480 := by
    rw [hShat1, show S_I - S_1 = (2 : ℝ) • eyeAR (Fin 16) by simp [S_1, hSI, two_smul],
      hP0, weightedFrobNormSq_smul_one, smul_eyeAR_frobNorm]; simp [hsqrt16]; norm_num
  have hfrob_diff : frobNorm (S_1 - S_0) = 8 := by
    rw [show S_1 - S_0 = (-2 : ℝ) • eyeAR (Fin 16) by simp [S_1, S_0, hSI]; module,
      smul_eyeAR_frobNorm]; simp [hsqrt16]; norm_num
  have hlhs_tr : lhs_trace = 0 := by simp [lhs_trace, hz]
  refine ⟨hr, hSI_mem, hSI_mem, hS1_mem, hlhs_tr, by simp [hz], ?_⟩
  rw [hwf0, hwf1, hz, quadForm_apply, Matrix.mulVec_zero, zero_dotProduct, mul_zero,
    hfrob_diff, hlhs_tr]; norm_num [γ, ε, M, D_r]

/-- **Erratum 5a** (`app_thm:RLS_k_1`, `proofs.tex:196`): at $T = 0$ with $n = p = M = D_r = 1$,
$\varepsilon = 100, \gamma = 1/1000, r_t = 1, S_{\mathrm{init}} = -I, S_0 = I$,
`rlsOneStepRegret = 2` exceeds the literal $T = 0$ bound ($\approx 0.244$). -/
theorem counterexample_thmD1_T_zero :
    let γ : ℝ := 1 / 1000
    let ε : ℝ := 100
    let M : ℝ := 1
    let D_r : ℝ := 1
    let r : ℤ → Fin 1 → ℝ := fun _ _ ↦ 1
    let S_I : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun i j ↦ if i = j.2 then 1 else 0
    let S_init : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := -S_I
    let S : ℕ → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun _ ↦ S_I
    HasBoundedTarget D_r 1 0 r ∧ S_init ∈ boundedOpBall M ∧ S 0 ∈ boundedOpBall M ∧
      rlsOneStepRegret γ ε M 1 0 S_init r S = 2 ∧
      (rlsBeta1 1 1 M ε D_r γ / (1 - γ)) * dynamicsPathLength 0 S +
        rlsBeta2 1 1 M D_r * (0 : ℝ) * Real.log (1 / γ) +
        rlsBeta3 1 1 M D_r * Real.log (1 / (1 - γ)) +
        rlsBeta4 1 1 M ε D_r γ < rlsOneStepRegret γ ε M 1 0 S_init r S := by
  intro γ ε M D_r r S_I S_init S
  have hSI : S_I = eyeAR (Fin 1) := rfl
  have hinit : S_init ∈ boundedOpBall M := by
    rw [show S_init = (-1 : ℝ) • eyeAR (Fin 1) by simp [S_init, hSI],
      smul_eyeAR_mem_boundedOpBall_iff]; norm_num [M]
  have hS0 : S 0 ∈ boundedOpBall M := by
    rw [show S 0 = (1 : ℝ) • eyeAR (Fin 1) by simp [S, hSI],
      smul_eyeAR_mem_boundedOpBall_iff]; norm_num [M]
  have hreg : rlsOneStepRegret γ ε M 1 0 S_init r S = 2 := by
    rw [rlsOneStepRegret_def, Finset.sum_range_one, Finset.sum_range_one, rlsOneStepEst_zero]
    have ha : euclidNorm (S_init *ᵥ arRegressor 1 r ((0 : ℕ) - 1) - r 0) ^ 2 = 4 := by
      simp [euclidNorm_sq, dotProduct, S_init, hSI, neg_mulVec, eyeAR_mulVec,
        arRegressor_apply, r]; norm_num
    have hb : euclidNorm (S 0 *ᵥ arRegressor 1 r ((0 : ℕ) - 1) - r 0) ^ 2 = 0 := by
      simp [euclidNorm_sq, dotProduct, S, hSI, eyeAR_mulVec, arRegressor_apply, r]
    rw [ha, hb]; norm_num
  have hV0 : dynamicsPathLength 0 S = 0 := by simp [dynamicsPathLength_def]
  have hb2 : rlsBeta2 1 1 M D_r = 4 := by rw [rlsBeta2_def]; norm_num [M, D_r]
  have hb3 : rlsBeta3 1 1 M D_r = 4 := by rw [rlsBeta3_def, hb2]
  have hlog1 : Real.log (1 / (1 - γ)) ≤ 1 / 999 :=
    (Real.log_le_sub_one_of_pos (by norm_num [γ])).trans (by norm_num [γ])
  have hlog2 : Real.log ((ε + (1 : ℝ) * D_r ^ 2) / ε) ≤ 1 / 100 :=
    (Real.log_le_sub_one_of_pos (by norm_num [ε, D_r])).trans (by norm_num [ε, D_r])
  refine ⟨hasBoundedTarget_const_fin1 0, hinit, hS0, hreg, ?_⟩
  rw [hV0, mul_zero, zero_add, mul_zero, zero_mul, zero_add, hreg, hb3, rlsBeta4_def, hb2]
  nlinarith [hlog1, hlog2, show γ = 1 / 1000 from rfl, show ε = 100 from rfl, show M = 1 from rfl]

private def scalarCovSeq (γ ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | t + 1 => γ * scalarCovSeq γ ε t + 1

private lemma scalarCovSeq_succ (γ ε : ℝ) (t : ℕ) :
    scalarCovSeq γ ε (t + 1) = γ * scalarCovSeq γ ε t + 1 := rfl

private lemma scalarCovSeq_pos {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ t : ℕ, 0 < scalarCovSeq γ ε t
  | 0 => hε
  | t + 1 => by rw [scalarCovSeq_succ]; linarith [mul_pos hγ (scalarCovSeq_pos hγ hε t)]

private lemma scalarCovSeq_ge_pow {γ ε : ℝ} (hγ : 0 < γ) :
    ∀ t : ℕ, γ ^ t * ε ≤ scalarCovSeq γ ε t
  | 0 => by rw [pow_zero, one_mul]; rfl
  | t + 1 => by
    rw [scalarCovSeq_succ, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (scalarCovSeq_ge_pow hγ t) hγ.le).trans
      (le_add_of_nonneg_right zero_le_one)

private lemma scalarCovSeq_le {γ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 ≤ ε) :
    ∀ t : ℕ, scalarCovSeq γ ε t ≤ ε + (t : ℝ)
  | 0 => by rw [Nat.cast_zero, add_zero]; rfl
  | t + 1 => by
    have hnn : 0 ≤ scalarCovSeq γ ε t :=
      Nat.rec hε (fun _ _ ↦ by rw [scalarCovSeq_succ]; positivity) t
    rw [scalarCovSeq_succ]; push_cast; nlinarith [scalarCovSeq_le hγ0 hγ1 hε t]

private lemma rlsOneStepCov_fin1_const (γ ε : ℝ) (t : ℕ) :
    rlsOneStepCov γ ε 1 (fun (_ : ℤ) (_ : Fin 1) ↦ (1 : ℝ)) t =
      scalarCovSeq γ ε (t + 1) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
  have hone : ∀ s : ℤ, vecMulVec (arRegressor 1 (fun (_ : ℤ) (_ : Fin 1) ↦ (1 : ℝ)) s)
      (arRegressor 1 (fun (_ : ℤ) (_ : Fin 1) ↦ (1 : ℝ)) s) = 1 := fun s ↦ by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; fin_cases j₁; fin_cases j₂; fin_cases i₁; fin_cases i₂
    simp [Matrix.vecMulVec_apply]
  have hadd : ∀ a : ℝ, a • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) + 1 = (a + 1) • 1 :=
    fun a ↦ by
      ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; fin_cases j₁; fin_cases j₂; fin_cases i₁; fin_cases i₂; simp
  induction t with
  | zero => rw [rlsOneStepCov_zero, hone, smul_smul, hadd]; rfl
  | succ t ih => rw [rlsOneStepCov_succ, ih, hone, smul_smul, hadd]; rfl

private lemma rls_scalar_step {γ ε p₀ : ℝ} (hp₀ : p₀ ≠ 0) (hp₁ : γ * p₀ + 1 ≠ 0) (t : ℕ) :
    (1 - 2 * γ ^ t * ε / p₀) + (1 - (1 - 2 * γ ^ t * ε / p₀)) * (γ * p₀ + 1)⁻¹ =
      1 - 2 * γ ^ (t + 1) * ε / (γ * p₀ + 1) := by
  rw [show γ * p₀ + 1 = 1 + p₀ * γ by ring] at hp₁ ⊢
  rw [inv_eq_one_div]; field_simp [hp₀, hp₁]; rw [pow_succ]; ring

private lemma rlsOneStepEst_fin1_const {γ ε : ℝ} (hγ0 : 0 < γ) (hε : 0 < ε) (t : ℕ) :
    rlsOneStepEst γ ε 1 1 (-eyeAR (Fin 1)) (fun (_ : ℤ) (_ : Fin 1) ↦ (1 : ℝ)) t =
      (1 - 2 * γ ^ t * ε / scalarCovSeq γ ε t) • eyeAR (Fin 1) := by
  induction t with
  | zero => rw [rlsOneStepEst_zero, pow_zero, mul_one, show scalarCovSeq γ ε 0 = ε from rfl,
      mul_div_cancel_right₀ _ hε.ne', show (1 - 2 : ℝ) = -1 by norm_num, neg_one_smul]
  | succ t ih =>
    set p₀ := scalarCovSeq γ ε t; set p₁ := scalarCovSeq γ ε (t + 1)
    set s₀ := 1 - 2 * γ ^ t * ε / p₀
    have hp₀ := scalarCovSeq_pos hγ0 hε t; have hp₁ := scalarCovSeq_pos hγ0 hε (t + 1)
    have hPinv : (p₁ • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ))⁻¹ = p₁⁻¹ • 1 :=
      Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hp₁.ne', one_smul,
        Matrix.mul_one])
    have hstar : s₀ • eyeAR (Fin 1) + Matrix.vecMulVec
          ((fun _ : Fin 1 ↦ (1 : ℝ)) -
            (s₀ • eyeAR (Fin 1)) *ᵥ arRegressor 1 (fun _ _ ↦ 1) ((t : ℤ) - 1))
          (arRegressor 1 (fun _ _ ↦ 1) ((t : ℤ) - 1)) *
          (p₁⁻¹ • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ)) =
        (1 - 2 * γ ^ (t + 1) * ε / p₁) • eyeAR (Fin 1) := by
      ext i ⟨j, i'⟩; fin_cases i; fin_cases j; fin_cases i'
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, eyeAR_apply, ↓reduceIte,
        mul_one, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Fintype.sum_prod_type,
        Fin.sum_univ_one, Matrix.one_apply, arRegressor_apply]
      have hmv :
          ((s₀ • eyeAR (Fin 1)) *ᵥ arRegressor 1 (fun _ _ ↦ 1) ((t : ℤ) - 1)) 0 = s₀ := by
        rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, eyeAR_mulVec]; simp
      have hscal : s₀ + (1 - s₀) * p₁⁻¹ = 1 - 2 * γ ^ (t + 1) * ε / p₁ :=
        rls_scalar_step hp₀.ne' hp₁.ne' t
      simpa [hmv] using hscal
    have hmem : (1 - 2 * γ ^ (t + 1) * ε / p₁) • eyeAR (Fin 1) ∈ boundedOpBall (1 : ℝ) := by
      rw [smul_eyeAR_mem_boundedOpBall_iff, abs_le]
      have hpow : γ ^ (t + 1) * ε ≤ p₁ := scalarCovSeq_ge_pow hγ0 (t + 1)
      have : 2 * γ ^ (t + 1) * ε / p₁ ≤ 2 := (div_le_iff₀ hp₁).mpr (by linarith)
      exact ⟨by linarith, by linarith [show 0 ≤ 2 * γ ^ (t + 1) * ε / p₁ by positivity]⟩
    rw [rlsOneStepEst_succ, ih, rlsOneStepCov_fin1_const γ ε t]; dsimp only; rw [hPinv, hstar]
    exact weightedFrobProj_smul_one_eq_self hp₁ hmem

/-- **Erratum 5b** (`thm:ar_prediction_regret`, `regret_analysis.tex:58`, `proofs.tex:358`):
for $n = p = k = M = D_r = 1$, $\varepsilon = 1000$, $T = 10000$, $\gamma = 1 - 10^{-8}$,
realizable constant target $r_t = 1$ ($V_T = 0$), and $S_{\mathrm{init}} = -I$,
`rlsMultiPredError ≥ 3600` strictly exceeds the unnormalized literal `rlsBeta4` bound ($< 2200$).
-/
theorem counterexample_thm45_beta4_unnormalized :
    let γ : ℝ := 1 - 1 / 100000000
    let ε : ℝ := 1000
    let M : ℝ := 1
    let D_r : ℝ := 1
    let T : ℕ := 10000
    let r : ℤ → Fin 1 → ℝ := fun _ _ ↦ 1
    let S_I : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun i j ↦ if i = j.2 then 1 else 0
    let S : ℕ → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun _ ↦ S_I
    let S_init : Fin 1 → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun _ ↦ -S_I
    0 < γ ∧ γ < 1 ∧ HasBoundedTarget D_r 1 T r ∧ HasBoundedMultiStep 1 M T S ∧
      IsFullARTrajectory 1 T S r ∧ (∀ i, S_init i ∈ boundedOpBall M) ∧
      3600 ≤ rlsMultiPredError γ ε M 1 1 Nat.one_pos T S_init r ∧
      (2 * rlsBeta1 1 1 M ε D_r γ / (1 - γ)) * multiStepPathLengthFrob 1 1 T S +
        rlsBeta2 1 1 M D_r * ((T : ℝ) + 1) * Real.log (1 / γ) +
        (1 : ℝ) * rlsBeta3 1 1 M D_r * Real.log (1 / (1 - γ)) +
        (1 : ℝ) * rlsBeta4 1 1 M ε D_r γ < 2200 := by
  intro γ ε M D_r T r S_I S S_init
  have hSI : S_I = eyeAR (Fin 1) := rfl
  have ⟨hγ0, hγ1, hε⟩ : 0 < γ ∧ γ < 1 ∧ 0 < ε := by norm_num [γ, ε]
  have hS : HasBoundedMultiStep 1 M T S := by
    rw [show S = fun _ ↦ (1 : ℝ) • eyeAR (Fin 1) from funext fun _ ↦ by simp [S, hSI]]
    exact hasBoundedMultiStep_smul_eyeAR (by norm_num [M]) (by norm_num [M])
      (fun _ ↦ by norm_num [M]) T
  have hreal : IsFullARTrajectory 1 T S r := isFullARTrajectory_iff.mpr fun t _ ↦ by
    ext i; fin_cases i; dsimp only [S]; rw [hSI, eyeAR_mulVec]; simp [arRegressor_apply, r]
  have hinit : ∀ i : Fin 1, S_init i ∈ boundedOpBall M := fun i ↦ by
    rw [show S_init i = (-1 : ℝ) • eyeAR (Fin 1) by simp [S_init, hSI],
      smul_eyeAR_mem_boundedOpBall_iff]; norm_num [M]
  have hpred_ge : 3600 ≤ rlsMultiPredError γ ε M 1 1 Nat.one_pos T S_init r := by
    have hterm_ge : ∀ s ∈ Finset.range T,
        4 * γ ^ (2 * T) * ε ^ 2 * (1 / (ε + (s : ℝ)) - 1 / (ε + ((s + 1 : ℕ) : ℝ))) ≤
          (2 * γ ^ s * ε / scalarCovSeq γ ε s) ^ 2 := fun s hs ↦ by
      have hsT := Finset.mem_range.mp hs
      have hp_pos := scalarCovSeq_pos hγ0 hε s; have hp_le := scalarCovSeq_le hγ0.le hγ1.le hε.le s
      have hpow_le : γ ^ (2 * T) ≤ (γ ^ s) ^ 2 := by
        rw [← pow_mul, mul_comm s 2]; exact pow_le_pow_of_le_one hγ0.le hγ1.le (by omega)
      have hsplit : 1 / (ε + (s : ℝ)) - 1 / (ε + ((s + 1 : ℕ) : ℝ)) =
          1 / ((ε + (s : ℝ)) * (ε + (s : ℝ) + 1)) := by
        push_cast; field_simp [(by positivity : ε + (s : ℝ) ≠ 0),
          (by positivity : ε + (s : ℝ) + 1 ≠ 0)]; ring
      rw [hsplit, div_pow, mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_one_div]
      exact div_le_div₀ (by positivity) (by gcongr) (sq_pos_of_pos hp_pos)
        (by nlinarith [hp_le])
    have htel : ∑ s ∈ Finset.range T,
          (4 * γ ^ (2 * T) * ε ^ 2 * (1 / (ε + (s : ℝ)) - 1 / (ε + ((s + 1 : ℕ) : ℝ)))) =
        4 * γ ^ (2 * T) * ε * (T : ℝ) / (ε + (T : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun s ↦ 1 / (ε + (s : ℝ))) T, Nat.cast_zero,
        add_zero]; field_simp [hε.ne', (by positivity : ε + (T : ℝ) ≠ 0)]; ring
    have hbern : 1 - (2 * T : ℕ) * (1 / 100000000 : ℝ) ≤ γ ^ (2 * T) := by
      simpa [γ, sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (a := -(1 / 100000000 : ℝ)) (by norm_num) (2 * T)
    have hnum : (3600 : ℝ) ≤ 4 * γ ^ (2 * T) * ε * (T : ℝ) / (ε + (T : ℝ)) :=
      (by norm_num [ε, T] : (3600 : ℝ) ≤
        4 * (1 - (2 * T : ℕ) * (1 / 100000000 : ℝ)) * ε * (T : ℝ) / (ε + (T : ℝ))).trans
        (by gcongr)
    rw [rlsMultiPredError_def, show T + 2 - 1 = T + 1 by omega]
    refine hnum.trans (htel.symm.le.trans ((Finset.sum_le_sum hterm_ge).trans ?_))
    rw [Finset.sum_range_succ (n := T)]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun s _ ↦ le_of_eq ?_) (sq_nonneg _)
    dsimp only; rw [rlsMultiEst_one_eq_rlsOneStepEst,
      show S_init ⟨0, Nat.one_pos⟩ = -eyeAR (Fin 1) from rfl, show (1 - 1 + s : ℕ) = s by omega,
      show r = fun (_ : ℤ) (_ : Fin 1) ↦ (1 : ℝ) from rfl, show M = 1 from rfl,
      rlsOneStepEst_fin1_const hγ0 hε s, euclidNorm_sq, dotProduct, Fin.sum_univ_one]
    simp [Matrix.smul_mulVec, eyeAR_mulVec]; ring
  have hVF0 : multiStepPathLengthFrob 1 1 T S = 0 := by
    rw [multiStepPathLengthFrob_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    refine Finset.sum_eq_zero fun s _ ↦ by
      dsimp only; rw [multiStepMatrix_one Nat.one_pos, multiStepMatrix_one Nat.one_pos]; simp [S]
  have hb2 : rlsBeta2 1 1 M D_r = 4 := by rw [rlsBeta2_def]; norm_num [M, D_r]
  have hb3 : rlsBeta3 1 1 M D_r = 4 := by rw [rlsBeta3_def, hb2]
  have hlog1 : Real.log (1 / γ) ≤ 1 / 99999999 :=
    (Real.log_le_sub_one_of_pos (by norm_num [γ])).trans (by norm_num [γ])
  have hlog2 : Real.log (1 / (1 - γ)) < 24 := by
    rw [show 1 / (1 - γ) = (10 : ℝ) ^ 8 by norm_num [γ], Real.log_lt_iff_lt_exp (by positivity)]
    calc (10 : ℝ) ^ 8 < ((27 / 10 : ℝ) ^ 3) ^ 8 := by norm_num
      _ < ((Real.exp 1) ^ 3) ^ 8 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = Real.exp 24 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hlog3 : Real.log ((ε + (1 : ℝ) * D_r ^ 2) / ε) ≤ 1 / 1000 :=
    (Real.log_le_sub_one_of_pos (by norm_num [ε, D_r])).trans (by norm_num [ε, D_r])
  refine ⟨hγ0, hγ1, hasBoundedTarget_const_fin1 T, hS, hreal, hinit, hpred_ge, ?_⟩
  rw [hVF0, mul_zero, zero_add, hb3, rlsBeta4_def, hb2]
  nlinarith [hlog1, hlog2, hlog3, show γ = 1 - 1 / 100000000 from rfl,
    show ε = 1000 from rfl, show M = 1 from rfl, show (T : ℝ) = 10000 by norm_num [T]]

end PredictionCounterexamples

/-! ### 4. Errata 6–7: Lemma C.3 ($M^2$ vs. $\max(M, 1)^2$, omitted $j = k+1$) and Corollary 4.2 -/

section PerturbationAndTuningCounterexamples

/-- **Erratum 6a** (`regret_analysis.tex:66`, `proofs.tex:493`): replacing $\max(M, 1)^2$ by $M^2$
in Lemma C.3 fails for $M = 1/2, n = p = k = 1, T = 2$ with $S_0 = S_2 = 0, S_1 = \frac{1}{2}I$.
-/
theorem counterexample_perturbation_without_max_one :
    let S_I : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun i j ↦ if i = j.2 then 1 else 0
    let S : ℕ → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun t ↦ if t = 1 then (1 / 2 : ℝ) • S_I else 0
    HasBoundedMultiStep 1 (1 / 2) 2 S ∧
      dynamicsPathLength 2 S = 1 ∧ multiStepPathLengthOp 1 1 2 S = 1 / 2 ∧
      multiStepPathLengthFrob 1 1 2 S = 1 ∧
      Real.sqrt (1 : ℝ) * (1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 * dynamicsPathLength 2 S <
        multiStepPathLengthOp 1 1 2 S ∧
      Real.sqrt (1 : ℝ) * (1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 * dynamicsPathLength 2 S <
        multiStepPathLengthFrob 1 1 2 S := by
  let c : ℕ → ℝ := fun t ↦ if t = 1 then 1 / 2 else 0
  let S : ℕ → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun t ↦ c t • eyeAR (Fin 1)
  have hS_pt : ∀ t, (if t = 1 then (1 / 2 : ℝ) •
      Matrix.of (fun (i : Fin 1) (j : Fin 1 × Fin 1) ↦ if i = j.2 then 1 else 0) else 0) =
      S t := fun t ↦ by ext i j; dsimp only [S, c]; split_ifs <;> simp
  dsimp only; simp_rw [hS_pt]
  have hS : HasBoundedMultiStep 1 (1 / 2) 2 S := hasBoundedMultiStep_smul_eyeAR
    (by norm_num) (by norm_num) (fun m ↦ by dsimp only [c]; split_ifs <;> norm_num) 2
  have h01 : S 1 - S 0 = (1 / 2 : ℝ) • eyeAR (Fin 1) := by simp [S, c]
  have h12 : S 2 - S 1 = (-1 / 2 : ℝ) • eyeAR (Fin 1) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, eyeAR_apply, S, c]
    norm_num; split_ifs <;> norm_num
  have hVT : dynamicsPathLength 2 S = 1 := by
    rw [dynamicsPathLength_def, Finset.sum_range_succ, Finset.sum_range_one, h01, h12,
      smul_eyeAR_frobNorm, smul_eyeAR_frobNorm]; norm_num
  have hOp : multiStepPathLengthOp 1 1 2 S = 1 / 2 := by
    rw [multiStepPathLengthOp_def, ite_eq_right_iff.mpr (by norm_num), show (2 - 1 : ℕ) = 1 by rfl,
      Finset.Icc_self, Finset.sum_singleton, multiStepMatrix_one Nat.one_pos,
      multiStepMatrix_one Nat.one_pos]
    change ‖S 2 - S 1‖ = 1 / 2; rw [h12, smul_eyeAR_opNorm]; norm_num
  have hFrob : multiStepPathLengthFrob 1 1 2 S = 1 := by
    rw [multiStepPathLengthFrob_def, ite_eq_right_iff.mpr (by norm_num),
      show 2 + 2 - 2 * 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only; simp only [multiStepMatrix_one Nat.one_pos]
    change frobNorm (S 1 - S 0) + frobNorm (S 2 - S 1) = 1
    rw [h01, h12, smul_eyeAR_frobNorm, smul_eyeAR_frobNorm]; norm_num
  exact ⟨hS, hVT, hOp, hFrob, by rw [hVT, hOp]; norm_num, by rw [hVT, hFrob]; norm_num⟩

/-- **Erratum 7a** (`regret_analysis.tex:26`, `proofs.tex:528`): for $n = 4, p = 1, M = 1$ and
$S_t = (-1)^t I_4$, $V_T = 4T > 2MT$ and the literal Corollary 4.2 factor gives $\gamma \le 0$.
-/
theorem counterexample_corollary_forgetting_nonpositive (T : ℕ) (hT : 1 ≤ T) :
    let S_I : Matrix (Fin 4) (Fin 1 × Fin 4) ℝ := Matrix.of fun i j ↦ if i = j.2 then 1 else 0
    let S : ℕ → Matrix (Fin 4) (Fin 1 × Fin 4) ℝ := fun t ↦ ((-1 : ℝ) ^ t) • S_I
    let γ : ℝ := 1 - Real.sqrt (max (dynamicsPathLength T S) (Real.log (T : ℝ) ^ 2 / (T : ℝ)) /
      (4 * 1 * (T : ℝ)))
    HasBoundedMultiStep 1 1 T S ∧ dynamicsPathLength T S = 4 * (T : ℝ) ∧
      2 * (1 : ℝ) * (T : ℝ) < dynamicsPathLength T S ∧ γ ≤ 0 ∧ γ ∉ Set.Ioo (0 : ℝ) 1 := by
  intro S_I S γ
  obtain ⟨hS, hVT_raw⟩ := alternating_eyeAR_props 4 T
  have hsqrt4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp
  have hVT : dynamicsPathLength T S = 4 * (T : ℝ) := by
    change dynamicsPathLength T (fun t ↦ ((-1 : ℝ) ^ t) • eyeAR (Fin 4)) = _
    rw [hVT_raw, show ((4 : ℕ) : ℝ) = 4 by norm_num, hsqrt4]; ring
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hγ_le : γ ≤ 0 := by
    have hone : 1 ≤ max (dynamicsPathLength T S) (Real.log (T : ℝ) ^ 2 / (T : ℝ)) /
        (4 * 1 * (T : ℝ)) :=
      (one_le_div (by positivity)).mpr (by rw [mul_one, hVT]; exact le_max_left _ _)
    dsimp only [γ]; linarith [Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt hone)]
  exact ⟨hS, hVT, by linarith, hγ_le, fun hmem ↦ by linarith [hmem.1]⟩

/-- Strict negativity $\gamma < 0$ in Corollary 4.2 (`regret_analysis.tex:26`, `proofs.tex:528`) at
$n = 5, p = 1, M = 1$ for every $T \ge 1$. -/
theorem counterexample_corollary_forgetting_neg (T : ℕ) (hT : 1 ≤ T) :
    let S_I : Matrix (Fin 5) (Fin 1 × Fin 5) ℝ := Matrix.of fun i j ↦ if i = j.2 then 1 else 0
    let S : ℕ → Matrix (Fin 5) (Fin 1 × Fin 5) ℝ := fun t ↦ ((-1 : ℝ) ^ t) • S_I
    let γ : ℝ := 1 - Real.sqrt (max (dynamicsPathLength T S) (Real.log (T : ℝ) ^ 2 / (T : ℝ)) /
      (4 * 1 * (T : ℝ)))
    HasBoundedMultiStep 1 1 T S ∧ 4 * (T : ℝ) < dynamicsPathLength T S ∧ γ < 0 := by
  intro S_I S γ
  obtain ⟨hS, hVT⟩ := alternating_eyeAR_props 5 T
  have hsq5 : (16 : ℝ) < (2 * Real.sqrt 5) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h45 : (4 : ℝ) < 2 * Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hVT_gt : 4 * (T : ℝ) < dynamicsPathLength T S := by
    change 4 * (T : ℝ) < dynamicsPathLength T (fun t ↦ ((-1 : ℝ) ^ t) • eyeAR (Fin 5))
    rw [hVT, show ((5 : ℕ) : ℝ) = 5 by norm_num]; exact mul_lt_mul_of_pos_right h45 hT_pos
  have hγ_lt : γ < 0 := by
    have hgt1 : 1 < max (dynamicsPathLength T S) (Real.log (T : ℝ) ^ 2 / (T : ℝ)) /
        (4 * 1 * (T : ℝ)) :=
      (one_lt_div (by positivity)).mpr (by rw [mul_one]; exact hVT_gt.trans_le (le_max_left _ _))
    dsimp only [γ]; linarith [Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one hgt1)]
  exact ⟨hS, hVT_gt, hγ_lt⟩

private def stepZeroOneS : ℕ → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ :=
  fun t ↦ (if t = 0 then (0 : ℝ) else 1) • eyeAR (Fin 1)

private lemma stepZeroOne_props (T : ℕ) :
    (∀ t, (if t = 0 then (0 : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ) else
      Matrix.of fun (i : Fin 1) (j : Fin 1 × Fin 1) ↦ if i = j.2 then 1 else 0) =
      stepZeroOneS t) ∧ HasBoundedMultiStep 1 1 T stepZeroOneS :=
  ⟨fun t ↦ by ext i j; dsimp only [stepZeroOneS]; split_ifs <;> simp,
   hasBoundedMultiStep_smul_eyeAR zero_le_one le_rfl (fun _ ↦ by split_ifs <;> norm_num) T⟩

/-- **Erratum 7b** (`proofs.tex:517`): for $n = p = M = 1, T = 4, S_0 = 0, S_t = I_1$ ($t \ge 1$),
$V_T / (1 - \gamma) = 4 > 2 \log 4 = \sqrt{4M} \min(\sqrt{V_T T}, \log T)$. -/
theorem counterexample_corollary_min_vs_max :
    let M : ℝ := 1
    let T : ℕ := 4
    let S_I : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun i j ↦ if i = j.2 then 1 else 0
    let S : ℕ → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun t ↦ if t = 0 then 0 else S_I
    let V_T : ℝ := dynamicsPathLength T S
    let γ : ℝ := 1 - Real.sqrt (max V_T (Real.log (T : ℝ) ^ 2 / (T : ℝ)) / (4 * M * (T : ℝ)))
    HasBoundedMultiStep 1 M T S ∧ V_T = 1 ∧ γ = 3 / 4 ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      V_T / (1 - γ) = 4 ∧
      Real.sqrt (4 * M) * min (Real.sqrt (V_T * (T : ℝ))) (Real.log (T : ℝ)) = 2 * Real.log 4 ∧
      Real.sqrt (4 * M) * min (Real.sqrt (V_T * (T : ℝ))) (Real.log (T : ℝ)) < V_T / (1 - γ) := by
  obtain ⟨hS_pt, hS⟩ := stepZeroOne_props 4
  dsimp only; simp_rw [hS_pt]
  have hVT : dynamicsPathLength 4 stepZeroOneS = 1 := by
    rw [dynamicsPathLength_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one,
      show stepZeroOneS 1 - stepZeroOneS 0 = (1 : ℝ) • eyeAR (Fin 1) by simp [stepZeroOneS],
      show stepZeroOneS 2 - stepZeroOneS 1 = 0 by simp [stepZeroOneS],
      show stepZeroOneS 3 - stepZeroOneS 2 = 0 by simp [stepZeroOneS],
      show stepZeroOneS 4 - stepZeroOneS 3 = 0 by simp [stepZeroOneS],
      smul_eyeAR_frobNorm, frobNorm_zero]; norm_num
  have hlog4_lt : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    calc (4 : ℝ) < (27 / 10 : ℝ) ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hmax : max (dynamicsPathLength 4 stepZeroOneS)
      (Real.log ((4 : ℕ) : ℝ) ^ 2 / ((4 : ℕ) : ℝ)) = 1 := by
    rw [hVT]; norm_num; nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hγ : 1 - Real.sqrt (max (dynamicsPathLength 4 stepZeroOneS)
      (Real.log ((4 : ℕ) : ℝ) ^ 2 / ((4 : ℕ) : ℝ)) / (4 * 1 * ((4 : ℕ) : ℝ))) = 3 / 4 := by
    rw [hmax]; norm_num [show Real.sqrt (1 / 16 : ℝ) = 1 / 4 by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num]; simp]
  have hLHS : dynamicsPathLength 4 stepZeroOneS / (1 - (3 / 4 : ℝ)) = 4 := by rw [hVT]; norm_num
  have hRHS : Real.sqrt (4 * 1) * min (Real.sqrt (dynamicsPathLength 4 stepZeroOneS *
      ((4 : ℕ) : ℝ))) (Real.log ((4 : ℕ) : ℝ)) = 2 * Real.log 4 := by
    rw [hVT]; norm_num [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp,
      min_eq_right hlog4_lt.le]
  exact ⟨hS, hVT, hγ, by rw [hγ]; exact ⟨by norm_num, by norm_num⟩, by rw [hγ]; exact hLHS, hRHS,
    by rw [hγ, hLHS, hRHS]; linarith⟩

/-- **Erratum 6b** (`proofs.tex:124-128, 139, 147`): at $n = p = k = 1, t = -1$ with $S_0 = 0,
S_1 = I_1$, $\Delta_{1,-1} = S_{1|0} - S_{0|-1} = I_1 \neq 0$, whereas the sum
$\sum_{j=2}^k \|S_{t+j} - S_{t+j-1}\| = \sum_{j=2}^k \|S_{j-1} - S_{j-2}\|$ omitting the leading
$j = k + 1$ term vanishes. -/
theorem counterexample_lemmaC3_proof_missing_j1 :
    let S_I : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun i j ↦ if i = j.2 then 1 else 0
    let S : ℕ → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun t ↦ if t = 0 then 0 else S_I
    HasBoundedMultiStep 1 1 1 S ∧
      multiStepMatrix 1 S 0 1 - multiStepMatrix 1 S (-1) 1 = S_I ∧
      ‖multiStepMatrix 1 S 0 1 - multiStepMatrix 1 S (-1) 1‖ = 1 ∧
      Real.sqrt (1 : ℝ) * max (1 : ℝ) 1 ^ 2 *
        ∑ j ∈ Finset.Icc 2 1, ‖S (j - 1) - S (j - 2)‖ = 0 ∧
      Real.sqrt (1 : ℝ) * max (1 : ℝ) 1 ^ 2 *
        ∑ j ∈ Finset.Icc 2 1, ‖S (j - 1) - S (j - 2)‖ <
          ‖multiStepMatrix 1 S 0 1 - multiStepMatrix 1 S (-1) 1‖ := by
  obtain ⟨hS_pt, hS⟩ := stepZeroOne_props 1
  dsimp only; simp_rw [hS_pt]
  have hdiff : multiStepMatrix 1 stepZeroOneS 0 1 - multiStepMatrix 1 stepZeroOneS (-1) 1 =
      eyeAR (Fin 1) := by
    rw [multiStepMatrix_one Nat.one_pos, multiStepMatrix_one Nat.one_pos]; simp [stepZeroOneS]
  have hnorm : ‖multiStepMatrix 1 stepZeroOneS 0 1 -
      multiStepMatrix 1 stepZeroOneS (-1) 1‖ = 1 := by
    rw [hdiff, ← one_smul ℝ (eyeAR (Fin 1)), smul_eyeAR_opNorm]; norm_num
  have hempty : Real.sqrt (1 : ℝ) * max (1 : ℝ) 1 ^ 2 *
      ∑ j ∈ Finset.Icc 2 1, ‖stepZeroOneS (j - 1) - stepZeroOneS (j - 2)‖ = 0 := by simp
  exact ⟨hS, hdiff, hnorm, hempty, by rw [hempty, hnorm]; norm_num⟩

end PerturbationAndTuningCounterexamples

end Papers.arxiv_2402_10036

end
