module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiqi Liu, Xiaojing Shen, Zhiguo Wang,
   Fanqin Meng, Junfeng Wang, Pramod, Varshney, "Randomized Multiple Model Multiple Hypothesis
   Tracking", arXiv:2105.01379 (v1), https://arxiv.org/abs/2105.01379. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01379.StochasticRCMKF

import Mathlib.Probability.Independence.InfinitePi

/-!
# Proposition 1: Global Linear Minimum-Variance Optimality of the RCMKF

Formalizes Section 2.2, Proposition 1 (``, equations `RCKF_1`–`RCKF_8`) of
*Randomized Multiple Model Multiple Hypothesis Tracking* (`arXiv:2105.01379v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): deterministic moment/covariance
recursions, stochastic filter trajectory `rcmkfFilterSeq`, unbiasedness, exact error covariance
tracking, orthogonality against arbitrary affine measurement-history estimators, global Loewner,
trace/MMSE, and `P`-a.e. uniqueness optimality, and a concrete multi-step non-degenerate witness.
-/

public section

namespace Papers.arxiv_2105_01379

open Matrix MeasureTheory ProbabilityTheory BigOperators

universe u

/-! ### Deterministic recursions, stochastic trajectory,
  and affine estimators (`RCKF_1`–`RCKF_5`) -/

section SecondMomentRecursion
variable {n S : Type*} [Fintype n] [Fintype S] (Pf : ℕ → S → ℝ) (Fk : ℕ → S → Matrix n n ℝ)
  (Qk : ℕ → S → Matrix n n ℝ) (μ₀ : n → ℝ) (P₀ : Matrix n n ℝ)

/-- Deterministic state second-moment recursion `E[x_k x_k']` (`RCKF_8` and initial condition). -/
@[expose] def rcmkfSecondMomentSeq : ℕ → Matrix n n ℝ
  | 0 => initialStateSecondMoment μ₀ P₀
  | k + 1 => nextStateSecondMoment (Pf k) (Fk k) (Qk k) (rcmkfSecondMomentSeq k)

theorem rcmkfSecondMomentSeq_def :
    rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ = Nat.rec (initialStateSecondMoment μ₀ P₀)
      (fun k Exx ↦ nextStateSecondMoment (Pf k) (Fk k) (Qk k) Exx) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [rcmkfSecondMomentSeq, ih]
@[simp, grind =] theorem rcmkfSecondMomentSeq_zero :
    rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ 0 = initialStateSecondMoment μ₀ P₀ := rfl
@[simp, grind =] theorem rcmkfSecondMomentSeq_succ (k : ℕ) :
    rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1) =
      nextStateSecondMoment (Pf k) (Fk k) (Qk k) (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ k) := rfl
end SecondMomentRecursion

section FilterTrajectory
variable {n m S M Ω : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype S] [Fintype M]

private lemma rcmkfStep_secondMoment_val (Pf : S → ℝ) (Fk Qk : S → Matrix n n ℝ) (Ph : M → ℝ)
    (Hk : M → Matrix m n ℝ) (Rk : M → Matrix m m ℝ) (st : RCMKFState n) (z : m → ℝ) :
    (rcmkfStep Pf Fk Qk Ph Hk Rk st z).secondMoment =
      nextStateSecondMoment Pf Fk Qk st.secondMoment := rfl
private lemma rcmkfStep_errCov_val (Pf : S → ℝ) (Fk Qk : S → Matrix n n ℝ) (Ph : M → ℝ)
    (Hk : M → Matrix m n ℝ) (Rk : M → Matrix m m ℝ) (st : RCMKFState n) (z : m → ℝ) :
    (rcmkfStep Pf Fk Qk Ph Hk Rk st z).errCov = rcmkfUpdateCov (meanMeasMatrix Ph Hk)
      (rcmkfPredCov (meanStateMatrix Pf Fk) st.errCov
        (effectiveProcessCov Pf Fk Qk st.secondMoment))
      (effectiveMeasCov Ph Hk Rk (nextStateSecondMoment Pf Fk Qk st.secondMoment)) := rfl
private lemma rcmkfStep_xEst_val (Pf : S → ℝ) (Fk Qk : S → Matrix n n ℝ) (Ph : M → ℝ)
    (Hk : M → Matrix m n ℝ) (Rk : M → Matrix m m ℝ) (st : RCMKFState n) (z : m → ℝ) :
    (rcmkfStep Pf Fk Qk Ph Hk Rk st z).xEst = rcmkfUpdateState (meanMeasMatrix Ph Hk)
      (rcmkfPredCov (meanStateMatrix Pf Fk) st.errCov
        (effectiveProcessCov Pf Fk Qk st.secondMoment))
      (effectiveMeasCov Ph Hk Rk (nextStateSecondMoment Pf Fk Qk st.secondMoment))
      (rcmkfPredState (meanStateMatrix Pf Fk) st.xEst) z := rfl

variable (Pf : ℕ → S → ℝ) (Fk : ℕ → S → Matrix n n ℝ) (Qk : ℕ → S → Matrix n n ℝ)
  (Ph : ℕ → M → ℝ) (Hk : ℕ → M → Matrix m n ℝ) (Rk : ℕ → M → Matrix m m ℝ)
  (μ₀ : n → ℝ) (P₀ : Matrix n n ℝ)

/-- Deterministic posterior error covariance recursion `\mathbf{P}_{k|k}` (`RCKF_3`–`RCKF_5`). -/
@[expose] noncomputable def rcmkfErrCovSeq : ℕ → Matrix n n ℝ
  | 0 => P₀
  | k + 1 => rcmkfUpdateCov (meanMeasMatrix (Ph k) (Hk k))
      (rcmkfPredCov (meanStateMatrix (Pf k) (Fk k)) (rcmkfErrCovSeq k)
        (effectiveProcessCov (Pf k) (Fk k) (Qk k) (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ k)))
      (effectiveMeasCov (Ph k) (Hk k) (Rk k) (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1)))

/-- Deterministic one-step predicted error covariance `\mathbf{P}_{k+1|k}` (`RCKF_3`). -/
@[expose] noncomputable def rcmkfPredCovSeq (k : ℕ) : Matrix n n ℝ :=
  rcmkfPredCov (meanStateMatrix (Pf k) (Fk k)) (rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k)
    (effectiveProcessCov (Pf k) (Fk k) (Qk k) (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ k))

@[simp, grind =] theorem rcmkfErrCovSeq_zero :
    rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ 0 = P₀ := rfl
@[simp, grind =] theorem rcmkfPredCovSeq_eq (k : ℕ) :
    rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k = rcmkfPredCov (meanStateMatrix (Pf k) (Fk k))
      (rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k)
      (effectiveProcessCov (Pf k) (Fk k) (Qk k) (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ k)) := rfl
@[simp, grind =] theorem rcmkfErrCovSeq_succ (k : ℕ) :
    rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ (k + 1) =
      rcmkfUpdateCov (meanMeasMatrix (Ph k) (Hk k)) (rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k)
        (effectiveMeasCov (Ph k) (Hk k) (Rk k)
          (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1))) := rfl

variable (x₀ : Ω → n → ℝ) (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ)
  (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ)

/-- Stochastic RCMKF filter trajectory driven recursively by `rcmkfInitState` and `rcmkfStep`. -/
@[expose] noncomputable def rcmkfFilterSeq : ℕ → Ω → RCMKFState n
  | 0 => fun _ ↦ rcmkfInitState μ₀ P₀
  | k + 1 => fun ω ↦ rcmkfStep (Pf k) (Fk k) (Qk k) (Ph k) (Hk k) (Rk k)
      (rcmkfFilterSeq k ω) (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode k ω)

@[simp, grind =] theorem rcmkfFilterSeq_zero (ω : Ω) :
    rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode 0 ω = rcmkfInitState μ₀ P₀ := rfl
@[simp, grind =] theorem rcmkfFilterSeq_succ (k : ℕ) (ω : Ω) :
    rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode (k + 1) ω =
      rcmkfStep (Pf k) (Fk k) (Qk k) (Ph k) (Hk k) (Rk k)
        (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω)
        (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode k ω) := rfl
@[simp] theorem rcmkfFilterSeq_secondMoment_eq (k : ℕ) (ω : Ω) :
    (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).secondMoment =
      rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ k := by
  induction k with | zero => rfl | succ k ih => rw [rcmkfFilterSeq_succ, rcmkfStep_secondMoment_val,
    ih, rcmkfSecondMomentSeq_succ]
@[simp] theorem rcmkfFilterSeq_errCov_eq (k : ℕ) (ω : Ω) :
    (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).errCov =
      rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k := by
  induction k with | zero => rfl | succ k ih => rw [rcmkfFilterSeq_succ, rcmkfStep_errCov_val, ih,
    rcmkfFilterSeq_secondMoment_eq, rcmkfErrCovSeq_succ, rcmkfPredCovSeq_eq,
    rcmkfSecondMomentSeq_succ]
@[simp] theorem rcmkfFilterSeq_xEst_zero (ω : Ω) :
    (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode 0 ω).xEst = μ₀ := rfl

/-- Filter state estimate recursion (`RCKF_1` & `RCKF_2`) for `rcmkfFilterSeq`. -/
theorem rcmkfFilterSeq_xEst_succ (k : ℕ) (ω : Ω) :
    (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode (k + 1) ω).xEst =
      rcmkfUpdateState (meanMeasMatrix (Ph k) (Hk k)) (rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k)
        (effectiveMeasCov (Ph k) (Hk k) (Rk k) (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1)))
        (rcmkfPredState (meanStateMatrix (Pf k) (Fk k))
          (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst)
        (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode k ω) := by
  rw [rcmkfFilterSeq_succ, rcmkfStep_xEst_val, rcmkfFilterSeq_errCov_eq,
    rcmkfFilterSeq_secondMoment_eq, rcmkfPredCovSeq_eq, rcmkfSecondMomentSeq_succ]

private lemma predError_pt (k : ℕ) (ω : Ω) :
    rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω - rcmkfPredState (meanStateMatrix (Pf k) (Fk k))
        (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst =
      meanStateMatrix (Pf k) (Fk k) *ᵥ (rcmkfStateSeq Fk x₀ σF vMode k ω -
          (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) +
        rcmkfEffProcessNoise Pf Fk x₀ σF vMode k ω := by
  rw [rcmkfStateSeq_succ_eq_mean_add_eff Pf Fk x₀ σF vMode k ω]; exact rcmkfPredError_eq ..

private lemma oneStepError_pt (k : ℕ) (G : Matrix n m ℝ) (ω : Ω) :
    let Hbar := meanMeasMatrix (Ph k) (Hk k)
    let xPred := rcmkfPredState (meanStateMatrix (Pf k) (Fk k))
      (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst
    rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω -
        (xPred + G *ᵥ (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode k ω - Hbar *ᵥ xPred)) =
      (1 - G * Hbar) *ᵥ (rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω - xPred) -
        G *ᵥ rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k ω := by
  dsimp only; rw [rcmkfMeasSeq_eq_mean_add_eff Fk Ph Hk x₀ σF vMode σH wMode k ω]
  exact posteriorError_linearGain_eq ..
end FilterTrajectory

section AffineEstimators
variable {n m S M Ω : Type*} [Fintype n] [Fintype m]
  (Fk : ℕ → S → Matrix n n ℝ) (Hk : ℕ → M → Matrix m n ℝ) (x₀ : Ω → n → ℝ)
  (σF : ℕ → Ω → S) (vMode : ℕ → Ω → S → n → ℝ) (σH : ℕ → Ω → M) (wMode : ℕ → Ω → M → m → ℝ)

/-- General affine estimator of `x_k` from the measurement history `z_1, ..., z_k`. -/
@[expose] def affineMeasEstimator (k : ℕ) (c : n → ℝ) (A : Fin k → Matrix n m ℝ) (ω : Ω) :
    n → ℝ := c + ∑ j : Fin k, A j *ᵥ rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode j.1 ω
theorem affineMeasEstimator_def (k : ℕ) (c : n → ℝ) (A : Fin k → Matrix n m ℝ) :
    affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c A =
      fun ω ↦ c + ∑ j : Fin k, A j *ᵥ rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode j.1 ω := rfl
@[simp, grind =] theorem affineMeasEstimator_apply (k : ℕ) (c : n → ℝ) (A : Fin k → Matrix n m ℝ)
    (ω : Ω) : affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c A ω =
      c + ∑ j : Fin k, A j *ᵥ rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode j.1 ω := rfl
end AffineEstimators

/-! ### Private `MemLp` and second-moment helpers -/

section PrivateMomentHelpers
variable {Ω ι ι' κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma memLp_vec_add {X Y : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) (i : ι) : MemLp (fun ω ↦ (X ω + Y ω) i) 2 P :=
  (hX i).add (hY i)
private lemma memLp_vec_sub {X Y : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) (i : ι) : MemLp (fun ω ↦ (X ω - Y ω) i) 2 P :=
  (hX i).sub (hY i)
private lemma vecSecondMoment_mulVec_eq [Fintype ι] (A : Matrix ι' ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    vecSecondMoment P (fun ω ↦ A *ᵥ X ω) = A * vecSecondMoment P X * Aᵀ := by
  rw [vecSecondMoment_eq_vecCrossMoment,
    vecCrossMoment_mulVec_right A (fun i ↦ memLp_mulVec A hX i) hX,
    vecCrossMoment_mulVec_left A hX hX, ← vecSecondMoment_eq_vecCrossMoment]
private lemma vecSecondMoment_add_of_cross_zero {X Y : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P)
    (hXY : vecCrossMoment P X Y = 0) :
    vecSecondMoment P (fun ω ↦ X ω + Y ω) = vecSecondMoment P X + vecSecondMoment P Y := by
  have hYX : vecCrossMoment P Y X = 0 := by rw [← vecCrossMoment_transpose, hXY, transpose_zero]
  rw [vecSecondMoment_eq_vecCrossMoment, vecCrossMoment_add_left hX hY (memLp_vec_add hX hY),
    vecCrossMoment_add_right hX hX hY, vecCrossMoment_add_right hY hX hY, hXY, hYX, add_zero,
    zero_add, ← vecSecondMoment_eq_vecCrossMoment, ← vecSecondMoment_eq_vecCrossMoment]
private lemma vecSecondMoment_sub_of_cross_zero {X Y : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P)
    (hXY : vecCrossMoment P X Y = 0) :
    vecSecondMoment P (fun ω ↦ X ω - Y ω) = vecSecondMoment P X + vecSecondMoment P Y := by
  have hYX : vecCrossMoment P Y X = 0 := by rw [← vecCrossMoment_transpose, hXY, transpose_zero]
  rw [vecSecondMoment_eq_vecCrossMoment, vecCrossMoment_sub_left hX hY (memLp_vec_sub hX hY),
    vecCrossMoment_sub_right hX hX hY, vecCrossMoment_sub_right hY hX hY, hXY, hYX, sub_zero,
    zero_sub, sub_neg_eq_add, ← vecSecondMoment_eq_vecCrossMoment,
    ← vecSecondMoment_eq_vecCrossMoment]
private lemma vecCrossMoment_const_right_eq_zero {X : Ω → ι → ℝ} (hmean : vecMean P X = 0)
    (c : κ → ℝ) : vecCrossMoment P X (fun _ ↦ c) = 0 := by
  ext i j; simp only [vecCrossMoment_apply, Matrix.zero_apply, integral_mul_const,
    show ∫ ω, X ω i ∂P = 0 from congr_fun hmean i, zero_mul]
private lemma vecCrossMoment_finsetSum_right {α : Type*} (s : Finset α) {X : Ω → ι → ℝ}
    {Y : α → Ω → κ → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ a ∈ s, ∀ j, MemLp (fun ω ↦ Y a ω j) 2 P) :
    vecCrossMoment P X (fun ω ↦ ∑ a ∈ s, Y a ω) = ∑ a ∈ s, vecCrossMoment P X (Y a) := by
  ext i j; simp only [vecCrossMoment_apply, Finset.sum_apply, Finset.mul_sum, Matrix.sum_apply]
  exact integral_finsetSum s fun a ha ↦ (hX i).integrable_mul (hY a ha j)
private lemma cross_gain_innov_eq_zero {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) {Ppred : Matrix n n ℝ} {Rtilde : Matrix m m ℝ} (hP : Ppred.PosSemidef)
    (hR : Rtilde.PosSemidef) {ePred : Ω → n → ℝ} {wTilde : Ω → m → ℝ}
    (heLp : ∀ i, MemLp (fun ω ↦ ePred ω i) 2 P) (hwLp : ∀ j, MemLp (fun ω ↦ wTilde ω j) 2 P)
    (he2 : vecSecondMoment P ePred = Ppred) (hw2 : vecSecondMoment P wTilde = Rtilde)
    (hew : vecCrossMoment P ePred wTilde = 0) :
    let K := rcmkfGain Hbar Ppred Rtilde
    vecCrossMoment P (fun ω ↦ (1 - K * Hbar) *ᵥ ePred ω - K *ᵥ wTilde ω)
      (fun ω ↦ Hbar *ᵥ ePred ω + wTilde ω) = 0 := by
  dsimp only; set K := rcmkfGain Hbar Ppred Rtilde
  have hKS := rcmkfGain_mul_innovCov Hbar Ppred Rtilde hP.isHermitian hR.isHermitian
    (rcmkfInnovCov_mul_pinv_mul_eq_of_posSemidef Hbar Ppred Rtilde hP hR)
  have hwe : vecCrossMoment P wTilde ePred = 0 := by
    rw [← vecCrossMoment_transpose, hew, transpose_zero]
  have hinnovLp := memLp_vec_add (fun l ↦ memLp_mulVec Hbar heLp l) hwLp
  rw [vecCrossMoment_sub_left (fun i ↦ memLp_mulVec (1 - K * Hbar) heLp i)
      (fun i ↦ memLp_mulVec K hwLp i) hinnovLp,
    vecCrossMoment_mulVec_left (1 - K * Hbar) heLp hinnovLp, vecCrossMoment_mulVec_left K hwLp
      hinnovLp, vecCrossMoment_add_right heLp (fun l ↦ memLp_mulVec Hbar heLp l) hwLp,
    vecCrossMoment_add_right hwLp (fun l ↦ memLp_mulVec Hbar heLp l) hwLp,
    vecCrossMoment_mulVec_right Hbar heLp heLp, vecCrossMoment_mulVec_right Hbar hwLp heLp, hew,
    hwe, Matrix.zero_mul, add_zero, zero_add, ← vecSecondMoment_eq_vecCrossMoment,
    ← vecSecondMoment_eq_vecCrossMoment, he2,
    hw2, show (1 - K * Hbar) * (Ppred * Hbarᵀ) - K * Rtilde = Ppred * Hbarᵀ -
      K * rcmkfInnovCov Hbar Ppred Rtilde from by
        rw [rcmkfInnovCov_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add]
        simp only [Matrix.mul_assoc]; abel, hKS, sub_self]
end PrivateMomentHelpers

/-! ### System connection (`RCKF_6`–`RCKF_8`), unbiasedness, covariance tracking,
  and Proposition 1 -/

section SystemProposition1
variable {n m S M : Type u} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [Fintype M] [DecidableEq M] [MeasurableSpace M] [DiscreteMeasurableSpace M]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Pf : ℕ → S → ℝ} {Fk : ℕ → S → Matrix n n ℝ} {Qk : ℕ → S → Matrix n n ℝ}
  {Ph : ℕ → M → ℝ} {Hk : ℕ → M → Matrix m n ℝ} {Rk : ℕ → M → Matrix m m ℝ}
  {μ₀ : n → ℝ} {P₀ : Matrix n n ℝ} {x₀ : Ω → n → ℝ} {σF : ℕ → Ω → S}
  {vMode : ℕ → Ω → S → n → ℝ} {σH : ℕ → Ω → M} {wMode : ℕ → Ω → M → m → ℝ}

/-- Condition 2 independence: state `x_k` is independent of the transition mode `σF k`. -/
theorem IsRCMKFSystem.indepFun_stateSeq_modeF
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    IndepFun (rcmkfStateSeq Fk x₀ σF vMode k) (σF k) P :=
  indepFun_of_factorsThroughShocks_disjoint h.indep h.meas
    (by rw [Finset.disjoint_singleton_right]; simp)
    (factorsThroughShocks_stateSeq Fk x₀ σF vMode σH wMode k)
    (factorsThroughShocks_shock (.modeF k) (Finset.mem_singleton_self _))
/-- Condition 2 independence: state `x_{k+1}` is independent of the measurement mode `σH k`. -/
theorem IsRCMKFSystem.indepFun_stateSeq_modeH
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    IndepFun (rcmkfStateSeq Fk x₀ σF vMode (k + 1)) (σH k) P :=
  indepFun_of_factorsThroughShocks_disjoint h.indep h.meas
    (by rw [Finset.disjoint_singleton_right]; simp)
    (factorsThroughShocks_stateSeq Fk x₀ σF vMode σH wMode (k + 1))
    (factorsThroughShocks_shock (.modeH k) (Finset.mem_singleton_self _))
/-- Equation `RCKF_8`: `rcmkfSecondMomentSeq` tracks `E[x_k x_k']` exactly. -/
theorem IsRCMKFSystem.rcmkfSecondMomentSeq_eq_vecSecondMoment
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ k = vecSecondMoment P (rcmkfStateSeq Fk x₀ σF vMode k) := by
  induction k with
  | zero => exact (h.vecSecondMoment_stateSeq_zero).symm
  | succ k ih => rw [rcmkfSecondMomentSeq_succ, ih, ← h.vecSecondMoment_stateSeq_succ k]
/-- Equation `RCKF_6`: `effectiveProcessCov` equals `E[\tilde{v}_k \tilde{v}_k']`. -/
theorem IsRCMKFSystem.effectiveProcessCov_eq_vecSecondMoment
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    effectiveProcessCov (Pf k) (Fk k) (Qk k) (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ k) =
      vecSecondMoment P (rcmkfEffProcessNoise Pf Fk x₀ σF vMode k) := by
  rw [h.rcmkfSecondMomentSeq_eq_vecSecondMoment k, ← h.vecSecondMoment_effProcessNoise k]
/-- Equation `RCKF_7`: `effectiveMeasCov` equals `E[\tilde{w}_{k+1} \tilde{w}_{k+1}']`. -/
theorem IsRCMKFSystem.effectiveMeasCov_eq_vecSecondMoment
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    effectiveMeasCov (Ph k) (Hk k) (Rk k) (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1)) =
      vecSecondMoment P (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k) := by
  rw [h.rcmkfSecondMomentSeq_eq_vecSecondMoment (k + 1), ← h.vecSecondMoment_effMeasNoise k]
theorem IsRCMKFSystem.posSemidef_rcmkfErrCovSeq
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    (rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k).PosSemidef := by
  induction k with
  | zero => exact h.posSemidef_P₀
  | succ k ih =>
      refine posSemidef_rcmkfUpdateCov _ _ _ (posSemidef_rcmkfPredCov _ _ _ ih ?_) ?_
      · rw [h.effectiveProcessCov_eq_vecSecondMoment k]
        exact posSemidef_vecSecondMoment (h.memLp_effProcessNoise k)
      · rw [h.effectiveMeasCov_eq_vecSecondMoment k]
        exact posSemidef_vecSecondMoment (h.memLp_effMeasNoise k)
theorem IsRCMKFSystem.posSemidef_rcmkfPredCovSeq
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    (rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k).PosSemidef :=
  posSemidef_rcmkfPredCov _ _ _ (h.posSemidef_rcmkfErrCovSeq k) (by
    rw [h.effectiveProcessCov_eq_vecSecondMoment k]
    exact posSemidef_vecSecondMoment (h.memLp_effProcessNoise k))

theorem IsRCMKFSystem.factorsThroughShocks_filterEst
    (_h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    FactorsThroughShocks x₀ σF vMode σH wMode (pastObsShocks k)
      (fun ω ↦ (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) := by
  induction k with
  | zero => exact factorsThroughShocks_const (pastObsShocks 0) μ₀
  | succ k ih =>
      set xF := rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode
      set K := rcmkfGain (meanMeasMatrix (Ph k) (Hk k)) (rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k)
        (effectiveMeasCov (Ph k) (Hk k) (Rk k) (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1)))
      have hpred := factorsThroughShocks_mulVec (meanStateMatrix (Pf k) (Fk k))
        (factorsThroughShocks_mono (pastObsShocks_mono (Nat.le_succ k)) ih)
      have hinnov := factorsThroughShocks_sub (factorsThroughShocks_measSeq Fk Hk x₀ σF vMode
        σH wMode k) (factorsThroughShocks_mulVec (meanMeasMatrix (Ph k) (Hk k)) hpred)
      rw [show (fun ω ↦ (xF (k + 1) ω).xEst) = fun ω ↦ meanStateMatrix (Pf k) (Fk k) *ᵥ
            (xF k ω).xEst + K *ᵥ (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode k ω -
              meanMeasMatrix (Ph k) (Hk k) *ᵥ (meanStateMatrix (Pf k) (Fk k) *ᵥ (xF k ω).xEst))
          from funext fun ω ↦ rcmkfFilterSeq_xEst_succ ..]
      exact factorsThroughShocks_add hpred (factorsThroughShocks_mulVec K hinnov)

theorem IsRCMKFSystem.memLp_filterEst
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) (i : n) :
    MemLp (fun ω ↦ (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst i)
      2 P := by
  induction k generalizing i with
  | zero => exact memLp_const (μ₀ i)
  | succ k ih =>
      set xF := rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode
      set K := rcmkfGain (meanMeasMatrix (Ph k) (Hk k)) (rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k)
        (effectiveMeasCov (Ph k) (Hk k) (Rk k) (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1)))
      have hpred : ∀ l, MemLp (fun ω ↦ (meanStateMatrix (Pf k) (Fk k) *ᵥ (xF k ω).xEst) l) 2 P :=
        fun l ↦ memLp_mulVec _ ih l
      have hinnov : ∀ j, MemLp (fun ω ↦ (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode k ω -
          meanMeasMatrix (Ph k) (Hk k) *ᵥ (meanStateMatrix (Pf k) (Fk k) *ᵥ (xF k ω).xEst)) j)
          2 P := fun j ↦ (h.memLp_measSeq k j).sub (memLp_mulVec _ hpred j)
      rw [show (fun ω ↦ (xF (k + 1) ω).xEst i) = fun ω ↦ (meanStateMatrix (Pf k) (Fk k) *ᵥ
            (xF k ω).xEst) i + (K *ᵥ (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode k ω -
              meanMeasMatrix (Ph k) (Hk k) *ᵥ (meanStateMatrix (Pf k) (Fk k) *ᵥ (xF k ω).xEst))) i
          from funext fun ω ↦ congr_fun (rcmkfFilterSeq_xEst_succ ..) i]
      exact (hpred i).add (memLp_mulVec K hinnov i)

/-- Unbiasedness of the RCMKF posterior state estimate: `E[x_k - x_{k|k}] = 0`. -/
theorem IsRCMKFSystem.vecMean_filterError_eq_zero
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecMean P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode k ω -
      (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) = 0 := by
  induction k with
  | zero =>
      simp only [rcmkfStateSeq_zero, rcmkfFilterSeq_xEst_zero]
      rw [vecMean_sub (fun i ↦ (h.memLpInit i).integrable one_le_two)
        (fun i ↦ integrable_const (μ₀ i)), h.meanInit, vecMean_const, sub_self]
  | succ k ih =>
      set xS := rcmkfStateSeq Fk x₀ σF vMode
      set xF := rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode
      set Fbar := meanStateMatrix (Pf k) (Fk k); set Hbar := meanMeasMatrix (Ph k) (Hk k)
      set K := rcmkfGain Hbar (rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k)
        (effectiveMeasCov (Ph k) (Hk k) (Rk k) (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1)))
      have hekLp := memLp_vec_sub (h.memLp_stateSeq k) (h.memLp_filterEst k)
      have hePredLp : ∀ i, MemLp (fun ω ↦ (xS (k + 1) ω - rcmkfPredState Fbar (xF k ω).xEst) i)
          2 P := memLp_vec_sub (h.memLp_stateSeq (k + 1))
        (fun i ↦ memLp_mulVec Fbar (h.memLp_filterEst k) i)
      have hePredMean : vecMean P (fun ω ↦ xS (k + 1) ω - rcmkfPredState Fbar (xF k ω).xEst) =
          0 := by
        rw [funext (predError_pt Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k),
          vecMean_add (fun i ↦ (memLp_mulVec Fbar hekLp i).integrable one_le_two)
            (fun i ↦ (h.memLp_effProcessNoise k i).integrable one_le_two),
          vecMean_mulVec Fbar (fun i ↦ (hekLp i).integrable one_le_two), ih, mulVec_zero,
          h.vecMean_effProcessNoise k, add_zero]
      have hpt : (fun ω ↦ xS (k + 1) ω - (xF (k + 1) ω).xEst) = fun ω ↦ (1 - K * Hbar) *ᵥ
          (xS (k + 1) ω - rcmkfPredState Fbar (xF k ω).xEst) -
            K *ᵥ rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k ω := by
        ext ω i; simpa only [Pi.sub_apply, rcmkfFilterSeq_xEst_succ, rcmkfUpdateState_def, xS, xF,
          Fbar, Hbar, K] using congr_fun (oneStepError_pt Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode
          σH wMode k K ω) i
      rw [hpt, vecMean_sub (fun i ↦ (memLp_mulVec (1 - K * Hbar) hePredLp i).integrable one_le_two)
          (fun i ↦ (memLp_mulVec K (h.memLp_effMeasNoise k) i).integrable one_le_two),
        vecMean_mulVec (1 - K * Hbar) (fun i ↦ (hePredLp i).integrable one_le_two), hePredMean,
        mulVec_zero, vecMean_mulVec K (fun j ↦ (h.memLp_effMeasNoise k j).integrable one_le_two),
        h.vecMean_effMeasNoise k, mulVec_zero, sub_self]

/-- Unbiasedness of the RCMKF one-step predicted estimate: `E[x_{k+1} - x_{k+1|k}] = 0`. -/
theorem IsRCMKFSystem.vecMean_predError_eq_zero
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecMean P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω -
      rcmkfPredState (meanStateMatrix (Pf k) (Fk k))
        (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) = 0 := by
  have hekLp := memLp_vec_sub (h.memLp_stateSeq k) (h.memLp_filterEst k)
  rw [funext (predError_pt Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k),
    vecMean_add (fun i ↦ (memLp_mulVec _ hekLp i).integrable one_le_two)
      (fun i ↦ (h.memLp_effProcessNoise k i).integrable one_le_two),
    vecMean_mulVec _ (fun i ↦ (hekLp i).integrable one_le_two), h.vecMean_filterError_eq_zero k,
    mulVec_zero, h.vecMean_effProcessNoise k, add_zero]

private lemma IsRCMKFSystem.cross_err_effV
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecCrossMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode k ω -
        (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst)
      (rcmkfEffProcessNoise Pf Fk x₀ σF vMode k) = 0 :=
  (h.vecCrossMoment_effProcessNoise_of_disjoint k
    (by rw [Finset.disjoint_left]; rintro (_ | _ | _ | _ | _) h1 h2 <;> simp at h1 h2 <;> omega)
    (factorsThroughShocks_sub (factorsThroughShocks_mono (pastStateShocks_subset_pastObsShocks k)
      (factorsThroughShocks_stateSeq Fk x₀ σF vMode σH wMode k))
        (h.factorsThroughShocks_filterEst k))
    (memLp_vec_sub (h.memLp_stateSeq k) (h.memLp_filterEst k))).2
private lemma IsRCMKFSystem.cross_predErr_effW
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecCrossMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω -
        rcmkfPredState (meanStateMatrix (Pf k) (Fk k))
          (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst)
      (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k) = 0 :=
  (h.vecCrossMoment_effMeasNoise_of_disjoint k
    (by rw [Finset.disjoint_left]; rintro (_ | _ | _ | _ | _) h1 h2 <;> simp at h1 h2 <;> omega)
    (factorsThroughShocks_sub (factorsThroughShocks_mono Finset.subset_union_left
      (factorsThroughShocks_stateSeq Fk x₀ σF vMode σH wMode (k + 1)))
      (factorsThroughShocks_mono Finset.subset_union_right
        (factorsThroughShocks_mulVec _ (h.factorsThroughShocks_filterEst k))))
    (memLp_vec_sub (h.memLp_stateSeq (k + 1)) (fun i ↦ memLp_mulVec _ (h.memLp_filterEst k) i))).2
private lemma IsRCMKFSystem.predCov_of_errCov
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ)
    (hk : vecSecondMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode k ω -
        (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) =
      rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k) :
    vecSecondMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω -
        rcmkfPredState (meanStateMatrix (Pf k) (Fk k))
          (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) =
      rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k := by
  set Fbar := meanStateMatrix (Pf k) (Fk k)
  have heLp := memLp_vec_sub (h.memLp_stateSeq k) (h.memLp_filterEst k)
  rw [funext (predError_pt Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k),
    vecSecondMoment_add_of_cross_zero (fun i ↦ memLp_mulVec Fbar heLp i)
      (h.memLp_effProcessNoise k) (by rw [vecCrossMoment_mulVec_left Fbar heLp
        (h.memLp_effProcessNoise k), h.cross_err_effV k, Matrix.mul_zero]),
    vecSecondMoment_mulVec_eq Fbar heLp, hk, ← h.effectiveProcessCov_eq_vecSecondMoment k,
    rcmkfPredCovSeq_eq, rcmkfPredCov_def]
private lemma IsRCMKFSystem.joseph_of_predCov
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) (G : Matrix n m ℝ)
    (hpred : vecSecondMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω -
        rcmkfPredState (meanStateMatrix (Pf k) (Fk k))
          (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) =
      rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k) :
    let Hbar := meanMeasMatrix (Ph k) (Hk k)
    let xPred : Ω → n → ℝ := fun ω ↦ rcmkfPredState (meanStateMatrix (Pf k) (Fk k))
      (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst
    vecSecondMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω -
        (xPred ω + G *ᵥ (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode k ω - Hbar *ᵥ xPred ω))) =
      josephPosteriorCov Hbar (rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k)
        (effectiveMeasCov (Ph k) (Hk k) (Rk k)
          (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1))) G := by
  dsimp only; set Fbar := meanStateMatrix (Pf k) (Fk k); set Hbar := meanMeasMatrix (Ph k) (Hk k)
  set ePred : Ω → n → ℝ := fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω -
    rcmkfPredState Fbar (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst
  have hePredLp : ∀ i, MemLp (fun ω ↦ ePred ω i) 2 P :=
    memLp_vec_sub (h.memLp_stateSeq (k + 1)) (fun i ↦ memLp_mulVec Fbar (h.memLp_filterEst k) i)
  rw [funext (oneStepError_pt Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k G)]
  change vecSecondMoment P (fun ω ↦ (1 - G * Hbar) *ᵥ ePred ω -
      G *ᵥ rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k ω) = _
  rw [vecSecondMoment_sub_of_cross_zero (fun i ↦ memLp_mulVec (1 - G * Hbar) hePredLp i)
      (fun i ↦ memLp_mulVec G (h.memLp_effMeasNoise k) i) (by
        rw [vecCrossMoment_mulVec_right G (fun i ↦ memLp_mulVec (1 - G * Hbar) hePredLp i)
            (h.memLp_effMeasNoise k), vecCrossMoment_mulVec_left (1 - G * Hbar) hePredLp
            (h.memLp_effMeasNoise k), h.cross_predErr_effW k, Matrix.mul_zero, Matrix.zero_mul]),
    vecSecondMoment_mulVec_eq (1 - G * Hbar) hePredLp,
    vecSecondMoment_mulVec_eq G (h.memLp_effMeasNoise k), hpred,
    ← h.effectiveMeasCov_eq_vecSecondMoment k, josephPosteriorCov_def]

/-- Exact posterior error second-moment tracking: `E[(x_k - x_{k|k})(x_k - x_{k|k})'] = P_{k|k}`.
-/
theorem IsRCMKFSystem.vecSecondMoment_filterError_eq
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecSecondMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode k ω -
      (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) =
      rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k := by
  induction k with
  | zero =>
      rw [vecSecondMoment_eq_vecCov_of_vecMean_eq_zero (h.vecMean_filterError_eq_zero 0),
        rcmkfErrCovSeq_zero]
      exact (vecCov_sub_const (fun i ↦ (h.memLpInit i).integrable one_le_two) μ₀).trans h.covInit
  | succ k ih =>
      set Hbar := meanMeasMatrix (Ph k) (Hk k)
      set Ppred := rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k
      set Rtilde := effectiveMeasCov (Ph k) (Hk k) (Rk k)
        (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1))
      have hPpred := h.posSemidef_rcmkfPredCovSeq k
      have hRtilde : Rtilde.PosSemidef := by
        rw [show Rtilde = vecSecondMoment P (rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k)
          from h.effectiveMeasCov_eq_vecSecondMoment k]
        exact posSemidef_vecSecondMoment (h.memLp_effMeasNoise k)
      have hJ := h.joseph_of_predCov k (rcmkfGain Hbar Ppred Rtilde) (h.predCov_of_errCov k ih)
      simp_rw [rcmkfFilterSeq_xEst_succ, rcmkfUpdateState_def]
      rw [hJ, rcmkfErrCovSeq_succ]
      exact josephPosteriorCov_rcmkfGain Hbar Ppred Rtilde hPpred.isHermitian hRtilde.isHermitian
        (rcmkfInnovCov_mul_pinv_mul_eq_of_posSemidef Hbar Ppred Rtilde hPpred hRtilde)
theorem IsRCMKFSystem.vecSecondMoment_predError_eq
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecSecondMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω -
      rcmkfPredState (meanStateMatrix (Pf k) (Fk k))
        (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) =
      rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k :=
  h.predCov_of_errCov k (h.vecSecondMoment_filterError_eq k)
theorem IsRCMKFSystem.vecCov_filterError_eq
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecCov P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode k ω -
      (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) =
      rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k := by
  rw [← vecSecondMoment_eq_vecCov_of_vecMean_eq_zero (h.vecMean_filterError_eq_zero k),
    h.vecSecondMoment_filterError_eq k]
theorem IsRCMKFSystem.vecCov_predError_eq
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    vecCov P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω -
      rcmkfPredState (meanStateMatrix (Pf k) (Fk k))
        (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) =
      rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k := by
  rw [← vecSecondMoment_eq_vecCov_of_vecMean_eq_zero (h.vecMean_predError_eq_zero k),
    h.vecSecondMoment_predError_eq k]
/-- Single-step linear gain update achieves `josephPosteriorCov` and matches
`rcmkfFilterSeq (k + 1)` at `G = rcmkfGain`. -/
theorem IsRCMKFSystem.oneStepLinearGain_errorCov_eq_joseph
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) (G : Matrix n m ℝ) :
    let Hbar := meanMeasMatrix (Ph k) (Hk k)
    let xPred : Ω → n → ℝ := fun ω ↦ rcmkfPredState (meanStateMatrix (Pf k) (Fk k))
      (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst
    vecSecondMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode (k + 1) ω -
        (xPred ω + G *ᵥ (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode k ω - Hbar *ᵥ xPred ω))) =
      josephPosteriorCov Hbar (rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k)
        (effectiveMeasCov (Ph k) (Hk k) (Rk k)
          (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1))) G :=
  h.joseph_of_predCov k G (h.vecSecondMoment_predError_eq k)

theorem IsRCMKFSystem.memLp_affineMeasEstimator
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode)
    (k : ℕ) (c : n → ℝ) (A : Fin k → Matrix n m ℝ) (i : n) :
    MemLp (fun ω ↦ affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c A ω i) 2 P :=
  (memLp_const (c i)).add (by
    simpa only [Finset.sum_apply] using memLp_finsetSum Finset.univ
      fun j _ ↦ memLp_mulVec (A j) (h.memLp_measSeq j.1) i)

/-- The RCMKF state estimate `x_{k|k}` is an affine function of `z_1, ..., z_k`. -/
theorem IsRCMKFSystem.exists_affineMeasEstimator_filterEst
    (_h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    ∃ (c : n → ℝ) (A : Fin k → Matrix n m ℝ), ∀ ω,
      (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst =
        affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c A ω := by
  induction k with
  | zero => exact ⟨μ₀, Fin.elim0, fun ω ↦ by simp [affineMeasEstimator_apply]⟩
  | succ k ih =>
      rcases ih with ⟨c, A, hA⟩
      set Fbar := meanStateMatrix (Pf k) (Fk k); set Hbar := meanMeasMatrix (Ph k) (Hk k)
      set K := rcmkfGain Hbar (rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k)
        (effectiveMeasCov (Ph k) (Hk k) (Rk k) (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1)))
      set L : Matrix n n ℝ := (1 - K * Hbar) * Fbar
      set zS := rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode
      refine ⟨L *ᵥ c, Fin.snoc (fun j : Fin k ↦ L * A j) K, fun ω ↦ ?_⟩
      rw [rcmkfFilterSeq_xEst_succ, rcmkfUpdateState_def, rcmkfPredState_def,
        affineMeasEstimator_apply, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
      have hlin : ∀ v : n → ℝ, Fbar *ᵥ v + K *ᵥ (zS k ω - Hbar *ᵥ (Fbar *ᵥ v)) =
          L *ᵥ v + K *ᵥ zS k ω := fun v ↦ by
        ext i; simp only [L, Pi.add_apply, Pi.sub_apply, mulVec_sub, mulVec_mulVec, Matrix.sub_mul,
          Matrix.one_mul, sub_mulVec, Matrix.mul_assoc]; ring
      have hmulSum : L *ᵥ (c + ∑ j : Fin k, A j *ᵥ zS j.1 ω) =
          L *ᵥ c + ∑ j : Fin k, (L * A j) *ᵥ zS j.1 ω := by
        rw [mulVec_add, show L *ᵥ (∑ j : Fin k, A j *ᵥ zS j.1 ω) = ∑ j : Fin k, L *ᵥ
          (A j *ᵥ zS j.1 ω) from map_sum (Matrix.mulVecLin L) _ _]; simp_rw [mulVec_mulVec]
      rw [hlin, hA ω, affineMeasEstimator_apply, hmulSum, add_assoc]

private lemma IsRCMKFSystem.cross_affine_zero
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode)
    {k : ℕ} {e : Ω → n → ℝ} (heLp : ∀ i, MemLp (fun ω ↦ e ω i) 2 P) (heMean : vecMean P e = 0)
    (heMeas : ∀ {j : ℕ}, j < k →
      vecCrossMoment P e (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode j) = 0)
    (c : n → ℝ) (A : Fin k → Matrix n m ℝ) :
    vecCrossMoment P e (affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c A) = 0 := by
  have hsumLp : ∀ i, MemLp (fun ω ↦ (∑ j : Fin k,
      A j *ᵥ rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode j.1 ω) i) 2 P := fun i ↦ by
    simpa only [Finset.sum_apply] using memLp_finsetSum Finset.univ fun j _ ↦
      memLp_mulVec (A j) (h.memLp_measSeq j.1) i
  rw [affineMeasEstimator_def, vecCrossMoment_add_right heLp (fun i ↦ memLp_const (c i)) hsumLp,
    vecCrossMoment_const_right_eq_zero heMean c, zero_add,
    vecCrossMoment_finsetSum_right Finset.univ heLp
      (fun j _ i ↦ memLp_mulVec (A j) (h.memLp_measSeq j.1) i)]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [vecCrossMoment_mulVec_right (A j) heLp (h.memLp_measSeq j.1), heMeas j.2, Matrix.zero_mul]

/-- **Orthogonality Principle**: `x_k - x_{k|k}` is orthogonal to every measurement `z_{j+1}` for
`j < k`. -/
theorem IsRCMKFSystem.vecCrossMoment_filterError_measSeq
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) {k j : ℕ} (hjk : j < k) :
    vecCrossMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode k ω -
        (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst)
      (rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode j) = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
      set xS := rcmkfStateSeq Fk x₀ σF vMode; set zS := rcmkfMeasSeq Fk Hk x₀ σF vMode σH wMode
      set xF := rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode
      set Fbar := meanStateMatrix (Pf k) (Fk k); set Hbar := meanMeasMatrix (Ph k) (Hk k)
      set Ppred := rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k
      set Rtilde := effectiveMeasCov (Ph k) (Hk k) (Rk k)
        (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1))
      set K := rcmkfGain Hbar Ppred Rtilde
      set ePred : Ω → n → ℝ := fun ω ↦ xS (k + 1) ω - rcmkfPredState Fbar (xF k ω).xEst
      set wTilde := rcmkfEffMeasNoise Fk Ph Hk x₀ σF vMode σH wMode k
      have hekLp := memLp_vec_sub (h.memLp_stateSeq k) (h.memLp_filterEst k)
      have hePredLp : ∀ i, MemLp (fun ω ↦ ePred ω i) 2 P :=
        memLp_vec_sub (h.memLp_stateSeq (k + 1)) (fun i ↦ memLp_mulVec Fbar (h.memLp_filterEst k) i)
      have heNextEq : (fun ω ↦ xS (k + 1) ω - (xF (k + 1) ω).xEst) =
          fun ω ↦ (1 - K * Hbar) *ᵥ ePred ω - K *ᵥ wTilde ω := by
        ext ω i; simpa only [Pi.sub_apply, rcmkfFilterSeq_xEst_succ, rcmkfUpdateState_def, xS, xF,
          Fbar, Hbar, Ppred, Rtilde, K, ePred, wTilde] using congr_fun (oneStepError_pt Pf Fk Qk
          Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k K ω) i
      have hePredMeas : ∀ {r : ℕ}, r < k → vecCrossMoment P ePred (zS r) = 0 := fun {r} hr ↦ by
        rw [show ePred = fun ω ↦ Fbar *ᵥ (xS k ω - (xF k ω).xEst) +
              rcmkfEffProcessNoise Pf Fk x₀ σF vMode k ω from
            funext (predError_pt Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k),
          vecCrossMoment_add_left (fun i ↦ memLp_mulVec Fbar hekLp i) (h.memLp_effProcessNoise k)
            (h.memLp_measSeq r), vecCrossMoment_mulVec_left Fbar hekLp (h.memLp_measSeq r), ih hr,
          Matrix.mul_zero, h.vecCrossMoment_effProcessNoise_measSeq_of_lt hr, add_zero]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | hjk_eq
      · rw [heNextEq, vecCrossMoment_sub_left (fun i ↦ memLp_mulVec (1 - K * Hbar) hePredLp i)
          (fun i ↦ memLp_mulVec K (h.memLp_effMeasNoise k) i) (h.memLp_measSeq j),
          vecCrossMoment_mulVec_left (1 - K * Hbar) hePredLp (h.memLp_measSeq j),
          vecCrossMoment_mulVec_left K (h.memLp_effMeasNoise k) (h.memLp_measSeq j),
          hePredMeas hlt, h.vecCrossMoment_effMeasNoise_measSeq_of_lt hlt, Matrix.mul_zero,
          Matrix.mul_zero, sub_self]
      · rw [hjk_eq]; set xPred : Ω → n → ℝ := fun ω ↦ rcmkfPredState Fbar (xF k ω).xEst
        have hxPredLp : ∀ i, MemLp (fun ω ↦ xPred ω i) 2 P :=
          fun i ↦ memLp_mulVec Fbar (h.memLp_filterEst k) i
        have hzkSplit : zS k = fun ω ↦ (Hbar *ᵥ ePred ω + wTilde ω) + Hbar *ᵥ xPred ω := by
          ext ω i
          have hm := congr_fun (rcmkfMeasSeq_eq_mean_add_eff Fk Ph Hk x₀ σF vMode σH wMode k ω) i
          have hH : (Hbar *ᵥ ePred ω + Hbar *ᵥ xPred ω) i = (Hbar *ᵥ xS (k + 1) ω) i := by
            rw [← mulVec_add, show ePred ω + xPred ω = xS (k + 1) ω from sub_add_cancel _ _]
          simp only [Pi.add_apply, Hbar, wTilde, zS, xS] at hm hH ⊢; linarith
        have horthPredX : vecCrossMoment P ePred xPred = 0 := by
          rcases h.exists_affineMeasEstimator_filterEst k with ⟨c, A, hA⟩
          rw [show xPred = fun ω ↦ Fbar *ᵥ (xF k ω).xEst from rfl,
            vecCrossMoment_mulVec_right Fbar hePredLp (h.memLp_filterEst k),
            show vecCrossMoment P ePred (fun ω ↦ (xF k ω).xEst) = 0 from by
              rw [show (fun ω ↦ (xF k ω).xEst) =
                affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c A from funext hA]
              exact h.cross_affine_zero hePredLp (h.vecMean_predError_eq_zero k) hePredMeas c A,
            Matrix.zero_mul]
        have horthWX : vecCrossMoment P wTilde (fun ω ↦ Hbar *ᵥ xPred ω) = 0 :=
          (h.vecCrossMoment_effMeasNoise_of_disjoint k
            (by rw [Finset.disjoint_left]; rintro (_ | _ | _ | _ | _) h1 h2 <;> simp at h1 h2 <;>
              omega) (factorsThroughShocks_mulVec Hbar (factorsThroughShocks_mulVec Fbar
              (h.factorsThroughShocks_filterEst k))) (fun l ↦ memLp_mulVec Hbar hxPredLp l)).1
        have horth2 : vecCrossMoment P (fun ω ↦ (1 - K * Hbar) *ᵥ ePred ω - K *ᵥ wTilde ω)
            (fun ω ↦ Hbar *ᵥ xPred ω) = 0 := by
          rw [vecCrossMoment_sub_left (fun i ↦ memLp_mulVec (1 - K * Hbar) hePredLp i)
              (fun i ↦ memLp_mulVec K (h.memLp_effMeasNoise k) i)
              (fun l ↦ memLp_mulVec Hbar hxPredLp l), vecCrossMoment_mulVec_left (1 - K * Hbar)
              hePredLp (fun l ↦ memLp_mulVec Hbar hxPredLp l), vecCrossMoment_mulVec_right Hbar
              hePredLp hxPredLp, horthPredX, Matrix.zero_mul, Matrix.mul_zero,
            vecCrossMoment_mulVec_left K (h.memLp_effMeasNoise k)
              (fun l ↦ memLp_mulVec Hbar hxPredLp l), horthWX, Matrix.mul_zero, sub_self]
        have hRtilde : Rtilde.PosSemidef := by
          rw [show Rtilde = vecSecondMoment P wTilde from h.effectiveMeasCov_eq_vecSecondMoment k]
          exact posSemidef_vecSecondMoment (h.memLp_effMeasNoise k)
        rw [heNextEq, hzkSplit, vecCrossMoment_add_right
            (memLp_vec_sub (fun i ↦ memLp_mulVec (1 - K * Hbar) hePredLp i)
              (fun i ↦ memLp_mulVec K (h.memLp_effMeasNoise k) i))
            (memLp_vec_add (fun l ↦ memLp_mulVec Hbar hePredLp l) (h.memLp_effMeasNoise k))
            (fun l ↦ memLp_mulVec Hbar hxPredLp l),
          cross_gain_innov_eq_zero Hbar (h.posSemidef_rcmkfPredCovSeq k) hRtilde hePredLp
            (h.memLp_effMeasNoise k) (h.vecSecondMoment_predError_eq k)
            (h.effectiveMeasCov_eq_vecSecondMoment k).symm (h.cross_predErr_effW k),
          horth2, add_zero]

/-- **Orthogonality Principle (affine form)**: `x_k - x_{k|k}` is orthogonal to every affine
function of `z_1, ..., z_k`. -/
theorem IsRCMKFSystem.vecCrossMoment_filterError_affineMeasEstimator
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode)
    (k : ℕ) (c : n → ℝ) (A : Fin k → Matrix n m ℝ) :
    vecCrossMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode k ω -
        (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst)
      (affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c A) = 0 :=
  h.cross_affine_zero (memLp_vec_sub (h.memLp_stateSeq k) (h.memLp_filterEst k))
    (h.vecMean_filterError_eq_zero k) (fun hj ↦ h.vecCrossMoment_filterError_measSeq hj) c A

/-- **Proposition 1 (Pythagorean Decomposition)**:
`E[(x_k - xHat)(x_k - xHat)'] = P_{k|k} + E[(x_{k|k} - xHat)(x_{k|k} - xHat)']`. -/
theorem IsRCMKFSystem.vecSecondMoment_sub_affineMeasEstimator
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode)
    (k : ℕ) (c : n → ℝ) (A : Fin k → Matrix n m ℝ) :
    let xHat := affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c A
    vecSecondMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode k ω - xHat ω) =
      rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k +
        vecSecondMoment P (fun ω ↦
          (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst - xHat ω) := by
  dsimp only; set xHat := affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c A
  set xEst : Ω → n → ℝ := fun ω ↦
    (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst
  have heLp := memLp_vec_sub (h.memLp_stateSeq k) (h.memLp_filterEst k)
  have hdLp := memLp_vec_sub (h.memLp_filterEst k) (h.memLp_affineMeasEstimator k c A)
  have hcrossEst : vecCrossMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode k ω - xEst ω) xEst =
      0 := by
    rcases h.exists_affineMeasEstimator_filterEst k with ⟨c₀, A₀, hA₀⟩
    conv_lhs => arg 3; rw [show xEst = affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c₀ A₀
      from funext hA₀]
    exact h.vecCrossMoment_filterError_affineMeasEstimator k c₀ A₀
  have hcross : vecCrossMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode k ω - xEst ω)
      (fun ω ↦ xEst ω - xHat ω) = 0 := by
    rw [vecCrossMoment_sub_right heLp (h.memLp_filterEst k) (h.memLp_affineMeasEstimator k c A),
      hcrossEst, h.vecCrossMoment_filterError_affineMeasEstimator k c A, sub_self]
  rw [show (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode k ω - xHat ω) = fun ω ↦
        (rcmkfStateSeq Fk x₀ σF vMode k ω - xEst ω) + (xEst ω - xHat ω) from
      by ext ω i; simp only [Pi.sub_apply, Pi.add_apply]; ring,
    vecSecondMoment_add_of_cross_zero heLp hdLp hcross, h.vecSecondMoment_filterError_eq k]

/-- **Proposition 1 (Loewner PSD Optimality)**: `E[(x_k - xHat)(x_k - xHat)'] - P_{k|k} ⪰ 0`. -/
theorem IsRCMKFSystem.posSemidef_sub_affineMeasEstimator
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode)
    (k : ℕ) (c : n → ℝ) (A : Fin k → Matrix n m ℝ) :
    (vecSecondMoment P (fun ω ↦ rcmkfStateSeq Fk x₀ σF vMode k ω -
        affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c A ω) -
      rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k).PosSemidef := by
  rw [h.vecSecondMoment_sub_affineMeasEstimator k c A, add_sub_cancel_left]
  exact posSemidef_vecSecondMoment
    (memLp_vec_sub (h.memLp_filterEst k) (h.memLp_affineMeasEstimator k c A))

/-- Exact MSE identity for the RCMKF: `E[‖x_k - x_{k|k}‖²] = tr(P_{k|k})`. -/
theorem IsRCMKFSystem.integral_dotProduct_filterError_eq_trace
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    ∫ ω, (rcmkfStateSeq Fk x₀ σF vMode k ω -
        (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) ⬝ᵥ
      (rcmkfStateSeq Fk x₀ σF vMode k ω -
        (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) ∂P =
      (rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k).trace := by
  rw [← h.vecSecondMoment_filterError_eq k, trace_vecSecondMoment_eq_integral_dotProduct
    (memLp_vec_sub (h.memLp_stateSeq k) (h.memLp_filterEst k))]

/-- **Proposition 1 (Trace / MMSE Optimality)**: the RCMKF minimizes `E[‖x_k - xHat‖²]` among all
affine estimators of `z_1, ..., z_k`. -/
theorem IsRCMKFSystem.trace_mse_le_affineMeasEstimator
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode)
    (k : ℕ) (c : n → ℝ) (A : Fin k → Matrix n m ℝ) :
    let xHat := affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c A
    ∫ ω, (rcmkfStateSeq Fk x₀ σF vMode k ω -
        (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) ⬝ᵥ
      (rcmkfStateSeq Fk x₀ σF vMode k ω -
        (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) ∂P ≤
      ∫ ω, (rcmkfStateSeq Fk x₀ σF vMode k ω - xHat ω) ⬝ᵥ
        (rcmkfStateSeq Fk x₀ σF vMode k ω - xHat ω) ∂P := by
  dsimp only
  have htr := (h.posSemidef_sub_affineMeasEstimator k c A).trace_nonneg
  rw [Matrix.trace_sub, trace_vecSecondMoment_eq_integral_dotProduct
    (memLp_vec_sub (h.memLp_stateSeq k) (h.memLp_affineMeasEstimator k c A)),
    ← h.integral_dotProduct_filterError_eq_trace k] at htr; linarith

/-- **Proposition 1 (`P`-a.e. Uniqueness)**: minimal MSE holds iff `xHat = x_{k|k}` `P`-a.e. -/
theorem IsRCMKFSystem.trace_mse_eq_iff_ae_eq
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode)
    (k : ℕ) (c : n → ℝ) (A : Fin k → Matrix n m ℝ) :
    let xHat := affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c A
    let xEst : Ω → n → ℝ := fun ω ↦
      (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst
    (∫ ω, (rcmkfStateSeq Fk x₀ σF vMode k ω - xHat ω) ⬝ᵥ
        (rcmkfStateSeq Fk x₀ σF vMode k ω - xHat ω) ∂P =
      ∫ ω, (rcmkfStateSeq Fk x₀ σF vMode k ω - xEst ω) ⬝ᵥ
        (rcmkfStateSeq Fk x₀ σF vMode k ω - xEst ω) ∂P) ↔
      ∀ᵐ ω ∂P, xHat ω = xEst ω := by
  dsimp only; set xHat := affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k c A
  set xEst : Ω → n → ℝ := fun ω ↦
    (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst
  refine ⟨fun heq ↦ ?_, fun hae ↦ integral_congr_ae (by filter_upwards [hae] with ω hω; rw [hω])⟩
  have hdLp := memLp_vec_sub (h.memLp_filterEst k) (h.memLp_affineMeasEstimator k c A)
  have hpyth := congrArg Matrix.trace (h.vecSecondMoment_sub_affineMeasEstimator k c A)
  rw [Matrix.trace_add, trace_vecSecondMoment_eq_integral_dotProduct
      (memLp_vec_sub (h.memLp_stateSeq k) (h.memLp_affineMeasEstimator k c A)),
    trace_vecSecondMoment_eq_integral_dotProduct hdLp,
    ← h.integral_dotProduct_filterError_eq_trace k] at hpyth
  have hzero : ∫ ω, (xEst ω - xHat ω) ⬝ᵥ (xEst ω - xHat ω) ∂P = 0 := by linarith
  have hint : Integrable (fun ω ↦ (xEst ω - xHat ω) ⬝ᵥ (xEst ω - xHat ω)) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hdLp i).integrable_mul (hdLp i)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ Finset.sum_nonneg fun i _ ↦
    mul_self_nonneg _) hint).mp hzero] with ω hω
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).mp hω
  ext i; exact (sub_eq_zero.mp (mul_self_eq_zero.mp (hsum i (Finset.mem_univ i)))).symm

/-- **Proposition 1 (`k + 1` form over `z_1, ..., z_{k+1}`)**: bundled global LMMSE optimality
and `P`-a.e. uniqueness of `x_{k+1|k+1}`. -/
theorem IsRCMKFSystem.proposition1_lmmse_succ
    (h : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode) (k : ℕ) :
    let xNext := rcmkfStateSeq Fk x₀ σF vMode (k + 1)
    let xEst : Ω → n → ℝ := fun ω ↦
      (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode (k + 1) ω).xEst
    let PNext := rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ (k + 1)
    vecMean P (fun ω ↦ xNext ω - xEst ω) = 0 ∧ vecCov P (fun ω ↦ xNext ω - xEst ω) = PNext ∧
    ∫ ω, (xNext ω - xEst ω) ⬝ᵥ (xNext ω - xEst ω) ∂P = PNext.trace ∧
    ∀ (c : n → ℝ) (A : Fin (k + 1) → Matrix n m ℝ),
      let xHat := affineMeasEstimator Fk Hk x₀ σF vMode σH wMode (k + 1) c A
      (vecSecondMoment P (fun ω ↦ xNext ω - xHat ω) - PNext).PosSemidef ∧
      ∫ ω, (xNext ω - xEst ω) ⬝ᵥ (xNext ω - xEst ω) ∂P ≤
        ∫ ω, (xNext ω - xHat ω) ⬝ᵥ (xNext ω - xHat ω) ∂P ∧
      ((∫ ω, (xNext ω - xHat ω) ⬝ᵥ (xNext ω - xHat ω) ∂P =
        ∫ ω, (xNext ω - xEst ω) ⬝ᵥ (xNext ω - xEst ω) ∂P) ↔ ∀ᵐ ω ∂P, xHat ω = xEst ω) :=
  ⟨h.vecMean_filterError_eq_zero (k + 1), h.vecCov_filterError_eq (k + 1),
    h.integral_dotProduct_filterError_eq_trace (k + 1), fun c A ↦
    ⟨h.posSemidef_sub_affineMeasEstimator (k + 1) c A,
      h.trace_mse_le_affineMeasEstimator (k + 1) c A, h.trace_mse_eq_iff_ae_eq (k + 1) c A⟩⟩
end SystemProposition1

/-! ### Concrete multi-step non-degenerate witness for Proposition 1 -/

section NondegenerateProposition1Witness
private def rad4 : Fin 4 → Fin 2 → ℝ
  | 0 => ![1, 1] | 1 => ![1, -1] | 2 => ![-1, 1] | 3 => ![-1, -1]
private noncomputable def unif4 : Measure (Fin 4) :=
  (1 / 4 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
private noncomputable def unif2 : Measure (Fin 2) :=
  (1 / 2 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)
private lemma isProb_unif4 : IsProbabilityMeasure unif4 := ⟨by
  simp only [unif4, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul]; rw [show (1 : ENNReal) + 1 + 1 + 1 = 4 by norm_num]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)⟩
private lemma isProb_unif2 : IsProbabilityMeasure unif2 := ⟨by
  simp only [unif2, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul]; rw [show (1 : ENNReal) + 1 = 2 by norm_num]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)⟩
private lemma integral_unif4 (g : Fin 4 → ℝ) :
    ∫ c, g c ∂unif4 = (1 / 4 : ℝ) * (g 0 + g 1 + g 2 + g 3) := by
  simp only [unif4, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  rw [integral_add_measure .of_finite .of_finite, integral_add_measure .of_finite .of_finite,
    integral_add_measure .of_finite .of_finite, integral_dirac, integral_dirac, integral_dirac,
    integral_dirac]
private lemma posDef_joseph_of_posDef {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) {Ppred : Matrix n n ℝ} {Rtilde : Matrix m m ℝ} (G : Matrix n m ℝ)
    (hP : Ppred.PosDef) (hR : Rtilde.PosDef) : (josephPosteriorCov Hbar Ppred Rtilde G).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ((hP.posSemidef.mul_mul_conjTranspose_same _).add
    (hR.posSemidef.mul_mul_conjTranspose_same _)).isHermitian fun v hv ↦ ?_
  have hq1 : star v ⬝ᵥ (((1 - G * Hbar) * Ppred * (1 - G * Hbar)ᵀ) *ᵥ v) =
      star ((1 - G * Hbar)ᵀ *ᵥ v) ⬝ᵥ (Ppred *ᵥ ((1 - G * Hbar)ᵀ *ᵥ v)) := by
    rw [star_trivial, star_trivial, mulVec_transpose, ← dotProduct_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, ← mulVec_transpose]
  have hq2 : star v ⬝ᵥ ((G * Rtilde * Gᵀ) *ᵥ v) = star (Gᵀ *ᵥ v) ⬝ᵥ (Rtilde *ᵥ (Gᵀ *ᵥ v)) := by
    rw [star_trivial, star_trivial, mulVec_transpose, ← dotProduct_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, ← mulVec_transpose]
  rw [josephPosteriorCov_def, add_mulVec, dotProduct_add, hq1, hq2]
  by_cases hGv : Gᵀ *ᵥ v = 0
  · have hv1 : (1 - G * Hbar)ᵀ *ᵥ v = v := by
      rw [transpose_sub, transpose_one, transpose_mul, sub_mulVec, one_mulVec, ← mulVec_mulVec,
        hGv, mulVec_zero, sub_zero]
    rw [hv1, hGv, mulVec_zero, dotProduct_zero, add_zero]; exact hP.dotProduct_mulVec_pos hv
  · linarith [hP.posSemidef.dotProduct_mulVec_nonneg ((1 - G * Hbar)ᵀ *ᵥ v),
      hR.dotProduct_mulVec_pos hGv]
private lemma trace_pos_of_posDef {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : 0 < A.trace :=
  Finset.sum_pos (fun i _ ↦ by
    classical
    have hs : (Pi.single i (1 : ℝ) : n → ℝ) ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 i; simp at this
    simpa [Matrix.diag_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using
      hA.dotProduct_mulVec_pos hs) Finset.univ_nonempty
private lemma rcmkfGain_ne_zero_of_posDef {n m : Type*} [Fintype n] [Fintype m]
    {Hbar : Matrix m n ℝ} {Ppred : Matrix n n ℝ} {Rtilde : Matrix m m ℝ}
    (hP : Ppred.PosDef) (hR : Rtilde.PosDef) (hH : Hbar ≠ 0) : rcmkfGain Hbar Ppred Rtilde ≠ 0 := by
  classical
  intro hK0
  have hKS := rcmkfGain_mul_innovCov Hbar Ppred Rtilde hP.isHermitian hR.isHermitian
    (rcmkfInnovCov_mul_pinv_mul_eq_of_posSemidef Hbar Ppred Rtilde hP.posSemidef hR.posSemidef)
  rw [hK0, Matrix.zero_mul] at hKS
  have hHT := congrArg (fun M ↦ Ppred⁻¹ * M) hKS.symm
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Ppred
    ((Matrix.isUnit_iff_isUnit_det Ppred).mp hP.isUnit), Matrix.one_mul, Matrix.mul_zero] at hHT
  exact hH (by simpa using congrArg Matrix.transpose hHT)

/-- Concrete multi-step non-degenerate witness for Proposition 1 at `k = 1` and `k = 2`, proving
strictly positive posterior error trace, nonzero Kalman gain, and strict MSE improvement over
the zero affine estimator. -/
theorem exists_nondegenerate_proposition1_witness :
    ∃ (Pf : ℕ → Fin 2 → ℝ) (Fk Qk : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (Ph : ℕ → Fin 2 → ℝ) (Hk Rk : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (μ₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 2 → ℝ) (σF : ℕ → Ω → Fin 2) (vMode : ℕ → Ω → Fin 2 → Fin 2 → ℝ)
      (σH : ℕ → Ω → Fin 2) (wMode : ℕ → Ω → Fin 2 → Fin 2 → ℝ),
      IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode ∧
      Fk 0 0 ≠ Fk 0 1 ∧ Hk 0 0 ≠ Hk 0 1 ∧
      ∀ k ∈ ({1, 2} : Finset ℕ),
        0 < (rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k).trace ∧
        rcmkfGain (meanMeasMatrix (Ph k) (Hk k)) (rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k)
          (effectiveMeasCov (Ph k) (Hk k) (Rk k)
            (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1))) ≠ 0 ∧
        ∫ ω, (rcmkfStateSeq Fk x₀ σF vMode k ω -
            (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) ⬝ᵥ
          (rcmkfStateSeq Fk x₀ σF vMode k ω -
            (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst) ∂P <
          ∫ ω, (rcmkfStateSeq Fk x₀ σF vMode k ω -
              affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k 0 0 ω) ⬝ᵥ
            (rcmkfStateSeq Fk x₀ σF vMode k ω -
              affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k 0 0 ω) ∂P := by
  let μ₀ : Fin 2 → ℝ := ![1, 2]; let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Pf : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 2; let Ph : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let Fk : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ s ↦ if s = 0 then 1 else (2 : ℝ) • 1
  let Hk : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ r ↦ if r = 0 then 1 else (3 : ℝ) • 1
  let Qk : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let Rk : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let φInit : Fin 4 → Fin 2 → ℝ := fun c ↦ μ₀ + rad4 c
  let φN : Fin 4 → Fin 2 → Fin 2 → ℝ := fun c _ ↦ rad4 c
  let ν : (idx : RCMKFShockIdx) → Measure (RCMKFShockSpace (Fin 2) (Fin 2) (Fin 2) (Fin 2) idx)
    | .init => unif4.map φInit | .modeF _ => unif2 | .noiseF _ => unif4.map φN
    | .modeH _ => unif2 | .noiseH _ => unif4.map φN
  have hU4 := isProb_unif4; have hU2 := isProb_unif2
  have hProbν : ∀ idx, IsProbabilityMeasure (ν idx) := fun idx ↦ by
    cases idx <;> first | exact (Measure.isProbabilityMeasure_map_iff
      Measurable.of_discrete.aemeasurable).mpr hU4 | exact hU2
  let Ω := ∀ idx : RCMKFShockIdx, RCMKFShockSpace (Fin 2) (Fin 2) (Fin 2) (Fin 2) idx
  let P : Measure Ω := Measure.infinitePi ν
  let x₀ : Ω → Fin 2 → ℝ := fun ω ↦ ω .init; let σF : ℕ → Ω → Fin 2 := fun k ω ↦ ω (.modeF k)
  let vMode : ℕ → Ω → Fin 2 → Fin 2 → ℝ := fun k ω ↦ ω (.noiseF k)
  let σH : ℕ → Ω → Fin 2 := fun k ω ↦ ω (.modeH k)
  let wMode : ℕ → Ω → Fin 2 → Fin 2 → ℝ := fun k ω ↦ ω (.noiseH k)
  have hfam : rcmkfShockFamily x₀ σF vMode σH wMode = fun idx (ω : Ω) ↦ ω idx := by
    ext idx ω; cases idx <;> rfl
  have hProb2 : ∀ {f : Ω → Fin 2}, MeasurePreserving f P unif2 → ∀ s, P.real {ω | f ω = s} =
      1 / 2 := fun {f} hmp s ↦ by
    rw [show {ω | f ω = s} = f ⁻¹' {s} from rfl, Measure.real_def,
      hmp.measure_preimage (MeasurableSet.of_discrete (s := {s})).nullMeasurableSet]
    fin_cases s <;> simp [unif2]
  have hInt4 : ∀ {α : Type} [MeasurableSpace α] {f : Ω → α} {φ : Fin 4 → α},
      MeasurePreserving f P (unif4.map φ) → ∀ g : α → ℝ, Measurable g →
        ∫ ω, g (f ω) ∂P = (1 / 4 : ℝ) * (g (φ 0) + g (φ 1) + g (φ 2) + g (φ 3)) :=
    fun hmp g hg ↦ by rw [← integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable,
      hmp.map_eq, integral_map Measurable.of_discrete.aemeasurable hg.aestronglyMeasurable,
      integral_unif4]
  have hLp4 : ∀ {α : Type} [MeasurableSpace α] {f : Ω → α} {φ : Fin 4 → α},
      MeasurePreserving f P (unif4.map φ) → ∀ g : α → ℝ, Measurable g →
        MemLp (fun ω ↦ g (f ω)) 2 P := fun hmp g hg ↦
    ((memLp_map_measure_iff hg.aestronglyMeasurable Measurable.of_discrete.aemeasurable).mpr
      ((memLp_two_iff_integrable_sq (hg.comp Measurable.of_discrete).aestronglyMeasurable).mpr
        .of_finite)).comp_measurePreserving hmp
  have hmpInit : MeasurePreserving x₀ P (unif4.map φInit) :=
    measurePreserving_eval_infinitePi ν .init
  have hMeanInit : vecMean P x₀ = μ₀ := by
    ext i; rw [vecMean_apply, hInt4 hmpInit (fun x ↦ x i) (measurable_pi_apply i)]
    fin_cases i <;> simp [φInit, μ₀, rad4] <;> norm_num
  have hNMean : ∀ {f : Ω → Fin 2 → Fin 2 → ℝ}, MeasurePreserving f P (unif4.map φN) →
      ∀ s : Fin 2, vecMean P (fun ω ↦ f ω s) = 0 := fun hmp s ↦ by
    ext i; rw [vecMean_apply, hInt4 hmp (fun x ↦ x s i) (by fun_prop)]
    fin_cases i <;> simp [φN, rad4]
  have hNCov : ∀ {f : Ω → Fin 2 → Fin 2 → ℝ}, MeasurePreserving f P (unif4.map φN) →
      ∀ s : Fin 2, vecCov P (fun ω ↦ f ω s) = 1 := fun hmp s ↦ by
    ext i j; rw [vecCov_apply, covariance_eq_sub (hLp4 hmp (fun x ↦ x s i) (by fun_prop))
      (hLp4 hmp (fun x ↦ x s j) (by fun_prop))]; simp only [Pi.mul_apply]
    rw [hInt4 hmp (fun x ↦ x s i * x s j) (by fun_prop), hInt4 hmp (fun x ↦ x s i) (by fun_prop),
      hInt4 hmp (fun x ↦ x s j) (by fun_prop)]
    fin_cases i <;> fin_cases j <;> simp [φN, rad4] <;> norm_num
  have hsys : IsRCMKFSystem P Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode :=
    ⟨by rw [hfam]; exact iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id),
      fun idx ↦ by rw [hfam]; exact measurable_pi_apply idx,
      fun i ↦ hLp4 hmpInit (fun x ↦ x i) (measurable_pi_apply i),
      fun k s i ↦ hLp4 (measurePreserving_eval_infinitePi ν (.noiseF k)) (fun x ↦ x s i)
        (by fun_prop),
      fun k r j ↦ hLp4 (measurePreserving_eval_infinitePi ν (.noiseH k)) (fun x ↦ x r j)
        (by fun_prop),
      fun k s ↦ hProb2 (measurePreserving_eval_infinitePi ν (.modeF k)) s,
      fun k r ↦ hProb2 (measurePreserving_eval_infinitePi ν (.modeH k)) r, hMeanInit, by
        ext i j; rw [vecCov_apply, covariance_eq_sub (hLp4 hmpInit (fun x ↦ x i)
          (measurable_pi_apply i)) (hLp4 hmpInit (fun x ↦ x j) (measurable_pi_apply j))]
        simp only [Pi.mul_apply]
        rw [hInt4 hmpInit (fun x ↦ x i * x j) (by fun_prop), hInt4 hmpInit (fun x ↦ x i)
          (measurable_pi_apply i), hInt4 hmpInit (fun x ↦ x j) (measurable_pi_apply j)]
        fin_cases i <;> fin_cases j <;> simp [φInit, μ₀, P₀, rad4] <;> norm_num,
      fun k s ↦ hNMean (measurePreserving_eval_infinitePi ν (.noiseF k)) s,
      fun k s ↦ hNCov (measurePreserving_eval_infinitePi ν (.noiseF k)) s,
      fun k r ↦ hNMean (measurePreserving_eval_infinitePi ν (.noiseH k)) r,
      fun k r ↦ hNCov (measurePreserving_eval_infinitePi ν (.noiseH k)) r⟩
  have hFbar : ∀ k, meanStateMatrix (Pf k) (Fk k) = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    fun k ↦ by ext i j; simp only [meanStateMatrix_def, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Pf, Fk]; fin_cases i <;> fin_cases j <;> norm_num
  have hHbar : ∀ k, meanMeasMatrix (Ph k) (Hk k) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    fun k ↦ by ext i j; simp only [meanMeasMatrix_def, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Ph, Hk]; fin_cases i <;> fin_cases j <;> norm_num
  have hMixPD : ∀ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ),
      E.PosSemidef → (∑ s : Fin 2, (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        A s * E * (A s)ᵀ)).PosDef := fun A E hE ↦ by
    rw [Fin.sum_univ_two]
    exact ((Matrix.PosDef.one.add_posSemidef (hE.mul_mul_conjTranspose_same _)).smul
      (by norm_num)).add_posSemidef
      (((Matrix.PosDef.one.posSemidef).add (hE.mul_mul_conjTranspose_same _)).smul (by norm_num))
  have hExxPSD : ∀ k, (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ k).PosSemidef := fun k ↦ by
    rw [hsys.rcmkfSecondMomentSeq_eq_vecSecondMoment k]
    exact posSemidef_vecSecondMoment (hsys.memLp_stateSeq k)
  have hQPD : ∀ k, (effectiveProcessCov (Pf k) (Fk k) (Qk k)
      (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ k)).PosDef := fun k ↦ hMixPD _ _ (hExxPSD k)
  have hRPD : ∀ k, (effectiveMeasCov (Ph k) (Hk k) (Rk k)
      (rcmkfSecondMomentSeq Pf Fk Qk μ₀ P₀ (k + 1))).PosDef := fun k ↦ hMixPD _ _ (hExxPSD (k + 1))
  have hPpredPD : ∀ k, (rcmkfPredCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k).PosDef := fun k ↦
    (hQPD k).posSemidef_add ((hsys.posSemidef_rcmkfErrCovSeq k).mul_mul_conjTranspose_same _)
  have hPerrPD : ∀ k, (rcmkfErrCovSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ k).PosDef := fun k ↦ by
    cases k with
    | zero => exact Matrix.PosDef.one
    | succ k =>
        rw [rcmkfErrCovSeq_succ, ← josephPosteriorCov_rcmkfGain _ _ _
          (hPpredPD k).isHermitian.isSymm (hRPD k).isHermitian.isSymm
          (rcmkfInnovCov_mul_pinv_mul_eq_of_posSemidef _ _ _
            (hPpredPD k).posSemidef (hRPD k).posSemidef)]
        exact posDef_joseph_of_posDef _ _ (hPpredPD k) (hRPD k)
  have hMeanX : ∀ k, vecMean P (rcmkfStateSeq Fk x₀ σF vMode k) = ((3 / 2 : ℝ) ^ k) • μ₀ := by
    intro k; induction k with
    | zero => simpa using hMeanInit
    | succ k ih =>
        rw [show rcmkfStateSeq Fk x₀ σF vMode (k + 1) = fun ω ↦ meanStateMatrix (Pf k) (Fk k) *ᵥ
              rcmkfStateSeq Fk x₀ σF vMode k ω + rcmkfEffProcessNoise Pf Fk x₀ σF vMode k ω from
            funext (rcmkfStateSeq_succ_eq_mean_add_eff Pf Fk x₀ σF vMode k),
          vecMean_add (fun i ↦ (memLp_mulVec _ (hsys.memLp_stateSeq k) i).integrable one_le_two)
            (fun i ↦ (hsys.memLp_effProcessNoise k i).integrable one_le_two),
          vecMean_mulVec _ (fun i ↦ (hsys.memLp_stateSeq k i).integrable one_le_two),
          hsys.vecMean_effProcessNoise k, add_zero, hFbar k, ih, smul_mulVec, one_mulVec,
          smul_smul, pow_succ']
  refine ⟨Pf, Fk, Qk, Ph, Hk, Rk, μ₀, P₀, Ω, inferInstance, P, inferInstance,
    x₀, σF, vMode, σH, wMode, hsys,
    fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [Fk] at h0,
    fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [Hk] at h0,
    fun k _ ↦ ⟨trace_pos_of_posDef (hPerrPD k), rcmkfGain_ne_zero_of_posDef (hPpredPD k) (hRPD k)
      (fun h0 ↦ by have h00 := congr_fun (congr_fun (hHbar k ▸ h0) 0) 0; norm_num at h00), ?_⟩⟩
  set xEst : Ω → Fin 2 → ℝ := fun ω ↦
    (rcmkfFilterSeq Pf Fk Qk Ph Hk Rk μ₀ P₀ x₀ σF vMode σH wMode k ω).xEst
  have hpyth := congrArg Matrix.trace (hsys.vecSecondMoment_sub_affineMeasEstimator k 0 0)
  rw [Matrix.trace_add, trace_vecSecondMoment_eq_integral_dotProduct
      (memLp_vec_sub (hsys.memLp_stateSeq k) (hsys.memLp_affineMeasEstimator k 0 0)),
    trace_vecSecondMoment_eq_integral_dotProduct
      (memLp_vec_sub (hsys.memLp_filterEst k) (hsys.memLp_affineMeasEstimator k 0 0)),
    ← hsys.integral_dotProduct_filterError_eq_trace k] at hpyth
  have hEstMean : vecMean P xEst = ((3 / 2 : ℝ) ^ k) • μ₀ := by
    have h0 := hsys.vecMean_filterError_eq_zero k
    rw [vecMean_sub (fun i ↦ (hsys.memLp_stateSeq k i).integrable one_le_two)
      (fun i ↦ (hsys.memLp_filterEst k i).integrable one_le_two), sub_eq_zero] at h0
    rw [← h0, hMeanX k]
  have hEstPos : 0 < ∫ ω, (xEst ω - affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k 0 0 ω) ⬝ᵥ
      (xEst ω - affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k 0 0 ω) ∂P := by
    rw [show affineMeasEstimator Fk Hk x₀ σF vMode σH wMode k 0 0 = 0 from
      by ext ω i; simp [affineMeasEstimator_apply]]
    simp only [Pi.zero_apply, sub_zero]
    rw [integral_dotProduct_self_eq_vecMean_add_trace_vecCov (hsys.memLp_filterEst k), hEstMean]
    have hcov := (posSemidef_vecCov (hsys.memLp_filterEst k)).trace_nonneg
    have hmean : 0 < (((3 / 2 : ℝ) ^ k) • μ₀) ⬝ᵥ (((3 / 2 : ℝ) ^ k) • μ₀) := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, μ₀,
        Matrix.cons_val_zero, Matrix.cons_val_one]; positivity
    linarith
  linarith
end NondegenerateProposition1Witness

end Papers.arxiv_2105_01379
