module

public import PaperLib.Probability.Filtering.KalmanBoundedness
public import PaperLib.Probability.MonteCarlo.CovGaussianRWMH
public import TauCeti.Probability.Distributions.StudentT.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isambi S. Mbalawata, Simo Särkkä, Matti
   Vihola, Heikki Haario, "Adaptive Metropolis Algorithm Using Variational Bayesian Adaptive
   Kalman Filter", arXiv:1308.5875v2 (Revised_VBAM_corrected.tex),
   https://arxiv.org/abs/1308.5875v2. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Definitions and Algorithms for VB-AKF and VBAM (`arXiv:1308.5875v2`)

Formalizes the core state-space model, Variational Bayesian Adaptive Kalman Filter (VB-AKF)
fixed-point recursion, Variational Bayesian Adaptive Metropolis (VBAM) algorithm, observability and
controllability Gramian definitions (Definitions 2–5), and Section 5 random-walk model (Eq. (27))
from Mbalawata–Särkkä–Vihola–Haario (`arXiv:1308.5875v2`, `Revised_VBAM_corrected.tex`).
-/

public section

noncomputable section

open Matrix ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_1308_5875

/-! ### 1. Variational Bayesian Adaptive Kalman Filter (Algorithm 1 / Eq. (22)) -/

/-- State bundle for one inner fixed-point iteration of VB-AKF (`alg:vbakf`). -/
@[ext]
structure VBAKFInnerState (n d : ℕ) where
  /-- Current measurement noise covariance estimate `Σ_k^{(j)}`. -/
  Sigma : Matrix (Fin d) (Fin d) ℝ
  /-- Current state mean estimate `m_k^{(j)}`. -/
  mean : Fin n → ℝ
  /-- Current state covariance estimate `P_k^{(j)}`. -/
  cov : Matrix (Fin n) (Fin n) ℝ

/-- One inner VB-AKF update step (Algorithm 1 / Eq. (22), `eq:vk`) using the literal
degrees-of-freedom numerator `nuPrev - d - 1` from `Revised_VBAM_corrected.tex:647`. -/
@[expose] def vbakfInnerStepLiteral {n d : ℕ} (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ) (nuPrev nuK : ℝ)
    (SigmaPred : Matrix (Fin d) (Fin d) ℝ) (st : VBAKFInnerState n d) : VBAKFInnerState n d :=
  let S : Matrix (Fin d) (Fin d) ℝ := H * P_pred * Hᵀ + st.Sigma
  let K : Matrix (Fin n) (Fin d) ℝ := P_pred * Hᵀ * S⁻¹
  let mNext : Fin n → ℝ := m_pred + K *ᵥ (y - H *ᵥ m_pred)
  let PNext : Matrix (Fin n) (Fin n) ℝ := P_pred - K * S * Kᵀ
  let innov : Fin d → ℝ := y - H *ᵥ mNext
  let SigmaNext : Matrix (Fin d) (Fin d) ℝ :=
    ((nuPrev - d - 1) / (nuK - d - 1)) • SigmaPred +
      (1 / (nuK - d - 1)) • (H * PNext * Hᵀ) +
      (1 / (nuK - d - 1)) • Matrix.vecMulVec innov innov
  ⟨SigmaNext, mNext, PNext⟩

lemma vbakfInnerStepLiteral_def {n d : ℕ} (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ) (nuPrev nuK : ℝ)
    (SigmaPred : Matrix (Fin d) (Fin d) ℝ) (st : VBAKFInnerState n d) :
    vbakfInnerStepLiteral P_pred m_pred H y nuPrev nuK SigmaPred st =
      let S : Matrix (Fin d) (Fin d) ℝ := H * P_pred * Hᵀ + st.Sigma
      let K : Matrix (Fin n) (Fin d) ℝ := P_pred * Hᵀ * S⁻¹
      let mNext : Fin n → ℝ := m_pred + K *ᵥ (y - H *ᵥ m_pred)
      let PNext : Matrix (Fin n) (Fin n) ℝ := P_pred - K * S * Kᵀ
      let innov : Fin d → ℝ := y - H *ᵥ mNext
      let SigmaNext : Matrix (Fin d) (Fin d) ℝ :=
        ((nuPrev - d - 1) / (nuK - d - 1)) • SigmaPred +
          (1 / (nuK - d - 1)) • (H * PNext * Hᵀ) +
          (1 / (nuK - d - 1)) • Matrix.vecMulVec innov innov
      ⟨SigmaNext, mNext, PNext⟩ := rfl

/-- One inner VB-AKF update step (Algorithm 1 / Eq. (22), `eq:vk`) with the repaired
degrees-of-freedom numerator `nuPred - d - 1` (matching `V_k^- = (nu_k^- - d - 1) Sigma_k^-`). -/
@[expose] def vbakfInnerStepRepaired {n d : ℕ} (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ) (nuPred nuK : ℝ)
    (SigmaPred : Matrix (Fin d) (Fin d) ℝ) (st : VBAKFInnerState n d) : VBAKFInnerState n d :=
  let S : Matrix (Fin d) (Fin d) ℝ := H * P_pred * Hᵀ + st.Sigma
  let K : Matrix (Fin n) (Fin d) ℝ := P_pred * Hᵀ * S⁻¹
  let mNext : Fin n → ℝ := m_pred + K *ᵥ (y - H *ᵥ m_pred)
  let PNext : Matrix (Fin n) (Fin n) ℝ := P_pred - K * S * Kᵀ
  let innov : Fin d → ℝ := y - H *ᵥ mNext
  let SigmaNext : Matrix (Fin d) (Fin d) ℝ :=
    ((nuPred - d - 1) / (nuK - d - 1)) • SigmaPred +
      (1 / (nuK - d - 1)) • (H * PNext * Hᵀ) +
      (1 / (nuK - d - 1)) • Matrix.vecMulVec innov innov
  ⟨SigmaNext, mNext, PNext⟩

lemma vbakfInnerStepRepaired_def {n d : ℕ} (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ) (nuPred nuK : ℝ)
    (SigmaPred : Matrix (Fin d) (Fin d) ℝ) (st : VBAKFInnerState n d) :
    vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred st =
      let S : Matrix (Fin d) (Fin d) ℝ := H * P_pred * Hᵀ + st.Sigma
      let K : Matrix (Fin n) (Fin d) ℝ := P_pred * Hᵀ * S⁻¹
      let mNext : Fin n → ℝ := m_pred + K *ᵥ (y - H *ᵥ m_pred)
      let PNext : Matrix (Fin n) (Fin n) ℝ := P_pred - K * S * Kᵀ
      let innov : Fin d → ℝ := y - H *ᵥ mNext
      let SigmaNext : Matrix (Fin d) (Fin d) ℝ :=
        ((nuPred - d - 1) / (nuK - d - 1)) • SigmaPred +
          (1 / (nuK - d - 1)) • (H * PNext * Hᵀ) +
          (1 / (nuK - d - 1)) • Matrix.vecMulVec innov innov
      ⟨SigmaNext, mNext, PNext⟩ := rfl

lemma vbakfInnerStepLiteral_eq_repaired_when_rho_one {n d : ℕ}
    (P_pred : Matrix (Fin n) (Fin n) ℝ) (m_pred : Fin n → ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ) (nuPrev : ℝ)
    (SigmaPred : Matrix (Fin d) (Fin d) ℝ) (st : VBAKFInnerState n d) :
    vbakfInnerStepLiteral P_pred m_pred H y nuPrev
      ((1 : ℝ) * (nuPrev - d - 1) + d + 1 + 1) SigmaPred st =
    vbakfInnerStepRepaired P_pred m_pred H y ((1 : ℝ) * (nuPrev - d - 1) + d + 1)
      ((1 : ℝ) * (nuPrev - d - 1) + d + 1 + 1) SigmaPred st := by
  have hnu : (1 : ℝ) * (nuPrev - d - 1) + d + 1 = nuPrev := by ring
  rw [hnu]
  rfl

/-- `N`-step inner fixed-point loop for VB-AKF (`alg:vbakf`), initialized at
`Sigma^{(1)} = SigmaPred`. Note that `N` iterations of `(j = 1, ..., N)` yield iterate `N + 1`
(`Sigma^{(N+1)}`), whereas line 658 writes `Sigma_k = Sigma_k^{(N)}`. -/
@[expose] def vbakfInnerIterate {n d : ℕ} (step : VBAKFInnerState n d → VBAKFInnerState n d)
    (m_pred : Fin n → ℝ) (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (SigmaPred : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) : VBAKFInnerState n d :=
  Nat.rec ⟨SigmaPred, m_pred, P_pred⟩ (fun _ st ↦ step st) N

lemma vbakfInnerIterate_def {n d : ℕ} (step : VBAKFInnerState n d → VBAKFInnerState n d)
    (m_pred : Fin n → ℝ) (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (SigmaPred : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    vbakfInnerIterate step m_pred P_pred SigmaPred N =
      Nat.rec ⟨SigmaPred, m_pred, P_pred⟩ (fun _ st ↦ step st) N := rfl

@[simp]
lemma vbakfInnerIterate_zero {n d : ℕ} (step : VBAKFInnerState n d → VBAKFInnerState n d)
    (m_pred : Fin n → ℝ) (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (SigmaPred : Matrix (Fin d) (Fin d) ℝ) :
    vbakfInnerIterate step m_pred P_pred SigmaPred 0 = ⟨SigmaPred, m_pred, P_pred⟩ := rfl

@[simp]
lemma vbakfInnerIterate_succ {n d : ℕ} (step : VBAKFInnerState n d → VBAKFInnerState n d)
    (m_pred : Fin n → ℝ) (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (SigmaPred : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    vbakfInnerIterate step m_pred P_pred SigmaPred (N + 1) =
      step (vbakfInnerIterate step m_pred P_pred SigmaPred N) := rfl

/-- Outer state bundle for VB-AKF (`alg:vbakf`). -/
@[ext]
structure VBAKFState (n d : ℕ) where
  /-- Inverse-Wishart degrees-of-freedom parameter `ν_k`. -/
  nu : ℝ
  /-- Filtered state mean `m_k`. -/
  mean : Fin n → ℝ
  /-- Filtered state covariance `P_k`. -/
  cov : Matrix (Fin n) (Fin n) ℝ
  /-- Estimated measurement noise covariance `Σ_k`. -/
  Sigma : Matrix (Fin d) (Fin d) ℝ

/-- One outer prediction-and-update cycle of VB-AKF (`alg:vbakf`), parameterized by the inner
update rule (`vbakfInnerStepLiteral` or `vbakfInnerStepRepaired`) and inner iteration count `N`. -/
@[expose] def vbakfOuterStep {n d : ℕ} (useRepaired : Bool) (N : ℕ) (rho : ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) (st : VBAKFState n d) : VBAKFState n d :=
  let mPred : Fin n → ℝ := A *ᵥ st.mean
  let PPred : Matrix (Fin n) (Fin n) ℝ := A * st.cov * Aᵀ + Q
  let nuPred : ℝ := rho * (st.nu - d - 1) + d + 1
  let SigmaPred : Matrix (Fin d) (Fin d) ℝ := B * st.Sigma * Bᵀ
  let nuK : ℝ := nuPred + 1
  let step := if useRepaired
    then vbakfInnerStepRepaired PPred mPred H y nuPred nuK SigmaPred
    else vbakfInnerStepLiteral PPred mPred H y st.nu nuK SigmaPred
  let inner := vbakfInnerIterate step mPred PPred SigmaPred N
  ⟨nuK, inner.mean, inner.cov, inner.Sigma⟩

lemma vbakfOuterStep_def {n d : ℕ} (useRepaired : Bool) (N : ℕ) (rho : ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) (st : VBAKFState n d) :
    vbakfOuterStep useRepaired N rho B A Q H y st =
      let mPred : Fin n → ℝ := A *ᵥ st.mean
      let PPred : Matrix (Fin n) (Fin n) ℝ := A * st.cov * Aᵀ + Q
      let nuPred : ℝ := rho * (st.nu - d - 1) + d + 1
      let SigmaPred : Matrix (Fin d) (Fin d) ℝ := B * st.Sigma * Bᵀ
      let nuK : ℝ := nuPred + 1
      let step := if useRepaired
        then vbakfInnerStepRepaired PPred mPred H y nuPred nuK SigmaPred
        else vbakfInnerStepLiteral PPred mPred H y st.nu nuK SigmaPred
      let inner := vbakfInnerIterate step mPred PPred SigmaPred N
      ⟨nuK, inner.mean, inner.cov, inner.Sigma⟩ := rfl

/-- Full VB-AKF state sequence indexed by step `k : ℕ` (`alg:vbakf`). -/
@[expose] def vbakfRun {n d : ℕ} (useRepaired : Bool) (N : ℕ) (rho : ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (H : ℕ → Matrix (Fin d) (Fin n) ℝ)
    (y : ℕ → Fin d → ℝ) (st₀ : VBAKFState n d) : ℕ → VBAKFState n d
  | 0 => st₀
  | k + 1 => vbakfOuterStep useRepaired N rho B (A k) (Q k) (H (k + 1)) (y (k + 1))
      (vbakfRun useRepaired N rho B A Q H y st₀ k)

@[simp]
lemma vbakfRun_zero {n d : ℕ} (useRepaired : Bool) (N : ℕ) (rho : ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (H : ℕ → Matrix (Fin d) (Fin n) ℝ)
    (y : ℕ → Fin d → ℝ) (st₀ : VBAKFState n d) :
    vbakfRun useRepaired N rho B A Q H y st₀ 0 = st₀ := rfl

@[simp]
lemma vbakfRun_succ {n d : ℕ} (useRepaired : Bool) (N : ℕ) (rho : ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (H : ℕ → Matrix (Fin d) (Fin n) ℝ)
    (y : ℕ → Fin d → ℝ) (st₀ : VBAKFState n d) (k : ℕ) :
    vbakfRun useRepaired N rho B A Q H y st₀ (k + 1) =
      vbakfOuterStep useRepaired N rho B (A k) (Q k) (H (k + 1)) (y (k + 1))
        (vbakfRun useRepaired N rho B A Q H y st₀ k) := rfl

/-! ### 2. VBAM Algorithm, Robbins–Monro Scaling, and Proposal Kernels (Algorithm 2) -/

/-- Projection of a real scalar onto the compact interval `[lo, hi]` (`alg:ama`, step 6). -/
@[expose] def clampInterval (lo hi x : ℝ) : ℝ := max lo (min hi x)

@[simp]
lemma clampInterval_def (lo hi x : ℝ) : clampInterval lo hi x = max lo (min hi x) := rfl

lemma clampInterval_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    clampInterval lo hi x ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

lemma abs_clampInterval_sub_le {lo hi : ℝ} {x y : ℝ} (hx : x ∈ Set.Icc lo hi) :
    |clampInterval lo hi y - x| ≤ |y - x| := by
  dsimp only [clampInterval]
  have h1 : max lo (min hi y) - x ≤ |y - x| := by
    rw [sub_le_iff_le_add]
    exact max_le (hx.1.trans (le_add_of_nonneg_left (abs_nonneg _)))
      ((min_le_right hi y).trans (sub_le_iff_le_add.mp (le_abs_self (y - x))))
  have h2 : -|y - x| ≤ max lo (min hi y) - x := by
    have hle : x - |y - x| ≤ min hi y :=
      le_min (sub_le_self x (abs_nonneg _) |>.trans hx.2)
        (sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp (by simpa [neg_sub] using neg_le_abs (y -
          x))))
    linarith [le_max_right lo (min hi y)]
  exact abs_le.mpr ⟨h2, h1⟩

/-- Robbins–Monro log-scale update (Eq. (7), `eq:rma`) with truncation to
`[deltaLambda, deltaLambda⁻¹]` (Algorithm 2, item 5 and step 6). -/
@[expose] def vbamScaleUpdate (deltaLambda alphaBar gammaK alphaK lambdaPrev : ℝ) : ℝ :=
  clampInterval deltaLambda deltaLambda⁻¹ (lambdaPrev * Real.exp (gammaK * (alphaK - alphaBar)))

@[simp]
lemma vbamScaleUpdate_def (deltaLambda alphaBar gammaK alphaK lambdaPrev : ℝ) :
    vbamScaleUpdate deltaLambda alphaBar gammaK alphaK lambdaPrev =
      clampInterval deltaLambda deltaLambda⁻¹
        (lambdaPrev * Real.exp (gammaK * (alphaK - alphaBar))) := rfl

/-- Loewner feasibility predicate `mu₁ • 1 ≤ Sigma ∧ Sigma ≤ mu₂ • 1` (`sec:amcmcvb`, item 4). -/
@[expose] def IsFeasibleCov {d : ℕ} (mu₁ mu₂ : ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (Sigma - mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
    (mu₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - Sigma).PosSemidef

@[simp]
lemma isFeasibleCov_iff {d : ℕ} (mu₁ mu₂ : ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    IsFeasibleCov mu₁ mu₂ Sigma ↔
      (Sigma - mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
        (mu₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - Sigma).PosSemidef := Iff.rfl

/-- VBAM covariance and filter update with boundary check (`alg:ama`, step 5): if the candidate
`SigmaCand` satisfies the feasibility bounds, keep `(mCand, PCand, SigmaCand)`; otherwise revert to
`SigmaPrev` and perform one standard Kalman measurement update using `SigmaPrev`. -/
@[expose] def vbamFilterCovStep {n d : ℕ} (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ)
    (SigmaCand : Matrix (Fin d) (Fin d) ℝ) (mCand : Fin n → ℝ)
    (PCand : Matrix (Fin n) (Fin n) ℝ) (SigmaPrev : Matrix (Fin d) (Fin d) ℝ)
    (isFeasible : Bool) : VBAKFInnerState n d :=
  if isFeasible then ⟨SigmaCand, mCand, PCand⟩
  else
    let K : Matrix (Fin n) (Fin d) ℝ := kalmanFilterGain H SigmaPrev P_pred
    let mFallback : Fin n → ℝ := m_pred + K *ᵥ (y - H *ᵥ m_pred)
    let PFallback : Matrix (Fin n) (Fin n) ℝ := kalmanMeasUpdateCov H SigmaPrev P_pred
    ⟨SigmaPrev, mFallback, PFallback⟩

lemma vbamFilterCovStep_def {n d : ℕ} (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ)
    (SigmaCand : Matrix (Fin d) (Fin d) ℝ) (mCand : Fin n → ℝ)
    (PCand : Matrix (Fin n) (Fin n) ℝ) (SigmaPrev : Matrix (Fin d) (Fin d) ℝ)
    (isFeasible : Bool) :
    vbamFilterCovStep P_pred m_pred H y SigmaCand mCand PCand SigmaPrev isFeasible =
      if isFeasible then ⟨SigmaCand, mCand, PCand⟩
      else
        let K : Matrix (Fin n) (Fin d) ℝ := kalmanFilterGain H SigmaPrev P_pred
        let mFallback : Fin n → ℝ := m_pred + K *ᵥ (y - H *ᵥ m_pred)
        let PFallback : Matrix (Fin n) (Fin n) ℝ := kalmanMeasUpdateCov H SigmaPrev P_pred
        ⟨SigmaPrev, mFallback, PFallback⟩ := rfl

/-- VBAM Gaussian random-walk Metropolis–Hastings kernel `Pi_{lambda, Sigma}` (`sec:lln`). -/
abbrev vbamKernel {d : ℕ} (piHat : EuclideanSpace ℝ (Fin d) → ℝ) (lambda : ℝ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) :=
  ProbabilityTheory.covGaussianRWMHKernel piHat (lambda • Sigma)

lemma vbamKernel_def {d : ℕ} (piHat : EuclideanSpace ℝ (Fin d) → ℝ) (lambda : ℝ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    vbamKernel piHat lambda Sigma =
      ProbabilityTheory.covGaussianRWMHKernel piHat (lambda • Sigma) := rfl

/-- Radial Student-`t` step weight with `nu` degrees of freedom evaluating the 1D Student-`t`
density `TauCeti.Probability.studentTPDFReal nu` on `‖y - x‖` (Remark 10 at
`Revised_VBAM_corrected.tex:1068-1076`). Because it uses the 1D normalizing constant, it
normalizes to a probability density (and yields a Markov kernel via `studentTRWMHKernel`, proved in
`invariant_studentTRWMHKernel_finOne`) only in dimension `d = 1`; Remark 10's multivariate
Student-`t` SLLN and unbounded-scaling extensions are outside the formalized theorem scope. -/
@[expose] def studentTRWStepPDF {d : ℕ} (nu : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.studentTPDFReal nu ‖y - x‖

@[simp]
lemma studentTRWStepPDF_def {d : ℕ} (nu : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    studentTRWStepPDF nu x y = TauCeti.Probability.studentTPDFReal nu ‖y - x‖ := rfl

lemma studentTRWStepPDF_symm {d : ℕ} (nu : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    studentTRWStepPDF nu x y = studentTRWStepPDF nu y x := by
  simp [studentTRWStepPDF, norm_sub_rev]

/-! ### 3. State-Transition Products, Information/Controllability Gramians, and Random Walk Model -/

/-- Paper's literal backward transition product `Phi(k, M) = A_{k-1}⁻¹ ... A_{M-1}⁻¹`
(Definition 2, `Revised_VBAM_corrected.tex:811`), which has an off-by-one extra factor
`A_{k-1}⁻¹`. -/
@[expose] def paperBackwardTransitionLiteral {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (k M : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (List.range' k (M + 1 - k)).foldr (fun j acc ↦ (A (j - 1))⁻¹ * acc) 1

/-- Paper's literal forward transition product `Phi(M, k) = A_{M-1} ... A_{k-1}`
(Definition 3, `Revised_VBAM_corrected.tex:822`), which has an off-by-one extra factor `A_{k-1}`. -/
@[expose] def paperForwardTransitionLiteral {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (M k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (List.range' k (M + 1 - k)).foldl (fun acc j ↦ A (j - 1) * acc) 1

/-- Canonical Jazwinski information matrix (Definition 2, `KalmanBoundedness.kalmanInfoMatrix`). -/
abbrev vbamInfoMatrix {n d : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (H : ℕ → Matrix (Fin d) (Fin n) ℝ) (Sigma : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (M₀ M : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ProbabilityTheory.kalmanInfoMatrix A H Sigma M₀ M

/-- Canonical Jazwinski controllability matrix (Definition 3,
`KalmanBoundedness.kalmanControlMatrix`) with identity input matrix `G = 1` and process noise
covariance `Q`. -/
abbrev vbamControlMatrix {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (M₀ M : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ProbabilityTheory.kalmanControlMatrix A (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) Q M₀ M

/-- Uniform complete observability (Definition 4, `def:uco`). -/
abbrev IsVBAMUniformlyCompletelyObservable {n d : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (H : ℕ → Matrix (Fin d) (Fin n) ℝ) (Sigma : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (L : ℕ) (beta₁ beta₂ : ℝ) : Prop :=
  ProbabilityTheory.IsUniformlyCompletelyObservable A H Sigma L beta₁ beta₂

/-- Uniform complete controllability (Definition 5, `def:ucc`). -/
abbrev IsVBAMUniformlyCompletelyControllable {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (L : ℕ) (gamma₁ gamma₂ : ℝ) : Prop :=
  ProbabilityTheory.IsUniformlyCompletelyControllable A
    (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) Q L gamma₁ gamma₂

/-- Section 5 random-walk state-space model (Eq. (27), `eq:RWM`): `A_k = I`, `Q_k = sigmaQ^2 I`,
`H_k = I`. -/
@[expose] def rwmProcessCov (d : ℕ) (sigmaQ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (sigmaQ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)

@[simp]
lemma rwmProcessCov_def (d : ℕ) (sigmaQ : ℝ) :
    rwmProcessCov d sigmaQ = (sigmaQ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

end Papers.arxiv_1308_5875
