module

public import Papers.arxiv_1308_5875.Defs
public import PaperLib.Probability.Filtering.KalmanBoundedness
public import PaperLib.Probability.Filtering.KalmanStateStability

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isambi S. Mbalawata, Simo Särkkä, Matti
   Vihola, Heikki Haario, "Adaptive Metropolis Algorithm Using Variational Bayesian Adaptive
   Kalman Filter", arXiv:1308.5875, https://arxiv.org/abs/1308.5875. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# VB-AKF Outer Boundedness and Section 5 Random-Walk Stability (`arXiv:1308.5875`)

Formalizes the source-indexing fidelity checks, the outer fixed-point reduction of the VBAM
filter step to standard Kalman filtering, Lemma 6 (`lem:boundedness`), uniform Frobenius-norm
bounds for the outer sequence, and the Section 5 random-walk observability and controllability
verification from Mbalawata–Särkkä–Vihola–Haario (`arXiv:1308.5875`), under standard Lean
axioms:
1. Indexing and equation fidelity checks (`paperTransitionLiteral_self_ne_one` and
   `vbakfInnerStepLiteral_ne_repaired_of_rho_lt_one`).
2. Outer VBAM fixed-point update (`IsVBAMFixedPointUpdate`), one-step Kalman reduction lemmas,
   one-iteration outer step equivalence (`vbakfOuterStep_one_eq_kalman`), and sequential
   reduction (`IsVBAMFixedPointSequence`, `isVBAMFixedPointSequence_eq_filtered`).
3. Uniform Loewner covariance bounds, Euclidean mean norm bounds (`lem_boundedness`,
   `lem_boundedness_of_all_feasible`), and Frobenius-norm bounds (`lem_boundedness_frob_bounds`).
4. Section 5 random-walk UCO/UCC verification (`rwm_isUCO`, `rwm_isUCC`) and an explicit
   non-vacuity witness (`lem_boundedness_nonvacuous_witness`).
-/

public section

noncomputable section

open Matrix ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_1308_5875

/-! ### 1. Source Indexing and Degrees-of-Freedom Fidelity Checks -/

private lemma paperForwardTransitionLiteral_def {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (M k : ℕ) :
    paperForwardTransitionLiteral A M k =
      (List.range' k (M + 1 - k)).foldl (fun acc j ↦ A (j - 1) * acc) 1 := rfl

private lemma paperBackwardTransitionLiteral_def {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (k M : ℕ) :
    paperBackwardTransitionLiteral A k M =
      (List.range' k (M + 1 - k)).foldr (fun j acc ↦ (A (j - 1))⁻¹ * acc) 1 := rfl

/-- Source-indexing fidelity check (Definitions 2–3, `Revised_VBAM_corrected.tex:811,822`): the
literal transition products include an extra `A_{k-1}` (or `A_{k-1}⁻¹`) factor at `k = M = 1`, so
for `A _ = (2 : ℝ) • 1` on `Fin 1` both `paperForwardTransitionLiteral A 1 1` and
`paperBackwardTransitionLiteral A 1 1` differ from `1`, whereas `kalmanTransition A 1 1 = 1`;
moreover, at `k = 1, M = 2`, the non-commutative forward product evaluates to `A 1 * A 0` and
the backward product evaluates to `(A 0)⁻¹ * (A 1)⁻¹`. -/
theorem paperTransitionLiteral_self_ne_one :
    (let A : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (2 : ℝ) • 1
     paperForwardTransitionLiteral A 1 1 ≠ 1 ∧
       paperBackwardTransitionLiteral A 1 1 ≠ 1 ∧
       kalmanTransition A 1 1 = 1) ∧
    (∀ B : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      paperForwardTransitionLiteral B 2 1 = B 1 * B 0 ∧
        paperBackwardTransitionLiteral B 1 2 = (B 0)⁻¹ * (B 1)⁻¹) := by
  refine ⟨?_, fun B ↦ ⟨?_, ?_⟩⟩
  · dsimp only
    let A : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (2 : ℝ) • 1
    have hrange : List.range' 1 (1 + 1 - 1) = [1] := rfl
    refine ⟨?_, ?_, kalmanTransition_self A 1⟩
    · rw [paperForwardTransitionLiteral_def, hrange]
      dsimp only [List.foldl]
      intro h
      have h00 := congr_fun (congr_fun h 0) 0
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      norm_num at h00
    · rw [paperBackwardTransitionLiteral_def, hrange]
      dsimp only [List.foldr]
      intro h
      have hinv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 / 2 : ℝ) • 1 := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        norm_num
      have h00 := congr_fun (congr_fun h 0) 0
      simp only [hinv, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      norm_num at h00
  · rw [paperForwardTransitionLiteral_def]
    have hrange : List.range' 1 (2 + 1 - 1) = [1, 2] := rfl
    rw [hrange]
    simp [List.foldl]
  · rw [paperBackwardTransitionLiteral_def]
    have hrange : List.range' 1 (2 + 1 - 1) = [1, 2] := rfl
    rw [hrange]
    simp [List.foldr]

/-- Degrees-of-freedom fidelity check (Algorithm 1, Eq. (22), `eq:vk`): when `rho = 1 / 2 < 1`,
`d = 1`, `n = 1`, and `nuPrev = 4`, the literal numerator `nuPrev - d - 1` differs from the
repaired numerator `nuPred - d - 1`, causing both the inner update step and the `N = 1` outer
step to disagree. -/
theorem vbakfInnerStepLiteral_ne_repaired_of_rho_lt_one :
    let rho : ℝ := 1 / 2
    let nuPrev : ℝ := 4
    let nuPred : ℝ := rho * (nuPrev - (1 : ℕ) - 1) + (1 : ℕ) + 1
    let nuK : ℝ := nuPred + 1
    let P_pred : Matrix (Fin 1) (Fin 1) ℝ := 1
    let m_pred : Fin 1 → ℝ := 0
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : Fin 1 → ℝ := 0
    let SigmaPred : Matrix (Fin 1) (Fin 1) ℝ := 1
    let st : VBAKFInnerState 1 1 := ⟨1, 0, 1⟩
    nuPrev - (1 : ℕ) - 1 ≠ nuPred - (1 : ℕ) - 1 ∧
      vbakfInnerStepLiteral P_pred m_pred H y nuPrev nuK SigmaPred st ≠
        vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred st ∧
      vbakfOuterStep false 1 rho 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 y ⟨nuPrev, 0, 1, 1⟩ ≠
        vbakfOuterStep true 1 rho 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 y ⟨nuPrev, 0, 1, 1⟩ := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_⟩
  · intro h
    have hsig := congr_fun (congr_fun (congrArg VBAKFInnerState.Sigma h) 0) 0
    rw [vbakfInnerStepLiteral_def, vbakfInnerStepRepaired_def] at hsig
    dsimp only at hsig
    simp only [Nat.cast_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at hsig
    linarith only [hsig]
  · intro h
    have hsig := congr_fun (congr_fun (congrArg VBAKFState.Sigma h) 0) 0
    rw [vbakfOuterStep_def, vbakfOuterStep_def] at hsig
    simp only [Bool.false_eq_true, ↓reduceIte] at hsig
    rw [vbakfInnerIterate_succ, vbakfInnerIterate_zero,
      vbakfInnerIterate_succ, vbakfInnerIterate_zero,
      vbakfInnerStepLiteral_def, vbakfInnerStepRepaired_def] at hsig
    dsimp only at hsig
    simp only [Nat.cast_one, Matrix.one_mul, Matrix.transpose_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hsig
    linarith only [hsig]

/-! ### 2. VBAM Fixed-Point Outer Update and Connection to Kalman Recursion -/

/-- One-step VBAM outer update relation (`alg:ama`, step 5): either `out` is a feasible,
strictly positive-definite fixed point of the repaired VB-AKF inner iteration, or truncation
reverts `out.Sigma` to `SigmaPrev` and updates `(out.mean, out.cov)` by one Kalman measurement
update with noise covariance `SigmaPrev`. -/
def IsVBAMFixedPointUpdate {n d : ℕ} (mu₁ mu₂ : ℝ) (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ)
    (nuPrev nuK : ℝ) (SigmaPrev : Matrix (Fin d) (Fin d) ℝ)
    (out : VBAKFInnerState n d) : Prop :=
  (IsFeasibleCov mu₁ mu₂ out.Sigma ∧ out.Sigma.PosDef ∧
      vbakfInnerStepRepaired P_pred m_pred H y nuPrev nuK SigmaPrev out = out) ∨
    (out.Sigma = SigmaPrev ∧
      out.mean = m_pred + kalmanFilterGain H SigmaPrev P_pred *ᵥ (y - H *ᵥ m_pred) ∧
      out.cov = kalmanMeasUpdateCov H SigmaPrev P_pred)

/-- Definitional characterization of `IsVBAMFixedPointUpdate`. -/
@[simp]
lemma isVBAMFixedPointUpdate_iff {n d : ℕ} (mu₁ mu₂ : ℝ) (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ)
    (nuPrev nuK : ℝ) (SigmaPrev : Matrix (Fin d) (Fin d) ℝ)
    (out : VBAKFInnerState n d) :
    IsVBAMFixedPointUpdate mu₁ mu₂ P_pred m_pred H y nuPrev nuK SigmaPrev out ↔
      (IsFeasibleCov mu₁ mu₂ out.Sigma ∧ out.Sigma.PosDef ∧
          vbakfInnerStepRepaired P_pred m_pred H y nuPrev nuK SigmaPrev out = out) ∨
        (out.Sigma = SigmaPrev ∧
          out.mean = m_pred + kalmanFilterGain H SigmaPrev P_pred *ᵥ (y - H *ᵥ m_pred) ∧
          out.cov = kalmanMeasUpdateCov H SigmaPrev P_pred) := Iff.rfl

/-- In either branch of `IsVBAMFixedPointUpdate`, when `P_pred` is positive semidefinite,
`out.cov` equals the Kalman measurement-update covariance with noise covariance `out.Sigma`. -/
theorem isVBAMFixedPointUpdate_cov_eq {n d : ℕ} {mu₁ mu₂ : ℝ}
    {P_pred : Matrix (Fin n) (Fin n) ℝ} {m_pred : Fin n → ℝ}
    {H : Matrix (Fin d) (Fin n) ℝ} {y : Fin d → ℝ} {nuPrev nuK : ℝ}
    {SigmaPrev : Matrix (Fin d) (Fin d) ℝ} {out : VBAKFInnerState n d}
    (hP : P_pred.PosSemidef)
    (hupd : IsVBAMFixedPointUpdate mu₁ mu₂ P_pred m_pred H y nuPrev nuK SigmaPrev out) :
    out.cov = kalmanMeasUpdateCov H out.Sigma P_pred := by
  rw [isVBAMFixedPointUpdate_iff] at hupd
  rcases hupd with ⟨_, hSig_pd, hfp⟩ | ⟨hSig, _, hcov⟩
  · have hcov_eq := congrArg VBAKFInnerState.cov hfp
    rw [vbakfInnerStepRepaired_def] at hcov_eq
    dsimp only at hcov_eq
    rw [← hcov_eq, kalmanMeasUpdateCov_eq_sub_quad H hP hSig_pd,
      kalmanFilterGain_def, kalmanInnovCov_def]
  · rw [hcov, hSig]

/-- In either branch of `IsVBAMFixedPointUpdate`, `out.mean` equals the Kalman filtered mean
update with noise covariance `out.Sigma`. -/
theorem isVBAMFixedPointUpdate_mean_eq {n d : ℕ} {mu₁ mu₂ : ℝ}
    {P_pred : Matrix (Fin n) (Fin n) ℝ} {m_pred : Fin n → ℝ}
    {H : Matrix (Fin d) (Fin n) ℝ} {y : Fin d → ℝ} {nuPrev nuK : ℝ}
    {SigmaPrev : Matrix (Fin d) (Fin d) ℝ} {out : VBAKFInnerState n d}
    (hupd : IsVBAMFixedPointUpdate mu₁ mu₂ P_pred m_pred H y nuPrev nuK SigmaPrev out) :
    out.mean = m_pred + kalmanFilterGain H out.Sigma P_pred *ᵥ (y - H *ᵥ m_pred) := by
  rw [isVBAMFixedPointUpdate_iff] at hupd
  rcases hupd with ⟨_, _, hfp⟩ | ⟨hSig, hmean, _⟩
  · have hmean_eq := congrArg VBAKFInnerState.mean hfp
    rw [vbakfInnerStepRepaired_def] at hmean_eq
    dsimp only at hmean_eq
    rw [← hmean_eq, kalmanFilterGain_def]
  · rw [hmean, hSig]

/-- In either branch of `IsVBAMFixedPointUpdate`, `out.Sigma` either remains equal to `SigmaPrev`
(truncation) or satisfies the VB-AKF fixed-point equation Eq. (22) (`eq:vk`). -/
theorem isVBAMFixedPointUpdate_sigma_eq_or_trunc {n d : ℕ} {mu₁ mu₂ : ℝ}
    {P_pred : Matrix (Fin n) (Fin n) ℝ} {m_pred : Fin n → ℝ}
    {H : Matrix (Fin d) (Fin n) ℝ} {y : Fin d → ℝ} {nuPrev nuK : ℝ}
    {SigmaPrev : Matrix (Fin d) (Fin d) ℝ} {out : VBAKFInnerState n d}
    (hupd : IsVBAMFixedPointUpdate mu₁ mu₂ P_pred m_pred H y nuPrev nuK SigmaPrev out) :
    out.Sigma = SigmaPrev ∨
      out.Sigma = ((nuPrev - d - 1) / (nuK - d - 1)) • SigmaPrev +
        (1 / (nuK - d - 1)) • (H * out.cov * Hᵀ) +
        (1 / (nuK - d - 1)) •
          Matrix.vecMulVec (y - H *ᵥ out.mean) (y - H *ᵥ out.mean) := by
  rw [isVBAMFixedPointUpdate_iff] at hupd
  rcases hupd with ⟨_, _, hfp⟩ | ⟨hSig, _, _⟩
  · right
    have hsig_eq := congrArg VBAKFInnerState.Sigma hfp
    have hmean_eq := congrArg VBAKFInnerState.mean hfp
    have hcov_eq := congrArg VBAKFInnerState.cov hfp
    rw [vbakfInnerStepRepaired_def] at hsig_eq hmean_eq hcov_eq
    dsimp only at hsig_eq hmean_eq hcov_eq
    rw [← hsig_eq, ← hmean_eq, ← hcov_eq]
  · exact Or.inl hSig

/-- For one inner iteration (`N = 1`, `ρ = 1`, `B = I`) of `vbakfOuterStep` followed by
`vbamFilterCovStep`, `(out.mean, out.cov)` equals the Kalman update using `st.Sigma` and
`out.Sigma` satisfies either truncation or Eq. (22) (`eq:vk`) with `nuK = st.nu + 1`. -/
theorem vbakfOuterStep_one_eq_kalman {n d : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) (st : VBAKFState n d) (isFeasible : Bool)
    (hP_pred : (A * st.cov * Aᵀ + Q).PosSemidef) (hSigma : st.Sigma.PosDef) :
    let cand := vbakfOuterStep true 1 1 (1 : Matrix (Fin d) (Fin d) ℝ) A Q H y st
    let m_pred := A *ᵥ st.mean
    let P_pred := A * st.cov * Aᵀ + Q
    let out := vbamFilterCovStep P_pred m_pred H y cand.Sigma cand.mean cand.cov st.Sigma
      isFeasible
    cand.nu = st.nu + 1 ∧
      out.mean = m_pred + kalmanFilterGain H st.Sigma P_pred *ᵥ (y - H *ᵥ m_pred) ∧
      out.cov = kalmanMeasUpdateCov H st.Sigma P_pred ∧
      (out.Sigma = st.Sigma ∨
        out.Sigma = ((st.nu - d - 1) / (cand.nu - d - 1)) • st.Sigma +
          (1 / (cand.nu - d - 1)) • (H * out.cov * Hᵀ) +
          (1 / (cand.nu - d - 1)) •
            Matrix.vecMulVec (y - H *ᵥ out.mean) (y - H *ᵥ out.mean)) := by
  dsimp only
  have hnuPred : (1 : ℝ) * (st.nu - d - 1) + d + 1 = st.nu := by ring
  have hSigPred : (1 : Matrix (Fin d) (Fin d) ℝ) * st.Sigma * 1ᵀ = st.Sigma := by simp
  let m_pred := A *ᵥ st.mean
  let P_pred := A * st.cov * Aᵀ + Q
  have hcand_nu :
      (vbakfOuterStep true 1 1 (1 : Matrix (Fin d) (Fin d) ℝ) A Q H y st).nu = st.nu + 1 := by
    rw [vbakfOuterStep_def]; dsimp only; rw [hnuPred]
  have hcand_mean :
      (vbakfOuterStep true 1 1 (1 : Matrix (Fin d) (Fin d) ℝ) A Q H y st).mean =
        m_pred + kalmanFilterGain H st.Sigma P_pred *ᵥ (y - H *ᵥ m_pred) := by
    rw [vbakfOuterStep_def]
    simp only [↓reduceIte]
    rw [vbakfInnerIterate_succ, vbakfInnerIterate_zero, vbakfInnerStepRepaired_def]
    dsimp only
    rw [hSigPred, kalmanFilterGain_def]
  have hcand_cov :
      (vbakfOuterStep true 1 1 (1 : Matrix (Fin d) (Fin d) ℝ) A Q H y st).cov =
        kalmanMeasUpdateCov H st.Sigma P_pred := by
    rw [vbakfOuterStep_def]
    simp only [↓reduceIte]
    rw [vbakfInnerIterate_succ, vbakfInnerIterate_zero, vbakfInnerStepRepaired_def]
    dsimp only
    rw [hSigPred, kalmanMeasUpdateCov_eq_sub_quad H hP_pred hSigma,
      kalmanFilterGain_def, kalmanInnovCov_def]
  have hcand_sig :
      (vbakfOuterStep true 1 1 (1 : Matrix (Fin d) (Fin d) ℝ) A Q H y st).Sigma =
        ((st.nu - d - 1) / (st.nu + 1 - d - 1)) • st.Sigma +
          (1 / (st.nu + 1 - d - 1)) •
            (H * (vbakfOuterStep true 1 1 (1 : Matrix (Fin d) (Fin d) ℝ) A Q H y st).cov * Hᵀ) +
          (1 / (st.nu + 1 - d - 1)) • Matrix.vecMulVec
            (y - H *ᵥ (vbakfOuterStep true 1 1
              (1 : Matrix (Fin d) (Fin d) ℝ) A Q H y st).mean)
            (y - H *ᵥ (vbakfOuterStep true 1 1
              (1 : Matrix (Fin d) (Fin d) ℝ) A Q H y st).mean) := by
    rw [vbakfOuterStep_def]
    simp only [↓reduceIte]
    rw [vbakfInnerIterate_succ, vbakfInnerIterate_zero, vbakfInnerStepRepaired_def]
    dsimp only
    rw [hnuPred, hSigPred]
  refine ⟨hcand_nu, ?_, ?_, ?_⟩
  · rw [vbamFilterCovStep_def]
    cases isFeasible <;> simp [hcand_mean, m_pred, P_pred]
  · rw [vbamFilterCovStep_def]
    cases isFeasible <;> simp [hcand_cov, P_pred]
  · rw [vbamFilterCovStep_def]
    cases isFeasible
    · exact Or.inl rfl
    · right
      dsimp only [↓reduceIte]
      rw [hcand_nu]
      exact hcand_sig

/-- Trajectory predicate for a VBAM filter sequence (`alg:ama`, step 5) using `ρ = 1`, `B = I`:
feasible initial/subsequent proposal covariances `Sigma_k`, positive-definite initial state
covariance `P₀`, linearly growing degrees of freedom `nu_{k+1} = nu_k + 1` with `nu_0 > d + 1`,
and each transition `(st k) ↦ (st (k + 1))` satisfying `IsVBAMFixedPointUpdate`. -/
def IsVBAMFixedPointSequence {n d : ℕ} (mu₁ mu₂ : ℝ)
    (A Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (H : ℕ → Matrix (Fin d) (Fin n) ℝ)
    (y : ℕ → Fin d → ℝ) (st : ℕ → VBAKFState n d) : Prop :=
  IsFeasibleCov mu₁ mu₂ (st 0).Sigma ∧
    (st 0).cov.PosDef ∧
    (d : ℝ) + 1 < (st 0).nu ∧
    ∀ k : ℕ,
      (st (k + 1)).nu = (st k).nu + 1 ∧
      IsFeasibleCov mu₁ mu₂ (st (k + 1)).Sigma ∧
      IsVBAMFixedPointUpdate mu₁ mu₂
        (A k * (st k).cov * (A k)ᵀ + Q k)
        (A k *ᵥ (st k).mean)
        (H (k + 1))
        (y (k + 1))
        (st k).nu
        (st (k + 1)).nu
        (st k).Sigma
        ⟨(st (k + 1)).Sigma, (st (k + 1)).mean, (st (k + 1)).cov⟩

/-- Definitional characterization of `IsVBAMFixedPointSequence`. -/
@[simp]
lemma isVBAMFixedPointSequence_iff {n d : ℕ} (mu₁ mu₂ : ℝ)
    (A Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (H : ℕ → Matrix (Fin d) (Fin n) ℝ)
    (y : ℕ → Fin d → ℝ) (st : ℕ → VBAKFState n d) :
    IsVBAMFixedPointSequence mu₁ mu₂ A Q H y st ↔
      IsFeasibleCov mu₁ mu₂ (st 0).Sigma ∧
        (st 0).cov.PosDef ∧
        (d : ℝ) + 1 < (st 0).nu ∧
        ∀ k : ℕ,
          (st (k + 1)).nu = (st k).nu + 1 ∧
          IsFeasibleCov mu₁ mu₂ (st (k + 1)).Sigma ∧
          IsVBAMFixedPointUpdate mu₁ mu₂
            (A k * (st k).cov * (A k)ᵀ + Q k)
            (A k *ᵥ (st k).mean)
            (H (k + 1))
            (y (k + 1))
            (st k).nu
            (st (k + 1)).nu
            (st k).Sigma
            ⟨(st (k + 1)).Sigma, (st (k + 1)).mean, (st (k + 1)).cov⟩ := Iff.rfl

private lemma posSemidef_of_isFeasibleCov {d : ℕ} {mu₁ mu₂ : ℝ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hmu₁ : 0 < mu₁) (hfeas : IsFeasibleCov mu₁ mu₂ Sigma) : Sigma.PosSemidef := by
  rw [isFeasibleCov_iff] at hfeas
  have hI : (mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hmu₁.le
  rw [show Sigma = (Sigma - mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
      mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ) by abel]
  exact hfeas.1.add hI

private lemma posDef_of_isFeasibleCov {d : ℕ} {mu₁ mu₂ : ℝ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hmu₁ : 0 < mu₁) (hfeas : IsFeasibleCov mu₁ mu₂ Sigma) : Sigma.PosDef := by
  rw [isFeasibleCov_iff] at hfeas
  have hI : (mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hmu₁
  have hH : Sigma.IsHermitian := by
    rw [show Sigma = (Sigma - mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ) by abel]
    exact hfeas.1.isHermitian.add hI.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have h1 := hfeas.1.dotProduct_mulVec_nonneg x
  have h2 := hI.dotProduct_mulVec_pos hx
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h1
  simp only [star_trivial] at h2 ⊢
  linarith

/-- Any `IsVBAMFixedPointSequence` with `0 < mu₁` and positive-semidefinite `Q k` satisfies
the standard Kalman covariance and state recursions `filteredCov` and `filteredState` with
noise covariances `R j = (st (j + 1)).Sigma`, observation matrices `H (j + 1)`, and measurements
`y (j + 1)`. -/
theorem isVBAMFixedPointSequence_eq_filtered {n d : ℕ} {mu₁ mu₂ : ℝ}
    {A Q : ℕ → Matrix (Fin n) (Fin n) ℝ} {H : ℕ → Matrix (Fin d) (Fin n) ℝ}
    {y : ℕ → Fin d → ℝ} {st : ℕ → VBAKFState n d}
    (hmu₁ : 0 < mu₁) (hQ : ∀ k, (Q k).PosSemidef)
    (hseq : IsVBAMFixedPointSequence mu₁ mu₂ A Q H y st) (k : ℕ) :
    (st k).cov =
        filteredCov (st 0).cov A (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) Q
          (fun j ↦ H (j + 1)) (fun j ↦ (st (j + 1)).Sigma) k ∧
      (st k).mean =
        filteredState (st 0).mean (st 0).cov A (fun _ ↦ (0 : Matrix (Fin n) (Fin 0) ℝ))
          (fun _ ↦ (0 : Fin 0 → ℝ)) (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) Q
          (fun j ↦ H (j + 1)) (fun j ↦ (st (j + 1)).Sigma) (fun j ↦ y (j + 1)) k := by
  rw [isVBAMFixedPointSequence_iff] at hseq
  have hCov : IsWellPosedStateSpaceCov (st 0).cov Q (fun j ↦ (st (j + 1)).Sigma) := by
    rw [isWellPosedStateSpaceCov_iff]
    exact ⟨hseq.2.1.posSemidef, hQ, fun j ↦ posDef_of_isFeasibleCov hmu₁ (hseq.2.2.2 j).2.1⟩
  induction k with
  | zero =>
    rw [filteredCov_zero, filteredState_zero]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih_cov, ih_mean⟩ := ih
    have hPpred_eq :
        A k * (st k).cov * (A k)ᵀ + Q k =
          predictedCov (st 0).cov A (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) Q
            (fun j ↦ H (j + 1)) (fun j ↦ (st (j + 1)).Sigma) k := by
      rw [predictedCov_apply, kalmanTimeUpdateCov_def, ih_cov]
      simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    have hPpred_psd : (A k * (st k).cov * (A k)ᵀ + Q k).PosSemidef := by
      rw [hPpred_eq]
      exact posSemidef_predictedCov A (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun j ↦ H (j + 1)) hCov k
    have hupd := (hseq.2.2.2 k).2.2
    have hcov_succ :
        (st (k + 1)).cov =
          filteredCov (st 0).cov A (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) Q
            (fun j ↦ H (j + 1)) (fun j ↦ (st (j + 1)).Sigma) (k + 1) := by
      have h1 := isVBAMFixedPointUpdate_cov_eq hPpred_psd hupd
      dsimp only at h1
      rw [h1, hPpred_eq, filteredCov_succ]
    have hmean_succ :
        (st (k + 1)).mean =
          filteredState (st 0).mean (st 0).cov A (fun _ ↦ (0 : Matrix (Fin n) (Fin 0) ℝ))
            (fun _ ↦ (0 : Fin 0 → ℝ)) (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) Q
            (fun j ↦ H (j + 1)) (fun j ↦ (st (j + 1)).Sigma) (fun j ↦ y (j + 1)) (k + 1) := by
      have h1 := isVBAMFixedPointUpdate_mean_eq hupd
      dsimp only at h1
      rw [h1, hPpred_eq, ih_mean]
      rw [filteredState_succ, predictedState_apply, seqInnovation_apply, seqKalmanGain_def,
        predictedState_apply]
      simp only [Matrix.zero_mulVec, add_zero]
    exact ⟨hcov_succ, hmean_succ⟩

/-! ### 3. Boundedness of Means, State Covariances, and Frobenius Increments (Lemma 6) -/

private lemma single_one_dotProduct {n : Type*} [Fintype n] [DecidableEq n] (k : n)
    (v : n → ℝ) : Pi.single k (1 : ℝ) ⬝ᵥ v = v k := by
  simp [dotProduct, Pi.single_apply]

private lemma abs_entry_le_of_posSemidef_le {n : Type*} [Finite n] [DecidableEq n]
    {A : Matrix n n ℝ} {c : ℝ} (hA : A.PosSemidef)
    (hc : (c • (1 : Matrix n n ℝ) - A).PosSemidef) (i j : n) : |A i j| ≤ c := by
  have := Fintype.ofFinite n
  have hdiag : ∀ k : n, 0 ≤ A k k ∧ A k k ≤ c := fun k ↦ by
    have h0 := hA.dotProduct_mulVec_nonneg (Pi.single k 1)
    have h1 := hc.dotProduct_mulVec_nonneg (Pi.single k 1)
    simp only [star_trivial, mulVec_single, MulOpposite.op_one, one_smul, single_one_dotProduct,
      Matrix.col_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, sub_nonneg] at h0 h1
    exact ⟨h0, h1⟩
  have hc0 : 0 ≤ c := (hdiag i).1.trans (hdiag i).2
  have h2x2 : ∀ t : ℝ, 0 ≤ A i i + 2 * t * A i j + t ^ 2 * A j j := fun t ↦ by
    have h0 := hA.dotProduct_mulVec_nonneg (Pi.single i 1 + t • Pi.single j 1)
    have hsym : A j i = A i j := hA.isHermitian.isSymm.apply i j
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, mulVec_single, MulOpposite.op_one,
      one_smul, single_one_dotProduct, Matrix.col_apply, smul_eq_mul, hsym] at h0
    ring_nf at h0 ⊢
    linarith only [h0]
  have hsq : A i j ^ 2 ≤ A i i * A j j := by
    by_cases hjj : A j j = 0
    · by_contra hne
      have haij : A i j ≠ 0 := fun h ↦ hne (by simp [h, hjj])
      have htest := h2x2 (-(A i i + 1) / (2 * A i j))
      rw [hjj, mul_zero, add_zero] at htest
      have hcancel : 2 * (-(A i i + 1) / (2 * A i j)) * A i j = -(A i i + 1) := by
        field_simp [haij]
      linarith only [htest, hcancel]
    · have hjj_pos : 0 < A j j := lt_of_le_of_ne (hdiag j).1 (Ne.symm hjj)
      have htest := h2x2 (-A i j / A j j)
      have hsimp : A i i + 2 * (-A i j / A j j) * A i j + (-A i j / A j j) ^ 2 * A j j =
          A i i - A i j ^ 2 / A j j := by field_simp [hjj_pos.ne']; ring
      rw [hsimp, sub_nonneg, div_le_iff₀ hjj_pos] at htest
      linarith only [htest]
  have hprod : A i i * A j j ≤ c ^ 2 := by
    nlinarith only [(hdiag i).1, (hdiag i).2, (hdiag j).1, (hdiag j).2, hc0]
  exact abs_le.mpr ⟨by nlinarith only [hsq, hprod, hc0], by nlinarith only [hsq, hprod, hc0]⟩

private lemma entry_mul_le {m n p : Type*} [Fintype n] {A : Matrix m n ℝ} {B : Matrix n p ℝ}
    {M_A M_B : ℝ} (hMA : 0 ≤ M_A)
    (hA : ∀ i j, |A i j| ≤ M_A) (hB : ∀ j k, |B j k| ≤ M_B) (i : m) (k : p) :
    |(A * B) i k| ≤ (Fintype.card n : ℝ) * M_A * M_B := by
  calc |(A * B) i k| = |∑ j : n, A i j * B j k| := by rw [Matrix.mul_apply]
    _ ≤ ∑ j : n, |A i j * B j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, M_A * M_B := Finset.sum_le_sum fun j _ ↦
        (abs_mul _ _).trans_le (mul_le_mul (hA i j) (hB j k) (abs_nonneg _) hMA)
    _ = (Fintype.card n : ℝ) * M_A * M_B := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma frob_le_of_entry_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i j, |M i j| ≤ C) :
    Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2) ≤ (d : ℝ) * C := by
  have hsq : ∀ i j : Fin d, (M i j) ^ 2 ≤ C ^ 2 := fun i j ↦ by
    have hij := hM i j
    nlinarith only [hij, hC, abs_nonneg (M i j), le_abs_self (M i j), neg_le_abs (M i j)]
  have hsum : ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 ≤ ((d : ℝ) * C) ^ 2 := by
    calc ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2
        ≤ ∑ _i : Fin d, ∑ _j : Fin d, C ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsq i j
      _ = ((d : ℝ) * C) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
  exact Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg d) hC)

private lemma mulVec_dotProduct_le_of_entry_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) (x : Fin n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (m : ℝ) * (n : ℝ) * M ^ 2 * (x ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec]
  have hrow : ∀ i : Fin m, (∑ j : Fin n, A i j * x j) ^ 2 ≤
      (n : ℝ) * M ^ 2 * ∑ j : Fin n, x j ^ 2 := fun i ↦ by
    have hcs : (∑ j : Fin n, A i j * x j) ^ 2 ≤
        (∑ j : Fin n, A i j ^ 2) * ∑ j : Fin n, x j ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
    have hA2 : ∑ j : Fin n, A i j ^ 2 ≤ (n : ℝ) * M ^ 2 := by
      have hterm : ∀ j : Fin n, A i j ^ 2 ≤ M ^ 2 := fun j ↦ by
        have hij := hA i j
        nlinarith only [hij, hM, abs_nonneg (A i j), le_abs_self (A i j), neg_le_abs (A i j)]
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j
    exact hcs.trans (mul_le_mul_of_nonneg_right hA2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  calc ∑ i : Fin m, (∑ j : Fin n, A i j * x j) * ∑ j : Fin n, A i j * x j
      = ∑ i : Fin m, (∑ j : Fin n, A i j * x j) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    _ ≤ ∑ _i : Fin m, ((n : ℝ) * M ^ 2 * ∑ j : Fin n, x j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (m : ℝ) * (n : ℝ) * M ^ 2 * ∑ j : Fin n, x j * x j := by
        simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc, mul_left_comm]

/-- **Lemma 6 (`lem:boundedness`, `Revised_VBAM_corrected.tex:862-871`)**: for any
`IsVBAMFixedPointSequence` with `0 < mu₁ ≤ mu₂`, invertible uniformly bounded transitions `A k`,
PSD uniformly bounded process covariances `Q k`, uniformly bounded observation matrices `H k`,
uniformly bounded observations `y k`, and UCO/UCC on `(A, H (· + 1), (st (· + 1)).Sigma, Q)`,
the filtered covariances `(st k).cov` stay uniformly bounded above and away from zero in the
Loewner order and the filtered means `(st k).mean` stay uniformly bounded in Euclidean norm. -/
theorem lem_boundedness {n d : ℕ} {mu₁ mu₂ : ℝ}
    {A Q : ℕ → Matrix (Fin n) (Fin n) ℝ} {H : ℕ → Matrix (Fin d) (Fin n) ℝ}
    {y : ℕ → Fin d → ℝ} {st : ℕ → VBAKFState n d}
    {L : ℕ} {β₁ β₂ γ₁ γ₂ M_A M_Ainv M_Q M_H R_y : ℝ}
    (hmu₁ : 0 < mu₁) (_ : mu₁ ≤ mu₂)
    (hQ : ∀ k, (Q k).PosSemidef) (hA : ∀ k, IsUnit (A k))
    (hMA : ∀ k i j, |A k i j| ≤ M_A) (hMAinv : ∀ k i j, |(A k)⁻¹ i j| ≤ M_Ainv)
    (hMQ : ∀ k i j, |Q k i j| ≤ M_Q) (hMH : ∀ k i j, |H k i j| ≤ M_H)
    (hy_bd : ∀ k, Real.sqrt (y k ⬝ᵥ y k) ≤ R_y)
    (hseq : IsVBAMFixedPointSequence mu₁ mu₂ A Q H y st)
    (hUCO : IsVBAMUniformlyCompletelyObservable A (fun j ↦ H (j + 1))
      (fun j ↦ (st (j + 1)).Sigma) L β₁ β₂)
    (hUCC : IsVBAMUniformlyCompletelyControllable A Q L γ₁ γ₂) :
    ∃ p_lo p_hi M_m : ℝ, 0 < p_lo ∧ p_lo ≤ p_hi ∧ 0 ≤ M_m ∧
      (∀ k, ((st k).cov - p_lo • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
        (p_hi • (1 : Matrix (Fin n) (Fin n) ℝ) - (st k).cov).PosSemidef) ∧
      (∀ k, Real.sqrt ((st k).mean ⬝ᵥ (st k).mean) ≤ M_m) := by
  have hseq' := hseq
  rw [isVBAMFixedPointSequence_iff] at hseq'
  have hCov : IsWellPosedStateSpaceCov (st 0).cov Q (fun j ↦ (st (j + 1)).Sigma) := by
    rw [isWellPosedStateSpaceCov_iff]
    exact ⟨hseq'.2.1.posSemidef, hQ, fun j ↦ posDef_of_isFeasibleCov hmu₁ (hseq'.2.2.2 j).2.1⟩
  have hfilt : ∀ k,
      (st k).cov =
          filteredCov (st 0).cov A (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) Q
            (fun j ↦ H (j + 1)) (fun j ↦ (st (j + 1)).Sigma) k ∧
        (st k).mean =
          filteredState (st 0).mean (st 0).cov A (fun _ ↦ (0 : Matrix (Fin n) (Fin 0) ℝ))
            (fun _ ↦ (0 : Fin 0 → ℝ)) (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) Q
            (fun j ↦ H (j + 1)) (fun j ↦ (st (j + 1)).Sigma) (fun j ↦ y (j + 1)) k :=
    fun k ↦ isVBAMFixedPointSequence_eq_filtered hmu₁ hQ hseq k
  obtain ⟨p_lo, p_hi, hp_lo, hp_lohi, hP_bnd⟩ :=
    exists_posDef_bounds_filteredCov hCov hseq'.2.1 hA hUCO hUCC
  have hG_bd : ∀ (_ : ℕ) (i j : Fin n), |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 :=
    fun _ i j ↦ by
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
  have hB_bd : ∀ (_ : ℕ) (i : Fin n) (j : Fin 0),
      |(0 : Matrix (Fin n) (Fin 0) ℝ) i j| ≤ 0 := fun _ _ j ↦ j.elim0
  have hu_bd : ∀ _ : ℕ, Real.sqrt ((0 : Fin 0 → ℝ) ⬝ᵥ (0 : Fin 0 → ℝ)) ≤ 0 := fun _ ↦ by
    simp
  have hR_lo : ∀ j,
      ((st (j + 1)).Sigma - mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := fun j ↦ by
    have hf := (hseq'.2.2.2 j).2.1
    rw [isFeasibleCov_iff] at hf
    exact hf.1
  have hR_hi : ∀ j,
      (mu₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - (st (j + 1)).Sigma).PosSemidef := fun j ↦ by
    have hf := (hseq'.2.2.2 j).2.1
    rw [isFeasibleCov_iff] at hf
    exact hf.2
  obtain ⟨M_m, hMm0, hm_bnd⟩ := exists_norm_filteredState_le_of_uco_ucc (st 0).mean
    hCov hseq'.2.1 hA hUCO hUCC hMA hMAinv hB_bd hG_bd hMQ (fun k ↦ hMH (k + 1))
    hmu₁ hR_lo hR_hi hu_bd (fun k ↦ hy_bd (k + 1))
  refine ⟨p_lo, p_hi, M_m, hp_lo, hp_lohi, hMm0, ?_, ?_⟩
  · intro k
    rw [(hfilt k).1]
    exact hP_bnd k
  · intro k
    rw [(hfilt k).2]
    exact hm_bnd k

/-- Wrapper matching the literal wording of Lemma 6 (`lem:boundedness`): assumes UCO and UCC
for every feasible sequence `Sigma_seq` satisfying `∀ k, IsFeasibleCov mu₁ mu₂ (Sigma_seq k)`. -/
theorem lem_boundedness_of_all_feasible {n d : ℕ} {mu₁ mu₂ : ℝ}
    {A Q : ℕ → Matrix (Fin n) (Fin n) ℝ} {H : ℕ → Matrix (Fin d) (Fin n) ℝ}
    {y : ℕ → Fin d → ℝ} {st : ℕ → VBAKFState n d}
    {L : ℕ} {β₁ β₂ γ₁ γ₂ M_A M_Ainv M_Q M_H R_y : ℝ}
    (hmu₁ : 0 < mu₁) (hmu₁₂ : mu₁ ≤ mu₂)
    (hQ : ∀ k, (Q k).PosSemidef) (hA : ∀ k, IsUnit (A k))
    (hMA : ∀ k i j, |A k i j| ≤ M_A) (hMAinv : ∀ k i j, |(A k)⁻¹ i j| ≤ M_Ainv)
    (hMQ : ∀ k i j, |Q k i j| ≤ M_Q) (hMH : ∀ k i j, |H k i j| ≤ M_H)
    (hy_bd : ∀ k, Real.sqrt (y k ⬝ᵥ y k) ≤ R_y)
    (hseq : IsVBAMFixedPointSequence mu₁ mu₂ A Q H y st)
    (hUCO_UCC : ∀ Sigma_seq : ℕ → Matrix (Fin d) (Fin d) ℝ,
      (∀ k, IsFeasibleCov mu₁ mu₂ (Sigma_seq k)) →
      IsVBAMUniformlyCompletelyObservable A (fun j ↦ H (j + 1)) Sigma_seq L β₁ β₂ ∧
        IsVBAMUniformlyCompletelyControllable A Q L γ₁ γ₂) :
    ∃ p_lo p_hi M_m : ℝ, 0 < p_lo ∧ p_lo ≤ p_hi ∧ 0 ≤ M_m ∧
      (∀ k, ((st k).cov - p_lo • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
        (p_hi • (1 : Matrix (Fin n) (Fin n) ℝ) - (st k).cov).PosSemidef) ∧
      (∀ k, Real.sqrt ((st k).mean ⬝ᵥ (st k).mean) ≤ M_m) := by
  have hseq' := hseq
  rw [isVBAMFixedPointSequence_iff] at hseq'
  obtain ⟨hUCO, hUCC⟩ :=
    hUCO_UCC (fun j ↦ (st (j + 1)).Sigma) (fun j ↦ (hseq'.2.2.2 j).2.1)
  exact lem_boundedness hmu₁ hmu₁₂ hQ hA hMA hMAinv hMQ hMH hy_bd hseq hUCO hUCC

/-- Uniform Frobenius-norm bounds (needed for Lemma 8 `lem:sigmadifference`) deduced from
`lem_boundedness` for `(st (k - 1)).Sigma`, `H k * (st k).cov * (H k)ᵀ`, and
`(y k - H k *ᵥ (st k).mean) (y k - H k *ᵥ (st k).mean)ᵀ`. -/
theorem lem_boundedness_frob_bounds {n d : ℕ} {mu₁ mu₂ : ℝ}
    {A Q : ℕ → Matrix (Fin n) (Fin n) ℝ} {H : ℕ → Matrix (Fin d) (Fin n) ℝ}
    {y : ℕ → Fin d → ℝ} {st : ℕ → VBAKFState n d}
    {L : ℕ} {β₁ β₂ γ₁ γ₂ M_A M_Ainv M_Q M_H R_y : ℝ}
    (hmu₁ : 0 < mu₁) (hmu₁₂ : mu₁ ≤ mu₂)
    (hQ : ∀ k, (Q k).PosSemidef) (hA : ∀ k, IsUnit (A k))
    (hMA : ∀ k i j, |A k i j| ≤ M_A) (hMAinv : ∀ k i j, |(A k)⁻¹ i j| ≤ M_Ainv)
    (hMQ : ∀ k i j, |Q k i j| ≤ M_Q) (hMH : ∀ k i j, |H k i j| ≤ M_H)
    (hy_bd : ∀ k, Real.sqrt (y k ⬝ᵥ y k) ≤ R_y)
    (hseq : IsVBAMFixedPointSequence mu₁ mu₂ A Q H y st)
    (hUCO : IsVBAMUniformlyCompletelyObservable A (fun j ↦ H (j + 1))
      (fun j ↦ (st (j + 1)).Sigma) L β₁ β₂)
    (hUCC : IsVBAMUniformlyCompletelyControllable A Q L γ₁ γ₂) :
    ∃ cSigma cP cXi : ℝ, 0 ≤ cSigma ∧ 0 ≤ cP ∧ 0 ≤ cXi ∧
      ∀ k ≥ 1,
        Real.sqrt (∑ i, ∑ j, ((st (k - 1)).Sigma i j) ^ 2) ≤ cSigma ∧
          Real.sqrt (∑ i, ∑ j, ((H k * (st k).cov * (H k)ᵀ) i j) ^ 2) ≤ cP ∧
          Real.sqrt (∑ i, ∑ j, ((Matrix.vecMulVec (y k - H k *ᵥ (st k).mean)
            (y k - H k *ᵥ (st k).mean)) i j) ^ 2) ≤ cXi := by
  obtain ⟨p_lo, p_hi, M_m, hp_lo, hp_lohi, hMm0, hP_bnd, hm_bnd⟩ :=
    lem_boundedness hmu₁ hmu₁₂ hQ hA hMA hMAinv hMQ hMH hy_bd hseq hUCO hUCC
  have hmu₂0 : 0 ≤ mu₂ := hmu₁.le.trans hmu₁₂
  have hp_hi0 : 0 ≤ p_hi := hp_lo.le.trans hp_lohi
  let M_H' : ℝ := max M_H 0
  have hMH'0 : 0 ≤ M_H' := le_max_right _ _
  have hMH' : ∀ k i j, |H k i j| ≤ M_H' := fun k i j ↦ (hMH k i j).trans (le_max_left _ _)
  let cSigma : ℝ := (d : ℝ) * mu₂
  let cP : ℝ := (d : ℝ) * ((n : ℝ) ^ 2 * M_H' ^ 2 * p_hi)
  let cXi : ℝ := 2 * R_y ^ 2 + 2 * (d : ℝ) * (n : ℝ) * M_H' ^ 2 * M_m ^ 2
  have hseq' := hseq
  rw [isVBAMFixedPointSequence_iff] at hseq'
  have hfeas_all : ∀ m, IsFeasibleCov mu₁ mu₂ (st m).Sigma := fun m ↦ by
    cases m with
    | zero => exact hseq'.1
    | succ m => exact (hseq'.2.2.2 m).2.1
  refine ⟨cSigma, cP, cXi, by dsimp only [cSigma]; positivity, by dsimp only [cP]; positivity,
    by dsimp only [cXi]; positivity, fun k _ ↦ ⟨?_, ?_, ?_⟩⟩
  · have hf := hfeas_all (k - 1)
    have hpsd := posSemidef_of_isFeasibleCov hmu₁ hf
    rw [isFeasibleCov_iff] at hf
    exact frob_le_of_entry_le hmu₂0 (abs_entry_le_of_posSemidef_le hpsd hf.2)
  · have hPpsd : (st k).cov.PosSemidef := by
      have h1 := (hP_bnd k).1
      have hI : (p_lo • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul hp_lo.le
      rw [show (st k).cov = ((st k).cov - p_lo • (1 : Matrix (Fin n) (Fin n) ℝ)) +
          p_lo • (1 : Matrix (Fin n) (Fin n) ℝ) by abel]
      exact h1.add hI
    have hP_ent : ∀ a b : Fin n, |(st k).cov a b| ≤ p_hi :=
      abs_entry_le_of_posSemidef_le hPpsd (hP_bnd k).2
    have hHP_ent : ∀ i : Fin d, ∀ b : Fin n, |(H k * (st k).cov) i b| ≤ (n : ℝ) * M_H' * p_hi :=
      fun i b ↦ by simpa only [Fintype.card_fin] using entry_mul_le hMH'0 (hMH' k) hP_ent i b
    have hHPH_ent : ∀ i j : Fin d,
        |(H k * (st k).cov * (H k)ᵀ) i j| ≤ (n : ℝ) ^ 2 * M_H' ^ 2 * p_hi := fun i j ↦ by
      have h1 := entry_mul_le (by positivity) hHP_ent
        (fun b a ↦ show |(H k)ᵀ b a| ≤ M_H' from hMH' k a b) i j
      refine h1.trans_eq ?_
      simp only [Fintype.card_fin]
      ring
    exact frob_le_of_entry_le (by positivity) hHPH_ent
  · let v : Fin d → ℝ := y k - H k *ᵥ (st k).mean
    have hsum_eq : ∑ i : Fin d, ∑ j : Fin d, ((Matrix.vecMulVec v v) i j) ^ 2 =
        (v ⬝ᵥ v) ^ 2 := by
      simp only [Matrix.vecMulVec_apply, dotProduct, sq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [hsum_eq, Real.sqrt_sq hv_nn]
    have hy_sq : y k ⬝ᵥ y k ≤ R_y ^ 2 := by
      have hnn : 0 ≤ y k ⬝ᵥ y k := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      rw [← Real.sq_sqrt hnn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hy_bd k) 2
    have hm_sq : (st k).mean ⬝ᵥ (st k).mean ≤ M_m ^ 2 := by
      have hnn : 0 ≤ (st k).mean ⬝ᵥ (st k).mean := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      rw [← Real.sq_sqrt hnn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hm_bnd k) 2
    have hHm_sq : (H k *ᵥ (st k).mean) ⬝ᵥ (H k *ᵥ (st k).mean) ≤
        (d : ℝ) * (n : ℝ) * M_H' ^ 2 * M_m ^ 2 := by
      have h1 := mulVec_dotProduct_le_of_entry_le hMH'0 (hMH' k) (st k).mean
      exact h1.trans (mul_le_mul_of_nonneg_left hm_sq (by positivity))
    have hv_split : v ⬝ᵥ v ≤
        2 * (y k ⬝ᵥ y k) + 2 * ((H k *ᵥ (st k).mean) ⬝ᵥ (H k *ᵥ (st k).mean)) := by
      simp only [v, dotProduct, Pi.sub_apply]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq0 : 0 ≤ (y k i + (H k *ᵥ (st k).mean) i) ^ 2 := sq_nonneg _
      linarith only [hsq0]
    dsimp only [cXi]
    linarith only [hv_split, hy_sq, hHm_sq]

/-! ### 4. Section 5 Random-Walk State Space Model and Non-Vacuity Witness -/

private lemma inv_smul_one {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma posDef_inv_sub_inv {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAB : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := by simpa only [add_sub_cancel] using hA.add_posSemidef hAB
  let _ := hA.isUnit.invertible
  let _ := hB.isUnit.invertible
  have hblockA :
      (fromBlocks A (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)ᴴ
        A⁻¹).PosSemidef :=
    (Matrix.PosDef.fromBlocks₁₁ _ _ hA).mpr (by simpa using Matrix.PosSemidef.zero)
  have hpad :
      (fromBlocks (B - A) (0 : Matrix (Fin d) (Fin d) ℝ) (0 : Matrix (Fin d) (Fin d) ℝ)
        0).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext (i | i) (j | j) <;> simp [hAB.isHermitian.isSymm.apply]
    · have hmv :
          fromBlocks (B - A) (0 : Matrix (Fin d) (Fin d) ℝ) (0 : Matrix (Fin d) (Fin d) ℝ) 0 *ᵥ
              x =
            Sum.elim ((B - A) *ᵥ (x ∘ Sum.inl)) 0 := by
        ext (i | i) <;> simp [Matrix.fromBlocks_mulVec]
      rw [hmv]
      simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simpa [star_trivial, dotProduct] using hAB.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have hblockB :
      (fromBlocks B (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)ᴴ
        A⁻¹).PosSemidef := by
    convert hblockA.add hpad using 1
    ext (i | i) (j | j) <;> simp
  simpa using (Matrix.PosDef.fromBlocks₁₁ _ _ hB).mp hblockB

/-- For the Section 5 random-walk state-space model (Eq. (27), `eq:RWM`, `A_k = I`, `H_k = I`),
any feasible covariance sequence `mu₁ • I ≤ Sigma_k ≤ mu₂ • I` (`0 < mu₁ ≤ mu₂`) yields
uniform complete observability on horizon `L = 1` with constants `mu₂⁻¹` and `mu₁⁻¹`. -/
theorem rwm_isUCO {d : ℕ} {mu₁ mu₂ : ℝ} {Sigma : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hmu₁ : 0 < mu₁) (hmu₁₂ : mu₁ ≤ mu₂) (hfeas : ∀ k, IsFeasibleCov mu₁ mu₂ (Sigma k)) :
    IsVBAMUniformlyCompletelyObservable (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Sigma 1 mu₂⁻¹ mu₁⁻¹ := by
  have hmu₂ : 0 < mu₂ := hmu₁.trans_le hmu₁₂
  refine (isUniformlyCompletelyObservable_iff _ _ _ _ _ _).mpr ?_
  refine ⟨zero_lt_one, inv_pos.mpr hmu₂, inv_anti₀ hmu₁ hmu₁₂, fun M hM ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have hI :
      kalmanInfoMatrix (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
          (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Sigma (k + 1 - 1) (k + 1) =
        (Sigma k)⁻¹ := by
    rw [kalmanInfoMatrix_def, Nat.add_sub_cancel, Finset.sum_Ico_succ_top (Nat.le_refl k),
      Finset.Ico_self, Finset.sum_empty, zero_add, kalmanTransition_self,
      Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  rw [hI]
  have hf := hfeas k
  have hSig_pd : (Sigma k).PosDef := posDef_of_isFeasibleCov hmu₁ hf
  rw [isFeasibleCov_iff] at hf
  have hlo : ((Sigma k)⁻¹ - mu₂⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    have h := posDef_inv_sub_inv hSig_pd hf.2
    rwa [inv_smul_one hmu₂.ne'] at h
  have hhi : (mu₁⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - (Sigma k)⁻¹).PosSemidef := by
    have h := posDef_inv_sub_inv (Matrix.PosDef.one.smul hmu₁) hf.1
    rwa [inv_smul_one hmu₁.ne'] at h
  exact ⟨hlo, hhi⟩

/-- For the Section 5 random-walk state-space model (Eq. (27), `eq:RWM`, `A_k = I`,
`Q_k = sigmaQ^2 I`) with `sigmaQ ≠ 0`, uniform complete controllability holds on horizon `L = 1`
with constants `sigmaQ^2` and `sigmaQ^2`. -/
theorem rwm_isUCC {d : ℕ} {sigmaQ : ℝ} (hsigma : sigmaQ ≠ 0) :
    IsVBAMUniformlyCompletelyControllable (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ ↦ rwmProcessCov d sigmaQ) 1 (sigmaQ ^ 2) (sigmaQ ^ 2) := by
  refine (isUniformlyCompletelyControllable_iff _ _ _ _ _ _).mpr ?_
  refine ⟨zero_lt_one, sq_pos_of_ne_zero hsigma, le_rfl, fun M hM ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have hC :
      kalmanControlMatrix (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
          (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ ↦ rwmProcessCov d sigmaQ)
          (k + 1 - 1) (k + 1) =
        (sigmaQ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [kalmanControlMatrix_def, Nat.add_sub_cancel, Finset.sum_Ico_succ_top (Nat.le_refl k),
      Finset.Ico_self, Finset.sum_empty, zero_add, kalmanTransition_self,
      Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      rwmProcessCov_def]
  rw [hC, sub_self]
  exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩

/-- **Unconditional non-vacuity witness for Lemma 6 (`lem:boundedness`)**: on `Fin 2` with the
Section 5 random-walk model (`A = 1`, `H = 1`, `Q = rwmProcessCov 2 1`), alternating
observations `y`, and an anisotropic `IsVBAMFixedPointSequence` `st` with non-constant mean and
covariance, all hypotheses and conclusions of `lem_boundedness` hold simultaneously. -/
theorem lem_boundedness_nonvacuous_witness :
    ∃ (mu₁ mu₂ : ℝ) (A Q H : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ℕ → Fin 2 → ℝ)
      (st : ℕ → VBAKFState 2 2) (L : ℕ) (β₁ β₂ γ₁ γ₂ M_A M_Ainv M_Q M_H R_y : ℝ),
      A = (fun _ ↦ 1) ∧ H = (fun _ ↦ 1) ∧ Q = (fun _ ↦ rwmProcessCov 2 1) ∧
      y 1 ≠ y 0 ∧ st 1 ≠ st 0 ∧ (st 1).mean ≠ (st 0).mean ∧ (st 1).cov ≠ (st 0).cov ∧
      0 < mu₁ ∧ mu₁ ≤ mu₂ ∧
      (∀ k, (Q k).PosSemidef) ∧ (∀ k, IsUnit (A k)) ∧
      (∀ k i j, |A k i j| ≤ M_A) ∧ (∀ k i j, |(A k)⁻¹ i j| ≤ M_Ainv) ∧
      (∀ k i j, |Q k i j| ≤ M_Q) ∧ (∀ k i j, |H k i j| ≤ M_H) ∧
      (∀ k, Real.sqrt (y k ⬝ᵥ y k) ≤ R_y) ∧
      IsVBAMFixedPointSequence mu₁ mu₂ A Q H y st ∧
      IsVBAMUniformlyCompletelyObservable A (fun j ↦ H (j + 1))
        (fun j ↦ (st (j + 1)).Sigma) L β₁ β₂ ∧
      IsVBAMUniformlyCompletelyControllable A Q L γ₁ γ₂ ∧
      (∃ p_lo p_hi M_m : ℝ, 0 < p_lo ∧ p_lo ≤ p_hi ∧ 0 ≤ M_m ∧
        (∀ k, ((st k).cov - p_lo • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
          (p_hi • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (st k).cov).PosSemidef) ∧
        (∀ k, Real.sqrt ((st k).mean ⬝ᵥ (st k).mean) ≤ M_m)) := by
  let mu₁ : ℝ := 1 / 2
  let mu₂ : ℝ := 2
  let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let H : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ rwmProcessCov 2 1
  let y : ℕ → Fin 2 → ℝ := fun k ↦ if k % 2 = 0 then ![1, 0] else ![-1, 1]
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let Sigma₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3 / 2]
  let st₀ : VBAKFState 2 2 := ⟨4, 0, P₀, Sigma₀⟩
  let stepFn : ℕ → VBAKFState 2 2 → VBAKFState 2 2 := fun k prev ↦
    let P_pred := 1 * prev.cov * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ + rwmProcessCov 2 1
    let m_pred := (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ prev.mean
    let K := kalmanFilterGain (1 : Matrix (Fin 2) (Fin 2) ℝ) prev.Sigma P_pred
    ⟨prev.nu + 1, m_pred + K *ᵥ (y (k + 1) - (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ m_pred),
      kalmanMeasUpdateCov (1 : Matrix (Fin 2) (Fin 2) ℝ) prev.Sigma P_pred, prev.Sigma⟩
  let st : ℕ → VBAKFState 2 2 := Nat.rec st₀ stepFn
  have hSig_const : ∀ k, (st k).Sigma = Sigma₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  have hSig0_feas : IsFeasibleCov mu₁ mu₂ Sigma₀ := by
    rw [isFeasibleCov_iff]
    constructor
    · rw [show Sigma₀ - mu₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal ![1 / 2, 1] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Sigma₀, mu₁] <;> norm_num]
      exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
    · rw [show mu₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Sigma₀ =
          Matrix.diagonal ![1, 1 / 2] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Sigma₀, mu₂] <;> norm_num]
      exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hP0_pd : P₀.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hst0 : st 0 = st₀ := rfl
  have hst1 : st 1 = stepFn 0 st₀ := rfl
  have hseq : IsVBAMFixedPointSequence mu₁ mu₂ A Q H y st := by
    rw [isVBAMFixedPointSequence_iff]
    refine ⟨hSig0_feas, hP0_pd, by dsimp only [st, st₀]; norm_num, fun k ↦ ⟨rfl, ?_, ?_⟩⟩
    · rw [hSig_const (k + 1)]
      exact hSig0_feas
    · rw [isVBAMFixedPointUpdate_iff]
      exact Or.inr ⟨rfl, rfl, rfl⟩
  have hQ_psd : ∀ k, (Q k).PosSemidef := fun _ ↦ by
    dsimp only [Q]
    rw [rwmProcessCov_def, one_pow, one_smul]
    exact Matrix.PosSemidef.one
  have h1_bd : ∀ (_ : ℕ) (i j : Fin 2), |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 :=
    fun _ i j ↦ by
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
  have hQ_bd : ∀ k i j, |Q k i j| ≤ 1 := fun k i j ↦ by
    dsimp only [Q]
    rw [rwmProcessCov_def, one_pow, one_smul]
    exact h1_bd k i j
  have hy_bd : ∀ k, Real.sqrt (y k ⬝ᵥ y k) ≤ 2 := fun k ↦ by
    dsimp only [y]
    split_ifs
    · have h1 : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by simp [dotProduct]
      rw [h1, Real.sqrt_one]
      norm_num
    · have h2 : (![-1, 1] : Fin 2 → ℝ) ⬝ᵥ ![-1, 1] = 2 := by
        simp [dotProduct, Fin.sum_univ_two]
        norm_num
      rw [h2, Real.sqrt_le_iff]
      norm_num
  have hUCO : IsVBAMUniformlyCompletelyObservable A (fun j ↦ H (j + 1))
      (fun j ↦ (st (j + 1)).Sigma) 1 mu₂⁻¹ mu₁⁻¹ :=
    rwm_isUCO (by norm_num : 0 < mu₁) (by norm_num : mu₁ ≤ mu₂) fun j ↦ by
      rw [hSig_const (j + 1)]
      exact hSig0_feas
  have hUCC : IsVBAMUniformlyCompletelyControllable A Q 1 ((1 : ℝ) ^ 2) ((1 : ℝ) ^ 2) :=
    rwm_isUCC one_ne_zero
  have hy_ne : y 1 ≠ y 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp [y] at h0
    norm_num at h0
  have hmean_ne : (st 1).mean ≠ (st 0).mean := fun h ↦ by
    rw [hst1, hst0] at h
    have h0 := congr_fun h 0
    dsimp only [stepFn, st₀, P₀, Sigma₀, y] at h0
    rw [kalmanFilterGain_def, rwmProcessCov_def] at h0
    have hS : Matrix.diagonal (![1, 2] : Fin 2 → ℝ) + 1 + Matrix.diagonal ![1, 3 / 2] =
        Matrix.diagonal ![3, 9 / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hPpred : Matrix.diagonal (![1, 2] : Fin 2 → ℝ) + 1 = Matrix.diagonal ![2, 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hSinv : (Matrix.diagonal (![3, 9 / 2] : Fin 2 → ℝ))⁻¹ =
        Matrix.diagonal ![1 / 3, 2 / 9] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;> simp
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, one_pow, one_smul,
      Matrix.one_mulVec, sub_zero, zero_add] at h0
    rw [hS, hPpred, hSinv] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.isValue] at h0
    norm_num at h0
  have hcov_ne : (st 1).cov ≠ (st 0).cov := fun h ↦ by
    rw [hst1, hst0] at h
    have h00 := congr_fun (congr_fun h 0) 0
    dsimp only [stepFn, st₀, P₀, Sigma₀] at h00
    rw [kalmanMeasUpdateCov_def, kalmanFilterGain_def, rwmProcessCov_def] at h00
    have hS : Matrix.diagonal (![1, 2] : Fin 2 → ℝ) + 1 + Matrix.diagonal ![1, 3 / 2] =
        Matrix.diagonal ![3, 9 / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hPpred : Matrix.diagonal (![1, 2] : Fin 2 → ℝ) + 1 = Matrix.diagonal ![2, 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hSinv : (Matrix.diagonal (![3, 9 / 2] : Fin 2 → ℝ))⁻¹ =
        Matrix.diagonal ![1 / 3, 2 / 9] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;> simp
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, one_pow, one_smul] at h00
    rw [hS, hPpred, hSinv] at h00
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.one_apply_eq, Fin.sum_univ_two, Fin.isValue] at h00
    norm_num at h00
  have hst_ne : st 1 ≠ st 0 := fun h ↦ hmean_ne (congrArg VBAKFState.mean h)
  have hAinv_bd : ∀ k i j, |(A k)⁻¹ i j| ≤ 1 := fun k i j ↦ by
    dsimp only [A]
    rw [inv_one]
    exact h1_bd k i j
  have hA_unit : ∀ k, IsUnit (A k) := fun _ ↦ isUnit_one
  exact ⟨mu₁, mu₂, A, Q, H, y, st, 1, mu₂⁻¹, mu₁⁻¹, (1 : ℝ) ^ 2, (1 : ℝ) ^ 2,
    1, 1, 1, 1, 2, rfl, rfl, rfl, hy_ne, hst_ne, hmean_ne, hcov_ne,
    by norm_num, by norm_num, hQ_psd, hA_unit, h1_bd, hAinv_bd, hQ_bd, h1_bd, hy_bd,
    hseq, hUCO, hUCC,
    lem_boundedness (by norm_num) (by norm_num) hQ_psd hA_unit h1_bd hAinv_bd hQ_bd h1_bd
      hy_bd hseq hUCO hUCC⟩

end Papers.arxiv_1308_5875
