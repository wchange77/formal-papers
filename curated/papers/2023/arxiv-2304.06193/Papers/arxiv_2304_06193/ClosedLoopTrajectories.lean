module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas H. Barbara, Ruigang Wang, Ian R.
   Manchester, "Learning Over Contracting and Lipschitz Closed-Loops for Partially-Observed
   Nonlinear Systems (Extended Version)", arXiv:2304.06193 (v1),
   https://arxiv.org/abs/2304.06193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06193.YoulaArchitecture
public import Papers.arxiv_2304_06193.AuxiliaryLemmas

/-!
# Closed-Loop Trajectory Decomposition & Observer Error Decay (`arXiv:2304.06193v1`)

This module formalizes the closed-loop state, innovation, and control-input projections of
`youlaClosedLoopSystem` (`eqn:cl-dynamics`, `proof.tex` lines 123–146) together with the subsystem
trajectory identities and exponential decay of the observer error `x̃_t` and innovation `ỹ_t`
under standard Lean axioms:
* `clBaseState`, `clPlantState`, `clObsError`, `clObsState`, `clYoulaState`, `clInnovation`,
  `clYoulaOutput`, `clTotalInput`, `clMeasuredOutput` and their `@[simp]` `_apply` lemmas.
* Subsystem trajectory decompositions (`clYoulaState_eq_toSystem_stateTraj`,
  `clYoulaOutput_eq_toSystem_outputTraj`, `clBaseState_eq_baseClosedLoop_stateTraj`,
  `youlaClosedLoop_outputTraj_eq`, `clPlantState_eq_observer_stateTraj`,
  `clObsState_eq_observer_stateTraj`, `clObsError_eq_observer_diff`).
* `observer_error_exponential_decay` (`proof.tex` line 136) and
  `innovation_exponential_convergence` (`proof.tex` lines 139–146).
* `baseClosedLoopSystem_isLipschitzMaps` and `youlaParameter_toSystem_isLipschitzMaps`.
-/

public section

namespace Papers.arxiv_2304_06193

/-! ## Closed-Loop Trajectory Projections and Subsystem Decomposition (`eqn:cl-dynamics`) -/

section ClosedLoopProjections

variable {n m p q : ℕ}
variable (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)

/-- Base state component `s_t = (x_t, x̃_t) ∈ ℝ^{n+n}` of `youlaClosedLoopSystem G Kb Q`. -/
noncomputable def clBaseState (x_bar₀ : Euc (n + n + q)) (r : Signal m) : Signal (n + n) :=
  fun t => vecFst ((youlaClosedLoopSystem G Kb Q).stateTraj x_bar₀ r t)

@[simp]
theorem clBaseState_apply (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clBaseState G Kb Q x_bar₀ r t =
      vecFst ((youlaClosedLoopSystem G Kb Q).stateTraj x_bar₀ r t) := by rfl

/-- Plant state component `x_t ∈ ℝ^n` of `youlaClosedLoopSystem G Kb Q`. -/
noncomputable def clPlantState (x_bar₀ : Euc (n + n + q)) (r : Signal m) : Signal n :=
  fun t => vecFst (clBaseState G Kb Q x_bar₀ r t)

@[simp]
theorem clPlantState_apply (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clPlantState G Kb Q x_bar₀ r t = vecFst (clBaseState G Kb Q x_bar₀ r t) := by rfl

/-- Observer error component `x̃_t = x_t - x̂_t ∈ ℝ^n` of `youlaClosedLoopSystem G Kb Q`. -/
noncomputable def clObsError (x_bar₀ : Euc (n + n + q)) (r : Signal m) : Signal n :=
  fun t => vecSnd (clBaseState G Kb Q x_bar₀ r t)

@[simp]
theorem clObsError_apply (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clObsError G Kb Q x_bar₀ r t = vecSnd (clBaseState G Kb Q x_bar₀ r t) := by rfl

/-- Estimated state component `x̂_t = x_t - x̃_t ∈ ℝ^n` of `youlaClosedLoopSystem G Kb Q`. -/
noncomputable def clObsState (x_bar₀ : Euc (n + n + q)) (r : Signal m) : Signal n :=
  fun t => clPlantState G Kb Q x_bar₀ r t - clObsError G Kb Q x_bar₀ r t

@[simp]
theorem clObsState_apply (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clObsState G Kb Q x_bar₀ r t =
      clPlantState G Kb Q x_bar₀ r t - clObsError G Kb Q x_bar₀ r t := by rfl

/-- Youla parameter state component `q_t ∈ ℝ^q` of `youlaClosedLoopSystem G Kb Q`. -/
noncomputable def clYoulaState (x_bar₀ : Euc (n + n + q)) (r : Signal m) : Signal q :=
  fun t => vecSnd ((youlaClosedLoopSystem G Kb Q).stateTraj x_bar₀ r t)

@[simp]
theorem clYoulaState_apply (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clYoulaState G Kb Q x_bar₀ r t =
      vecSnd ((youlaClosedLoopSystem G Kb Q).stateTraj x_bar₀ r t) := by rfl

/-- Innovation signal `ỹ_t = c(x_t) - c(x̂_t) ∈ ℝ^p` along a closed-loop trajectory. -/
noncomputable def clInnovation (x_bar₀ : Euc (n + n + q)) (r : Signal m) : Signal p :=
  fun t => G.c (clPlantState G Kb Q x_bar₀ r t) - G.c (clObsState G Kb Q x_bar₀ r t)

@[simp]
theorem clInnovation_apply (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clInnovation G Kb Q x_bar₀ r t =
      G.c (clPlantState G Kb Q x_bar₀ r t) - G.c (clObsState G Kb Q x_bar₀ r t) := by rfl

/-- Youla parameter control modification `ũ_t = h_q(q_t, r_t, ỹ_t) ∈ ℝ^m` along a closed-loop
trajectory. -/
noncomputable def clYoulaOutput (x_bar₀ : Euc (n + n + q)) (r : Signal m) : Signal m :=
  fun t => Q.h_q (clYoulaState G Kb Q x_bar₀ r t) (r t) (clInnovation G Kb Q x_bar₀ r t)

@[simp]
theorem clYoulaOutput_apply (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clYoulaOutput G Kb Q x_bar₀ r t =
      Q.h_q (clYoulaState G Kb Q x_bar₀ r t) (r t) (clInnovation G Kb Q x_bar₀ r t) := by rfl

/-- Total plant input signal `ū_t = k(x̂_t) + ũ_t + r_t ∈ ℝ^m` along a closed-loop trajectory. -/
noncomputable def clTotalInput (x_bar₀ : Euc (n + n + q)) (r : Signal m) : Signal m :=
  fun t => Kb.k (clObsState G Kb Q x_bar₀ r t) + clYoulaOutput G Kb Q x_bar₀ r t + r t

@[simp]
theorem clTotalInput_apply (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clTotalInput G Kb Q x_bar₀ r t =
      Kb.k (clObsState G Kb Q x_bar₀ r t) + clYoulaOutput G Kb Q x_bar₀ r t + r t := by rfl

/-- Measured plant output signal `y_t = c(x_t) ∈ ℝ^p` along a closed-loop trajectory. -/
noncomputable def clMeasuredOutput (x_bar₀ : Euc (n + n + q)) (r : Signal m) : Signal p :=
  fun t => G.c (clPlantState G Kb Q x_bar₀ r t)

@[simp]
theorem clMeasuredOutput_apply (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clMeasuredOutput G Kb Q x_bar₀ r t = G.c (clPlantState G Kb Q x_bar₀ r t) := by rfl

/-- The Youla state trajectory `q_t` in `𝒢_CL` coincides with the state trajectory of `Q.toSystem`
driven by `(r, ỹ)`. -/
theorem clYoulaState_eq_toSystem_stateTraj (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clYoulaState G Kb Q x_bar₀ r t =
      Q.toSystem.stateTraj (vecSnd x_bar₀)
        (vecPairSignal r (clInnovation G Kb Q x_bar₀ r)) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [clYoulaState_apply, System.stateTraj_succ, System.stateTraj_succ, youlaClosedLoopSystem_f,
      vecSnd_vecTriple, YoulaParameter.toSystem_f, vecPairSignal_apply, vecFst_vecPair,
      vecSnd_vecPair, ← ih]
    simp

/-- The Youla output `ũ_t` in `𝒢_CL` coincides with the output trajectory of `Q.toSystem`
driven by `(r, ỹ)`. -/
theorem clYoulaOutput_eq_toSystem_outputTraj (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clYoulaOutput G Kb Q x_bar₀ r t =
      Q.toSystem.outputTraj (vecSnd x_bar₀)
        (vecPairSignal r (clInnovation G Kb Q x_bar₀ r)) t := by
  rw [System.outputTraj_apply, ← clYoulaState_eq_toSystem_stateTraj]
  simp

/-- The base state trajectory `s_t = (x_t, x̃_t)` in `𝒢_CL` coincides with the state trajectory
of `baseClosedLoopSystem G Kb` driven by the perturbed reference signal `r + ũ`. -/
theorem clBaseState_eq_baseClosedLoop_stateTraj
    (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clBaseState G Kb Q x_bar₀ r t =
      (baseClosedLoopSystem G Kb).stateTraj (vecFst x_bar₀)
        (r + clYoulaOutput G Kb Q x_bar₀ r) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [clBaseState_apply, System.stateTraj_succ, System.stateTraj_succ, youlaClosedLoopSystem_f,
      vecFst_vecTriple, baseClosedLoopSystem_f, ← ih]
    simp [add_assoc, add_comm (r t)]

/-- The closed-loop output `z_t = (x_t, k(x̂_t) + ũ_t)` decomposes as the output of
`baseClosedLoopSystem G Kb` (driven by `r + ũ`) plus `(0, ũ_t)`. -/
theorem youlaClosedLoop_outputTraj_eq (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    (youlaClosedLoopSystem G Kb Q).outputTraj x_bar₀ r t =
      (baseClosedLoopSystem G Kb).outputTraj (vecFst x_bar₀)
        (r + clYoulaOutput G Kb Q x_bar₀ r) t +
        vecPair (0 : Euc n) (clYoulaOutput G Kb Q x_bar₀ r t) := by
  rw [System.outputTraj_apply, System.outputTraj_apply, ← clBaseState_eq_baseClosedLoop_stateTraj,
    youlaClosedLoopSystem_h, baseClosedLoopSystem_h, ← vecPair_add, add_zero]
  simp

/-- Under Assumption A2 (observer correctness), the true plant trajectory `x_t` in `𝒢_CL` is a
state trajectory of `Kb.observerSystem` driven by `(ū, y)`. -/
theorem clPlantState_eq_observer_stateTraj (hA2 : AssumptionA2 G Kb)
    (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clPlantState G Kb Q x_bar₀ r t =
      Kb.observerSystem.stateTraj (vecFst (vecFst x_bar₀))
        (vecPairSignal (clTotalInput G Kb Q x_bar₀ r) (clMeasuredOutput G Kb Q x_bar₀ r)) t := by
  rw [assumptionA2_def] at hA2
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : clPlantState G Kb Q x_bar₀ r (t + 1) =
        G.f (clPlantState G Kb Q x_bar₀ r t) (clTotalInput G Kb Q x_bar₀ r t) := by
      simp [System.stateTraj_succ]
    rw [hstep, hA2, System.stateTraj_succ, ← ih]
    simp

/-- The estimated state trajectory `x̂_t = x_t - x̃_t` in `𝒢_CL` is a state trajectory of
`Kb.observerSystem` driven by the same input `(ū, y)`. -/
theorem clObsState_eq_observer_stateTraj
    (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clObsState G Kb Q x_bar₀ r t =
      Kb.observerSystem.stateTraj (vecFst (vecFst x_bar₀) - vecSnd (vecFst x_bar₀))
        (vecPairSignal (clTotalInput G Kb Q x_bar₀ r) (clMeasuredOutput G Kb Q x_bar₀ r)) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : clObsState G Kb Q x_bar₀ r (t + 1) =
        Kb.f_o (clObsState G Kb Q x_bar₀ r t)
          (clTotalInput G Kb Q x_bar₀ r t) (clMeasuredOutput G Kb Q x_bar₀ r t) := by
      simp [System.stateTraj_succ, sub_sub_cancel]
    rw [hstep, System.stateTraj_succ, ← ih]
    simp

/-- Therefore `x̃_t = 𝒪_{x₀}(ū, y)_t - 𝒪_{x̂₀}(ū, y)_t` (`proof.tex` line 136). -/
theorem clObsError_eq_observer_diff (hA2 : AssumptionA2 G Kb)
    (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ) :
    clObsError G Kb Q x_bar₀ r t =
      Kb.observerSystem.stateTraj (vecFst (vecFst x_bar₀))
        (vecPairSignal (clTotalInput G Kb Q x_bar₀ r) (clMeasuredOutput G Kb Q x_bar₀ r)) t -
      Kb.observerSystem.stateTraj (vecFst (vecFst x_bar₀) - vecSnd (vecFst x_bar₀))
        (vecPairSignal (clTotalInput G Kb Q x_bar₀ r) (clMeasuredOutput G Kb Q x_bar₀ r)) t := by
  rw [← clPlantState_eq_observer_stateTraj G Kb Q hA2, ← clObsState_eq_observer_stateTraj,
    clObsState_apply, sub_sub_cancel]

end ClosedLoopProjections

/-! ## Exponential Decay of Observer Error & Innovations (`proof.tex` lines 136–146) -/

/-- **Observer Error Exponential Decay (`proof.tex` line 136)**:
Under Assumptions A2 and A3, there exist `β_O > 0` and `α_O ∈ [0, 1)` such that for any closed-loop
trajectory starting at `x̄₀` under any input sequence `r ∈ ℓ_{2e}^m`,
`|x̃_t| ≤ β_O α_O^t |x̃_0|` for all `t ∈ ℕ`. -/
theorem observer_error_exponential_decay {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (hA2 : AssumptionA2 G Kb) (hA3 : AssumptionA3 Kb) :
    ∃ (β_O α_O : ℝ), 0 < β_O ∧ 0 ≤ α_O ∧ α_O < 1 ∧
      ∀ (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ),
        ‖clObsError G Kb Q x_bar₀ r t‖ ≤
          β_O * α_O ^ t * ‖vecSnd (vecFst x_bar₀)‖ := by
  rw [assumptionA3_def] at hA3
  obtain ⟨β_O, α_O, hβ_O, hα_O₀, hα_O₁, hunif⟩ := lem_contracting_uniform hA3.1
  refine ⟨β_O, α_O, hβ_O, hα_O₀, hα_O₁, fun x_bar₀ r t => ?_⟩
  rw [clObsError_eq_observer_diff G Kb Q hA2 x_bar₀ r t]
  have h1 := hunif
    (vecPairSignal (clTotalInput G Kb Q x_bar₀ r) (clMeasuredOutput G Kb Q x_bar₀ r))
    (vecFst (vecFst x_bar₀)) (vecFst (vecFst x_bar₀) - vecSnd (vecFst x_bar₀)) t
  rwa [sub_sub_cancel] at h1

/-- **Innovation Exponential Decay and Equation (34) (`proof.tex` lines 139–146)**:
Under Assumptions A2, A3, A4, for any two closed-loop trajectories starting from `x̄₀₁, x̄₀₂` under
inputs `r₁, r₂`, the innovations `ỹ¹_t, ỹ²_t` satisfy `|ỹ^i_t| ≤ γ_c β_O α_O^t |x̃^i_0|` and
`|ỹ¹_t - ỹ²_t| ≤ γ_c β_O (|x̃¹_0| + |x̃²_0|) α_O^t`. -/
theorem innovation_exponential_convergence {n m p q : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (Q : YoulaParameter m p q)
    (hA2 : AssumptionA2 G Kb) (hA3 : AssumptionA3 Kb) (hA4 : AssumptionA4 G Kb) :
    ∃ (γ_c β_O α_O : ℝ), 0 < γ_c ∧ 0 < β_O ∧ 0 ≤ α_O ∧ α_O < 1 ∧
      (∀ (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ),
        ‖clInnovation G Kb Q x_bar₀ r t‖ ≤
          γ_c * β_O * α_O ^ t * ‖vecSnd (vecFst x_bar₀)‖) ∧
      ∀ (x_bar₀₁ x_bar₀₂ : Euc (n + n + q)) (r₁ r₂ : Signal m) (t : ℕ),
        ‖clInnovation G Kb Q x_bar₀₁ r₁ t - clInnovation G Kb Q x_bar₀₂ r₂ t‖ ≤
          γ_c * (β_O * (‖vecSnd (vecFst x_bar₀₁)‖ + ‖vecSnd (vecFst x_bar₀₂)‖)) * α_O ^ t := by
  obtain ⟨β_O, α_O, hβ_O, hα_O₀, hα_O₁, herr⟩ :=
    observer_error_exponential_decay G Kb Q hA2 hA3
  rw [assumptionA4_def] at hA4
  obtain ⟨γ_c, hγ_c_w⟩ := (isLipschitzMap_def _).mp hA4.2.1
  obtain ⟨hγ_c_pos, hγ_c⟩ := (isLipschitzMapWith_def _ _).mp hγ_c_w
  have hsingle : ∀ (x_bar₀ : Euc (n + n + q)) (r : Signal m) (t : ℕ),
      ‖clInnovation G Kb Q x_bar₀ r t‖ ≤
        γ_c * β_O * α_O ^ t * ‖vecSnd (vecFst x_bar₀)‖ := by
    intro x_bar₀ r t
    rw [clInnovation_apply, clObsState_apply]
    have hlip := hγ_c (clPlantState G Kb Q x_bar₀ r t)
      (clPlantState G Kb Q x_bar₀ r t - clObsError G Kb Q x_bar₀ r t)
    rw [sub_sub_cancel] at hlip
    calc ‖G.c (clPlantState G Kb Q x_bar₀ r t) -
          G.c (clPlantState G Kb Q x_bar₀ r t - clObsError G Kb Q x_bar₀ r t)‖
        ≤ γ_c * ‖clObsError G Kb Q x_bar₀ r t‖ := hlip
      _ ≤ γ_c * (β_O * α_O ^ t * ‖vecSnd (vecFst x_bar₀)‖) := by
          rw [clObsError_apply]
          exact mul_le_mul_of_nonneg_left (herr x_bar₀ r t) (le_of_lt hγ_c_pos)
      _ = γ_c * β_O * α_O ^ t * ‖vecSnd (vecFst x_bar₀)‖ := by ring
  refine ⟨γ_c, β_O, α_O, hγ_c_pos, hβ_O, hα_O₀, hα_O₁, hsingle,
    fun x_bar₀₁ x_bar₀₂ r₁ r₂ t => ?_⟩
  calc ‖clInnovation G Kb Q x_bar₀₁ r₁ t - clInnovation G Kb Q x_bar₀₂ r₂ t‖
      ≤ ‖clInnovation G Kb Q x_bar₀₁ r₁ t‖ + ‖clInnovation G Kb Q x_bar₀₂ r₂ t‖ :=
        norm_sub_le _ _
    _ ≤ γ_c * β_O * α_O ^ t * ‖vecSnd (vecFst x_bar₀₁)‖ +
        γ_c * β_O * α_O ^ t * ‖vecSnd (vecFst x_bar₀₂)‖ :=
        add_le_add (hsingle x_bar₀₁ r₁ t) (hsingle x_bar₀₂ r₂ t)
    _ = γ_c * (β_O * (‖vecSnd (vecFst x_bar₀₁)‖ + ‖vecSnd (vecFst x_bar₀₂)‖)) * α_O ^ t := by
        ring

/-! ## Lipschitz Maps of `baseClosedLoopSystem` and `Q.toSystem` -/

/-- Under Assumption A4, the state transition and output maps of `baseClosedLoopSystem G Kb`
are globally Lipschitz continuous. -/
theorem baseClosedLoopSystem_isLipschitzMaps {n m p : ℕ}
    (G : Plant n m p) (Kb : BaseController n m p) (hA4 : AssumptionA4 G Kb) :
    IsLipschitzMap (fun sr : Euc (n + n) × Euc m => (baseClosedLoopSystem G Kb).f sr.1 sr.2) ∧
    IsLipschitzMap (fun sr : Euc (n + n) × Euc m => (baseClosedLoopSystem G Kb).h sr.1 sr.2) := by
  rw [assumptionA4_def] at hA4
  obtain ⟨L_f, hLf_w⟩ := (isLipschitzMap_def _).mp hA4.1
  obtain ⟨hLf_pos, hLf⟩ := (isLipschitzMapWith_def _ _).mp hLf_w
  obtain ⟨L_c, hLc_w⟩ := (isLipschitzMap_def _).mp hA4.2.1
  obtain ⟨hLc_pos, hLc⟩ := (isLipschitzMapWith_def _ _).mp hLc_w
  obtain ⟨L_fo, hLfo_w⟩ := (isLipschitzMap_def _).mp hA4.2.2.1
  obtain ⟨hLfo_pos, hLfo⟩ := (isLipschitzMapWith_def _ _).mp hLfo_w
  obtain ⟨L_k, hLk_w⟩ := (isLipschitzMap_def _).mp hA4.2.2.2.1
  obtain ⟨hLk_pos, hLk⟩ := (isLipschitzMapWith_def _ _).mp hLk_w
  have hx_hat_lip : ∀ s₁ s₂ : Euc (n + n),
      ‖(vecFst s₁ - vecSnd s₁) - (vecFst s₂ - vecSnd s₂)‖ ≤ 2 * ‖s₁ - s₂‖ := by
    intro s₁ s₂
    have heq : (vecFst s₁ - vecSnd s₁) - (vecFst s₂ - vecSnd s₂) =
        vecFst (s₁ - s₂) - vecSnd (s₁ - s₂) := by
      rw [vecFst_sub, vecSnd_sub]; abel
    rw [heq]
    calc ‖vecFst (s₁ - s₂) - vecSnd (s₁ - s₂)‖
        ≤ ‖vecFst (s₁ - s₂)‖ + ‖vecSnd (s₁ - s₂)‖ := norm_sub_le _ _
      _ ≤ ‖s₁ - s₂‖ + ‖s₁ - s₂‖ := add_le_add (norm_vecFst_le _) (norm_vecSnd_le _)
      _ = 2 * ‖s₁ - s₂‖ := by ring
  constructor
  · let L_ubar : ℝ := 2 * L_k + 1
    let L_total : ℝ := (2 * L_f + L_fo) * (2 + L_ubar + L_c)
    refine (isLipschitzMap_def _).mpr
      ⟨L_total, (isLipschitzMapWith_def _ _).mpr ⟨by positivity, fun sr₁ sr₂ => ?_⟩⟩
    let s₁ := sr₁.1; let r₁ := sr₁.2
    let s₂ := sr₂.1; let r₂ := sr₂.2
    let x₁ := vecFst s₁; let x₂ := vecFst s₂
    let xh₁ := vecFst s₁ - vecSnd s₁; let xh₂ := vecFst s₂ - vecSnd s₂
    let ub₁ := Kb.k xh₁ + r₁; let ub₂ := Kb.k xh₂ + r₂
    have hx_le : ‖x₁ - x₂‖ ≤ ‖sr₁ - sr₂‖ := by
      dsimp [x₁, x₂, s₁, s₂]; rw [← vecFst_sub]
      exact le_trans (norm_vecFst_le _) (le_max_left _ _)
    have hxh_le : ‖xh₁ - xh₂‖ ≤ 2 * ‖sr₁ - sr₂‖ :=
      le_trans (hx_hat_lip s₁ s₂)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    have hub_le : ‖ub₁ - ub₂‖ ≤ L_ubar * ‖sr₁ - sr₂‖ := by
      have heq : ub₁ - ub₂ = (Kb.k xh₁ - Kb.k xh₂) + (r₁ - r₂) := by dsimp [ub₁, ub₂]; abel
      rw [heq]
      calc ‖(Kb.k xh₁ - Kb.k xh₂) + (r₁ - r₂)‖
          ≤ ‖Kb.k xh₁ - Kb.k xh₂‖ + ‖r₁ - r₂‖ := norm_add_le _ _
        _ ≤ L_k * ‖xh₁ - xh₂‖ + ‖sr₁ - sr₂‖ :=
            add_le_add (hLk xh₁ xh₂) (le_max_right _ _)
        _ ≤ L_k * (2 * ‖sr₁ - sr₂‖) + ‖sr₁ - sr₂‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hxh_le (le_of_lt hLk_pos)) le_rfl
        _ = L_ubar * ‖sr₁ - sr₂‖ := by dsimp [L_ubar]; ring
    have hc_le : ‖G.c x₁ - G.c x₂‖ ≤ L_c * ‖sr₁ - sr₂‖ :=
      le_trans (hLc x₁ x₂) (mul_le_mul_of_nonneg_left hx_le (le_of_lt hLc_pos))
    have hf_le : ‖G.f x₁ ub₁ - G.f x₂ ub₂‖ ≤ L_f * (2 + L_ubar + L_c) * ‖sr₁ - sr₂‖ := by
      calc ‖G.f x₁ ub₁ - G.f x₂ ub₂‖
          ≤ L_f * max ‖x₁ - x₂‖ ‖ub₁ - ub₂‖ := hLf (x₁, ub₁) (x₂, ub₂)
        _ ≤ L_f * (‖x₁ - x₂‖ + ‖ub₁ - ub₂‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hLf_pos)
            exact max_le (le_add_of_nonneg_right (norm_nonneg _))
              (le_add_of_nonneg_left (norm_nonneg _))
        _ ≤ L_f * (‖sr₁ - sr₂‖ + L_ubar * ‖sr₁ - sr₂‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hx_le hub_le) (le_of_lt hLf_pos)
        _ ≤ L_f * (2 + L_ubar + L_c) * ‖sr₁ - sr₂‖ := by
            have hcoef : 1 + L_ubar ≤ 2 + L_ubar + L_c := by linarith
            calc L_f * (‖sr₁ - sr₂‖ + L_ubar * ‖sr₁ - sr₂‖)
                = L_f * (1 + L_ubar) * ‖sr₁ - sr₂‖ := by ring
              _ ≤ L_f * (2 + L_ubar + L_c) * ‖sr₁ - sr₂‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hcoef (le_of_lt hLf_pos)) (norm_nonneg _)
    have hfo_le :
        ‖Kb.f_o xh₁ ub₁ (G.c x₁) - Kb.f_o xh₂ ub₂ (G.c x₂)‖ ≤
          L_fo * (2 + L_ubar + L_c) * ‖sr₁ - sr₂‖ := by
      calc ‖Kb.f_o xh₁ ub₁ (G.c x₁) - Kb.f_o xh₂ ub₂ (G.c x₂)‖
          ≤ L_fo * max ‖xh₁ - xh₂‖ (max ‖ub₁ - ub₂‖ ‖G.c x₁ - G.c x₂‖) :=
            hLfo (xh₁, ub₁, G.c x₁) (xh₂, ub₂, G.c x₂)
        _ ≤ L_fo * (‖xh₁ - xh₂‖ + ‖ub₁ - ub₂‖ + ‖G.c x₁ - G.c x₂‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hLfo_pos)
            have hm1 : max ‖ub₁ - ub₂‖ ‖G.c x₁ - G.c x₂‖ ≤
                ‖ub₁ - ub₂‖ + ‖G.c x₁ - G.c x₂‖ :=
              max_le (le_add_of_nonneg_right (norm_nonneg _))
                (le_add_of_nonneg_left (norm_nonneg _))
            have hm2 : max ‖xh₁ - xh₂‖ (max ‖ub₁ - ub₂‖ ‖G.c x₁ - G.c x₂‖) ≤
                ‖xh₁ - xh₂‖ + (‖ub₁ - ub₂‖ + ‖G.c x₁ - G.c x₂‖) :=
              max_le (le_add_of_nonneg_right (by positivity))
                (le_trans hm1 (le_add_of_nonneg_left (norm_nonneg _)))
            linarith
        _ ≤ L_fo * (2 * ‖sr₁ - sr₂‖ + L_ubar * ‖sr₁ - sr₂‖ + L_c * ‖sr₁ - sr₂‖) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add hxh_le hub_le) hc_le)
              (le_of_lt hLfo_pos)
        _ = L_fo * (2 + L_ubar + L_c) * ‖sr₁ - sr₂‖ := by ring
    rw [baseClosedLoopSystem_f, baseClosedLoopSystem_f, ← vecPair_sub]
    calc ‖vecPair (G.f x₁ ub₁ - G.f x₂ ub₂)
            ((G.f x₁ ub₁ - Kb.f_o xh₁ ub₁ (G.c x₁)) -
             (G.f x₂ ub₂ - Kb.f_o xh₂ ub₂ (G.c x₂)))‖
        ≤ ‖G.f x₁ ub₁ - G.f x₂ ub₂‖ +
          ‖(G.f x₁ ub₁ - Kb.f_o xh₁ ub₁ (G.c x₁)) -
           (G.f x₂ ub₂ - Kb.f_o xh₂ ub₂ (G.c x₂))‖ := norm_vecPair_le_add _ _
      _ ≤ ‖G.f x₁ ub₁ - G.f x₂ ub₂‖ +
          (‖G.f x₁ ub₁ - G.f x₂ ub₂‖ +
           ‖Kb.f_o xh₁ ub₁ (G.c x₁) - Kb.f_o xh₂ ub₂ (G.c x₂)‖) := by
          refine add_le_add le_rfl ?_
          have heq : (G.f x₁ ub₁ - Kb.f_o xh₁ ub₁ (G.c x₁)) -
              (G.f x₂ ub₂ - Kb.f_o xh₂ ub₂ (G.c x₂)) =
              (G.f x₁ ub₁ - G.f x₂ ub₂) -
              (Kb.f_o xh₁ ub₁ (G.c x₁) - Kb.f_o xh₂ ub₂ (G.c x₂)) := by abel
          rw [heq]; exact norm_sub_le _ _
      _ ≤ L_total * ‖sr₁ - sr₂‖ := by dsimp [L_total]; linarith
  · refine (isLipschitzMap_def _).mpr
      ⟨1 + 2 * L_k, (isLipschitzMapWith_def _ _).mpr ⟨by positivity, fun sr₁ sr₂ => ?_⟩⟩
    rw [baseClosedLoopSystem_h, baseClosedLoopSystem_h, ← vecPair_sub]
    have hx_le : ‖vecFst sr₁.1 - vecFst sr₂.1‖ ≤ ‖sr₁ - sr₂‖ := by
      rw [← vecFst_sub]; exact le_trans (norm_vecFst_le _) (le_max_left _ _)
    have hxh_le : ‖(vecFst sr₁.1 - vecSnd sr₁.1) - (vecFst sr₂.1 - vecSnd sr₂.1)‖ ≤
        2 * ‖sr₁ - sr₂‖ :=
      le_trans (hx_hat_lip sr₁.1 sr₂.1)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    calc ‖vecPair (vecFst sr₁.1 - vecFst sr₂.1)
            (Kb.k (vecFst sr₁.1 - vecSnd sr₁.1) - Kb.k (vecFst sr₂.1 - vecSnd sr₂.1))‖
        ≤ ‖vecFst sr₁.1 - vecFst sr₂.1‖ +
          ‖Kb.k (vecFst sr₁.1 - vecSnd sr₁.1) - Kb.k (vecFst sr₂.1 - vecSnd sr₂.1)‖ :=
          norm_vecPair_le_add _ _
      _ ≤ ‖sr₁ - sr₂‖ + L_k * (2 * ‖sr₁ - sr₂‖) :=
          add_le_add hx_le (le_trans (hLk _ _)
            (mul_le_mul_of_nonneg_left hxh_le (le_of_lt hLk_pos)))
      _ = (1 + 2 * L_k) * ‖sr₁ - sr₂‖ := by ring

/-- Under `Q.IsLipschitzMaps`, the transition and output maps of `Q.toSystem` are globally
Lipschitz continuous. -/
theorem youlaParameter_toSystem_isLipschitzMaps {m p q : ℕ}
    (Q : YoulaParameter m p q) (hQ_lip : Q.IsLipschitzMaps) :
    IsLipschitzMap (fun qry : Euc q × Euc (m + p) => Q.toSystem.f qry.1 qry.2) ∧
    IsLipschitzMap (fun qry : Euc q × Euc (m + p) => Q.toSystem.h qry.1 qry.2) := by
  rw [YoulaParameter.isLipschitzMaps_def] at hQ_lip
  obtain ⟨L_fq, hLfq_w⟩ := (isLipschitzMap_def _).mp hQ_lip.1
  obtain ⟨hLfq_pos, hLfq⟩ := (isLipschitzMapWith_def _ _).mp hLfq_w
  obtain ⟨L_hq, hLhq_w⟩ := (isLipschitzMap_def _).mp hQ_lip.2
  obtain ⟨hLhq_pos, hLhq⟩ := (isLipschitzMapWith_def _ _).mp hLhq_w
  have hnorm_le : ∀ a b : Euc q × Euc (m + p),
      ‖((a.1, vecFst a.2, vecSnd a.2) : Euc q × Euc m × Euc p) -
        (b.1, vecFst b.2, vecSnd b.2)‖ ≤ ‖a - b‖ := by
    intro a b
    have h1 : ‖a.1 - b.1‖ ≤ ‖a - b‖ := le_max_left ‖a.1 - b.1‖ ‖a.2 - b.2‖
    have h2 : ‖vecFst a.2 - vecFst b.2‖ ≤ ‖a - b‖ := by
      rw [← vecFst_sub]
      exact le_trans (norm_vecFst_le (a.2 - b.2)) (le_max_right ‖a.1 - b.1‖ ‖a.2 - b.2‖)
    have h3 : ‖vecSnd a.2 - vecSnd b.2‖ ≤ ‖a - b‖ := by
      rw [← vecSnd_sub]
      exact le_trans (norm_vecSnd_le (a.2 - b.2)) (le_max_right ‖a.1 - b.1‖ ‖a.2 - b.2‖)
    change max ‖a.1 - b.1‖ (max ‖vecFst a.2 - vecFst b.2‖ ‖vecSnd a.2 - vecSnd b.2‖) ≤ ‖a - b‖
    exact max_le h1 (max_le h2 h3)
  refine ⟨(isLipschitzMap_def _).mpr ⟨L_fq, (isLipschitzMapWith_def _ _).mpr
      ⟨hLfq_pos, fun a b => ?_⟩⟩,
    (isLipschitzMap_def _).mpr ⟨L_hq, (isLipschitzMapWith_def _ _).mpr
      ⟨hLhq_pos, fun a b => ?_⟩⟩⟩
  · rw [YoulaParameter.toSystem_f, YoulaParameter.toSystem_f]
    exact le_trans (hLfq (a.1, vecFst a.2, vecSnd a.2) (b.1, vecFst b.2, vecSnd b.2))
      (mul_le_mul_of_nonneg_left (hnorm_le a b) (le_of_lt hLfq_pos))
  · rw [YoulaParameter.toSystem_h, YoulaParameter.toSystem_h]
    exact le_trans (hLhq (a.1, vecFst a.2, vecSnd a.2) (b.1, vecFst b.2, vecSnd b.2))
      (mul_le_mul_of_nonneg_left (hnorm_le a b) (le_of_lt hLhq_pos))

end Papers.arxiv_2304_06193
