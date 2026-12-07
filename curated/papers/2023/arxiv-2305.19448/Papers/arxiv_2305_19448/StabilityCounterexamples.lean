module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zawadi Mdoe, Dinesh Krishnamoorthy,
   Johannes Jäschke, "Stability Properties of the Adaptive Horizon Multi-Stage MPC",
   arXiv:2305.19448, https://arxiv.org/abs/2305.19448, DOI:
   https://doi.org/10.1016/j.jprocont.2023.103002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19448.ISpSStability

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Counterexamples for Section 4.2.1 (Lemma 1–2) and Section 5.3 (Assumption 8 & Theorem 5)

Machine-checked counterexamples complementing `README.md#formalization-notes` for Zawadi Mdoe,
Dinesh Krishnamoorthy,
and Johannes Jäschke, *Stability Properties of the Adaptive Horizon Multi-Stage MPC*
(`arXiv:2305.19448v1`, `manuscript.tex`, lines 463–488, 850–1023):

1. `exists_ass8_literal_omission_counterexample`: omitting `z₀ (H x_k N_k x_next + 1) ∈ Xf` from
   Assumption 8 (`manuscript.tex:855`) allows Case 1 (`H < N_k`) to increase `adaptiveValue` from
   `≤ 43/8` to `≥ 40`, refuting one-step Lyapunov descent and `HasIndexedISpSLyapunovAlong`.
2. `exists_theorem5_alpha_qpsi_narrow_counterexample`: witnesses a system satisfying
   Assumptions 4–7, Lemma 3 with `α_n = α_v = (1/100) s^2`, Assumption 8 for `(α_n, α_v)`, and
   `IsISpSLyapunovFun ∧ IsRegionalISpS`, while failing Assumption 8 for `(α_qψ, α_qψ)` (showing why
   Theorem 5 quantifies over `{α_n α_v}`).
3. `exists_lemma1_q_le_one_terminalRadius_counterexample`: for `q = 1` and `q = 1/2`, the Lemma 1
   bound `‖ϕ(z, -K z, d)‖ ≤ M ‖z‖^q` holds on `X`, yet `IsPositiveInvariantSet` and closed-ball
   invariance fail on `closedBall 0 (terminalRadius ...)`, showing `1 < q` is essential.
-/

public section

open Filter Metric Set Dynamics Optimization ODE Matrix
open scoped Topology BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2305_19448

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

section StabilityCounterexamples

private noncomputable def vec1 (a : ℝ) : Euc 1 := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![a]
@[simp] private lemma vec1_zero (a : ℝ) : vec1 a 0 = a := by rfl
private lemma norm_euc1 (x : Euc 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
private lemma norm_vec1 (a : ℝ) : ‖vec1 a‖ = |a| := by simp [norm_euc1]
private noncomputable abbrev proj1 : StrongDual ℝ (Euc 1) := EuclideanSpace.proj (𝕜 := ℝ) 0
@[simp] private lemma proj1_apply (x : Euc 1) : proj1 x = x 0 := rfl
private noncomputable abbrev proj2 (k : Fin 2) : StrongDual ℝ (Euc 2) :=
  EuclideanSpace.proj (𝕜 := ℝ) k
@[simp] private lemma proj2_apply (k : Fin 2) (w : Euc 2) : proj2 k w = w k := rfl
private noncomputable def eUnit2 (k : Fin 2) : Euc 2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦ if j = k then 1 else 0
@[simp] private lemma eUnit2_apply (k j : Fin 2) : eUnit2 k j = if j = k then 1 else 0 := by rfl

private noncomputable def ce4aPlant : UncertainPlant 1 1 1 :=
  { dynamics := fun x u _ ↦ (1 / 2 : ℝ) • x + u,
    stateSet := closedBall 0 4, inputSet := closedBall 0 4, disturbanceSet := closedBall 0 1 }
private noncomputable def ce4aℓ (x u _ : Euc 1) : ℝ := ‖x‖ ^ 2 + 1000 * ‖u‖ ^ 2
private noncomputable def ce4aψ (x _ : Euc 1) : ℝ := 2 * ‖x‖ ^ 2
private noncomputable def ce4aXf : Set (Euc 1) := closedBall 0 (1 / 4)
private noncomputable def ce4aΓ : Set (Euc 1) := closedBall 0 2
private noncomputable def ce4aTree : ScenarioTree (Fin 1) (Fin 1) 1 :=
  { weight := fun _ ↦ 1, disturbanceParam := fun _ ↦ 0, scenarioDisturbance := fun _ _ ↦ 0,
    leafRealization := fun _ ↦ 0, robustHorizon := 3 }
private noncomputable def ce4aP : MultiStageMPCProblem (Fin 1) (Fin 1) 1 1 1 :=
  MultiStageMPCProblem.ofPlant ce4aPlant ce4aℓ ce4aψ (fun _ ↦ ce4aXf) ce4aTree 3

private noncomputable def ce4aκ : Euc 1 → Euc 1 := fun _ ↦ 0
private noncomputable def ce4aαp (s : ℝ) : ℝ := s ^ 2
private noncomputable def ce4aαqψ (s : ℝ) : ℝ := 2 * s ^ 2
private noncomputable def ce4aα3 (s : ℝ) : ℝ := (1 / 4 : ℝ) * s ^ 2

private lemma ce4a_hs :
    StageCostProperty ce4aPlant ce4aℓ ce4aTree.disturbanceParam 0 ce4aκ ce4aαp ce4aαp id :=
  ⟨ODE.isClassKInf_pow two_ne_zero, ODE.isClassKInf_pow two_ne_zero, ODE.isClassK_id,
    fun _ _ ↦ by simp [ce4aPlant, ce4aκ],
    fun x _ u _ _ ↦ by dsimp [ce4aℓ, ce4aαp]; linarith [sq_nonneg ‖u‖],
    fun x _ r ↦ by
      dsimp [ce4aℓ, ce4aαp, ce4aκ, id_eq]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, sub_zero]
      linarith [norm_nonneg (ce4aTree.disturbanceParam r)]⟩

private lemma ce4a_ht :
    TerminalConditionsAssumption ce4aPlant ce4aℓ ce4aψ ce4aTree.disturbanceParam 0
      (fun _ ↦ ce4aXf) ce4aXf ce4aκ ce4aαqψ ce4aαqψ id :=
  ⟨(iInter_const ce4aXf).symm, fun _ _ ↦ by simp [ce4aPlant, ce4aκ], fun x hx _ ↦ by
    have h1 : ‖x‖ ≤ 1 / 4 := by simpa [ce4aXf, mem_closedBall, dist_zero_right] using hx
    simpa [ce4aPlant, ce4aκ, ce4aXf, mem_closedBall, dist_zero_right, norm_smul] using by linarith,
  fun x hx ↦ by
    have h1 : ‖x‖ ≤ 1 / 4 := by simpa [ce4aXf, mem_closedBall, dist_zero_right] using hx
    simpa [ce4aPlant, mem_closedBall, dist_zero_right] using h1.trans (by norm_num),
  isCompact_closedBall 0 (1 / 4), interior_maximal ball_subset_closedBall isOpen_ball
    (mem_ball_self (by norm_num)),
  (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
  (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num), ODE.isClassK_id,
  fun _ _ _ ↦ by simp [ce4aψ, ce4aαqψ],
  fun _ _ r ↦ by
    dsimp [ce4aψ, ce4aαqψ, id_eq]; rw [sub_zero]
    linarith [norm_nonneg (ce4aTree.disturbanceParam r)],
  fun x _ _ ↦ by
    have hhalf : ‖(1 / 2 : ℝ) • x‖ ^ 2 = (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, mul_pow]; ring
    dsimp only [ce4aPlant, ce4aψ, ce4aℓ, ce4aκ]
    simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    rw [hhalf]; linarith [sq_nonneg ‖x‖]⟩

private lemma ce4a_hobj_nn (N : ℕ) (z ν : Fin 1 → ℕ → Euc 1) (hN : 0 < N) :
    0 ≤ multiStageObjective (ce4aP.withHorizon N) z ν := by
  rw [multiStageObjective_of_pos (by dsimp [ce4aP]; exact hN)]
  exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (by dsimp [ce4aP, ce4aTree]; norm_num)
    (add_nonneg (by dsimp [ce4aP, ce4aψ]; positivity)
      (Finset.sum_nonneg fun _ _ ↦ by dsimp [ce4aP, ce4aℓ]; positivity))

private lemma ce4a_hbdd_ms (N : ℕ) (x₀ : Euc 1) :
    BddBelow {v : ℝ | ∃ z ν, IsMultiStageFeasible (ce4aP.withHorizon N) x₀ z ν ∧
      multiStageObjective (ce4aP.withHorizon N) z ν = v} :=
  ⟨0, fun _ ⟨z, ν, hf, hv⟩ ↦
    hv ▸ ce4a_hobj_nn N z ν (by simpa [ce4aP] using ((isMultiStageFeasible_iff _ _ _ _).mp hf).1)⟩

private lemma ce4a_hbdd_nom (N : ℕ) (x₀ : Euc 1) :
    BddBelow {v : ℝ | ∃ z ν, IsNominalFeasible
      (standardNominalProblem ce4aPlant ce4aℓ ce4aψ ce4aXf N 0) x₀ z ν ∧
      nominalObjective (standardNominalProblem ce4aPlant ce4aℓ ce4aψ ce4aXf N 0) z ν = v} :=
  ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ by
    subst hv; simp only [nominalObjective_def, standardNominalProblem_terminalCost,
      standardNominalProblem_stageCost]
    exact add_nonneg (by dsimp [ce4aψ]; positivity)
      (Finset.sum_nonneg fun _ _ ↦ by dsimp [ce4aℓ]; positivity)⟩

private lemma ce4a_hrf : RecursiveFeasibilityAssumption ce4aP ce4aPlant 1 3 (fun _ _ _ ↦ 1) ce4aΓ :=
  have hfeas_one : ∀ x ∈ ce4aΓ, ∀ N ∈ admissibleHorizons 1 3,
      N ∈ feasibleHorizons ce4aP 1 3 x := fun x hx N hN ↦ by
    have hx2 : ‖x‖ ≤ 2 := by simpa [ce4aΓ, mem_closedBall, dist_zero_right] using hx
    have hNb := (mem_admissibleHorizons_iff 1 3 N).mp hN
    let z : Fin 1 → ℕ → Euc 1 := fun _ i ↦ if i = 0 then x else 0
    let ν : Fin 1 → ℕ → Euc 1 := fun _ i ↦ if i = 0 then -(1 / 2 : ℝ) • x else 0
    refine (mem_feasibleHorizons_iff ce4aP 1 3 x N).mpr ⟨hN, z, ν,
      (isMultiStageFeasible_iff _ _ _ _).mpr ⟨by simp [ce4aP]; omega, fun _ i _ ↦ ?_,
        fun _ ↦ rfl, fun c c' _ _ _ ↦ by fin_cases c; fin_cases c'; rfl,
        fun _ i _ ↦ ?_, fun _ i _ ↦ ?_,
        fun _ _ _ ↦ ⟨⟨0, rfl⟩, by simp [ce4aP, ce4aPlant, ce4aTree]⟩,
        fun _ ↦ by simp [ce4aP, ce4aXf, z, show N ≠ 0 by omega]⟩⟩
    · cases i with
      | zero => simp [ce4aP, ce4aPlant, z, ν]
      | succ _ => simp [ce4aP, ce4aPlant, z, ν]
    · cases i with
      | zero =>
        simpa [ce4aP, ce4aPlant, z, mem_closedBall, dist_zero_right] using hx2.trans (by norm_num)
      | succ _ => simp [ce4aP, ce4aPlant, z]
    · cases i with
      | zero =>
        simpa [ce4aP, ce4aPlant, ν, mem_closedBall, dist_zero_right, norm_smul] using by linarith
      | succ _ => simp [ce4aP, ce4aPlant, ν]
  have hstep_dom : ∀ x ∈ ce4aΓ, ∀ N ∈ feasibleHorizons ce4aP 1 3 x, ∀ r : Fin 1,
      ce4aPlant.dynamics x (adaptiveFeedback ce4aP N x) (ce4aTree.disturbanceParam r) ∈ ce4aΓ :=
    fun x hx N hN _ ↦ by
      have hx2 : ‖x‖ ≤ 2 := by simpa [ce4aΓ, mem_closedBall, dist_zero_right] using hx
      have hNa := ((mem_feasibleHorizons_iff ce4aP 1 3 x N).mp hN).1
      have hNb := (mem_admissibleHorizons_iff 1 3 N).mp hNa
      let z₀ : Fin 1 → ℕ → Euc 1 := fun _ i ↦ if i = 0 then x else 0
      let ν₀ : Fin 1 → ℕ → Euc 1 := fun _ i ↦ if i = 0 then -(1 / 2 : ℝ) • x else 0
      have hf_ex : IsMultiStageFeasible (ce4aP.withHorizon N) x z₀ ν₀ := by
        refine (isMultiStageFeasible_iff _ _ _ _).mpr ⟨by simp [ce4aP]; omega, fun _ i _ ↦ ?_,
          fun _ ↦ rfl, fun c c' _ _ _ ↦ by fin_cases c; fin_cases c'; rfl, fun _ i _ ↦ ?_,
          fun _ i _ ↦ ?_, fun _ _ _ ↦ ⟨⟨0, rfl⟩, by simp [ce4aP, ce4aPlant, ce4aTree]⟩,
          fun _ ↦ by simp [ce4aP, ce4aXf, z₀, show N ≠ 0 by omega]⟩
        · cases i with
          | zero => simp [ce4aP, ce4aPlant, z₀, ν₀]
          | succ _ => simp [ce4aP, ce4aPlant, z₀, ν₀]
        · cases i with
          | zero =>
            simpa [ce4aP, ce4aPlant, z₀, mem_closedBall, dist_zero_right] using
              hx2.trans (by norm_num)
          | succ _ => simp [ce4aP, ce4aPlant, z₀]
        · cases i with
          | zero =>
            simpa [ce4aP, ce4aPlant, ν₀, mem_closedBall, dist_zero_right, norm_smul] using by
              linarith
          | succ _ => simp [ce4aP, ce4aPlant, ν₀]
      have hobj₀ : multiStageObjective (ce4aP.withHorizon N) z₀ ν₀ = 251 * ‖x‖ ^ 2 := by
        rw [multiStageObjective_of_pos (by simp [ce4aP]; omega)]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
        simp only [ce4aP, MultiStageMPCProblem.ofPlant_tree,
          MultiStageMPCProblem.ofPlant_terminalCost, MultiStageMPCProblem.ofPlant_stageCost,
          MultiStageMPCProblem.withHorizon_horizon, MultiStageMPCProblem.withHorizon_terminalCost,
          MultiStageMPCProblem.withHorizon_stageCost, MultiStageMPCProblem.withHorizon_tree,
          Fin.sum_univ_one, ce4aTree, one_mul, hm, Finset.sum_range_succ']
        simp only [z₀, ν₀, ce4aψ, ce4aℓ, ↓reduceIte, Nat.succ_ne_zero, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, norm_neg, norm_smul,
          Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, Finset.sum_const_zero]
        ring
      have hval_le : adaptiveValue ce4aP N x ≤ 251 * ‖x‖ ^ 2 := by
        rw [adaptiveValue_def, ← hobj₀]; exact multiStageValue_le hf_ex (ce4a_hbdd_ms N x)
      have hval_lt_inf : ∀ z ν, IsMultiStageFeasible (ce4aP.withHorizon N) x z ν →
          multiStageObjective (ce4aP.withHorizon N) z ν ≤ 251 * ‖x‖ ^ 2 →
          ‖ν 0 0‖ ≤ (1 / 2 : ℝ) * ‖x‖ := fun z ν hf hle ↦ by
        rw [multiStageObjective_of_pos (by simp [ce4aP]; omega)] at hle
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
        simp only [ce4aP, MultiStageMPCProblem.ofPlant_tree,
          MultiStageMPCProblem.ofPlant_terminalCost, MultiStageMPCProblem.ofPlant_stageCost,
          MultiStageMPCProblem.withHorizon_horizon, MultiStageMPCProblem.withHorizon_terminalCost,
          MultiStageMPCProblem.withHorizon_stageCost, MultiStageMPCProblem.withHorizon_tree,
          Fin.sum_univ_one, ce4aTree, one_mul, hm, Finset.sum_range_succ'] at hle
        have hz0 : z 0 0 = x := ((isMultiStageFeasible_iff _ _ _ _).mp hf).2.2.1 0
        have htl : 0 ≤ ∑ k ∈ Finset.range m, ce4aℓ (z 0 (k + 1)) (ν 0 (k + 1)) 0 :=
          Finset.sum_nonneg fun _ _ ↦ by dsimp [ce4aℓ]; positivity
        have hψn : 0 ≤ ce4aψ (z 0 m.succ) 0 := by dsimp [ce4aψ]; positivity
        have h0_le : ce4aℓ (z 0 0) (ν 0 0) 0 ≤ 251 * ‖x‖ ^ 2 := by linarith
        rw [hz0] at h0_le; dsimp only [ce4aℓ] at h0_le
        have hsq : ‖ν 0 0‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by rw [mul_pow]; norm_num; linarith
        nlinarith [norm_nonneg (ν 0 0), norm_nonneg x]
      have hnorm_fb : ‖adaptiveFeedback ce4aP N x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
        classical
        by_cases hopt : ∃ z ν, IsMultiStageOptimal (ce4aP.withHorizon N) x z ν
        · obtain ⟨z', ν', ho', hfb'⟩ := adaptiveFeedback_spec hopt
          have h1 := ((isMultiStageOptimal_iff _ _ _ _).mp ho').1
          have h2 : multiStageObjective (ce4aP.withHorizon N) z' ν' ≤ 251 * ‖x‖ ^ 2 := by
            rw [((isMultiStageOptimal_iff _ _ _ _).mp ho').2, ← adaptiveValue_def]; exact hval_le
          rw [← hfb' 0]; exact hval_lt_inf z' ν' h1 h2
        · have hfb0 : adaptiveFeedback ce4aP N x = 0 := by
            simp only [adaptiveFeedback_def, multiStageFeedback_def, hopt, ↓reduceDIte]
          rw [hfb0, norm_zero]; positivity
      have hnx : ‖ce4aPlant.dynamics x (adaptiveFeedback ce4aP N x) 0‖ ≤ ‖x‖ := by
        dsimp [ce4aPlant]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith
      simpa [ce4aΓ, mem_closedBall, dist_zero_right, ce4aTree] using hnx.trans hx2
  ⟨fun x hx ↦ by
    have h2 : ‖x‖ ≤ 2 := by simpa [ce4aΓ, mem_closedBall, dist_zero_right] using hx
    simpa [ce4aPlant, mem_closedBall, dist_zero_right] using h2.trans (by norm_num),
  by simp [ce4aΓ],
  fun x hx ↦ hfeas_one x hx 3 ((mem_admissibleHorizons_iff 1 3 3).mpr ⟨by norm_num, le_rfl⟩),
  hstep_dom,
  fun x hx N hN r ↦ hfeas_one _ (hstep_dom x hx N hN r) 1
    ((mem_admissibleHorizons_iff 1 3 1).mpr ⟨le_rfl, by norm_num⟩)⟩

private lemma ce4a_hnom_opt_obj_le {x : Euc 1} {N : ℕ} {z₀ ν₀ : ℕ → Euc 1} (hx : x ∈ ce4aΓ)
    (hN : N = 1 ∨ N = 2 ∨ N = 3)
    (ho : IsNominalOptimal (standardNominalProblem ce4aPlant ce4aℓ ce4aψ ce4aXf N 0) x z₀ ν₀) :
    (N = 1 → ‖z₀ 1‖ ≤ (21 / 40 : ℝ) * ‖x‖) ∧ (N = 2 ∨ N = 3 → ‖z₀ 2‖ ≤ (1 / 2 : ℝ) * ‖x‖) := by
  have hx2 : ‖x‖ ≤ 2 := by simpa [ce4aΓ, mem_closedBall, dist_zero_right] using hx
  obtain ⟨hf₀, hobj₀⟩ := (isNominalOptimal_iff _ _ _ _).mp ho
  have p := (isNominalFeasible_iff _ _ _ _).mp hf₀
  simp only [standardNominalProblem_horizon, standardNominalProblem_plant,
    standardNominalProblem_terminalSet, standardNominalProblem_nominalDisturbance] at p
  have hz_zero_feas : ∀ (n : ℕ), 1 ≤ n → ‖(1 / 2 : ℝ) ^ n • x‖ ≤ 1 / 4 →
      nominalObjective (standardNominalProblem ce4aPlant ce4aℓ ce4aψ ce4aXf n 0)
        (fun i ↦ (1 / 2 : ℝ) ^ i • x) (fun _ ↦ 0) =
        (∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i + 2 * (1 / 4 : ℝ) ^ n) * ‖x‖ ^ 2 := by
    intro n _ _
    simp only [nominalObjective_def, standardNominalProblem_horizon,
      standardNominalProblem_terminalCost, standardNominalProblem_stageCost, ce4aψ, ce4aℓ,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    have hterm : ∀ i, ‖(1 / 2 : ℝ) ^ i • x‖ ^ 2 = (1 / 4 : ℝ) ^ i * ‖x‖ ^ 2 := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, mul_pow,
        ← pow_mul, mul_comm i 2, pow_mul]
      norm_num
    simp_rw [hterm, ← Finset.sum_mul]; ring
  have hz_zero_isFeas : ∀ (n : ℕ), 1 ≤ n → ‖(1 / 2 : ℝ) ^ n • x‖ ≤ 1 / 4 →
      IsNominalFeasible (standardNominalProblem ce4aPlant ce4aℓ ce4aψ ce4aXf n 0) x
        (fun i ↦ (1 / 2 : ℝ) ^ i • x) (fun _ ↦ 0) := fun n hn hxf ↦
    (isNominalFeasible_iff _ _ _ _).mpr <| by
      simp only [standardNominalProblem_horizon, standardNominalProblem_plant,
        standardNominalProblem_terminalSet, standardNominalProblem_nominalDisturbance]
      refine ⟨hn, by simp, fun i _ ↦ ?_, fun i _ ↦ ?_, fun _ _ ↦ by simp [ce4aPlant],
        by simp [ce4aPlant], by simpa [ce4aXf, mem_closedBall, dist_zero_right] using hxf⟩
      · dsimp [ce4aPlant]; rw [add_zero, pow_succ', mul_smul]
      · have hi : ‖(1 / 2 : ℝ) ^ i • x‖ ≤ ‖x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_pow, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
        simpa [ce4aPlant, mem_closedBall, dist_zero_right] using hi.trans (hx2.trans (by norm_num))
  have hpow_le : ∀ i : ℕ, ‖(1 / 2 : ℝ) ^ i • x‖ = (1 / 2 : ℝ) ^ i * ‖x‖ := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_pow, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have hobj_expand : nominalObjective (standardNominalProblem ce4aPlant ce4aℓ ce4aψ ce4aXf N 0) z₀
      ν₀ = ce4aψ (z₀ N) 0 + ∑ i ∈ Finset.range N, ce4aℓ (z₀ i) (ν₀ i) 0 := by
    simp [nominalObjective_def]
  refine ⟨fun h1 ↦ ?_, fun h23 ↦ ?_⟩
  · subst h1
    by_cases hx0 : ‖x‖ ≤ 1 / 2
    · have hfz := hz_zero_isFeas 1 le_rfl (by rw [hpow_le]; norm_num; linarith)
      have hob := hz_zero_feas 1 le_rfl (by rw [hpow_le]; norm_num; linarith)
      have hle := hobj₀ ▸ nominalValue_le hfz (ce4a_hbdd_nom 1 x)
      rw [hob, hobj_expand] at hle
      simp only [Finset.sum_range_one, pow_zero, pow_one, ce4aψ, ce4aℓ, p.2.1] at hle
      have hν0 : ‖ν₀ 0‖ ≤ (1 / 40 : ℝ) * ‖x‖ := by
        have hsq : ‖ν₀ 0‖ ^ 2 ≤ ((1 / 40 : ℝ) * ‖x‖) ^ 2 := by
          nlinarith [sq_nonneg ‖z₀ 1‖, norm_nonneg x]
        nlinarith [norm_nonneg (ν₀ 0), norm_nonneg x]
      have hz1 : z₀ 1 = (1 / 2 : ℝ) • x + ν₀ 0 := by
        have hd := p.2.2.1 0 zero_lt_one; rw [p.2.1] at hd; exact hd
      rw [hz1]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith
    · have hxf : ‖z₀ 1‖ ≤ 1 / 4 := by
        simpa [ce4aXf, mem_closedBall, dist_zero_right] using p.2.2.2.2.2.2
      linarith [not_le.mp hx0]
  · rcases h23 with rfl | rfl
    · by_cases hx1 : ‖x‖ ≤ 1
      · have hfz := hz_zero_isFeas 2 (by norm_num) (by rw [hpow_le]; norm_num; linarith)
        have hob := hz_zero_feas 2 (by norm_num) (by rw [hpow_le]; norm_num; linarith)
        have hle := hobj₀ ▸ nominalValue_le hfz (ce4a_hbdd_nom 2 x)
        rw [hob, hobj_expand] at hle
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          ce4aψ, ce4aℓ, p.2.1] at hle
        have hnu : ‖ν₀ 0‖ ^ 2 + ‖ν₀ 1‖ ^ 2 ≤ ((1 / 40 : ℝ) * ‖x‖) ^ 2 := by
          nlinarith [sq_nonneg ‖z₀ 1‖, sq_nonneg ‖z₀ 2‖, norm_nonneg x]
        have h0 : ‖ν₀ 0‖ ≤ (1 / 40 : ℝ) * ‖x‖ := by
          nlinarith [sq_nonneg ‖ν₀ 1‖, norm_nonneg (ν₀ 0), norm_nonneg x]
        have h1 : ‖ν₀ 1‖ ≤ (1 / 40 : ℝ) * ‖x‖ := by
          nlinarith [sq_nonneg ‖ν₀ 0‖, norm_nonneg (ν₀ 1), norm_nonneg x]
        have hz1 : z₀ 1 = (1 / 2 : ℝ) • x + ν₀ 0 := by
          have hd := p.2.2.1 0 (by norm_num); rw [p.2.1] at hd; exact hd
        have hz2 : z₀ 2 = (1 / 4 : ℝ) • x + (1 / 2 : ℝ) • ν₀ 0 + ν₀ 1 := by
          have hd := p.2.2.1 1 (by norm_num); rw [hd, hz1]; dsimp [ce4aPlant]; module
        rw [hz2]
        calc ‖(1 / 4 : ℝ) • x + (1 / 2 : ℝ) • ν₀ 0 + ν₀ 1‖
            ≤ ‖(1 / 4 : ℝ) • x + (1 / 2 : ℝ) • ν₀ 0‖ + ‖ν₀ 1‖ := norm_add_le _ _
          _ ≤ ‖(1 / 4 : ℝ) • x‖ + ‖(1 / 2 : ℝ) • ν₀ 0‖ + ‖ν₀ 1‖ :=
                add_le_add (norm_add_le _ _) le_rfl
          _ ≤ (1 / 2 : ℝ) * ‖x‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  show |(1 / 4 : ℝ)| = 1 / 4 by norm_num, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
                linarith [norm_nonneg x]
      · have hxf : ‖z₀ 2‖ ≤ 1 / 4 := by
          simpa [ce4aXf, mem_closedBall, dist_zero_right] using p.2.2.2.2.2.2
        linarith [not_le.mp hx1]
    · have hfz := hz_zero_isFeas 3 (by norm_num) (by rw [hpow_le]; norm_num; linarith)
      have hob := hz_zero_feas 3 (by norm_num) (by rw [hpow_le]; norm_num; linarith)
      have hle := hobj₀ ▸ nominalValue_le hfz (ce4a_hbdd_nom 3 x)
      rw [hob, hobj_expand] at hle
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        ce4aψ, ce4aℓ, p.2.1] at hle
      have hnu : ‖ν₀ 0‖ ^ 2 + ‖ν₀ 1‖ ^ 2 ≤ ((1 / 40 : ℝ) * ‖x‖) ^ 2 := by
        nlinarith [sq_nonneg ‖z₀ 1‖, sq_nonneg ‖z₀ 2‖, sq_nonneg ‖z₀ 3‖, norm_nonneg x]
      have h0 : ‖ν₀ 0‖ ≤ (1 / 40 : ℝ) * ‖x‖ := by
        nlinarith [sq_nonneg ‖ν₀ 1‖, norm_nonneg (ν₀ 0), norm_nonneg x]
      have h1 : ‖ν₀ 1‖ ≤ (1 / 40 : ℝ) * ‖x‖ := by
        nlinarith [sq_nonneg ‖ν₀ 0‖, norm_nonneg (ν₀ 1), norm_nonneg x]
      have hz1 : z₀ 1 = (1 / 2 : ℝ) • x + ν₀ 0 := by
        have hd := p.2.2.1 0 (by norm_num); rw [p.2.1] at hd; exact hd
      have hz2 : z₀ 2 = (1 / 4 : ℝ) • x + (1 / 2 : ℝ) • ν₀ 0 + ν₀ 1 := by
        have hd := p.2.2.1 1 (by norm_num); rw [hd, hz1]; dsimp [ce4aPlant]; module
      rw [hz2]
      calc ‖(1 / 4 : ℝ) • x + (1 / 2 : ℝ) • ν₀ 0 + ν₀ 1‖
          ≤ ‖(1 / 4 : ℝ) • x + (1 / 2 : ℝ) • ν₀ 0‖ + ‖ν₀ 1‖ := norm_add_le _ _
        _ ≤ ‖(1 / 4 : ℝ) • x‖ + ‖(1 / 2 : ℝ) • ν₀ 0‖ + ‖ν₀ 1‖ :=
              add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (1 / 2 : ℝ) * ‖x‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                show |(1 / 4 : ℝ)| = 1 / 4 by norm_num, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
              linarith [norm_nonneg x]

private lemma ce4a_hV3_le : adaptiveValue ce4aP 3 (vec1 2) ≤ 43 / 8 := by
  let z3 : Fin 1 → ℕ → Euc 1 := fun _ i ↦ vec1 ((1 / 2 : ℝ) ^ i * 2)
  have hf3 : IsMultiStageFeasible (ce4aP.withHorizon 3) (vec1 2) z3 0 :=
    (isMultiStageFeasible_iff _ _ _ _).mpr ⟨by simp [ce4aP], fun _ i _ ↦ by
      ext k; fin_cases k; simp [ce4aP, ce4aPlant, z3, pow_succ']; ring,
    fun _ ↦ by simp [z3], fun c c' _ _ _ ↦ by fin_cases c; fin_cases c'; rfl,
    fun _ i _ ↦ by
      simp only [MultiStageMPCProblem.withHorizon_plant, ce4aP,
        MultiStageMPCProblem.ofPlant_plant, ce4aPlant, z3, mem_closedBall, dist_zero_right,
        norm_vec1]
      rw [abs_of_nonneg (by positivity)]
      have hpow : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith,
    fun _ _ _ ↦ by simp [ce4aP, ce4aPlant],
    fun _ _ _ ↦ ⟨⟨0, rfl⟩, by simp [ce4aP, ce4aPlant, ce4aTree]⟩,
    fun _ ↦ by
      simp only [MultiStageMPCProblem.withHorizon_terminalSet,
        MultiStageMPCProblem.withHorizon_horizon, ce4aP, MultiStageMPCProblem.ofPlant_terminalSet,
        ce4aXf, z3, mem_closedBall, dist_zero_right, norm_vec1]
      norm_num⟩
  have hobj3 : multiStageObjective (ce4aP.withHorizon 3) z3 0 = 43 / 8 := by
    rw [multiStageObjective_of_pos (by simp [ce4aP])]
    simp [ce4aP, ce4aTree, ce4aψ, ce4aℓ, z3, Finset.sum_range_succ, norm_vec1]; norm_num
  rw [adaptiveValue_def, ← hobj3]; exact multiStageValue_le hf3 (ce4a_hbdd_ms 3 (vec1 2))

private lemma ce4a_hV1_ge :
    40 ≤ adaptiveValue ce4aP 1
      (ce4aPlant.dynamics (vec1 2) (adaptiveFeedback ce4aP 3 (vec1 2)) 0) :=
  by
  have hx_k_mem : vec1 2 ∈ ce4aΓ := by simp [ce4aΓ, mem_closedBall, dist_zero_right, norm_vec1]
  have h3_feas : 3 ∈ feasibleHorizons ce4aP 1 3 (vec1 2) := ce4a_hrf.init_feasible (vec1 2) hx_k_mem
  have hx_next_ge : 9 / 10 ≤
      (ce4aPlant.dynamics (vec1 2) (adaptiveFeedback ce4aP 3 (vec1 2)) 0) 0 := by
    have h_of_opt : ∀ z ν, IsMultiStageOptimal (ce4aP.withHorizon 3) (vec1 2) z ν →
        -(1 / 10 : ℝ) ≤ ν 0 0 0 := fun z ν ho ↦ by
      have ho_le : multiStageObjective (ce4aP.withHorizon 3) z ν ≤ 43 / 8 := by
        rw [((isMultiStageOptimal_iff _ _ _ _).mp ho).2, ← adaptiveValue_def]; exact ce4a_hV3_le
      rw [multiStageObjective_of_pos (by simp [ce4aP])] at ho_le
      simp only [ce4aP, MultiStageMPCProblem.ofPlant_tree,
        MultiStageMPCProblem.ofPlant_terminalCost, MultiStageMPCProblem.ofPlant_stageCost,
        MultiStageMPCProblem.withHorizon_horizon, MultiStageMPCProblem.withHorizon_terminalCost,
        MultiStageMPCProblem.withHorizon_stageCost, MultiStageMPCProblem.withHorizon_tree,
        Fin.sum_univ_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ce4aTree,
        one_mul, ce4aψ, ce4aℓ, norm_euc1, sq_abs] at ho_le
      have hsq : ν 0 0 0 ^ 2 ≤ 1 / 100 := by
        nlinarith [sq_nonneg (z 0 0 0), sq_nonneg (z 0 1 0), sq_nonneg (z 0 2 0),
          sq_nonneg (z 0 3 0), sq_nonneg (ν 0 1 0), sq_nonneg (ν 0 2 0)]
      exact (abs_le.mp (by nlinarith [sq_abs (ν 0 0 0), abs_nonneg (ν 0 0 0)])).1
    have hfb_lb : -(1 / 10 : ℝ) ≤ (adaptiveFeedback ce4aP 3 (vec1 2)) 0 := by
      classical
      by_cases hopt : ∃ z ν, IsMultiStageOptimal (ce4aP.withHorizon 3) (vec1 2) z ν
      · obtain ⟨z', ν', ho', hfb'⟩ := adaptiveFeedback_spec hopt
        rw [← hfb' 0]; exact h_of_opt z' ν' ho'
      · have hfb0 : adaptiveFeedback ce4aP 3 (vec1 2) = 0 := by
          simp only [adaptiveFeedback_def, multiStageFeedback_def, hopt, ↓reduceDIte]
        rw [hfb0]; norm_num
    change ((1 / 2 : ℝ) • vec1 2 + adaptiveFeedback ce4aP 3 (vec1 2)) 0 ≥ 9 / 10
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec1_zero]
    linarith
  generalize hxn : ce4aPlant.dynamics (vec1 2) (adaptiveFeedback ce4aP 3 (vec1 2)) 0 = xn
  obtain ⟨_, z1, ν1, hf1⟩ := (mem_feasibleHorizons_iff ce4aP 1 3 xn 1).mp
    (hxn ▸ ce4a_hrf.step_feasible (vec1 2) hx_k_mem 3 h3_feas 0)
  rw [adaptiveValue_def]; refine le_multiStageValue ⟨z1, ν1, hf1⟩ fun z' ν' hf' ↦ ?_
  have p' := (isMultiStageFeasible_iff _ _ _ _).mp hf'
  have hz1 : z' 0 1 0 = (1 / 2 : ℝ) * xn 0 + ν' 0 0 0 := by
    have hd := congrArg (fun v : Euc 1 ↦ v 0) (p'.2.1 0 0 (by simp [ce4aP]))
    rw [p'.2.2.1 0] at hd
    dsimp only [MultiStageMPCProblem.withHorizon_plant, ce4aP,
      MultiStageMPCProblem.ofPlant_plant, ce4aPlant] at hd
    exact hd
  have hxf : z' 0 1 0 ≤ 1 / 4 := (abs_le.mp (by
    simpa [ce4aP, ce4aXf, mem_closedBall, dist_zero_right, norm_euc1] using
      p'.2.2.2.2.2.2.2 0)).2
  have hnu : ν' 0 0 0 ≤ -1 / 5 := by linarith [hxn ▸ hx_next_ge]
  rw [multiStageObjective_of_pos (by simp [ce4aP])]
  simp only [ce4aP, MultiStageMPCProblem.ofPlant_tree, MultiStageMPCProblem.ofPlant_terminalCost,
    MultiStageMPCProblem.ofPlant_stageCost, MultiStageMPCProblem.withHorizon_horizon,
    MultiStageMPCProblem.withHorizon_terminalCost, MultiStageMPCProblem.withHorizon_stageCost,
    MultiStageMPCProblem.withHorizon_tree, Fin.sum_univ_one, Finset.sum_range_one, ce4aTree,
    one_mul, ce4aψ, ce4aℓ, norm_euc1, sq_abs]
  nlinarith [sq_nonneg (z' 0 0 0), sq_nonneg (z' 0 1 0)]

private lemma ce4a_hnom_opt3 : ∃ z₀ ν₀,
    IsNominalOptimal (standardNominalProblem ce4aPlant ce4aℓ ce4aψ ce4aXf 3 0) (vec1 2) z₀ ν₀ ∧
    z₀ (1 + 1) ∉ ce4aXf := by
  let S := standardNominalProblem ce4aPlant ce4aℓ ce4aψ ce4aXf 3 0
  let Φ3 : (Fin 3 → ℝ) → ℝ := fun u ↦
    4 + 1000 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) +
      (1 + u 0) ^ 2 + (1 / 2 + 1 / 2 * u 0 + u 1) ^ 2 +
      2 * (1 / 4 + 1 / 4 * u 0 + 1 / 2 * u 1 + u 2) ^ 2
  let F3 : Set (Fin 3 → ℝ) := {u | (∀ i, |u i| ≤ 4) ∧
    |1 + u 0| ≤ 4 ∧ |1 / 2 + 1 / 2 * u 0 + u 1| ≤ 4 ∧
    |1 / 4 + 1 / 4 * u 0 + 1 / 2 * u 1 + u 2| ≤ 1 / 4}
  have hF3_cp : IsCompact F3 := by
    refine (isCompact_univ_pi fun _ : Fin 3 ↦
      isCompact_Icc (a := (-4 : ℝ)) (b := 4)).of_isClosed_subset
        ?_ (fun u hu i _ ↦ abs_le.mp (hu.1 i))
    have hc0 : Continuous fun u : Fin 3 → ℝ ↦ u 0 := continuous_apply 0
    have hc1 : Continuous fun u : Fin 3 → ℝ ↦ u 1 := continuous_apply 1
    have hc2 : Continuous fun u : Fin 3 → ℝ ↦ u 2 := continuous_apply 2
    have h0 : IsClosed {u : Fin 3 → ℝ | ∀ i : Fin 3, |u i| ≤ 4} := by
      rw [show {u : Fin 3 → ℝ | ∀ i : Fin 3, |u i| ≤ 4} = ⋂ i : Fin 3, {u | |u i| ≤ 4} by
        ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i).abs continuous_const
    have h1 : IsClosed {u : Fin 3 → ℝ | |1 + u 0| ≤ 4} :=
      isClosed_le (continuous_const.add hc0).abs continuous_const
    have h2 : IsClosed {u : Fin 3 → ℝ | |1 / 2 + 1 / 2 * u 0 + u 1| ≤ 4} :=
      isClosed_le ((continuous_const.add (continuous_const.mul hc0)).add hc1).abs continuous_const
    have h3 : IsClosed {u : Fin 3 → ℝ | |1 / 4 + 1 / 4 * u 0 + 1 / 2 * u 1 + u 2| ≤ 1 / 4} :=
      isClosed_le (((continuous_const.add (continuous_const.mul hc0)).add
        (continuous_const.mul hc1)).add hc2).abs continuous_const
    have hF3_eq : F3 = {u : Fin 3 → ℝ | ∀ i : Fin 3, |u i| ≤ 4} ∩
        {u : Fin 3 → ℝ | |1 + u 0| ≤ 4} ∩
        {u : Fin 3 → ℝ | |1 / 2 + 1 / 2 * u 0 + u 1| ≤ 4} ∩
        {u : Fin 3 → ℝ | |1 / 4 + 1 / 4 * u 0 + 1 / 2 * u 1 + u 2| ≤ 1 / 4} := by
      ext u; simp [F3, and_assoc]
    rw [hF3_eq]; exact ((h0.inter h1).inter h2).inter h3
  have h0_F3 : (0 : Fin 3 → ℝ) ∈ F3 :=
    ⟨fun _ ↦ by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hΦ3_cont : Continuous Φ3 := by
    have hc0 : Continuous fun u : Fin 3 → ℝ ↦ u 0 := continuous_apply 0
    have hc1 : Continuous fun u : Fin 3 → ℝ ↦ u 1 := continuous_apply 1
    have hc2 : Continuous fun u : Fin 3 → ℝ ↦ u 2 := continuous_apply 2
    exact ((((continuous_const.add (continuous_const.mul
      (((hc0.pow 2).add (hc1.pow 2)).add (hc2.pow 2)))).add
      ((continuous_const.add hc0).pow 2)).add
      (((continuous_const.add (continuous_const.mul hc0)).add hc1).pow 2)).add
      (continuous_const.mul ((((continuous_const.add (continuous_const.mul hc0)).add
        (continuous_const.mul hc1)).add hc2).pow 2)))
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    hF3_cp.exists_isMinOn ⟨0, h0_F3⟩ hΦ3_cont.continuousOn
  let zStar : ℕ → Euc 1 := fun i ↦ match i with
    | 0 => vec1 2
    | 1 => vec1 (1 + uStar 0)
    | 2 => vec1 (1 / 2 + 1 / 2 * uStar 0 + uStar 1)
    | _ => vec1 (1 / 4 + 1 / 4 * uStar 0 + 1 / 2 * uStar 1 + uStar 2)
  let νStar : ℕ → Euc 1 := fun i ↦ match i with
    | 0 => vec1 (uStar 0)
    | 1 => vec1 (uStar 1)
    | _ => vec1 (uStar 2)
  have hfStar : IsNominalFeasible S (vec1 2) zStar νStar :=
    (isNominalFeasible_iff _ _ _ _).mpr <| by
      simp only [S, standardNominalProblem_horizon, standardNominalProblem_plant,
        standardNominalProblem_terminalSet, standardNominalProblem_nominalDisturbance]
      refine ⟨by norm_num, rfl, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, by simp [ce4aPlant],
        by simpa [ce4aXf, zStar, mem_closedBall, dist_zero_right, norm_vec1] using
          huStar_mem.2.2.2⟩
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · ext k; fin_cases k; simp [ce4aPlant, zStar, νStar]
        · ext k; fin_cases k; simp [ce4aPlant, zStar, νStar]; ring
        · ext k; fin_cases k; simp [ce4aPlant, zStar, νStar]; ring
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · simp [ce4aPlant, zStar, mem_closedBall, dist_zero_right, norm_vec1]; norm_num
        · simpa [ce4aPlant, zStar, mem_closedBall, dist_zero_right, norm_vec1] using
            huStar_mem.2.1
        · simpa [ce4aPlant, zStar, mem_closedBall, dist_zero_right, norm_vec1] using
            huStar_mem.2.2.1
        · simpa [ce4aPlant, zStar, mem_closedBall, dist_zero_right, norm_vec1] using
            huStar_mem.2.2.2.trans (by norm_num)
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · simpa [ce4aPlant, νStar, mem_closedBall, dist_zero_right, norm_vec1] using
            huStar_mem.1 0
        · simpa [ce4aPlant, νStar, mem_closedBall, dist_zero_right, norm_vec1] using
            huStar_mem.1 1
        · simpa [ce4aPlant, νStar, mem_closedBall, dist_zero_right, norm_vec1] using
            huStar_mem.1 2
  have hnom_eval : ∀ z ν, IsNominalFeasible S (vec1 2) z ν →
      ![ν 0 0, ν 1 0, ν 2 0] ∈ F3 ∧ nominalObjective S z ν = Φ3 ![ν 0 0, ν 1 0, ν 2 0] :=
    fun z ν hf ↦ by
      have p := (isNominalFeasible_iff _ _ _ _).mp hf
      simp only [S, standardNominalProblem_horizon, standardNominalProblem_plant,
        standardNominalProblem_terminalSet, standardNominalProblem_nominalDisturbance] at p
      have hz0 : z 0 0 = 2 := by simpa using congrArg (fun v : Euc 1 ↦ v 0) p.2.1
      have hz1 : z 1 0 = 1 + ν 0 0 := by
        have h := congrArg (fun v : Euc 1 ↦ v 0) (p.2.2.1 0 (by norm_num))
        have h01 : z 1 0 = (1 / 2 : ℝ) * z 0 0 + ν 0 0 := by simpa [ce4aPlant] using h
        linarith only [hz0, h01]
      have hz2 : z 2 0 = 1 / 2 + 1 / 2 * ν 0 0 + ν 1 0 := by
        have h := congrArg (fun v : Euc 1 ↦ v 0) (p.2.2.1 1 (by norm_num))
        have h12 : z 2 0 = (1 / 2 : ℝ) * z 1 0 + ν 1 0 := by simpa [ce4aPlant] using h
        linarith only [hz1, h12]
      have hz3 : z 3 0 = 1 / 4 + 1 / 4 * ν 0 0 + 1 / 2 * ν 1 0 + ν 2 0 := by
        have h := congrArg (fun v : Euc 1 ↦ v 0) (p.2.2.1 2 (by norm_num))
        have h23 : z 3 0 = (1 / 2 : ℝ) * z 2 0 + ν 2 0 := by simpa [ce4aPlant] using h
        linarith only [hz2, h23]
      refine ⟨⟨fun i ↦ ?_, ?_, ?_, ?_⟩, ?_⟩
      · fin_cases i
        · simpa [ce4aPlant, mem_closedBall, dist_zero_right, norm_euc1] using
            p.2.2.2.2.1 0 (by norm_num)
        · simpa [ce4aPlant, mem_closedBall, dist_zero_right, norm_euc1] using
            p.2.2.2.2.1 1 (by norm_num)
        · simpa [ce4aPlant, mem_closedBall, dist_zero_right, norm_euc1] using
            p.2.2.2.2.1 2 (by norm_num)
      · have hm : |z 1 0| ≤ 4 := by
          simpa [ce4aPlant, mem_closedBall, dist_zero_right, norm_euc1] using
            p.2.2.2.1 1 (by norm_num)
        rw [hz1] at hm; simpa using hm
      · have hm : |z 2 0| ≤ 4 := by
          simpa [ce4aPlant, mem_closedBall, dist_zero_right, norm_euc1] using
            p.2.2.2.1 2 (by norm_num)
        rw [hz2] at hm; simpa using hm
      · have hm : |z 3 0| ≤ 1 / 4 := by
          simpa [ce4aXf, mem_closedBall, dist_zero_right, norm_euc1] using p.2.2.2.2.2.2
        rw [hz3] at hm; simpa using hm
      · simp only [nominalObjective_def, S, standardNominalProblem_horizon,
          standardNominalProblem_terminalCost, standardNominalProblem_stageCost,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ce4aψ, ce4aℓ, norm_euc1,
          sq_abs]
        rw [hz0, hz1, hz2, hz3]; dsimp only [Φ3]; simp; ring
  have hoptStar : IsNominalOptimal S (vec1 2) zStar νStar :=
    isNominalOptimal_of_le hfStar fun z ν hf ↦ by
      obtain ⟨hF, heq⟩ := hnom_eval z ν hf
      obtain ⟨_, heqS⟩ := hnom_eval zStar νStar hfStar
      have hvecS : ![νStar 0 0, νStar 1 0, νStar 2 0] = uStar := by
        ext i; fin_cases i <;> rfl
      rw [heq, heqS, hvecS]; exact huStar_min hF
  have hΦ_le : Φ3 uStar ≤ 43 / 8 := by
    have h0 : Φ3 0 = 43 / 8 := by dsimp [Φ3]; norm_num
    exact (huStar_min h0_F3).trans_eq h0
  have hsq01 : 1000 * (uStar 0 ^ 2 + uStar 1 ^ 2) ≤ 11 / 8 := by
    have hle' := hΦ_le
    dsimp only [Φ3] at hle'
    nlinarith only [hle', sq_nonneg (uStar 2), sq_nonneg (1 + uStar 0),
      sq_nonneg (1 / 2 + 1 / 2 * uStar 0 + uStar 1),
      sq_nonneg (1 / 4 + 1 / 4 * uStar 0 + 1 / 2 * uStar 1 + uStar 2)]
  have hu0_lt : |uStar 0| < 1 / 20 := by
    have hsq : uStar 0 ^ 2 < (1 / 20 : ℝ) ^ 2 := by nlinarith only [hsq01, sq_nonneg (uStar 1)]
    rw [← sq_abs (uStar 0)] at hsq
    nlinarith only [hsq, abs_nonneg (uStar 0)]
  have hu1_lt : |uStar 1| < 1 / 20 := by
    have hsq : uStar 1 ^ 2 < (1 / 20 : ℝ) ^ 2 := by nlinarith only [hsq01, sq_nonneg (uStar 0)]
    rw [← sq_abs (uStar 1)] at hsq
    nlinarith only [hsq, abs_nonneg (uStar 1)]
  refine ⟨zStar, νStar, hoptStar, fun hmem ↦ ?_⟩
  have hb : |1 / 2 + 1 / 2 * uStar 0 + uStar 1| ≤ 1 / 4 := by
    simpa [ce4aXf, zStar, mem_closedBall, dist_zero_right, norm_vec1] using hmem
  linarith only [(abs_lt.mp hu0_lt).1, (abs_lt.mp hu1_lt).1, (abs_le.mp hb).2]

private lemma ce4a_hl3 {x : Euc 1} (hx : x ∈ ce4aXf) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ adaptiveValue (ce4aP.nominalEquivalent 0) N x ∧
    adaptiveValue (ce4aP.nominalEquivalent 0) N x ≤
      nominalLQRCost ce4aPlant ce4aℓ ce4aψ 0 ce4aκ N x ∧
    nominalLQRCost ce4aPlant ce4aℓ ce4aψ 0 ce4aκ N x ≤ ce4aψ x 0 ∧
    |nominalLQRCost ce4aPlant ce4aℓ ce4aψ 0 ce4aκ N x - ce4aψ x 0| ≤ ce4aαqψ ‖x‖ ∧
    |ce4aψ x 0 - adaptiveValue (ce4aP.nominalEquivalent 0) N x| ≤ ce4aαqψ ‖x‖ := by
  have hnom_eq : ce4aP.nominalEquivalent 0 = ce4aP := by
    ext c <;> simp [ce4aP, ce4aTree, ScenarioTree.withNominalDisturbance_def]
  have hx4 : ‖x‖ ≤ 1 / 4 := by simpa [ce4aXf, mem_closedBall, dist_zero_right] using hx
  let zL : Fin 1 → ℕ → Euc 1 := fun _ i ↦ (1 / 2 : ℝ) ^ i • x
  have hpow_le : ∀ i : ℕ, ‖(1 / 2 : ℝ) ^ i • x‖ ≤ ‖x‖ := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_pow, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hfL : IsMultiStageFeasible (ce4aP.withHorizon N) x zL 0 :=
    (isMultiStageFeasible_iff _ _ _ _).mpr ⟨by dsimp [ce4aP]; omega, fun _ i _ ↦ by
      simp only [MultiStageMPCProblem.withHorizon_plant, ce4aP,
        MultiStageMPCProblem.ofPlant_plant, ce4aPlant, zL, Pi.zero_apply, add_zero, pow_succ',
        mul_smul],
    fun _ ↦ by simp [zL], fun _ _ _ _ _ ↦ rfl,
    fun _ i _ ↦ by
      simpa [ce4aP, ce4aPlant, zL, mem_closedBall, dist_zero_right] using
        (hpow_le i).trans (hx4.trans (by norm_num)),
    fun _ _ _ ↦ by simp [ce4aP, ce4aPlant],
    fun _ _ _ ↦ ⟨⟨0, rfl⟩, by simp [ce4aP, ce4aPlant, ce4aTree]⟩,
    fun _ ↦ by
      simpa [ce4aP, ce4aXf, zL, mem_closedBall, dist_zero_right] using (hpow_le N).trans hx4⟩
  have hobjL : multiStageObjective (ce4aP.withHorizon N) zL 0 =
      nominalLQRCost ce4aPlant ce4aℓ ce4aψ 0 ce4aκ N x := by
    rw [multiStageObjective_of_pos (by dsimp [ce4aP]; omega), nominalLQRCost_def]
    have hzl : ∀ i, nominalLQRState ce4aPlant 0 ce4aκ x i = (1 / 2 : ℝ) ^ i • x := fun i ↦ by
      induction i with
      | zero => simp
      | succ k ih =>
        rw [nominalLQRState_succ, ih]; simp [ce4aPlant, ce4aκ, pow_succ', mul_smul]
    simp only [ce4aP, MultiStageMPCProblem.ofPlant_tree,
      MultiStageMPCProblem.ofPlant_terminalCost, MultiStageMPCProblem.ofPlant_stageCost,
      MultiStageMPCProblem.withHorizon_horizon, MultiStageMPCProblem.withHorizon_terminalCost,
      MultiStageMPCProblem.withHorizon_stageCost, MultiStageMPCProblem.withHorizon_tree,
      Fin.sum_univ_one, ce4aTree, one_mul, hzl, zL, ce4aκ, Pi.zero_apply]
  have hv_nn : 0 ≤ adaptiveValue ce4aP N x :=
    adaptiveValue_def ce4aP N x ▸
      le_multiStageValue ⟨zL, 0, hfL⟩ fun z ν _ ↦ ce4a_hobj_nn N z ν (lt_of_lt_of_le zero_lt_one hN)
  have hv_le : adaptiveValue ce4aP N x ≤ nominalLQRCost ce4aPlant ce4aℓ ce4aψ 0 ce4aκ N x := by
    rw [adaptiveValue_def, ← hobjL]; exact multiStageValue_le hfL (ce4a_hbdd_ms N x)
  have hnom_le : nominalLQRCost ce4aPlant ce4aℓ ce4aψ 0 ce4aκ N x ≤ ce4aψ x 0 := by
    simpa [nominalLQRCost_def] using
      nominalLQRCost_antitone (r_nom := (0 : Fin 1)) ce4a_ht rfl hx (Nat.zero_le N)
  have hnom_nn : 0 ≤ nominalLQRCost ce4aPlant ce4aℓ ce4aψ 0 ce4aκ N x := hv_nn.trans hv_le
  rw [hnom_eq]
  refine ⟨hv_nn, hv_le, hnom_le, ?_, ?_⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hnom_le), neg_sub]
    dsimp only [ce4aψ, ce4aαqψ]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (hv_le.trans hnom_le))]
    dsimp only [ce4aψ, ce4aαqψ]; linarith

/-- **Counterexample 4a (literal Assumption 8 omitting `z₀ (H + 1) ∈ Xf`)**: on a 1D quadratic-cost
MPC problem satisfying `StageCostProperty`, `TerminalConditionsAssumption`,
`RecursiveFeasibilityAssumption`, Lemma 3, and literal Assumption 8 without `z₀ (H + 1) ∈ Xf`,
decreasing the horizon from `N_k = 3` to `H = 1` at `x_k = vec1 2` jumps `adaptiveValue` from
`≤ 43/8` to `≥ 40`, refuting one-step descent and `HasIndexedISpSLyapunovAlong` (`c₁ = c₂ = 0`). -/
theorem exists_ass8_literal_omission_counterexample :
    ∃ (P : MultiStageMPCProblem (Fin 1) (Fin 1) 1 1 1) (plant : UncertainPlant 1 1 1)
      (ℓ : Euc 1 → Euc 1 → Euc 1 → ℝ) (ψ : Euc 1 → Euc 1 → ℝ) (Xf Γ : Set (Euc 1)) (d₀ : Euc 1)
      (κ_s κ_f : Euc 1 → Euc 1) (α_p α_q α_pψ α_qψ α_3 : ℝ → ℝ) (x_k : Euc 1),
      (∀ c, P.plant c = plant) ∧ (∀ c, P.stageCost c = ℓ) ∧ (∀ c, P.terminalCost c = ψ) ∧
      (∀ c, P.terminalSet c = Xf) ∧ d₀ ∈ range P.tree.disturbanceParam ∧ Xf ⊆ Γ ∧ x_k ≠ 0 ∧
      StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s α_p α_q id ∧
      TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ (fun _ ↦ Xf) Xf κ_f
        α_pψ α_qψ id ∧
      RecursiveFeasibilityAssumption P plant 1 3 (fun _ _ _ ↦ 1) Γ ∧
      (∀ x ∈ Xf, ∀ N : ℕ, 1 ≤ N →
        0 ≤ adaptiveValue (P.nominalEquivalent d₀) N x ∧
        adaptiveValue (P.nominalEquivalent d₀) N x ≤ nominalLQRCost plant ℓ ψ d₀ κ_f N x ∧
        nominalLQRCost plant ℓ ψ d₀ κ_f N x ≤ ψ x d₀ ∧
        |nominalLQRCost plant ℓ ψ d₀ κ_f N x - ψ x d₀| ≤ α_qψ ‖x‖ ∧
        |ψ x d₀ - adaptiveValue (P.nominalEquivalent d₀) N x| ≤ α_qψ ‖x‖) ∧
      IsClassKInf α_3 ∧
      (∀ x ∈ Γ, ∀ N_k ∈ feasibleHorizons P 1 3 x, ∀ z₀ ν₀,
        IsNominalOptimal (standardNominalProblem plant ℓ ψ Xf N_k d₀) x z₀ ν₀ →
          N_k ≤ 1 → α_qψ ‖z₀ N_k‖ - α_p ‖x‖ ≤ -α_3 ‖x‖) ∧
      (∀ x ∈ Γ, ∀ N_k ∈ feasibleHorizons P 1 3 x, ∀ z₀ ν₀,
        IsNominalOptimal (standardNominalProblem plant ℓ ψ Xf N_k d₀) x z₀ ν₀ →
          1 < N_k → α_qψ ‖z₀ (1 + 1)‖ - α_p ‖x‖ ≤ -α_3 ‖x‖) ∧
      x_k ∈ Γ ∧ 3 ∈ feasibleHorizons P 1 3 x_k ∧
      (∃ z₀ ν₀, IsNominalOptimal (standardNominalProblem plant ℓ ψ Xf 3 d₀) x_k z₀ ν₀ ∧
        z₀ (1 + 1) ∉ Xf) ∧
      adaptiveValue P 3 x_k ≤ 43 / 8 ∧
      40 ≤ adaptiveValue P 1 (plant.dynamics x_k (adaptiveFeedback P 3 x_k) d₀) ∧
      ∀ α₁ α₂ α₃' σ M_max, ¬ HasIndexedISpSLyapunovAlong
        (adaptiveClosedLoopTrajectory P (fun _ _ _ ↦ 1) x_k 3 (fun _ ↦ d₀)) (fun _ ↦ d₀) d₀
        (fun k ↦ adaptiveValue P
          (adaptiveClosedLoopHorizonSeq P (fun _ _ _ ↦ 1) x_k 3 (fun _ ↦ d₀) k)
          (adaptiveClosedLoopTrajectory P (fun _ _ _ ↦ 1) x_k 3 (fun _ ↦ d₀) k))
        α₁ α₂ α₃' σ 0 0 M_max := by
  have hx_k_mem : vec1 2 ∈ ce4aΓ := by simp [ce4aΓ, mem_closedBall, dist_zero_right, norm_vec1]
  have h3_feas : 3 ∈ feasibleHorizons ce4aP 1 3 (vec1 2) := ce4a_hrf.init_feasible _ hx_k_mem
  have hass8_le : ∀ x ∈ ce4aΓ, ∀ N_k ∈ feasibleHorizons ce4aP 1 3 x, ∀ z₀ ν₀,
      IsNominalOptimal (standardNominalProblem ce4aPlant ce4aℓ ce4aψ ce4aXf N_k 0) x z₀ ν₀ →
      N_k ≤ 1 → ce4aαqψ ‖z₀ N_k‖ - ce4aαp ‖x‖ ≤ -ce4aα3 ‖x‖ :=
    fun x hx N_k hNk z₀ ν₀ ho hle ↦ by
      have hN1 : N_k = 1 := by
        have ha := (mem_admissibleHorizons_iff 1 3 N_k).mp
          ((mem_feasibleHorizons_iff ce4aP 1 3 x N_k).mp hNk).1
        omega
      subst hN1
      have hz := (ce4a_hnom_opt_obj_le hx (Or.inl rfl) ho).1 rfl
      have hsq : ‖z₀ 1‖ ^ 2 ≤ ((21 / 40 : ℝ) * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz 2
      rw [mul_pow] at hsq; norm_num at hsq
      dsimp only [ce4aαqψ, ce4aαp, ce4aα3]; linarith [sq_nonneg ‖x‖]
  have hass8_gt : ∀ x ∈ ce4aΓ, ∀ N_k ∈ feasibleHorizons ce4aP 1 3 x, ∀ z₀ ν₀,
      IsNominalOptimal (standardNominalProblem ce4aPlant ce4aℓ ce4aψ ce4aXf N_k 0) x z₀ ν₀ →
      1 < N_k → ce4aαqψ ‖z₀ (1 + 1)‖ - ce4aαp ‖x‖ ≤ -ce4aα3 ‖x‖ :=
    fun x hx N_k hNk z₀ ν₀ ho _ ↦ by
      have hN23 : N_k = 2 ∨ N_k = 3 := by
        have ha := (mem_admissibleHorizons_iff 1 3 N_k).mp
          ((mem_feasibleHorizons_iff ce4aP 1 3 x N_k).mp hNk).1
        omega
      have hz := (ce4a_hnom_opt_obj_le hx (Or.inr hN23) ho).2 hN23
      have hsq : ‖z₀ (1 + 1)‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz 2
      rw [mul_pow] at hsq; norm_num at hsq
      change ce4aαqψ ‖z₀ 2‖ - ce4aαp ‖x‖ ≤ -ce4aα3 ‖x‖
      dsimp only [ce4aαqψ, ce4aαp, ce4aα3]; linarith [sq_nonneg ‖x‖]
  refine ⟨ce4aP, ce4aPlant, ce4aℓ, ce4aψ, ce4aXf, ce4aΓ, 0, ce4aκ, ce4aκ, ce4aαp, ce4aαp,
    ce4aαqψ, ce4aαqψ, ce4aα3, vec1 2, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    ⟨0, rfl⟩, closedBall_subset_closedBall (by norm_num),
    fun h ↦ by have := congrArg (fun v : Euc 1 ↦ v 0) h; simp at this,
    ce4a_hs, ce4a_ht, ce4a_hrf, fun _ hx _ hN ↦ ce4a_hl3 hx hN,
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num), hass8_le, hass8_gt,
    hx_k_mem, h3_feas, ce4a_hnom_opt3, ce4a_hV3_le, ce4a_hV1_ge, ?_⟩
  intro α₁ α₂ α₃' σ M_max hlyap
  have hp := hasIndexedISpSLyapunovAlong_iff.mp hlyap
  have h0_up := hp.2.2.2.2.2.2.2.1 0
  have h0_desc := hp.2.2.2.2.2.2.2.2 0
  have hpl : ∀ c : Fin 1, ce4aP.plant c = ce4aPlant := fun _ ↦ rfl
  simp only [adaptiveClosedLoopTrajectory_zero, adaptiveClosedLoopHorizonSeq_zero,
    adaptiveClosedLoopTrajectory_succ, adaptiveClosedLoopHorizonSeq_succ,
    adaptiveClosedLoopDynamics_eq_plant hpl, sub_self, norm_zero,
    hp.2.2.2.1.map_zero, add_zero] at h0_up h0_desc
  have hα3_nn : 0 ≤ α₃' ‖vec1 2‖ := hp.2.2.1.isClassK.nonneg (norm_nonneg _)
  linarith [h0_desc, ce4a_hV3_le, ce4a_hV1_ge]

private noncomputable def ceT5Plant : UncertainPlant 1 1 1 :=
  { dynamics := fun x u _ ↦ x + u,
    stateSet := closedBall 0 1, inputSet := closedBall 0 2, disturbanceSet := closedBall 0 1 }
private noncomputable def ceT5ℓ (x u _ : Euc 1) : ℝ := (3 / 5 : ℝ) * ‖x‖ ^ 2 + 12 * ‖u‖ ^ 2
private noncomputable def ceT5ψ (x _ : Euc 1) : ℝ := 3 * ‖x‖ ^ 2
private noncomputable def ceT5Xf : Set (Euc 1) := closedBall 0 1
private noncomputable def ceT5Tree : ScenarioTree (Fin 1) (Fin 1) 1 :=
  { weight := fun _ ↦ 1, disturbanceParam := fun _ ↦ 0, scenarioDisturbance := fun _ _ ↦ 0,
    leafRealization := fun _ ↦ 0, robustHorizon := 1 }
private noncomputable def ceT5P : MultiStageMPCProblem (Fin 1) (Fin 1) 1 1 1 :=
  MultiStageMPCProblem.ofPlant ceT5Plant ceT5ℓ ceT5ψ (fun _ ↦ ceT5Xf) ceT5Tree 1
private noncomputable def ceT5J (wp : Euc 2 × Euc 1) : ℝ :=
  (3 / 5 : ℝ) * wp.2 0 ^ 2 + 12 * wp.1 0 ^ 2 + 3 * wp.1 1 ^ 2
private noncomputable def ceT5H (_ : Fin 1) (wp : Euc 2 × Euc 1) : ℝ :=
  wp.1 1 - (wp.2 0 + wp.1 0)
private noncomputable def ceT5G : Fin 4 → Euc 2 × Euc 1 → ℝ :=
  ![fun wp ↦ wp.1 0 - 2, fun wp ↦ -2 - wp.1 0, fun wp ↦ wp.1 1 - 1, fun wp ↦ -1 - wp.1 1]

private lemma ceT5_hjb_id (x u d : Euc 1) :
    ceT5ℓ x u d + ceT5ψ (x + u) d = 3 * ‖x‖ ^ 2 + 15 * ‖u + (1 / 5 : ℝ) • x‖ ^ 2 := by
  dsimp only [ceT5ℓ, ceT5ψ]
  have h1 : ‖x + u‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, u⟫_ℝ + ‖u‖ ^ 2 := norm_add_sq_real x u
  have h2 : ‖u + (1 / 5 : ℝ) • x‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * ⟪u, (1 / 5 : ℝ) • x⟫_ℝ + ‖(1 / 5 : ℝ) • x‖ ^ 2 := norm_add_sq_real u _
  have h3 : ⟪u, (1 / 5 : ℝ) • x⟫_ℝ = (1 / 5 : ℝ) * ⟪x, u⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_comm]
  have h4 : ‖(1 / 5 : ℝ) • x‖ ^ 2 = (1 / 25 : ℝ) * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, show |(1 / 5 : ℝ)| = 1 / 5 by norm_num, mul_pow]; ring
  rw [h1, h2, h3, h4]; ring

private lemma ceT5_chain_id {N : ℕ} (z ν : ℕ → Euc 1)
    (hdyn : ∀ i < N, z (i + 1) = z i + ν i) :
    ceT5ψ (z N) 0 + ∑ i ∈ Finset.range N, ceT5ℓ (z i) (ν i) 0 =
      3 * ‖z 0‖ ^ 2 + 15 * ∑ i ∈ Finset.range N, ‖ν i + (1 / 5 : ℝ) • z i‖ ^ 2 := by
  induction N with
  | zero => simp [ceT5ψ]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hl : ceT5ℓ (z m) (ν m) 0 + ceT5ψ (z (m + 1)) 0 =
        ceT5ψ (z m) 0 + 15 * ‖ν m + (1 / 5 : ℝ) • z m‖ ^ 2 := by
      rw [hdyn m (Nat.lt_succ_self m), ceT5_hjb_id]; simp [ceT5ψ]
    have hp := ih fun i hi ↦ hdyn i (Nat.lt_succ_of_lt hi)
    linarith

/-- **Counterexample 4b (Theorem 5 must not hardcode `α_n = α_v = α_qψ`)**: witnesses a 1D
linear-quadratic system satisfying `BasicStabilityAssumptions`, `StageCostProperty`,
`TerminalConditionsAssumption`, `RecursiveFeasibilityAssumption`, universal Lemma 3 with
`α_n = α_v = (1/100) s^2`, `NominalNonlinearEffectsAssumption ... α_p α_n α_v α_3`, and
`IsISpSLyapunovFun ∧ IsRegionalISpS`, while failing `NominalNonlinearEffectsAssumption` when
`(α_n, α_v)` are specialized to `(α_qψ, α_qψ)`. -/
theorem exists_theorem5_alpha_qpsi_narrow_counterexample :
    ∃ (P : MultiStageMPCProblem (Fin 1) (Fin 1) 1 1 1) (plant : UncertainPlant 1 1 1)
      (ℓ : Euc 1 → Euc 1 → Euc 1 → ℝ) (ψ : Euc 1 → Euc 1 → ℝ) (Xf Γ : Set (Euc 1)) (d₀ : Euc 1)
      (κ_s κ_f : Euc 1 → Euc 1) (α_p α_q α_pψ α_qψ α_n α_v α_3 : ℝ → ℝ),
      (∀ c, P.plant c = plant) ∧ (∀ c, P.stageCost c = ℓ) ∧ (∀ c, P.terminalCost c = ψ) ∧
      (∀ c, P.terminalSet c = Xf) ∧
      BasicStabilityAssumptions P plant ℓ ψ Xf d₀ 1 1 ∧
      StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s α_p α_q id ∧
      TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ (fun _ ↦ Xf) Xf κ_f
        α_pψ α_qψ id ∧
      RecursiveFeasibilityAssumption P plant 1 1 (fun _ _ _ ↦ 1) Γ ∧
      IsClassKInf α_n ∧ IsClassKInf α_v ∧
      (∀ x ∈ Xf, ∀ N : ℕ, 1 ≤ N →
        |nominalLQRCost plant ℓ ψ d₀ κ_f N x - ψ x d₀| ≤ α_n ‖x‖ ∧
        |ψ x d₀ - adaptiveValue (P.nominalEquivalent d₀) N x| ≤ α_v ‖x‖) ∧
      NominalNonlinearEffectsAssumption P plant ℓ ψ Xf d₀ 1 1 (fun _ _ _ ↦ 1) Γ α_p α_n α_v
        α_3 ∧
      IsISpSLyapunovFun (stateHorizonClosedLoop P (fun _ ↦ 1)) Γ Xf d₀
        (range P.tree.disturbanceParam) (fun x ↦ adaptiveValue P 1 x) ∧
      IsRegionalISpS (stateHorizonClosedLoop P (fun _ ↦ 1)) Γ d₀
        (range P.tree.disturbanceParam) ∧
      ∀ α_3' : ℝ → ℝ, ¬ NominalNonlinearEffectsAssumption P plant ℓ ψ Xf d₀ 1 1 (fun _ _ _ ↦ 1) Γ
        α_p α_qψ α_qψ α_3' := by
  let κ_s : Euc 1 → Euc 1 := fun x ↦ -(1 / 5 : ℝ) • x
  let κ_f : Euc 1 → Euc 1 := fun x ↦ -(1 / 5 : ℝ) • x
  let α_p : ℝ → ℝ := fun s ↦ (3 / 5 : ℝ) * s ^ 2
  let α_q : ℝ → ℝ := fun s ↦ (27 / 25 : ℝ) * s ^ 2
  let α_qψ : ℝ → ℝ := fun s ↦ 3 * s ^ 2
  let α_nv : ℝ → ℝ := fun s ↦ (1 / 100 : ℝ) * s ^ 2
  let α_3 : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ 2
  have hnom_eq : ceT5P.nominalEquivalent 0 = ceT5P := by
    ext c <;> simp [ceT5P, ceT5Tree, ScenarioTree.withNominalDisturbance_def]
  have hkappa_norm : ∀ x : Euc 1, ‖κ_s x‖ = (1 / 5 : ℝ) * ‖x‖ := fun x ↦ by
    dsimp only [κ_s]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, show |(1 / 5 : ℝ)| = 1 / 5 by norm_num]
  have hkf_norm : ∀ x : Euc 1, ‖κ_f x‖ = (1 / 5 : ℝ) * ‖x‖ := hkappa_norm
  have hstep_norm : ∀ x : Euc 1, ‖x + κ_f x‖ = (4 / 5 : ℝ) * ‖x‖ := fun x ↦ by
    have heq : x + κ_f x = (4 / 5 : ℝ) • x := by dsimp [κ_f]; module
    rw [heq, norm_smul, Real.norm_eq_abs, show |(4 / 5 : ℝ)| = 4 / 5 by norm_num]
  have hfeas_one : ∀ x ∈ ceT5Xf,
      let z : Fin 1 → ℕ → Euc 1 := fun _ i ↦ if i = 0 then x else x + κ_f x
      let ν : Fin 1 → ℕ → Euc 1 := fun _ _ ↦ κ_f x
      IsMultiStageFeasible (ceT5P.withHorizon 1) x z ν ∧
      multiStageObjective (ceT5P.withHorizon 1) z ν = 3 * ‖x‖ ^ 2 := fun x hx ↦ by
    have hx1 : ‖x‖ ≤ 1 := by simpa [ceT5Xf, mem_closedBall, dist_zero_right] using hx
    let z : Fin 1 → ℕ → Euc 1 := fun _ i ↦ if i = 0 then x else x + κ_f x
    let ν : Fin 1 → ℕ → Euc 1 := fun _ _ ↦ κ_f x
    refine ⟨(isMultiStageFeasible_iff _ _ _ _).mpr ⟨by simp [ceT5P], fun _ i hi ↦ by
      have hi0 : i = 0 := by simp [ceT5P] at hi; omega
      subst hi0; simp [ceT5P, ceT5Plant], fun _ ↦ rfl,
      fun c c' _ _ _ ↦ by fin_cases c; fin_cases c'; rfl,
      fun _ i _ ↦ by
        rcases eq_or_ne i 0 with rfl | hi0
        · simpa [ceT5P, ceT5Plant, z, ceT5Xf] using hx
        · simpa [ceT5P, ceT5Plant, z, hi0, mem_closedBall, dist_zero_right, hstep_norm] using
            by linarith,
      fun _ _ _ ↦ by
        simpa [ceT5P, ceT5Plant, ν, mem_closedBall, dist_zero_right, hkf_norm] using by linarith,
      fun _ _ _ ↦ ⟨⟨0, rfl⟩, by simp [ceT5P, ceT5Plant, ceT5Tree]⟩,
      fun _ ↦ by
        simpa [ceT5P, ceT5Xf, z, mem_closedBall, dist_zero_right, hstep_norm] using (by linarith)⟩,
      ?_⟩
    rw [multiStageObjective_of_pos (by simp [ceT5P])]
    simp only [ceT5P, MultiStageMPCProblem.ofPlant_tree, MultiStageMPCProblem.ofPlant_terminalCost,
      MultiStageMPCProblem.ofPlant_stageCost, MultiStageMPCProblem.withHorizon_horizon,
      MultiStageMPCProblem.withHorizon_terminalCost, MultiStageMPCProblem.withHorizon_stageCost,
      MultiStageMPCProblem.withHorizon_tree, Fin.sum_univ_one, Finset.sum_range_one, ceT5Tree,
      one_mul, ↓reduceIte, one_ne_zero]
    rw [add_comm, ceT5_hjb_id]
    have h0 : κ_f x + (1 / 5 : ℝ) • x = 0 := by dsimp [κ_f]; module
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  have hms_lb : ∀ x z ν, IsMultiStageFeasible (ceT5P.withHorizon 1) x z ν →
      3 * ‖x‖ ^ 2 + 15 * ‖ν 0 0 + (1 / 5 : ℝ) • x‖ ^ 2 =
        multiStageObjective (ceT5P.withHorizon 1) z ν := fun x z ν hf ↦ by
    have p := (isMultiStageFeasible_iff _ _ _ _).mp hf
    have hz1 : z 0 1 = x + ν 0 0 := by
      have hd := p.2.1 0 0 (by simp [ceT5P])
      dsimp only [MultiStageMPCProblem.withHorizon_plant, ceT5P,
        MultiStageMPCProblem.ofPlant_plant, ceT5Plant] at hd
      rw [p.2.2.1 0] at hd; exact hd
    rw [multiStageObjective_of_pos (by simp [ceT5P])]
    simp only [ceT5P, MultiStageMPCProblem.ofPlant_tree, MultiStageMPCProblem.ofPlant_terminalCost,
      MultiStageMPCProblem.ofPlant_stageCost, MultiStageMPCProblem.withHorizon_horizon,
      MultiStageMPCProblem.withHorizon_terminalCost, MultiStageMPCProblem.withHorizon_stageCost,
      MultiStageMPCProblem.withHorizon_tree, Fin.sum_univ_one, Finset.sum_range_one, ceT5Tree,
      one_mul, p.2.2.1 0, hz1]
    rw [add_comm (ceT5ψ _ _), ceT5_hjb_id]
  have hs : StageCostProperty ceT5Plant ceT5ℓ ceT5Tree.disturbanceParam 0 κ_s α_p α_q id :=
    ⟨(ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
      (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num), ODE.isClassK_id,
      fun x hx ↦ by
        have hx1 : ‖x‖ ≤ 1 := by simpa [ceT5Plant, mem_closedBall, dist_zero_right] using hx
        simpa [ceT5Plant, mem_closedBall, dist_zero_right, hkappa_norm] using by linarith,
      fun x _ u _ _ ↦ by dsimp only [ceT5ℓ, α_p]; linarith [sq_nonneg ‖u‖],
      fun x _ r ↦ by
        dsimp only [ceT5ℓ, α_q, id_eq]
        rw [hkappa_norm]
        linarith [norm_nonneg (ceT5Tree.disturbanceParam r - 0)]⟩
  have ht : TerminalConditionsAssumption ceT5Plant ceT5ℓ ceT5ψ ceT5Tree.disturbanceParam 0
      (fun _ ↦ ceT5Xf) ceT5Xf κ_f α_qψ α_qψ id :=
    ⟨(iInter_const ceT5Xf).symm, fun x hx ↦ by
      have hx1 : ‖x‖ ≤ 1 := by simpa [ceT5Xf, mem_closedBall, dist_zero_right] using hx
      simpa [ceT5Plant, mem_closedBall, dist_zero_right, hkf_norm] using by linarith,
    fun x hx _ ↦ by
      have hx1 : ‖x‖ ≤ 1 := by simpa [ceT5Xf, mem_closedBall, dist_zero_right] using hx
      simpa [ceT5Plant, ceT5Xf, mem_closedBall, dist_zero_right, hstep_norm] using by linarith,
    Subset.rfl, isCompact_closedBall 0 1,
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one),
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num), ODE.isClassK_id,
    fun _ _ _ ↦ by dsimp [ceT5ψ, α_qψ]; linarith,
    fun _ _ r ↦ by
      dsimp [ceT5ψ, α_qψ, id_eq]; linarith [norm_nonneg (ceT5Tree.disturbanceParam r - 0)],
    fun x _ _ ↦ by
      dsimp only [ceT5Plant]
      have h0 : κ_f x + (1 / 5 : ℝ) • x = 0 := by dsimp [κ_f]; module
      have hsub := ceT5_hjb_id x (κ_f x) 0
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hsub
      dsimp only [ceT5ψ, ceT5ℓ] at hsub ⊢; linarith⟩
  let wStar : Euc 1 → Euc 2 := fun p ↦
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(1 / 5) * p 0, (4 / 5) * p 0]
  have hnorm_coord2 : ∀ w : Euc 2, |w 0| ≤ ‖w‖ := fun w ↦ by
    have hsq : |w 0| ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [sq_abs, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp; nlinarith [sq_nonneg (w 1)]
    nlinarith [abs_nonneg (w 0), norm_nonneg w]
  have hJ_cd : ContDiff ℝ 2 ceT5J := by
    have p0 : ContDiff ℝ 2 (fun wp : Euc 2 × Euc 1 ↦ wp.1 0) :=
      (proj2 0).contDiff.comp contDiff_fst
    have p1 : ContDiff ℝ 2 (fun wp : Euc 2 × Euc 1 ↦ wp.1 1) :=
      (proj2 1).contDiff.comp contDiff_fst
    have px : ContDiff ℝ 2 (fun wp : Euc 2 × Euc 1 ↦ wp.2 0) :=
      proj1.contDiff.comp contDiff_snd
    exact ((contDiff_const.mul (px.pow 2)).add (contDiff_const.mul (p0.pow 2))).add
      (contDiff_const.mul (p1.pow 2))
  have h_corr : ∀ x ∈ ceT5Plant.stateSet,
      let dec := (fun (_ : Fin 1) i ↦ if i = 0 then x else vec1 ((wStar x) 1),
        fun (_ : Fin 1) (_ : ℕ) ↦ vec1 ((wStar x) 0))
      IsMultiStageFeasible (ceT5P.withHorizon 1) x dec.1 dec.2 ∧
        multiStageObjective (ceT5P.withHorizon 1) dec.1 dec.2 = ceT5J (wStar x, x) ∧
        (∀ z ν, IsMultiStageFeasible (ceT5P.withHorizon 1) x z ν →
          ceT5J (wStar x, x) ≤ multiStageObjective (ceT5P.withHorizon 1) z ν) ∧
        (∀ z ν, IsMultiStageOptimal (ceT5P.withHorizon 1) x z ν →
          ν (Classical.arbitrary (Fin 1)) 0 = vec1 ((wStar x) 0)) := fun x hx ↦ by
    have hf1 := hfeas_one x hx
    have hdz : (fun (_ : Fin 1) i ↦ if i = 0 then x else vec1 ((wStar x) 1)) =
        fun _ i ↦ if i = 0 then x else x + κ_f x :=
      funext fun _ ↦ funext fun i ↦ by
        split_ifs
        · rfl
        · ext k; fin_cases k; simp [wStar, κ_f]; ring
    have hdν : (fun (_ : Fin 1) (_ : ℕ) ↦ vec1 ((wStar x) 0)) = fun _ _ ↦ κ_f x :=
      funext fun _ ↦ funext fun _ ↦ by ext k; fin_cases k; simp [wStar, κ_f]
    have hJ_eq : ceT5J (wStar x, x) = 3 * ‖x‖ ^ 2 := by
      dsimp only [ceT5J, wStar]; rw [norm_euc1, sq_abs]; simp; ring
    refine ⟨by dsimp; rw [hdz, hdν]; exact hf1.1, ?_, ?_, fun z' ν' ho' ↦ ?_⟩
    · dsimp; rw [hdz, hdν, hf1.2, hJ_eq]
    · intro z ν hf; rw [hJ_eq, ← hms_lb x z ν hf]; linarith [sq_nonneg ‖ν 0 0 + (1 / 5 : ℝ) • x‖]
    · have hopt_f := isMultiStageOptimal_of_le hf1.1 fun z ν hf ↦ by
        rw [hf1.2, ← hms_lb x z ν hf]; linarith [sq_nonneg ‖ν 0 0 + (1 / 5 : ℝ) • x‖]
      have ho_eq : multiStageObjective (ceT5P.withHorizon 1) z' ν' = 3 * ‖x‖ ^ 2 :=
        ((isMultiStageOptimal_iff _ _ _ _).mp ho').2.trans
          (((isMultiStageOptimal_iff _ _ _ _).mp hopt_f).2.symm.trans hf1.2)
      rw [← hms_lb x z' ν' ((isMultiStageOptimal_iff _ _ _ _).mp ho').1] at ho_eq
      have hnz : ν' 0 0 + (1 / 5 : ℝ) • x = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      rw [Fin.eq_zero (Classical.arbitrary (Fin 1)), add_eq_zero_iff_eq_neg.mp hnz]
      ext k; fin_cases k; simp [wStar]
  let hb_branch : HorizonNLPBranch ceT5P ceT5Plant 0 1 :=
    { nw := 2, np := 1, ne := 1, ni := 4, J := ceT5J, h := ceT5H, g := ceT5G,
      encode := fun x _ ↦ x,
      decode := fun p w ↦ (fun _ i ↦ if i = 0 then p else vec1 (w 1), fun _ _ ↦ vec1 (w 0)),
      extractControl := fun w ↦ vec1 (w 0), K := closedBall 0 1, wStar := wStar,
      lamStar := fun p _ ↦ -(24 / 5) * p 0, muStar := fun _ _ ↦ 0,
      Lpx := 1, Lpd := 0, Lu := 1, Lpx_nonneg := zero_le_one, Lpd_nonneg := le_rfl,
      Lu_nonneg := zero_le_one, encode_lip := fun x₁ x₂ _ _ δ hδ _ ↦ by linarith,
      extractControl_lip := fun w₁ w₂ ↦ by rw [one_mul, norm_euc1]; exact hnorm_coord2 (w₁ - w₂),
      isCompact_K := isCompact_closedBall 0 1, mem_K_ms := fun _ hx _ ↦ hx,
      mem_K_nom := fun _ hx _ ↦ hx,
      wStar_continuousOn := by
        have hw : wStar = fun p ↦ (p 0) •
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(1 / 5 : ℝ), 4 / 5] := funext fun p ↦ by
          ext i; fin_cases i <;> simp [wStar] <;> ring
        rw [hw]; exact (proj1.continuous.smul continuous_const).continuousOn,
      J_contDiff := hJ_cd,
      h_contDiff := fun _ ↦ ((proj2 1).contDiff.comp contDiff_fst).sub
        ((proj1.contDiff.comp contDiff_snd).add ((proj2 0).contDiff.comp contDiff_fst)),
      g_contDiff := fun j ↦ by
        have p0 : ContDiff ℝ 2 (fun wp : Euc 2 × Euc 1 ↦ wp.1 0) :=
          (proj2 0).contDiff.comp contDiff_fst
        have p1 : ContDiff ℝ 2 (fun wp : Euc 2 × Euc 1 ↦ wp.1 1) :=
          (proj2 1).contDiff.comp contDiff_fst
        fin_cases j <;>
          dsimp only [ceT5G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · exact p0.sub contDiff_const
        · exact contDiff_const.sub p0
        · exact p1.sub contDiff_const
        · exact contDiff_const.sub p1,
      kkt_on_K := fun p hp ↦ by
        have hp1 : |p 0| ≤ 1 := by simpa [mem_closedBall, dist_zero_right, norm_euc1] using hp
        have hlt : ∀ j : Fin 4, ceT5G j (wStar p, p) < 0 := fun j ↦ by
          fin_cases j <;> simp [ceT5G, wStar] <;> linarith [abs_le.mp hp1]
        refine (isLeConKKTPoint_iff _ _ _ _ _ _ _).mpr ⟨(isLeConFeasible_iff _ _ _ _).mpr
          ⟨fun _ ↦ by simp [ceT5H, wStar]; ring, fun j ↦ (hlt j).le⟩,
          fun _ ↦ le_rfl, fun _ ↦ zero_mul _, ?_⟩
        have hJe : (fun y : Euc 2 ↦ ceT5J (y, p)) =
            fun y ↦ (3 / 5 : ℝ) * p 0 ^ 2 + 12 * y 0 ^ 2 + 3 * y 1 ^ 2 := rfl
        have hdJ : HasFDerivAt (fun y : Euc 2 ↦ ceT5J (y, p))
            ((-(24 / 5 : ℝ) * p 0) • proj2 0 + ((24 / 5 : ℝ) * p 0) • proj2 1) (wStar p) := by
          rw [hJe]
          refine (((hasFDerivAt_const _ _).add (((proj2 0).hasFDerivAt.pow 2).const_mul 12)).add
            (((proj2 1).hasFDerivAt.pow 2).const_mul 3)).congr_fderiv ?_
          ext v; simp [wStar]; ring
        have hdh : fderiv ℝ (fun y : Euc 2 ↦ ceT5H 0 (y, p)) (wStar p) = proj2 1 - proj2 0 :=
          (((proj2 1).hasFDerivAt.sub ((hasFDerivAt_const (p 0) (wStar p)).add
            (proj2 0).hasFDerivAt)).congr_fderiv (by ext v; simp)).fderiv
        rw [hdJ.fderiv, Fin.sum_univ_one, hdh]
        simp only [zero_smul, Finset.sum_const_zero, add_zero]
        ext v; simp; ring,
      licq_on_K := fun p hp ↦ by
        have hp1 : |p 0| ≤ 1 := by simpa [mem_closedBall, dist_zero_right, norm_euc1] using hp
        have hlt : ∀ j : Fin 4, ceT5G j (wStar p, p) < 0 := fun j ↦ by
          fin_cases j <;> simp [ceT5G, wStar] <;> linarith [abs_le.mp hp1]
        rw [hasLeConLICQ_iff_forall_sum_eq_zero]; intro dlam dmu hz hsum
        have hdmu : dmu = 0 := funext fun j ↦
          hz j fun hj ↦ (hlt j).ne ((mem_leConActiveSet_iff _ _ _ _).mp hj)
        have hdh : fderiv ℝ (fun y : Euc 2 ↦ ceT5H 0 (y, p)) (wStar p) = proj2 1 - proj2 0 :=
          (((proj2 1).hasFDerivAt.sub ((hasFDerivAt_const (p 0) (wStar p)).add
            (proj2 0).hasFDerivAt)).congr_fderiv (by ext v; simp)).fderiv
        rw [hdmu] at hsum
        simp only [Fin.sum_univ_one, hdh, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
          add_zero] at hsum
        have e1 : dlam 0 = 0 := by
          simpa using congr_arg (fun L : StrongDual ℝ (Euc 2) ↦ L (eUnit2 1)) hsum
        exact ⟨funext fun i ↦ by fin_cases i; exact e1, hdmu⟩,
      sc_on_K := fun p hp ↦ (hasLeConStrictComplementarity_iff _ _ _ _).mpr fun j hj ↦ by
        have hp1 : |p 0| ≤ 1 := by simpa [mem_closedBall, dist_zero_right, norm_euc1] using hp
        have hlt : ∀ j : Fin 4, ceT5G j (wStar p, p) < 0 := fun j ↦ by
          fin_cases j <;> simp [ceT5G, wStar] <;> linarith [abs_le.mp hp1]
        exact absurd ((mem_leConActiveSet_iff _ _ _ _).mp hj) (hlt j).ne,
      ssosc_on_K := fun p _ ↦ (hasLeConSSOSC_iff _ _ _ _ _ _ _).mpr fun q hq hne ↦ by
        rw [mem_leConStrongActiveKernel_iff] at hq
        have hdh : fderiv ℝ (fun y : Euc 2 ↦ ceT5H 0 (y, p)) (wStar p) = proj2 1 - proj2 0 :=
          (((proj2 1).hasFDerivAt.sub ((hasFDerivAt_const (p 0) (wStar p)).add
            (proj2 0).hasFDerivAt)).congr_fderiv (by ext v; simp)).fderiv
        have hq01 : q 1 - q 0 = 0 := by simpa [hdh] using hq.1 0
        have hq0 : q 0 ≠ 0 := fun h0 ↦ hne (by
          have hq1 : q 1 = 0 := by linarith
          ext i; fin_cases i <;> assumption)
        let L : Euc 2 → ℝ := fun z ↦
          leConLagrangian ceT5J ceT5H ceT5G z (fun _ ↦ -(24 / 5) * p 0) (fun _ ↦ 0) p
        have hLeq : L = fun z ↦ (3 / 5 : ℝ) * p 0 ^ 2 + 12 * z 0 ^ 2 + 3 * z 1 ^ 2 +
            (-(24 / 5 : ℝ) * p 0) * (z 1 - (p 0 + z 0)) := funext fun z ↦ by
          simp [L, leConLagrangian_apply, ceT5J, ceT5H]
        have hfL : ∀ y : Euc 2, HasFDerivAt L
            ((24 * y 0 + (24 / 5) * p 0) • proj2 0 + (6 * y 1 - (24 / 5) * p 0) • proj2 1) y :=
          fun y ↦ by
            rw [hLeq]
            refine (((((hasFDerivAt_const _ _).add (((proj2 0).hasFDerivAt.pow 2).const_mul 12)).add
              (((proj2 1).hasFDerivAt.pow 2).const_mul 3)).add
              ((((proj2 1).hasFDerivAt.sub ((hasFDerivAt_const _ _).add
                (proj2 0).hasFDerivAt)).const_mul (-(24 / 5 : ℝ) * p 0))))).congr_fderiv ?_
            ext v; simp; ring
        have hfL_eq : fderiv ℝ L = fun y : Euc 2 ↦
            (24 * y 0 + (24 / 5) * p 0) • proj2 0 + (6 * y 1 - (24 / 5) * p 0) • proj2 1 :=
          funext fun y ↦ (hfL y).fderiv
        have d0 : HasFDerivAt (fun y : Euc 2 ↦ 24 * y 0 + (24 / 5) * p 0)
            ((24 : ℝ) • proj2 0) (wStar p) :=
          (((proj2 0).hasFDerivAt.const_mul (24 : ℝ)).add_const _).congr_fderiv (by ext v; simp)
        have d1 : HasFDerivAt (fun y : Euc 2 ↦ 6 * y 1 - (24 / 5) * p 0)
            ((6 : ℝ) • proj2 1) (wStar p) :=
          (((proj2 1).hasFDerivAt.const_mul (6 : ℝ)).sub_const _).congr_fderiv (by ext v; simp)
        have hd2 : HasFDerivAt (fderiv ℝ L) (((24 : ℝ) • proj2 0).smulRight (proj2 0) +
            ((6 : ℝ) • proj2 1).smulRight (proj2 1)) (wStar p) := by
          rw [hfL_eq]; exact (d0.smul_const (proj2 0)).add (d1.smul_const (proj2 1))
        have hsec : leConLagrangianSecondDeriv ceT5J ceT5H ceT5G (wStar p)
            (fun _ ↦ -(24 / 5) * p 0) (fun _ ↦ 0) p q q = 24 * q 0 ^ 2 + 6 * q 1 ^ 2 := by
          rw [leConLagrangianSecondDeriv_apply]; change (fderiv ℝ (fderiv ℝ L) (wStar p)) q q = _
          rw [hd2.fderiv]; simp; ring
        rw [hsec]; exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (sq_pos_of_ne_zero hq0))
          (by positivity),
      ms_correspondence := fun x hx _ ↦ h_corr x hx,
      nom_correspondence := fun x hx _ ↦ by rw [hnom_eq]; exact h_corr x hx }
  have hL_lip : let Ω_ch := convexHull ℝ (range ceT5Tree.disturbanceParam)
      (∀ x₁ ∈ ceT5Plant.stateSet, ∀ x₂ ∈ ceT5Plant.stateSet, ∀ u₁ ∈ ceT5Plant.inputSet,
        ∀ u₂ ∈ ceT5Plant.inputSet, ∀ d₁ ∈ Ω_ch, ∀ d₂ ∈ Ω_ch,
        ‖ceT5Plant.dynamics x₁ u₁ d₁ - ceT5Plant.dynamics x₂ u₂ d₂‖ ≤
          1 * (‖x₁ - x₂‖ + ‖u₁ - u₂‖ + ‖d₁ - d₂‖)) ∧
      (∀ x₁ ∈ ceT5Plant.stateSet, ∀ x₂ ∈ ceT5Plant.stateSet, ∀ u₁ ∈ ceT5Plant.inputSet,
        ∀ u₂ ∈ ceT5Plant.inputSet, ∀ d₁ ∈ Ω_ch, ∀ d₂ ∈ Ω_ch,
        |ceT5ℓ x₁ u₁ d₁ - ceT5ℓ x₂ u₂ d₂| ≤ 48 * (‖x₁ - x₂‖ + ‖u₁ - u₂‖ + ‖d₁ - d₂‖)) ∧
      (∀ x₁ ∈ ceT5Plant.stateSet, ∀ x₂ ∈ ceT5Plant.stateSet, ∀ d₁ ∈ Ω_ch, ∀ d₂ ∈ Ω_ch,
        |ceT5ψ x₁ d₁ - ceT5ψ x₂ d₂| ≤ 6 * (‖x₁ - x₂‖ + ‖d₁ - d₂‖)) := by
    refine ⟨fun x₁ _ x₂ _ u₁ _ u₂ _ d₁ _ d₂ _ ↦ by
        dsimp only [ceT5Plant]; rw [one_mul, add_sub_add_comm]
        exact (norm_add_le _ _).trans (by linarith [norm_nonneg (d₁ - d₂)]),
      fun x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂ d₁ _ d₂ _ ↦ ?_,
      fun x₁ hx₁ x₂ hx₂ d₁ _ d₂ _ ↦ ?_⟩
    · have hx1 : ‖x₁‖ ≤ 1 := by simpa [ceT5Plant, mem_closedBall, dist_zero_right] using hx₁
      have hx2 : ‖x₂‖ ≤ 1 := by simpa [ceT5Plant, mem_closedBall, dist_zero_right] using hx₂
      have hu1 : ‖u₁‖ ≤ 2 := by simpa [ceT5Plant, mem_closedBall, dist_zero_right] using hu₁
      have hu2 : ‖u₂‖ ≤ 2 := by simpa [ceT5Plant, mem_closedBall, dist_zero_right] using hu₂
      have hsqx : |‖x₁‖ ^ 2 - ‖x₂‖ ^ 2| ≤ 2 * ‖x₁ - x₂‖ := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (by linarith) (abs_norm_sub_norm_le x₁ x₂) (abs_nonneg _) (by norm_num)
      have hsqu : |‖u₁‖ ^ 2 - ‖u₂‖ ^ 2| ≤ 4 * ‖u₁ - u₂‖ := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (by linarith) (abs_norm_sub_norm_le u₁ u₂) (abs_nonneg _) (by norm_num)
      dsimp only [ceT5ℓ]
      rw [show ((3 / 5 : ℝ) * ‖x₁‖ ^ 2 + 12 * ‖u₁‖ ^ 2) -
          ((3 / 5 : ℝ) * ‖x₂‖ ^ 2 + 12 * ‖u₂‖ ^ 2) =
          (3 / 5 : ℝ) * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2) + 12 * (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, show |(3 / 5 : ℝ)| = 3 / 5 by norm_num,
        show |(12 : ℝ)| = 12 by norm_num]
      linarith [norm_nonneg (x₁ - x₂), norm_nonneg (u₁ - u₂), norm_nonneg (d₁ - d₂)]
    · have hx1 : ‖x₁‖ ≤ 1 := by simpa [ceT5Plant, mem_closedBall, dist_zero_right] using hx₁
      have hx2 : ‖x₂‖ ≤ 1 := by simpa [ceT5Plant, mem_closedBall, dist_zero_right] using hx₂
      dsimp only [ceT5ψ]
      rw [show 3 * ‖x₁‖ ^ 2 - 3 * ‖x₂‖ ^ 2 = 3 * (‖x₁‖ + ‖x₂‖) * (‖x₁‖ - ‖x₂‖) by ring, abs_mul,
        abs_of_nonneg (by positivity)]
      exact (mul_le_mul (show 3 * (‖x₁‖ + ‖x₂‖) ≤ 6 by linarith) (abs_norm_sub_norm_le x₁ x₂)
        (abs_nonneg _) (by norm_num)).trans (by linarith [norm_nonneg (d₁ - d₂)])
  have hb : BasicStabilityAssumptions ceT5P ceT5Plant ceT5ℓ ceT5ψ ceT5Xf 0 1 1 :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, zero_lt_one, le_rfl,
      ⟨1, 48, 6, zero_lt_one, by norm_num, by norm_num, hL_lip.1, hL_lip.2.1, hL_lip.2.2⟩,
      isCompact_closedBall 0 1, interior_maximal ball_subset_closedBall isOpen_ball
        (mem_ball_self zero_lt_one),
      isCompact_closedBall 0 2, interior_maximal ball_subset_closedBall isOpen_ball
        (mem_ball_self (by norm_num)),
      fun _ ↦ zero_le_one, by simp [ceT5P, ceT5Tree], ⟨⟨0, rfl⟩, by simp [ceT5Plant]⟩,
      fun N hN ↦ by
        rw [(by have := (mem_admissibleHorizons_iff 1 1 N).mp hN; omega : N = 1)]
        exact ⟨hb_branch⟩⟩
  have hrf : RecursiveFeasibilityAssumption ceT5P ceT5Plant 1 1 (fun _ _ _ ↦ 1) ceT5Xf :=
    ⟨Subset.rfl, by simp [ceT5Xf], fun x hx ↦ (mem_feasibleHorizons_iff ceT5P 1 1 x 1).mpr
      ⟨(mem_admissibleHorizons_iff 1 1 1).mpr ⟨le_rfl, le_rfl⟩, _, _, (hfeas_one x hx).1⟩,
    fun x hx N_k hNk _ ↦ by
      have hN1 : N_k = 1 := by
        have ha := (mem_admissibleHorizons_iff 1 1 N_k).mp
          ((mem_feasibleHorizons_iff ceT5P 1 1 x N_k).mp hNk).1
        omega
      subst hN1
      have hx1 : ‖x‖ ≤ 1 := by simpa [ceT5Xf, mem_closedBall, dist_zero_right] using hx
      have hfb : adaptiveFeedback ceT5P 1 x = κ_f x :=
        (hb_branch.adaptiveFeedback_ms_eq hx ⟨_, _, (hfeas_one x hx).1⟩).trans
          (by ext k; fin_cases k; dsimp [hb_branch, wStar, κ_f]; simp)
      dsimp only [ceT5Plant]; rw [hfb]
      simpa [ceT5Xf, mem_closedBall, dist_zero_right, hstep_norm] using by linarith,
    fun x hx N_k hNk r ↦ by
      have hN1 : N_k = 1 := by
        have ha := (mem_admissibleHorizons_iff 1 1 N_k).mp
          ((mem_feasibleHorizons_iff ceT5P 1 1 x N_k).mp hNk).1
        omega
      subst hN1
      have hx1 : ‖x‖ ≤ 1 := by simpa [ceT5Xf, mem_closedBall, dist_zero_right] using hx
      have hfb : adaptiveFeedback ceT5P 1 x = κ_f x :=
        (hb_branch.adaptiveFeedback_ms_eq hx ⟨_, _, (hfeas_one x hx).1⟩).trans
          (by ext k; fin_cases k; dsimp [hb_branch, wStar, κ_f]; simp)
      have hxn : ceT5Plant.dynamics x (adaptiveFeedback ceT5P 1 x)
          (ceT5Tree.disturbanceParam r) ∈ ceT5Xf := by
        dsimp only [ceT5Plant]; rw [hfb]
        simpa [ceT5Xf, mem_closedBall, dist_zero_right, hstep_norm] using by linarith
      exact (mem_feasibleHorizons_iff ceT5P 1 1 _ 1).mpr
        ⟨(mem_admissibleHorizons_iff 1 1 1).mpr ⟨le_rfl, le_rfl⟩, _, _, (hfeas_one _ hxn).1⟩⟩
  have hl3_all : ∀ x ∈ ceT5Xf, ∀ N : ℕ, 1 ≤ N →
      nominalLQRCost ceT5Plant ceT5ℓ ceT5ψ 0 κ_f N x = ceT5ψ x 0 ∧
      adaptiveValue (ceT5P.nominalEquivalent 0) N x = ceT5ψ x 0 := by
    intro x hx N hN
    have hlqr_eq : nominalLQRCost ceT5Plant ceT5ℓ ceT5ψ 0 κ_f N x = ceT5ψ x 0 := by
      rw [nominalLQRCost_def, ceT5_chain_id _ _ (fun i _ ↦ nominalLQRState_succ _ _ _ _ i),
        nominalLQRState_zero, Finset.sum_eq_zero fun i _ ↦ by
          have h0 : κ_f (nominalLQRState ceT5Plant 0 κ_f x i) +
              (1 / 5 : ℝ) • nominalLQRState ceT5Plant 0 κ_f x i = 0 := by dsimp [κ_f]; module
          rw [h0, norm_zero, zero_pow two_ne_zero]]
      simp [ceT5ψ]
    refine ⟨hlqr_eq, ?_⟩
    have hval_le : adaptiveValue (ceT5P.nominalEquivalent 0) N x ≤
        nominalLQRCost ceT5Plant ceT5ℓ ceT5ψ 0 κ_f N x :=
      (effect_of_linearization_on_costs_with_terminalBound (r_nom := (0 : Fin 1))
        hb.plant_eq hb.stageCost_eq hb.terminalCost_eq hb.terminalSet_eq hb.weight_nonneg
        hb.weight_sum_eq_one rfl hb.nominal_mem.2 hs ht hx hN).2.1
    have hval_ge : ceT5ψ x 0 ≤ adaptiveValue (ceT5P.nominalEquivalent 0) N x := by
      rw [adaptiveValue_nominalEquivalent_eq_nominalValue ceT5P ceT5Plant ceT5ℓ ceT5ψ ceT5Xf 0 N x
        hb.plant_eq hb.stageCost_eq hb.terminalCost_eq hb.terminalSet_eq hb.weight_nonneg
        hb.weight_sum_eq_one hb.nominal_mem.1 ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ by
          subst hv; simp only [nominalObjective_def, standardNominalProblem_terminalCost,
            standardNominalProblem_stageCost]
          exact add_nonneg (by dsimp [ceT5ψ]; positivity)
            (Finset.sum_nonneg fun _ _ ↦ by dsimp [ceT5ℓ]; positivity)⟩]
      let z_lqr := nominalLQRState ceT5Plant 0 κ_f x
      have hz_xf : ∀ i, z_lqr i ∈ ceT5Xf := fun i ↦ by
        induction i with
        | zero => simpa [z_lqr] using hx
        | succ k ih =>
          dsimp only [z_lqr]; rw [nominalLQRState_succ]; exact ht.step_mem_terminal _ ih 0
      have hf_lqr : IsNominalFeasible (standardNominalProblem ceT5Plant ceT5ℓ ceT5ψ ceT5Xf N 0) x
          z_lqr (fun i ↦ κ_f (z_lqr i)) :=
        (isNominalFeasible_iff _ _ _ _).mpr <| by
          simp only [standardNominalProblem_horizon, standardNominalProblem_plant,
            standardNominalProblem_terminalSet, standardNominalProblem_nominalDisturbance]
          exact ⟨hN, nominalLQRState_zero _ _ _ _, fun i _ ↦ nominalLQRState_succ _ _ _ _ i,
            fun i _ ↦ hz_xf i, fun i _ ↦ ht.terminalFeedback_mem _ (hz_xf i), hb.nominal_mem.2,
            hz_xf N⟩
      exact le_nominalValue ⟨z_lqr, _, hf_lqr⟩ fun z ν hf ↦ by
        have p := (isNominalFeasible_iff _ _ _ _).mp hf
        simp only [standardNominalProblem_horizon, standardNominalProblem_plant,
          standardNominalProblem_terminalSet, standardNominalProblem_nominalDisturbance] at p
        rw [nominalObjective_def]; simp only [standardNominalProblem_horizon,
          standardNominalProblem_terminalCost, standardNominalProblem_stageCost,
          standardNominalProblem_nominalDisturbance]
        rw [ceT5_chain_id z ν (fun i hi ↦ p.2.2.1 i hi), p.2.1]
        dsimp only [ceT5ψ]
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, ‖ν i + (1 / 5 : ℝ) • z i‖ ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        linarith
    exact le_antisymm (by rw [← hlqr_eq]; exact hval_le) hval_ge
  have hnorm_z1 : ∀ {x_k : Euc 1} {z₀ ν₀ : ℕ → Euc 1},
      IsNominalOptimal (standardNominalProblem ceT5Plant ceT5ℓ ceT5ψ ceT5Xf 1 0) x_k z₀ ν₀ →
      ‖z₀ 1‖ = (4 / 5 : ℝ) * ‖x_k‖ := by
    intro x_k z₀ ν₀ ho
    obtain ⟨hf₀, hobj₀⟩ := (isNominalOptimal_iff _ _ _ _).mp ho
    have p := (isNominalFeasible_iff _ _ _ _).mp hf₀
    simp only [standardNominalProblem_horizon, standardNominalProblem_plant,
      standardNominalProblem_terminalSet, standardNominalProblem_nominalDisturbance] at p
    have hval1 : nominalValue (standardNominalProblem ceT5Plant ceT5ℓ ceT5ψ ceT5Xf 1 0) x_k ≤
        3 * ‖x_k‖ ^ 2 := by
      have hfeas_x : x_k ∈ ceT5Xf := p.2.1 ▸ p.2.2.2.1 0 (Nat.zero_le 1)
      have heq := (hl3_all x_k hfeas_x 1 le_rfl).2
      rw [adaptiveValue_nominalEquivalent_eq_nominalValue ceT5P ceT5Plant ceT5ℓ ceT5ψ ceT5Xf 0 1 x_k
        hb.plant_eq hb.stageCost_eq hb.terminalCost_eq hb.terminalSet_eq hb.weight_nonneg
        hb.weight_sum_eq_one hb.nominal_mem.1 ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ by
          subst hv; simp only [nominalObjective_def, standardNominalProblem_terminalCost,
            standardNominalProblem_stageCost]
          exact add_nonneg (by dsimp [ceT5ψ]; positivity)
            (Finset.sum_nonneg fun _ _ ↦ by dsimp [ceT5ℓ]; positivity)⟩] at heq
      exact heq.le
    rw [← hobj₀, nominalObjective_def] at hval1
    simp only [standardNominalProblem_horizon, standardNominalProblem_terminalCost,
      standardNominalProblem_stageCost, standardNominalProblem_nominalDisturbance,
      Finset.sum_range_one] at hval1
    have hz1' : z₀ 1 = x_k + ν₀ 0 := by
      have hd := p.2.2.1 0 zero_lt_one; rw [p.2.1] at hd; exact hd
    rw [p.2.1, hz1', add_comm (ceT5ψ _ _), ceT5_hjb_id] at hval1
    have hν0 : ν₀ 0 + (1 / 5 : ℝ) • x_k = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have hz1 : z₀ 1 = (4 / 5 : ℝ) • x_k := by
      rw [hz1', add_eq_zero_iff_eq_neg.mp hν0]; module
    rw [hz1, norm_smul, Real.norm_eq_abs, show |(4 / 5 : ℝ)| = 4 / 5 by norm_num]
  have hnl : NominalNonlinearEffectsAssumption ceT5P ceT5Plant ceT5ℓ ceT5ψ ceT5Xf 0 1 1
      (fun _ _ _ ↦ 1) ceT5Xf α_p α_nv α_nv α_3 :=
    ⟨(ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
      by
        intro x_k _ N_k hNk z₀ ν₀ ho _ _
        have hN1 : N_k = 1 := by
          have ha := (mem_admissibleHorizons_iff 1 1 N_k).mp
            ((mem_feasibleHorizons_iff ceT5P 1 1 x_k N_k).mp hNk).1
          omega
        subst hN1
        rw [hnorm_z1 ho]
        dsimp only [α_nv, α_p, α_3]
        rw [mul_pow]; norm_num
        linarith [sq_nonneg ‖x_k‖],
      fun _ _ N_k hNk _ _ _ _ hlt ↦ by
        have ha := (mem_admissibleHorizons_iff 1 1 N_k).mp
          ((mem_feasibleHorizons_iff ceT5P 1 1 _ N_k).mp hNk).1
        omega⟩
  have hnv_k : IsClassKInf α_nv := (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num)
  have hl3_n : ∀ x ∈ ceT5Xf, ∀ N ∈ admissibleHorizons 1 1,
      |nominalLQRCost ceT5Plant ceT5ℓ ceT5ψ 0 κ_f N x - ceT5ψ x 0| ≤ α_nv ‖x‖ := fun x hx N hN ↦ by
    rw [(hl3_all x hx N ((mem_admissibleHorizons_iff 1 1 N).mp hN).1).1, sub_self, abs_zero]
    exact hnv_k.isClassK.nonneg (norm_nonneg _)
  have hl3_v : ∀ x ∈ ceT5Xf, ∀ N ∈ admissibleHorizons 1 1,
      |ceT5ψ x 0 - adaptiveValue (ceT5P.nominalEquivalent 0) N x| ≤ α_nv ‖x‖ := fun x hx N hN ↦ by
    rw [(hl3_all x hx N ((mem_admissibleHorizons_iff 1 1 N).mp hN).1).2, sub_self, abs_zero]
    exact hnv_k.isClassK.nonneg (norm_nonneg _)
  have hcn : ∃ c_nom : Fin 1, ∀ i < 1, ceT5P.tree.scenarioDisturbance c_nom i = 0 :=
    ⟨0, fun _ _ ↦ rfl⟩
  have hstab := isISpSLyapunovFun_and_isRegionalISpS_of_stateHorizonPolicy (r_nom := (0 : Fin 1))
    hb rfl hcn hs ht hnv_k hnv_k hl3_n hl3_v hrf hnl Subset.rfl fun x hx ↦
    hrf.init_feasible x hx
  refine ⟨ceT5P, ceT5Plant, ceT5ℓ, ceT5ψ, ceT5Xf, ceT5Xf, 0, κ_s, κ_f, α_p, α_q, α_qψ, α_qψ,
    α_nv, α_nv, α_3, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hb, hs, ht, hrf,
    hnv_k, hnv_k, fun x hx N hN ↦ ⟨by
      rw [(hl3_all x hx N hN).1, sub_self, abs_zero]; exact hnv_k.isClassK.nonneg (norm_nonneg _),
      by
        rw [(hl3_all x hx N hN).2, sub_self, abs_zero]
        exact hnv_k.isClassK.nonneg (norm_nonneg _)⟩,
    hnl, hstab.1, hstab.2, ?_⟩
  intro α_3' hbad
  have hx1_mem : vec1 1 ∈ ceT5Xf := by simp [ceT5Xf, mem_closedBall, dist_zero_right, norm_vec1]
  have hopt1 : IsNominalOptimal (standardNominalProblem ceT5Plant ceT5ℓ ceT5ψ ceT5Xf 1 0) (vec1 1)
      (fun i ↦ if i = 0 then vec1 1 else vec1 (4 / 5)) (fun _ ↦ vec1 (-1 / 5)) :=
    isNominalOptimal_of_le ((isNominalFeasible_iff _ _ _ _).mpr <| by
      simp only [standardNominalProblem_horizon, standardNominalProblem_plant,
        standardNominalProblem_terminalSet, standardNominalProblem_nominalDisturbance]
      refine ⟨zero_lt_one, rfl, fun i hi ↦ ?_, fun i _ ↦ ?_, fun _ _ ↦ ?_, by simp [ceT5Plant],
        by simp [ceT5Xf, mem_closedBall, dist_zero_right, norm_vec1]; norm_num⟩
      · have hi0 : i = 0 := by omega
        subst hi0; ext k; fin_cases k; simp [ceT5Plant]; ring
      · rcases eq_or_ne i 0 with rfl | hi0
        · exact hx1_mem
        · simp [ceT5Plant, hi0, mem_closedBall, dist_zero_right, norm_vec1]; norm_num
      · simp [ceT5Plant, mem_closedBall, dist_zero_right, norm_vec1]; norm_num)
      fun z ν hf ↦ by
        have p := (isNominalFeasible_iff _ _ _ _).mp hf
        simp only [standardNominalProblem_horizon, standardNominalProblem_plant,
          standardNominalProblem_terminalSet, standardNominalProblem_nominalDisturbance] at p
        rw [nominalObjective_def, nominalObjective_def]
        simp only [standardNominalProblem_horizon, standardNominalProblem_terminalCost,
          standardNominalProblem_stageCost, standardNominalProblem_nominalDisturbance,
          Finset.sum_range_one]
        have h1 : vec1 1 + vec1 (-1 / 5) = vec1 (4 / 5) := by ext k; fin_cases k; simp; ring
        have hz1 : z 1 = vec1 1 + ν 0 := by
          have hd := p.2.2.1 0 zero_lt_one; rw [p.2.1] at hd; exact hd
        simp only [↓reduceIte, one_ne_zero]
        rw [p.2.1, hz1, ← h1, add_comm (ceT5ψ _ _), ceT5_hjb_id, add_comm (ceT5ψ _ _),
          ceT5_hjb_id]
        have h0 : vec1 (-1 / 5) + (1 / 5 : ℝ) • vec1 1 = 0 := by ext k; fin_cases k; simp; ring
        rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
        linarith [sq_nonneg ‖ν 0 + (1 / 5 : ℝ) • vec1 1‖]
  have hnb := hbad.nondec_bound (vec1 1) hx1_mem 1 (hrf.init_feasible (vec1 1) hx1_mem)
    _ _ hopt1 0 le_rfl
  simp only [one_ne_zero, ↓reduceIte, norm_vec1, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5),
    abs_one] at hnb
  have hα_nn : 0 ≤ α_3' 1 := hbad.isClassKInf_3.isClassK.nonneg zero_le_one
  dsimp only [α_qψ, α_p] at hnb
  linarith

/-- **Counterexample 3 (Lemma 1–2 necessity of `1 < q_r`)**: on a smooth 1D plant
`f(z, u, d) = (1/2) z + u + 2 z₀^2`, `X = closedBall 0 1`, `K = 0`, `σBar = 1/2`, `lamMinW = 1`,
`lamMaxW = 1`, `εLQ = 1/4`, `M = 2`, the nonlinear residual satisfies `‖ϕ(z, -K z, 0)‖ ≤ M ‖z‖^q`
on `X` for both `q = 1` and `q = 1/2`, yet `terminalRadius ... q` fails positive invariance of
`closedBall 0 (terminalRadius ... q)` in both cases (totalized `1 / 0 = 0` gives `R(1) = 1`
mapping `1 ↦ 5/2`, and `1 / (1/2 - 1) = -2` gives `R(1/2) > 64` outside `X` and non-invariant). -/
theorem exists_lemma1_q_le_one_terminalRadius_counterexample :
    ∃ (f : Euc 1 → Euc 1 → Euc 1 → Euc 1) (X : Set (Euc 1)) (K : Matrix (Fin 1) (Fin 1) ℝ)
      (d : Euc 1) (σBar lamMinW lamMaxW εLQ M : ℝ),
      0 ≤ σBar ∧ σBar < 1 ∧ 0 < εLQ ∧ εLQ < lamMinW ∧ lamMinW ≤ lamMaxW ∧ 0 < M ∧
      (∀ v : Euc 1, ‖(closedLoopMatrix f d K).toEuclideanLin v‖ ≤ σBar * ‖v‖) ∧
      (∀ q ∈ ({(1 : ℝ), 1 / 2} : Set ℝ),
        let R := terminalRadius σBar lamMinW lamMaxW εLQ M q
        0 < R ∧
        (∀ z ∈ X, ‖nonlinearResidual f z (terminalFeedbackLaw K z) d‖ ≤ M * ‖z‖ ^ q) ∧
        ¬ IsPositiveInvariantSet (fun x ↦ f x (terminalFeedbackLaw K x) d) X (closedBall 0 R) ∧
        (∃ x ∈ closedBall 0 R, f x (terminalFeedbackLaw K x) d ∉ closedBall 0 R)) := by
  let f : Euc 1 → Euc 1 → Euc 1 → Euc 1 := fun x u _ ↦ (1 / 2 : ℝ) • x + u + vec1 (2 * x 0 ^ 2)
  let X : Set (Euc 1) := closedBall 0 1
  let K : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hlin_x : fderiv ℝ (fun z ↦ f z 0 0) 0 =
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 1) := by
    have hf_eq : (fun z : Euc 1 ↦ f z 0 0) =
        fun z ↦ (1 / 2 : ℝ) • z + (2 * z 0 ^ 2) • vec1 1 := funext fun z ↦ by
      ext i; fin_cases i; simp [f]
    have hd1 : HasFDerivAt (fun z : Euc 1 ↦ (1 / 2 : ℝ) • z)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 1)) 0 :=
      (ContinuousLinearMap.id ℝ (Euc 1)).hasFDerivAt.const_smul (1 / 2 : ℝ)
    have hd2_scalar : HasFDerivAt (fun z : Euc 1 ↦ 2 * z 0 ^ 2) (0 : Euc 1 →L[ℝ] ℝ) 0 :=
      (((proj1.hasFDerivAt (x := (0 : Euc 1))).pow 2).const_mul (2 : ℝ)).congr_fderiv
        (by ext v; simp)
    have hd2 : HasFDerivAt (fun z : Euc 1 ↦ (2 * z 0 ^ 2) • vec1 1)
        (0 : Euc 1 →L[ℝ] Euc 1) 0 :=
      (hd2_scalar.smul_const (vec1 1)).congr_fderiv (by ext v; simp)
    rw [hf_eq]
    exact ((hd1.add hd2).congr_fderiv (by ext v; simp)).fderiv
  have hlin_u : fderiv ℝ (fun u : Euc 1 ↦ f 0 u 0) 0 = ContinuousLinearMap.id ℝ (Euc 1) := by
    have hf_eq : (fun u : Euc 1 ↦ f 0 u 0) = id := funext fun u ↦ by
      ext i; fin_cases i; simp [f]
    rw [hf_eq]; exact hasFDerivAt_id (0 : Euc 1) |>.fderiv
  have hAK_apply : ∀ v : Euc 1, (closedLoopMatrix f 0 K).toEuclideanLin v = (1 / 2 : ℝ) • v :=
    fun v ↦ by
      dsimp only [K]
      rw [closedLoopMatrix_def, Matrix.mul_zero, sub_zero, toEuclideanLin_linearizedStateMatrix,
        hlin_x]
      rfl
  have hres_apply : ∀ z : Euc 1,
      nonlinearResidual f z (terminalFeedbackLaw K z) 0 = vec1 (2 * z 0 ^ 2) := fun z ↦ by
    have htf : terminalFeedbackLaw K z = 0 := by ext i; simp [K]
    rw [nonlinearResidual_def, htf, toEuclideanLin_linearizedStateMatrix,
      toEuclideanLin_linearizedInputMatrix, hlin_x, hlin_u]
    ext i; fin_cases i; simp [f]
  let Λ : ℝ := terminalLambda 1 (1 / 2)
  have hΛ : Λ = 4 := by dsimp [Λ]; rw [terminalLambda_def]; norm_num
  let base : ℝ :=
    (-(1 / 2 : ℝ) * Λ + √(((1 / 2 : ℝ) * Λ) ^ 2 + ((1 : ℝ) - 1 / 4) * Λ)) / (Λ * 2)
  have hbase_eq : base = (-2 + √7) / 8 := by dsimp [base]; rw [hΛ]; norm_num
  have hsqrt7 : 2 < √7 ∧ √7 < 3 := by
    refine ⟨?_, ?_⟩
    · rw [show (2 : ℝ) = √(2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · rw [show (3 : ℝ) = √(3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hbase_bd : 0 < base ∧ base < 1 / 8 := by
    rw [hbase_eq]; constructor <;> linarith [hsqrt7.1, hsqrt7.2]
  have hf_zero : ∀ x : Euc 1, f x (terminalFeedbackLaw K x) 0 =
      (1 / 2 : ℝ) • x + vec1 (2 * x 0 ^ 2) := fun x ↦ by
    have htf : terminalFeedbackLaw K x = 0 := by ext i; simp [K]
    rw [htf]; dsimp [f]; rw [add_zero]
  refine ⟨f, X, K, 0, 1 / 2, 1, 1, 1 / 4, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    le_rfl, by norm_num, fun v ↦ by
      rw [hAK_apply, norm_smul, Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num], ?_⟩
  intro q hq
  rcases hq with rfl | rfl
  · have hR1 : terminalRadius (1 / 2) 1 1 (1 / 4) 2 1 = 1 := by
      rw [terminalRadius_def]; simp
    refine ⟨by rw [hR1]; norm_num, fun z hz ↦ ?_, fun hinv ↦ ?_, vec1 1, ?_, ?_⟩
    · have hz1 : |z 0| ≤ 1 := by simpa [X, mem_closedBall, dist_zero_right, norm_euc1] using hz
      rw [hres_apply, norm_vec1, norm_euc1, Real.rpow_one, abs_mul, abs_sq,
        show |(2 : ℝ)| = 2 by norm_num, ← sq_abs (z 0)]
      nlinarith [abs_nonneg (z 0)]
    · have hv1 : vec1 1 ∈ closedBall 0 (terminalRadius (1 / 2) 1 1 (1 / 4) 2 1) := by
        rw [hR1]; simp [mem_closedBall, dist_zero_right, norm_vec1]
      have hstep := (isPositiveInvariantSet_iff.mp hinv).2 (vec1 1) hv1
      rw [hf_zero, hR1] at hstep
      have hn : ‖(1 / 2 : ℝ) • vec1 1 + vec1 (2 * vec1 1 0 ^ 2)‖ ≤ 1 := by
        simpa [mem_closedBall, dist_zero_right] using hstep
      rw [norm_euc1] at hn; simp at hn; norm_num at hn
    · rw [hR1]; simp [mem_closedBall, dist_zero_right, norm_vec1]
    · rw [hR1, hf_zero, mem_closedBall, dist_zero_right, norm_euc1]; simp; norm_num
  · have hR_eq : terminalRadius (1 / 2) 1 1 (1 / 4) 2 (1 / 2) = (base ^ 2)⁻¹ := by
      rw [terminalRadius_def]
      change base ^ (1 / (1 / 2 - 1 : ℝ)) = _
      rw [show (1 / (1 / 2 - 1 : ℝ)) = (-2 : ℝ) by norm_num, Real.rpow_neg hbase_bd.1.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hR_gt : 64 < terminalRadius (1 / 2) 1 1 (1 / 4) 2 (1 / 2) := by
      rw [hR_eq]
      have hsq : base ^ 2 < 1 / 64 := by nlinarith [hbase_bd.1, hbase_bd.2]
      exact (show (64 : ℝ) = (1 / 64 : ℝ)⁻¹ by norm_num) ▸
        inv_strictAnti₀ (sq_pos_of_pos hbase_bd.1) hsq
    refine ⟨by linarith, fun z hz ↦ ?_, fun hinv ↦ ?_,
      vec1 (terminalRadius (1 / 2) 1 1 (1 / 4) 2 (1 / 2)), ?_, ?_⟩
    · have hz1 : |z 0| ≤ 1 := by simpa [X, mem_closedBall, dist_zero_right, norm_euc1] using hz
      rw [hres_apply, norm_vec1, norm_euc1, abs_mul, abs_sq, show |(2 : ℝ)| = 2 by norm_num]
      rcases eq_or_lt_of_le (abs_nonneg (z 0)) with h0 | hpos
      · have hz0 : z 0 = 0 := abs_eq_zero.mp h0.symm; simp [hz0]
      · have hrpow : |z 0| ^ (2 : ℝ) ≤ |z 0| ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hpos hz1 (by norm_num)
        rw [Real.rpow_two, sq_abs] at hrpow; linarith
    · have hv2 : vec1 2 ∈ closedBall 0 (terminalRadius (1 / 2) 1 1 (1 / 4) 2 (1 / 2)) := by
        simp only [mem_closedBall, dist_zero_right, norm_vec1,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hsub := (isPositiveInvariantSet_iff.mp hinv).1 hv2
      simp only [X, mem_closedBall, dist_zero_right, norm_vec1] at hsub; norm_num at hsub
    · simp only [mem_closedBall, dist_zero_right, norm_vec1, abs_of_pos (by linarith : 0 <
        terminalRadius (1 / 2) 1 1 (1 / 4) 2 (1 / 2)), le_rfl]
    · set R := terminalRadius (1 / 2) 1 1 (1 / 4) 2 (1 / 2)
      rw [hf_zero, mem_closedBall, dist_zero_right, norm_euc1]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec1_zero, not_le]
      rw [abs_of_pos (by positivity)]
      nlinarith

end StabilityCounterexamples

end Papers.arxiv_2305_19448
