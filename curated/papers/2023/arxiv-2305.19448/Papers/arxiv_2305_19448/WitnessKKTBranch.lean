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
public import Papers.arxiv_2305_19448.RecursiveFeasibility
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Hull
/-!
# Witness Plant and Parametric KKT Branch for `N = 1`
Defines the concrete 2D nonlinear multi-stage MPC witness problem (`witPlant`, `witTree`,
`witProb`), proves its quadratic optimality characterization (`wit_quad_opt_char`), and constructs
the parametric KKT NLP branch `witHorizonNLPBranch1` (`N = 1`) satisfying `HorizonNLPBranch` under
Assumption 4C (LICQ, strict complementarity, and SSOSC).
-/
public section
open Filter Metric Set Dynamics Optimization ODE Matrix
open scoped Topology BigOperators Matrix InnerProductSpace
namespace Papers.arxiv_2305_19448
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
section SharedWitnessDefs
/-- Two-dimensional Euclidean vector builder. -/
@[expose] noncomputable def mk2 (a b : ℝ) : Euc 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]
lemma mk2_def (a b : ℝ) : mk2 a b = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b] := rfl
@[simp] lemma mk2_zero (a b : ℝ) : mk2 a b 0 = a := by rfl
@[simp] lemma mk2_one (a b : ℝ) : mk2 a b 1 = b := by rfl
lemma mk2_apply (a b : ℝ) (i : Fin 2) : mk2 a b i = if i.1 = 0 then a else b := by
  fin_cases i <;> rfl
private lemma norm_sq_euc2 (v : Euc 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp
lemma abs_coord_le_norm_euc2 (v : Euc 2) : |v 0| ≤ ‖v‖ ∧ |v 1| ≤ ‖v‖ := by
  have := norm_sq_euc2 v
  exact ⟨by nlinarith [sq_abs (v 0), sq_nonneg (v 1), norm_nonneg v],
    by nlinarith [sq_abs (v 1), sq_nonneg (v 0), norm_nonneg v]⟩
/-- Nonlinear scalar first-coordinate transition for the 2D witness plant. -/
@[expose] noncomputable def witG0 (x d : Euc 2) : ℝ :=
  (1 / 4 : ℝ) * x 0 + (1 / 8 : ℝ) * x 0 ^ 2 + (1 / 16 : ℝ) * d 0 * x 0
lemma witG0_def (x d : Euc 2) :
    witG0 x d = (1 / 4 : ℝ) * x 0 + (1 / 8 : ℝ) * x 0 ^ 2 + (1 / 16 : ℝ) * d 0 * x 0 := rfl
/-- Discrete-time 2D nonlinear witness dynamics. -/
@[expose] noncomputable def witDyn (x u d : Euc 2) : Euc 2 :=
  mk2 (witG0 x d) ((1 / 4 : ℝ) * (x 1 + u 1))
lemma witDyn_def (x u d : Euc 2) :
    witDyn x u d = mk2 (witG0 x d) ((1 / 4 : ℝ) * (x 1 + u 1)) := rfl
/-- Linear terminal and optimal witness state feedback law $\kappa_f(x) = (0, -x_1)$. -/
@[expose] noncomputable def witKf (x : Euc 2) : Euc 2 := mk2 0 (-x 1)
lemma witKf_def (x : Euc 2) : witKf x = mk2 0 (-x 1) := rfl
/-- Stage cost for the 2D witness problem. -/
@[expose] noncomputable def witStage (x u d : Euc 2) : ℝ :=
  2 * ‖x‖ ^ 2 - 2 * witG0 x d ^ 2 + ‖u - witKf x‖ ^ 2
lemma witStage_def (x u d : Euc 2) :
    witStage x u d = 2 * ‖x‖ ^ 2 - 2 * witG0 x d ^ 2 + ‖u - witKf x‖ ^ 2 := rfl
/-- Terminal cost for the 2D witness problem. -/
@[expose] noncomputable def witTerm (x _ : Euc 2) : ℝ := 2 * ‖x‖ ^ 2
lemma witTerm_def (x d : Euc 2) : witTerm x d = 2 * ‖x‖ ^ 2 := rfl
/-- Binary disturbance parameter realization $d^0 = (0, 0)$, $d^1 = (1, 0)$. -/
@[expose] noncomputable def witDParam (r : Fin 2) : Euc 2 := if r = 0 then 0 else mk2 1 0
lemma witDParam_def (r : Fin 2) : witDParam r = if r = 0 then 0 else mk2 1 0 := rfl
/-- Concrete 2D witness uncertain plant with ball state, input, and disturbance sets. -/
@[expose] noncomputable def witPlant : UncertainPlant 2 2 2 :=
  ⟨witDyn, closedBall 0 1, closedBall 0 2, closedBall 0 1⟩
lemma witPlant_def : witPlant = ⟨witDyn, closedBall 0 1, closedBall 0 2, closedBall 0 1⟩ := rfl
/-- Fully branched two-stage scenario tree over `Fin 2 → Fin 2` for the witness problem. -/
@[expose] noncomputable def witTree : ScenarioTree (Fin 2 → Fin 2) (Fin 2) 2 :=
  fullyBranchedScenarioTree (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) witDParam 2 0
lemma witTree_def :
    witTree = fullyBranchedScenarioTree (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) witDParam 2 0 := rfl
/-- Multi-stage MPC problem instance for the 2D witness plant. -/
@[expose] noncomputable def witProb : MultiStageMPCProblem (Fin 2 → Fin 2) (Fin 2) 2 2 2 :=
  MultiStageMPCProblem.ofPlant witPlant witStage witTerm (fun _ ↦ closedBall 0 (1 / 2)) witTree 2
lemma witProb_def : witProb =
    MultiStageMPCProblem.ofPlant witPlant witStage witTerm (fun _ ↦ closedBall 0 (1 / 2))
      witTree 2 := rfl
/-- Exact one-step HJB identity `witStage x u d + witTerm (witDyn x u d) d`. -/
lemma wit_hjb_identity (x u d : Euc 2) : witStage x u d + witTerm (witDyn x u d) d =
    2 * ‖x‖ ^ 2 + u 0 ^ 2 + (9 / 8 : ℝ) * (u 1 + x 1) ^ 2 := by
  have h1 : ‖witDyn x u d‖ ^ 2 = witG0 x d ^ 2 + ((1 / 4 : ℝ) * (x 1 + u 1)) ^ 2 := by
    rw [norm_sq_euc2]; simp [witDyn]
  have h2 : ‖u - witKf x‖ ^ 2 = u 0 ^ 2 + (u 1 + x 1) ^ 2 := by
    rw [norm_sq_euc2]; simp [witKf, sub_eq_add_neg]
  dsimp only [witStage, witTerm]; rw [h1, h2]; ring
lemma witG0_abs_le_of_coord {x d : Euc 2} (hx0 : |x 0| ≤ 1) (hd0 : |d 0| ≤ 1) :
    |witG0 x d| ≤ (7 / 16 : ℝ) * |x 0| := by
  have hf : |(1 / 4 : ℝ) + (1 / 8) * x 0 + (1 / 16) * d 0| ≤ 7 / 16 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp hx0, abs_le.mp hd0]
  rw [show witG0 x d = ((1 / 4 : ℝ) + (1 / 8) * x 0 + (1 / 16) * d 0) * x 0 by
    dsimp [witG0]; ring, abs_mul]
  exact mul_le_mul hf le_rfl (abs_nonneg _) (by norm_num)
/-- Contraction bound `|witG0 x d| ≤ (1 / 2) * ‖x‖` on the unit ball. -/
lemma witG0_abs_le {x d : Euc 2} (hx : ‖x‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    |witG0 x d| ≤ (1 / 2 : ℝ) * ‖x‖ := by
  have hx0 := (abs_coord_le_norm_euc2 x).1; have hd0 := (abs_coord_le_norm_euc2 d).1
  exact (witG0_abs_le_of_coord (hx0.trans hx) (hd0.trans hd)).trans
    (by nlinarith [abs_nonneg (x 0), norm_nonneg x])
/-- Closed-loop one-step norm contraction under `witKf`. -/
lemma wit_step_contract {x d : Euc 2} (hx : ‖x‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖witDyn x (witKf x) d‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
  have hsq : ‖witDyn x (witKf x) d‖ ^ 2 = |witG0 x d| ^ 2 := by
    rw [norm_sq_euc2, sq_abs]; simp [witDyn, witKf]
  have hg := witG0_abs_le hx hd
  nlinarith [norm_nonneg (witDyn x (witKf x) d), abs_nonneg (witG0 x d)]
/-- Membership `witKf x ∈ closedBall 0 2` on the unit ball. -/
lemma wit_kf_mem_U {x : Euc 2} (hx : ‖x‖ ≤ 1) : witKf x ∈ closedBall (0 : Euc 2) 2 := by
  have hsq : ‖witKf x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_euc2, norm_sq_euc2]; change (0 : ℝ) ^ 2 + (-x 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2
    nlinarith [sq_nonneg (x 0)]
  rw [mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg (witKf x), norm_nonneg x]
/-- Scenario weights sum to `1`. -/
lemma wit_tree_sum : ∑ c : Fin 2 → Fin 2, witTree.weight c = 1 := by
  have hc : ∀ c : Fin 2 → Fin 2, witTree.weight c = (1 / 4 : ℝ) := fun c ↦ by
    simp [witTree]; norm_num
  simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; norm_num
/-- Unit-ball norm bound on parameter realizations `witDParam`. -/
lemma wit_dParam_norm (r : Fin 2) : ‖witDParam r‖ ≤ 1 := by
  have hn : ‖mk2 1 0‖ = 1 := by
    have hsq : ‖mk2 1 0‖ ^ 2 = 1 := by rw [norm_sq_euc2]; simp
    nlinarith [norm_nonneg (mk2 1 0)]
  fin_cases r <;> simp [witDParam, hn]
private lemma wit_chain_sum (N : ℕ) (z ν d_s : ℕ → Euc 2)
    (hdyn : ∀ i < N, z (i + 1) = witDyn (z i) (ν i) (d_s i)) :
    witTerm (z N) (d_s (N - 1)) + ∑ i ∈ Finset.range N, witStage (z i) (ν i) (d_s i) =
      2 * ‖z 0‖ ^ 2 + ∑ i ∈ Finset.range N, ((ν i 0) ^ 2 + (9 / 8 : ℝ) * (ν i 1 + z i 1) ^ 2) := by
  induction N with | zero => simp [witTerm] | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hl : witStage (z m) (ν m) (d_s m) + witTerm (z (m + 1)) (d_s m) =
        witTerm (z m) (d_s (m - 1)) + (ν m 0 ^ 2 + (9 / 8 : ℝ) * (ν m 1 + z m 1) ^ 2) := by
      rw [hdyn m (Nat.lt_succ_self m), wit_hjb_identity]; simp [witTerm]; ring
    have hp := ih fun i hi ↦ hdyn i (Nat.lt_succ_of_lt hi)
    simp only [Nat.add_sub_cancel]; linarith
private lemma wit_chain_opt {N : ℕ} {x : Euc 2} {z ν d_s : ℕ → Euc 2} (hz0 : z 0 = x)
    (hdyn : ∀ i < N, z (i + 1) = witDyn (z i) (ν i) (d_s i))
    (hle : witTerm (z N) (d_s (N - 1)) + ∑ i ∈ Finset.range N, witStage (z i) (ν i) (d_s i) ≤
      2 * ‖x‖ ^ 2) : ∀ i < N, ν i = witKf (z i) := fun i hi ↦ by
  rw [wit_chain_sum N z ν d_s hdyn, hz0] at hle
  have hnn : ∀ j ∈ Finset.range N, (0 : ℝ) ≤ (ν j 0) ^ 2 + (9 / 8 : ℝ) * (ν j 1 + z j 1) ^ 2 :=
    fun _ _ ↦ by positivity
  have ht0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm (by linarith) (Finset.sum_nonneg hnn)) i (Finset.mem_range.mpr hi)
  have h0sq : ν i 0 ^ 2 = 0 := by nlinarith [sq_nonneg (ν i 0), sq_nonneg (ν i 1 + z i 1)]
  have h1sq : (ν i 1 + z i 1) ^ 2 = 0 := by linarith
  ext a; fin_cases a <;> simp [witKf, sq_eq_zero_iff.mp h0sq,
    show ν i 1 = -z i 1 by linarith [sq_eq_zero_iff.mp h1sq]]
lemma wit_kf_rollout_bounds {x : Euc 2} (hx : ‖x‖ ≤ 1) (d_s : ℕ → Euc 2)
    (hd : ∀ i, ‖d_s i‖ ≤ 1) (i : ℕ) :
    ‖(Nat.rec x (fun k s ↦ witDyn s (witKf s) (d_s k)) i : Euc 2)‖ ≤ 1 ∧
      (1 ≤ i → ‖(Nat.rec x (fun k s ↦ witDyn s (witKf s) (d_s k)) i : Euc 2)‖ ≤ 1 / 2) := by
  induction i with | zero => exact ⟨hx, fun h ↦ absurd h (by omega)⟩ | succ i ih =>
    have hc : ‖witDyn (Nat.rec x (fun k s ↦ witDyn s (witKf s) (d_s k)) i)
        (witKf (Nat.rec x (fun k s ↦ witDyn s (witKf s) (d_s k)) i)) (d_s i)‖ ≤ 1 / 2 :=
      (wit_step_contract ih.1 (hd i)).trans (by linarith [ih.1])
    exact ⟨hc.trans (by norm_num), fun _ ↦ hc⟩
@[simp] lemma witProb_plant (c : Fin 2 → Fin 2) : witProb.plant c = witPlant := rfl
@[simp] lemma witProb_stageCost (c : Fin 2 → Fin 2) : witProb.stageCost c = witStage := rfl
@[simp] lemma witProb_terminalCost (c : Fin 2 → Fin 2) : witProb.terminalCost c = witTerm := rfl
@[simp] lemma witProb_terminalSet (c : Fin 2 → Fin 2) :
    witProb.terminalSet c = closedBall 0 (1 / 2) := rfl
@[simp] lemma witProb_disturbanceParam : witProb.tree.disturbanceParam = witDParam := by
  simp [witProb, witTree]
lemma witProb_weight (c : Fin 2 → Fin 2) : witProb.tree.weight c = 1 / 4 := by
  simp [witProb, witTree]; norm_num
lemma witProb_scenarioDisturbance (c : Fin 2 → Fin 2) (i : ℕ) :
    witProb.tree.scenarioDisturbance c i =
      if h : i < 2 then witDParam (c ⟨i, h⟩) else witDParam 0 := by simp [witProb, witTree]
/-- Exact quadratic optimal value, optimality, and optimal-policy characterization for `witProb`. -/
lemma wit_quad_opt_char (P₀ : MultiStageMPCProblem (Fin 2 → Fin 2) (Fin 2) 2 2 2)
    (N : ℕ) (hpl : ∀ c, P₀.plant c = witPlant) (hst : ∀ c, P₀.stageCost c = witStage)
    (htm : ∀ c, P₀.terminalCost c = witTerm) (hxf : ∀ c, P₀.terminalSet c = closedBall 0 (1 / 2))
    (hwt : P₀.tree.weight = witTree.weight) (hdp : P₀.tree.disturbanceParam = witDParam)
    (hN : 1 ≤ N) (hdist : ∀ c i, i < N → P₀.tree.scenarioDisturbance c i ∈ range witDParam ∧
      P₀.tree.scenarioDisturbance c i ∈ closedBall (0 : Euc 2) 1)
    {x : Euc 2} (hx : x ∈ closedBall (0 : Euc 2) 1) :
    (∃ z ν, IsMultiStageOptimal (P₀.withHorizon N) x z ν) ∧
      adaptiveValue P₀ N x = 2 * ‖x‖ ^ 2 ∧ adaptiveFeedback P₀ N x = witKf x ∧
      (∀ z ν, IsMultiStageFeasible (P₀.withHorizon N) x z ν →
        2 * ‖x‖ ^ 2 ≤ multiStageObjective (P₀.withHorizon N) z ν) ∧
      (∀ c₀ z ν, IsMultiStageOptimal (P₀.withHorizon N) x z ν → ν c₀ 0 = witKf x) := by
  let Qp := P₀.withHorizon N; have hQpN : 0 < Qp.horizon := hN
  let d_s : (Fin 2 → Fin 2) → ℕ → Euc 2 :=
    fun c i ↦ if i < N then P₀.tree.scenarioDisturbance c i else 0
  let zS : (Fin 2 → Fin 2) → ℕ → Euc 2 := fun c ↦ Nat.rec x fun i s ↦ witDyn s (witKf s) (d_s c i)
  let νS := fun c i ↦ witKf (zS c i)
  have hzin : ∀ c i, ‖zS c i‖ ≤ 1 ∧ (1 ≤ i → ‖zS c i‖ ≤ 1 / 2) := fun c i ↦
    wit_kf_rollout_bounds (by simpa [mem_closedBall, dist_zero_right] using hx) (d_s c)
      (fun k ↦ by
        dsimp only [d_s]; split_ifs with hk
        · simpa [mem_closedBall, dist_zero_right] using (hdist c k hk).2
        · simp) i
  have hfS : IsMultiStageFeasible Qp x zS νS := (isMultiStageFeasible_iff _ _ _ _).mpr ⟨hN,
    fun c i hi ↦ by
      simp only [Qp, MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.withHorizon_tree,
        MultiStageMPCProblem.withHorizon_horizon] at hi ⊢
      rw [hpl c]; change _ = witDyn _ _ _; simp [zS, νS, d_s, hi],
    fun _ ↦ rfl, fun _ _ _ _ hz ↦ congrArg witKf hz,
    fun c i _ ↦ by simpa [Qp, hpl c, witPlant, mem_closedBall, dist_zero_right] using (hzin c i).1,
    fun c i _ ↦ by
      simp only [Qp, MultiStageMPCProblem.withHorizon_plant, hpl c, witPlant]
      exact wit_kf_mem_U (hzin c i).1,
    fun c i hi ↦ by simpa [Qp, hpl c, witPlant, hdp] using hdist c i hi,
    fun c ↦ by simpa [Qp, hxf c, mem_closedBall, dist_zero_right] using (hzin c N).2 hN⟩
  have hge : ∀ z ν, IsMultiStageFeasible Qp x z ν → ∀ c, 2 * ‖x‖ ^ 2 ≤
      Qp.terminalCost c (z c N) (Qp.tree.scenarioDisturbance c (N - 1)) +
        ∑ i ∈ Finset.range N, Qp.stageCost c (z c i) (ν c i) (Qp.tree.scenarioDisturbance c i) :=
    fun z ν hf c ↦ by
      have p := (isMultiStageFeasible_iff _ _ _ _).mp hf
      simp only [Qp, MultiStageMPCProblem.withHorizon_terminalCost,
        MultiStageMPCProblem.withHorizon_stageCost, MultiStageMPCProblem.withHorizon_tree, htm c,
        hst c]
      rw [wit_chain_sum N (z c) (ν c) (P₀.tree.scenarioDisturbance c)
        (fun i hi ↦ by simpa [Qp, hpl c, witPlant] using p.2.1 c i hi), p.2.2.1 c]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range N) ↦
        show (0 : ℝ) ≤ (ν c i 0) ^ 2 + 9 / 8 * (ν c i 1 + z c i 1) ^ 2 by positivity]
  have hge_obj : ∀ z ν, IsMultiStageFeasible Qp x z ν →
      2 * ‖x‖ ^ 2 ≤ multiStageObjective Qp z ν := fun z ν hf ↦ by
    rw [multiStageObjective_of_pos hQpN]
    calc 2 * ‖x‖ ^ 2 = ∑ c, Qp.tree.weight c * (2 * ‖x‖ ^ 2) := by
          rw [← Finset.sum_mul]; simp [Qp, hwt, wit_tree_sum]
      _ ≤ _ := Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left (hge z ν hf c) (by simp [Qp, hwt, witTree])
  have hoS : multiStageObjective Qp zS νS = 2 * ‖x‖ ^ 2 := by
    rw [multiStageObjective_of_pos hQpN]
    have hsc : ∀ c, Qp.terminalCost c (zS c N) (Qp.tree.scenarioDisturbance c (N - 1)) +
        ∑ i ∈ Finset.range N, Qp.stageCost c (zS c i) (νS c i)
          (Qp.tree.scenarioDisturbance c i) = 2 * ‖x‖ ^ 2 := fun c ↦ by
      simp only [Qp, MultiStageMPCProblem.withHorizon_terminalCost,
        MultiStageMPCProblem.withHorizon_stageCost, MultiStageMPCProblem.withHorizon_tree, htm c,
        hst c]
      rw [wit_chain_sum N (zS c) (νS c) (P₀.tree.scenarioDisturbance c) fun i hi ↦ by
        simp [zS, νS, d_s, hi], show zS c 0 = x from rfl, Finset.sum_eq_zero fun i _ ↦ by
        simp [νS, witKf], add_zero]
    simp_rw [show Qp.horizon = N from rfl] at hsc ⊢
    simp_rw [hsc, ← Finset.sum_mul, Qp, MultiStageMPCProblem.withHorizon_tree, hwt, wit_tree_sum,
      one_mul]
  have hopS := isMultiStageOptimal_of_le hfS fun z ν hf ↦ hoS ▸ hge_obj z ν hf
  have hveq := ((isMultiStageOptimal_iff _ _ _ _).mp hopS).2.symm.trans hoS
  have hopt_u0 : ∀ c₀ z ν, IsMultiStageOptimal Qp x z ν → ν c₀ 0 = witKf x := fun c₀ z ν hopt ↦ by
    obtain ⟨hf, hobj⟩ := (isMultiStageOptimal_iff _ _ _ _).mp hopt
    have p := (isMultiStageFeasible_iff _ _ _ _).mp hf
    rw [hveq, multiStageObjective_of_pos hQpN] at hobj
    have hdf : ∑ c', witTree.weight c' * ((Qp.terminalCost c' (z c' N)
        (Qp.tree.scenarioDisturbance c' (N - 1)) + ∑ i ∈ Finset.range N,
        Qp.stageCost c' (z c' i) (ν c' i) (Qp.tree.scenarioDisturbance c' i)) -
        2 * ‖x‖ ^ 2) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, wit_tree_sum, one_mul]
      simp only [Qp, MultiStageMPCProblem.withHorizon_tree,
        MultiStageMPCProblem.withHorizon_horizon, hwt] at hobj
      exact sub_eq_zero.mpr hobj
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦
      mul_nonneg (by simp [witTree]) (sub_nonneg.mpr (hge z ν hf c'))).mp hdf
    have hcw := le_of_eq (sub_eq_zero.mp ((mul_eq_zero.mp
      (hall c₀ (Finset.mem_univ c₀))).resolve_left (by simp [witTree])))
    simp only [Qp, MultiStageMPCProblem.withHorizon_terminalCost,
      MultiStageMPCProblem.withHorizon_stageCost, MultiStageMPCProblem.withHorizon_tree,
      htm c₀, hst c₀] at hcw
    exact (wit_chain_opt (p.2.2.1 c₀) (fun i hi ↦ by
      simpa [Qp, hpl c₀, witPlant] using p.2.1 c₀ i hi) hcw 0 hN).trans
      (congrArg witKf (p.2.2.1 c₀))
  obtain ⟨z, ν, hopt, hfb⟩ := adaptiveFeedback_spec ⟨zS, νS, hopS⟩
  exact ⟨⟨zS, νS, hopS⟩, (adaptiveValue_def P₀ N x).trans hveq,
    (hfb (Classical.arbitrary _)).symm.trans (hopt_u0 (Classical.arbitrary _) z ν hopt),
    hge_obj, hopt_u0⟩
end SharedWitnessDefs
section KKTBranchHelpers
/-- Coordinate projection dual functional on `Euc n`. -/
noncomputable abbrev pEuc {n : ℕ} (k : Fin n) : StrongDual ℝ (Euc n) :=
  EuclideanSpace.proj (𝕜 := ℝ) k
/-- Construct an element of `EuclideanSpace ℝ (Fin n)` from a coordinate function. -/
@[expose] noncomputable def mkEuc {n : ℕ} (f : Fin n → ℝ) : Euc n := WithLp.toLp 2 f
@[simp] lemma mkEuc_apply {n : ℕ} (f : Fin n → ℝ) (k : Fin n) : mkEuc f k = f k := rfl
/-- Standard `k`-th basis vector in `Euc n`. -/
@[expose] noncomputable def eUnit {n : ℕ} (k : Fin n) : Euc n :=
  mkEuc fun m ↦ if m = k then 1 else 0
lemma eUnit_def {n : ℕ} (k : Fin n) : eUnit k = mkEuc fun m ↦ if m = k then 1 else 0 := rfl
@[simp] lemma eUnit_apply {n : ℕ} (k m : Fin n) : eUnit k m = if m = k then 1 else 0 := rfl
private lemma norm_sq_euc_eq {n : ℕ} (v : Euc n) : ‖v‖ ^ 2 = ∑ k : Fin n, v k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
lemma pEuc_cd {n : ℕ} (k : Fin n) : ContDiff ℝ 2 (fun v : Euc n ↦ v k) := (pEuc k).contDiff
lemma pEuc_fst_cd {nw np : ℕ} (k : Fin nw) : ContDiff ℝ 2 (fun wp : Euc nw × Euc np ↦ wp.1 k) :=
  ((pEuc k).comp (.fst ℝ (Euc nw) (Euc np))).contDiff
lemma pEuc_snd_cd {nw np : ℕ} (k : Fin np) : ContDiff ℝ 2 (fun wp : Euc nw × Euc np ↦ wp.2 k) :=
  ((pEuc k).comp (.snd ℝ (Euc nw) (Euc np))).contDiff
lemma witG0_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {fx fd : E → ℝ}
    (hfx : ContDiff ℝ 2 fx) (hfd : ContDiff ℝ 2 fd) :
    ContDiff ℝ 2 (fun e ↦ (1 / 4 : ℝ) * fx e + (1 / 8 : ℝ) * fx e ^ 2 +
      (1 / 16 : ℝ) * fd e * fx e) :=
  ((contDiff_const.mul hfx).add (contDiff_const.mul (hfx.pow 2))).add
    ((contDiff_const.mul hfd).mul hfx)
private lemma cd2_sum_univ {α : Type*} [Fintype α] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : α → E → ℝ} (hf : ∀ a, ContDiff ℝ 2 (f a)) :
    ContDiff ℝ 2 (fun x ↦ ∑ a : α, f a x) := ContDiff.sum fun a _ ↦ hf a
lemma fderiv_eq_zero_of_deriv_along {nw : ℕ} {F : Euc nw → ℝ} {w : Euc nw}
    (hF : DifferentiableAt ℝ F w)
    (hd : ∀ q : Euc nw, HasDerivAt (fun t : ℝ ↦ F (w + t • q)) 0 0) : fderiv ℝ F w = 0 := by
  ext q
  have hq : HasDerivAt (fun t : ℝ ↦ F (w + t • q)) (fderiv ℝ F w q) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ w + t • q) q 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add w
    have hF' : HasFDerivAt F (fderiv ℝ F w) (w + (0 : ℝ) • q) := by simpa using hF.hasFDerivAt
    exact hF'.comp_hasDerivAt 0 hl
  exact hq.unique (hd q)
lemma hasDerivAt_sq_sub_self_zero {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) :
    HasDerivAt (fun t : ℝ ↦ (g t - g 0) ^ 2) 0 0 := by
  convert (hg.hasDerivAt.sub_const (g 0)).pow 2 using 1; ring
lemma fderiv_fderiv_self_eq_deriv2 {nw : ℕ} {F : Euc nw → ℝ} {w q : Euc nw}
    (hF : ContDiff ℝ 2 F) (c₀ c₂ : ℝ) (heq : ∀ t : ℝ, F (w + t • q) = c₀ + c₂ * t ^ 2) :
    fderiv ℝ (fun y ↦ fderiv ℝ F y) w q q = 2 * c₂ := by
  have hder : ∀ t : ℝ, fderiv ℝ F (w + t • q) q = 2 * c₂ * t := fun t ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ w + s • q) q t := by
      simpa using ((hasDerivAt_id t).smul_const q).const_add w
    have h1 : HasDerivAt (fun s : ℝ ↦ F (w + s • q)) (fderiv ℝ F (w + t • q) q) t :=
      (hF.differentiable (by norm_num) (w + t • q)).hasFDerivAt.comp_hasDerivAt t hl
    have h2 : HasDerivAt (fun s : ℝ ↦ c₀ + c₂ * s ^ 2) (2 * c₂ * t) t := by
      rw [show 2 * c₂ * t = c₂ * (↑2 * t ^ (2 - 1)) by ring]
      exact ((hasDerivAt_pow 2 t).const_mul c₂).const_add c₀
    exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall heq))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ F) w :=
    (hF.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ha : HasDerivAt (fun t : ℝ ↦ fderiv ℝ F (w + t • q) q)
      (fderiv ℝ (fun y ↦ fderiv ℝ F y) w q q) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ w + t • q) q 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add w
    have hf1' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) w) (w + (0 : ℝ) • q) := by
      simpa using hf1.hasFDerivAt
    have hg : HasDerivAt (fun t : ℝ ↦ fderiv ℝ F (w + t • q))
        (fderiv ℝ (fun y ↦ fderiv ℝ F y) w q) 0 := hf1'.comp_hasDerivAt 0 hl
    exact (ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp_hasDerivAt 0 hg
  have hb : HasDerivAt (fun t : ℝ ↦ 2 * c₂ * t) (2 * c₂) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * c₂)
  exact ha.unique (hb.congr_of_eventuallyEq (Eventually.of_forall hder))
lemma leConKKT_stationarity_of_lag_deriv_zero {nw np ne ni : ℕ}
    (J : Euc nw × Euc np → ℝ) (h : Fin ne → Euc nw × Euc np → ℝ) (g : Fin ni → Euc nw × Euc np → ℝ)
    (hJ : ContDiff ℝ 2 J) (hh : ∀ i, ContDiff ℝ 2 (h i)) (w : Euc nw) (lam : Fin ne → ℝ)
    (p : Euc np)
    (hL : ∀ q : Euc nw, HasDerivAt (fun t : ℝ ↦ leConLagrangian J h g (w + t • q) lam 0 p) 0 0) :
    fderiv ℝ (fun y ↦ J (y, p)) w + (∑ i, lam i • fderiv ℝ (fun y ↦ h i (y, p)) w) +
      (∑ j : Fin ni, (0 : ℝ) • fderiv ℝ (fun y ↦ g j (y, p)) w) = 0 := by
  have hJd : Differentiable ℝ (fun y ↦ J (y, p)) := fun y ↦
    (hJ.differentiable (by norm_num) (y, p)).comp y ((differentiableAt_id).prodMk
      (differentiableAt_const p))
  have hhd : ∀ i, Differentiable ℝ (fun y ↦ h i (y, p)) := fun i y ↦
    ((hh i).differentiable (by norm_num) (y, p)).comp y ((differentiableAt_id).prodMk
      (differentiableAt_const p))
  have hFd : DifferentiableAt ℝ (fun y ↦ J (y, p) + ∑ i, lam i * h i (y, p)) w :=
    (hJd w).add (.fun_sum (u := Finset.univ) fun i _ ↦ (hhd i w).const_mul (lam i))
  have hEqL : ∀ y, leConLagrangian J h g y lam 0 p = J (y, p) + ∑ i, lam i * h i (y, p) :=
    fun y ↦ by simp [leConLagrangian_apply]
  have hfz : fderiv ℝ (fun y ↦ J (y, p) + ∑ i, lam i * h i (y, p)) w = 0 :=
    fderiv_eq_zero_of_deriv_along hFd fun q ↦ by simpa only [hEqL] using hL q
  have hfadd := fderiv_fun_add (hJd w)
    (.fun_sum (u := Finset.univ) fun i _ ↦ (hhd i w).const_mul (lam i))
  have hfsum := fderiv_fun_sum (u := Finset.univ) fun i _ ↦ (hhd i w).const_mul (lam i)
  have hfsc : ∀ i, fderiv ℝ (fun y ↦ lam i * h i (y, p)) w =
      lam i • fderiv ℝ (fun y ↦ h i (y, p)) w := fun i ↦ fderiv_const_mul (hhd i w) (lam i)
  simp only [zero_smul, Finset.sum_const_zero, add_zero]
  rw [hfadd, hfsum] at hfz; simpa only [hfsc] using hfz
lemma fderiv_coord_sub_const_along {nw : ℕ} (k : Fin nw) (φ : Euc nw → ℝ) (w q : Euc nw)
    (hφ : DifferentiableAt ℝ φ w) (hc : ∀ t : ℝ, φ (w + t • q) = φ w) :
    fderiv ℝ (fun y ↦ y k - φ y) w q = q k := by
  have hl : HasDerivAt (fun t : ℝ ↦ w + t • q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add w
  have hφ1 : HasFDerivAt φ (fderiv ℝ φ w) (w + (0 : ℝ) • q) := by simpa using hφ.hasFDerivAt
  have hφ2 : HasDerivAt (fun t : ℝ ↦ φ (w + t • q)) 0 0 :=
    (hasDerivAt_const 0 (φ w)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hc t)
  have hφ0 : fderiv ℝ φ w q = 0 := (hφ1.comp_hasDerivAt 0 hl).unique hφ2
  have hp : HasFDerivAt (fun y : Euc nw ↦ y k) (pEuc k) w := (pEuc k).hasFDerivAt
  rw [(hp.fun_sub hφ.hasFDerivAt).fderiv]; simp [hφ0]
/-- Encode binary scenario index `Fin 2 → Fin 2` into `Fin 4`. -/
@[expose] def cTo4 (c : Fin 2 → Fin 2) : Fin 4 := ⟨(c 0).1 * 2 + (c 1).1, by omega⟩
/-- Decode natural index `k` into binary scenario index `Fin 2 → Fin 2`. -/
@[expose] def cFromNat (k : ℕ) : Fin 2 → Fin 2 :=
  fun i ↦ if i = 0 then ⟨(k / 2) % 2, Nat.mod_lt _ two_pos⟩ else ⟨k % 2, Nat.mod_lt _ two_pos⟩
@[simp] lemma cFromNat_cTo4 (c : Fin 2 → Fin 2) : cFromNat (cTo4 c).1 = c := by
  have h0 := (c 0).isLt; have h1 := (c 1).isLt
  funext i; fin_cases i <;> apply Fin.ext <;> simp [cFromNat, cTo4] <;> omega
@[simp] lemma cFromNat_cTo4_mul2 (c : Fin 2 → Fin 2) (a : Fin 2) :
    cFromNat (((cTo4 c).1 * 2 + a.1) / 2) = c := by
  have h1 := a.isLt
  rw [show ((cTo4 c).1 * 2 + a.1) / 2 = (cTo4 c).1 by omega]
  exact cFromNat_cTo4 c
@[simp] lemma cTo4_cFromNat {k : ℕ} (hk : k < 4) : (cTo4 (cFromNat k)).1 = k := by
  simp [cTo4, cFromNat]; omega
private def cEquiv4 : (Fin 2 → Fin 2) ≃ Fin 4 :=
  ⟨cTo4, fun k ↦ cFromNat k.1, cFromNat_cTo4, fun k ↦ Fin.ext (cTo4_cFromNat k.isLt)⟩
lemma idx8_lt (c : Fin 2 → Fin 2) (a : Fin 2) : (cTo4 c).1 * 2 + a.1 < 8 := by
  have := (cTo4 c).isLt; have := a.isLt; omega
lemma sum_fin8_eq (f : Fin 8 → ℝ) : ∑ i : Fin 8, f i =
    ∑ c : Fin 2 → Fin 2, ∑ a : Fin 2, f ⟨(cTo4 c).1 * 2 + a.1, idx8_lt c a⟩ := by
  have hsub : (∑ c : Fin 2 → Fin 2, ∑ a : Fin 2, f ⟨(cTo4 c).1 * 2 + a.1, idx8_lt c a⟩) =
      ∑ k : Fin 4, (f ⟨k.1 * 2, by omega⟩ + f ⟨k.1 * 2 + 1, by omega⟩) :=
    Fintype.sum_equiv cEquiv4 _ _ fun c ↦ by rw [Fin.sum_univ_two]; rfl
  rw [hsub, Fin.sum_univ_eight, Fin.sum_univ_four]
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 =
    (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) + (f 6 + f 7)
  ring
/-- Compact hypercube `[-1, 1]^np` in `Euc np`. -/
def boxK (np : ℕ) : Set (Euc np) :=
  (WithLp.toLp 2 : (Fin np → ℝ) → Euc np) '' Set.univ.pi (fun _ ↦ Icc (-1 : ℝ) 1)
lemma mem_boxK_iff {np : ℕ} {p : Euc np} : p ∈ boxK np ↔ ∀ k : Fin np, |p k| ≤ 1 := by
  refine ⟨fun ⟨q, hq, hqp⟩ k ↦ ?_, fun hk ↦ ⟨p.ofLp, fun k _ ↦ abs_le.mp (hk k), rfl⟩⟩
  rw [← hqp]; exact abs_le.mpr (hq k (mem_univ k))
lemma isCompact_boxK (np : ℕ) : IsCompact (boxK np) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin np ↦ ℝ))
lemma abs_coord_le_norm_fin {n : ℕ} (v : Euc n) (k : Fin n) : |v k| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.norm_eq_abs]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ k))
lemma boxK_le_one_of_norm {n : ℕ} {v : Euc n} (hv : v ∈ closedBall (0 : Euc n) 1)
    (k : Fin n) : |v k| ≤ 1 :=
  (abs_coord_le_norm_fin v k).trans (by simpa [mem_closedBall, dist_zero_right] using hv)
lemma wit_correspondence_helper (P₀ : MultiStageMPCProblem (Fin 2 → Fin 2) (Fin 2) 2 2 2)
    (N : ℕ) (hpl : ∀ c, P₀.plant c = witPlant) (hst : ∀ c, P₀.stageCost c = witStage)
    (htm : ∀ c, P₀.terminalCost c = witTerm) (hxf : ∀ c, P₀.terminalSet c = closedBall 0 (1 / 2))
    (hwt : P₀.tree.weight = witTree.weight) (hdp : P₀.tree.disturbanceParam = witDParam)
    (hN : 1 ≤ N) (hdist : ∀ c i, i < N → P₀.tree.scenarioDisturbance c i ∈ range witDParam ∧
      P₀.tree.scenarioDisturbance c i ∈ closedBall (0 : Euc 2) 1) {x : Euc 2}
    (hx : x ∈ witPlant.stateSet) (z' : (Fin 2 → Fin 2) → ℕ → Euc 2)
    (ν' : (Fin 2 → Fin 2) → ℕ → Euc 2) (hJ : ℝ)
    (hz0 : ∀ c, z' c 0 = x) (hdyn : ∀ c, ∀ i < N, z' c (i + 1) =
      witDyn (z' c i) (ν' c i) (P₀.tree.scenarioDisturbance c i))
    (hν : ∀ c, ∀ i < N, ν' c i = witKf (z' c i))
    (hnac : ∀ c c', ∀ i < N, z' c i = z' c' i → ν' c i = ν' c' i)
    (hzX : ∀ c, ∀ i ≤ N, z' c i ∈ closedBall (0 : Euc 2) 1)
    (hνU : ∀ c, ∀ i < N, ν' c i ∈ closedBall (0 : Euc 2) 2)
    (hzXf : ∀ c, z' c N ∈ closedBall (0 : Euc 2) (1 / 2))
    (hJe : hJ = multiStageObjective (P₀.withHorizon N) z' ν') :
    IsMultiStageFeasible (P₀.withHorizon N) x z' ν' ∧
      multiStageObjective (P₀.withHorizon N) z' ν' = hJ ∧
      (∀ z ν, IsMultiStageFeasible (P₀.withHorizon N) x z ν →
        hJ ≤ multiStageObjective (P₀.withHorizon N) z ν) ∧
      (∀ z ν, IsMultiStageOptimal (P₀.withHorizon N) x z ν →
        ν (Classical.arbitrary _) 0 = witKf x) := by
  have hf' : IsMultiStageFeasible (P₀.withHorizon N) x z' ν' :=
    (isMultiStageFeasible_iff _ _ _ _).mpr ⟨hN,
      (fun c i hi ↦ by simpa [hpl c, witPlant] using hdyn c i hi), hz0, hnac,
      (fun c i hi ↦ by simpa [hpl c, witPlant] using hzX c i hi),
      (fun c i hi ↦ by simpa [hpl c, witPlant] using hνU c i hi),
      (fun c i hi ↦ by simpa [hpl c, witPlant, hdp] using hdist c i hi),
      (fun c ↦ by simpa [hxf c] using hzXf c)⟩
  have hobj_eq : multiStageObjective (P₀.withHorizon N) z' ν' = 2 * ‖x‖ ^ 2 := by
    rw [multiStageObjective_of_pos (lt_of_lt_of_le zero_lt_one hN)]
    have hsc : ∀ c, (P₀.withHorizon N).terminalCost c (z' c N)
        ((P₀.withHorizon N).tree.scenarioDisturbance c (N - 1)) +
        ∑ i ∈ Finset.range N, (P₀.withHorizon N).stageCost c (z' c i) (ν' c i)
          ((P₀.withHorizon N).tree.scenarioDisturbance c i) = 2 * ‖x‖ ^ 2 := fun c ↦ by
      simp only [MultiStageMPCProblem.withHorizon_terminalCost,
        MultiStageMPCProblem.withHorizon_stageCost, MultiStageMPCProblem.withHorizon_tree, htm c,
        hst c]
      rw [wit_chain_sum N (z' c) (ν' c) (P₀.tree.scenarioDisturbance c) (hdyn c), hz0 c,
        Finset.sum_eq_zero fun i hi ↦ by rw [hν c i (Finset.mem_range.mp hi)]; simp [witKf],
        add_zero]
    simp_rw [MultiStageMPCProblem.withHorizon_horizon, hsc, ← Finset.sum_mul,
      MultiStageMPCProblem.withHorizon_tree, hwt, wit_tree_sum, one_mul]
  have hq := wit_quad_opt_char P₀ N hpl hst htm hxf hwt hdp hN hdist hx
  exact ⟨hf', hJe.symm, fun z ν hf ↦ (hJe.trans hobj_eq).symm ▸ hq.2.2.2.1 z ν hf,
    fun z ν ho ↦ hq.2.2.2.2 (Classical.arbitrary _) z ν ho⟩
end KKTBranchHelpers
section Horizon1Branch
private noncomputable def b1X (p : Euc 10) : Euc 2 := mk2 (p 0) (p 1)
private noncomputable def b1D0 (p : Euc 10) (c : Fin 2 → Fin 2) : Euc 2 :=
  mk2 (p ⟨2 + 2 * (cTo4 c).1, by omega⟩) (p ⟨3 + 2 * (cTo4 c).1, by omega⟩)
private noncomputable def b1U0 (w : Euc 10) : Euc 2 := mk2 (w 0) (w 1)
private noncomputable def b1Z1 (w : Euc 10) (c : Fin 2 → Fin 2) : Euc 2 :=
  mk2 (w ⟨2 + 2 * (cTo4 c).1, by omega⟩) (w ⟨3 + 2 * (cTo4 c).1, by omega⟩)
@[simp] private lemma b1U0_add (w₁ w₂ : Euc 10) : b1U0 (w₁ + w₂) = b1U0 w₁ + b1U0 w₂ := by
  ext a; fin_cases a <;> rfl
@[simp] private lemma b1U0_smul (t : ℝ) (w : Euc 10) : b1U0 (t • w) = t • b1U0 w := by
  ext a; fin_cases a <;> rfl
@[simp] private lemma b1Z1_add (w₁ w₂ : Euc 10) (c : Fin 2 → Fin 2) :
    b1Z1 (w₁ + w₂) c = b1Z1 w₁ c + b1Z1 w₂ c := by ext a; fin_cases a <;> rfl
@[simp] private lemma b1Z1_smul (t : ℝ) (w : Euc 10) (c : Fin 2 → Fin 2) :
    b1Z1 (t • w) c = t • b1Z1 w c := by ext a; fin_cases a <;> rfl
private noncomputable def b1Encode (x : Euc 2) (d : (Fin 2 → Fin 2) → ℕ → Euc 2) : Euc 10 :=
  mkEuc fun k : Fin 10 ↦
    if h : k.1 < 2 then x ⟨k.1, h⟩ else d (cFromNat ((k.1 - 2) / 2)) 0 ⟨(k.1 - 2) % 2, by omega⟩
@[simp] private lemma b1X_encode (x : Euc 2) (d : (Fin 2 → Fin 2) → ℕ → Euc 2) :
    b1X (b1Encode x d) = x := by ext i; fin_cases i <;> rfl
@[simp] private lemma b1D0_encode (x : Euc 2) (d : (Fin 2 → Fin 2) → ℕ → Euc 2)
    (c : Fin 2 → Fin 2) : b1D0 (b1Encode x d) c = d c 0 := by
  ext a; have hlt := (cTo4 c).isLt
  fin_cases a
  · dsimp only [b1D0]; rw [mk2_apply]; dsimp only [b1Encode, mkEuc_apply]; simp only [↓reduceIte]
    split_ifs with h; · omega
    simp
  · dsimp only [b1D0]; rw [mk2_apply]; dsimp only [b1Encode, mkEuc_apply]
    simp only [one_ne_zero, ↓reduceIte]; split_ifs with h; · omega
    simp [show (3 + 2 * (cTo4 c).1 - 2) / 2 = (cTo4 c).1 by omega,
      show (3 + 2 * (cTo4 c).1 - 2) % 2 = 1 by omega]
private noncomputable def b1J (wp : Euc 10 × Euc 10) : ℝ :=
  ∑ c : Fin 2 → Fin 2, (1 / 4 : ℝ) * (witTerm (b1Z1 wp.1 c) (b1D0 wp.2 c) +
    witStage (b1X wp.2) (b1U0 wp.1) (b1D0 wp.2 c))
private noncomputable def b1H (i : Fin 8) (wp : Euc 10 × Euc 10) : ℝ :=
  let c := cFromNat (i.1 / 2); let a : Fin 2 := ⟨i.1 % 2, by omega⟩
  (b1Z1 wp.1 c - witDyn (b1X wp.2) (b1U0 wp.1) (b1D0 wp.2 c)) a
private noncomputable def b1G (j : Fin 9) (wp : Euc 10 × Euc 10) : ℝ :=
  if j.1 = 0 then ‖b1U0 wp.1‖ ^ 2 - 4
  else if j.1 < 5 then ‖b1Z1 wp.1 (cFromNat (j.1 - 1))‖ ^ 2 - 1
  else ‖b1Z1 wp.1 (cFromNat (j.1 - 5))‖ ^ 2 - 1 / 4
private noncomputable def b1WStar (p : Euc 10) : Euc 10 :=
  mkEuc fun k : Fin 10 ↦
    if h : k.1 < 2 then witKf (b1X p) ⟨k.1, h⟩
    else witDyn (b1X p) (witKf (b1X p)) (b1D0 p (cFromNat ((k.1 - 2) / 2)))
      ⟨(k.1 - 2) % 2, by omega⟩
private noncomputable def b1LamStar (p : Euc 10) (i : Fin 8) : ℝ :=
  -b1Z1 (b1WStar p) (cFromNat (i.1 / 2)) ⟨i.1 % 2, by omega⟩
@[simp] private lemma b1U0_wStar (p : Euc 10) : b1U0 (b1WStar p) = witKf (b1X p) := by
  ext a; fin_cases a <;> rfl
@[simp] private lemma b1Z1_wStar (p : Euc 10) (c : Fin 2 → Fin 2) :
    b1Z1 (b1WStar p) c = witDyn (b1X p) (witKf (b1X p)) (b1D0 p c) := by
  ext a; have hlt := (cTo4 c).isLt
  fin_cases a
  · dsimp only [b1Z1]; rw [mk2_apply]; dsimp only [b1WStar, mkEuc_apply]; simp only [↓reduceIte]
    split_ifs with h; · omega
    simp
  · dsimp only [b1Z1]; rw [mk2_apply]; dsimp only [b1WStar, mkEuc_apply]
    simp only [one_ne_zero, ↓reduceIte]; split_ifs with h; · omega
    simp [show (3 + 2 * (cTo4 c).1 - 2) / 2 = (cTo4 c).1 by omega,
      show (3 + 2 * (cTo4 c).1 - 2) % 2 = 1 by omega]
private lemma b1_g_lt_zero {p : Euc 10} (hp : p ∈ boxK 10) (j : Fin 9) :
    b1G j (b1WStar p, p) < 0 := by
  have hpb := mem_boxK_iff.mp hp
  have hx0 : |b1X p 0| ≤ 1 := hpb 0
  have hx1 : |b1X p 1| ≤ 1 := hpb 1
  have hz_lt : ∀ c, ‖b1Z1 (b1WStar p) c‖ ^ 2 < 1 / 4 := fun c ↦ by
    have hlt := (cTo4 c).isLt
    have hd0 : |b1D0 p c 0| ≤ 1 := hpb ⟨2 + 2 * (cTo4 c).1, by omega⟩
    have hg : |witG0 (b1X p) (b1D0 p c)| < 1 / 2 :=
      (witG0_abs_le_of_coord hx0 hd0).trans_lt (by linarith [abs_nonneg (b1X p 0)])
    rw [b1Z1_wStar, norm_sq_euc2]; simp only [witDyn, witKf, mk2_zero, mk2_one, add_neg_cancel,
      mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have h2 : |witG0 (b1X p) (b1D0 p c)| ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hg (abs_nonneg _) two_ne_zero
    rw [sq_abs] at h2; linarith
  dsimp only [b1G]; split_ifs with h0 h1
  · rw [b1U0_wStar, norm_sq_euc2]; simp only [witKf, mk2_zero, mk2_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, even_two, Even.neg_pow, zero_add]
    nlinarith [sq_abs (b1X p 1), abs_nonneg (b1X p 1), hx1]
  · linarith [hz_lt (cFromNat (j.1 - 1))]
  · exact sub_neg.mpr (hz_lt (cFromNat (j.1 - 5)))
private lemma b1_lag_along (p dw : Euc 10) (t : ℝ) :
    leConLagrangian b1J b1H b1G (b1WStar p + t • dw) (b1LamStar p) 0 p = 2 * ‖b1X p‖ ^ 2 +
      (‖b1U0 dw‖ ^ 2 + (1 / 2 : ℝ) * ∑ c : Fin 2 → Fin 2, ‖b1Z1 dw c‖ ^ 2) * t ^ 2 := by
  have hpart : ∀ c : Fin 2 → Fin 2,
      (1 / 4 : ℝ) * (witTerm (b1Z1 (b1WStar p + t • dw) c) (b1D0 p c) +
        witStage (b1X p) (b1U0 (b1WStar p + t • dw)) (b1D0 p c)) +
      (∑ a : Fin 2, b1LamStar p ⟨(cTo4 c).1 * 2 + a.1, idx8_lt c a⟩ *
        b1H ⟨(cTo4 c).1 * 2 + a.1, idx8_lt c a⟩ (b1WStar p + t • dw, p)) =
      (1 / 2 : ℝ) * ‖b1X p‖ ^ 2 + (1 / 4 : ℝ) * ‖b1U0 dw‖ ^ 2 * t ^ 2 +
        (1 / 2 : ℝ) * ‖b1Z1 dw c‖ ^ 2 * t ^ 2 := by
    intro c; have hlt := (cTo4 c).isLt
    rw [Fin.sum_univ_two]
    simp only [b1LamStar, b1H, b1Z1_add, b1Z1_smul, b1U0_add, b1U0_smul, b1Z1_wStar, b1U0_wStar,
      Fin.val_zero, Fin.val_one]
    simp only [Nat.add_zero, show ((cTo4 c).1 * 2) / 2 = (cTo4 c).1 by omega,
      show ((cTo4 c).1 * 2 + 1) / 2 = (cTo4 c).1 by omega,
      show ((cTo4 c).1 * 2) % 2 = 0 by omega,
      show ((cTo4 c).1 * 2 + 1) % 2 = 1 by omega, cFromNat_cTo4]
    simp only [witTerm, witStage, witDyn, witKf, norm_sq_euc2, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.sub_apply, mk2_apply]
    norm_num; ring
  simp only [leConLagrangian_apply, b1J]; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero]
  rw [sum_fin8_eq, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun c _ ↦ hpart c]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring
private lemma b1_dw_zero_of_quad_zero {dw : Euc 10}
    (h : ‖b1U0 dw‖ ^ 2 + (1 / 2 : ℝ) * ∑ c : Fin 2 → Fin 2, ‖b1Z1 dw c‖ ^ 2 ≤ 0) : dw = 0 := by
  have hsn : 0 ≤ ∑ c : Fin 2 → Fin 2, ‖b1Z1 dw c‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu_e : b1U0 dw = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖b1U0 dw‖]))
  have hz_e : ∀ c, b1Z1 dw c = 0 := fun c ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ sq_nonneg ‖b1Z1 dw c'‖).mp
      (le_antisymm (by nlinarith [sq_nonneg ‖b1U0 dw‖]) hsn) c (Finset.mem_univ c))
  ext k; by_cases hk : k.1 < 2
  · rcases (by omega : k.1 = 0 ∨ k.1 = 1) with hk0 | hk1
    · rw [show k = 0 from Fin.ext hk0]; exact congrFun (congrArg WithLp.ofLp hu_e) 0
    · rw [show k = 1 from Fin.ext hk1]; exact congrFun (congrArg WithLp.ofLp hu_e) 1
  · rcases (by omega : (k.1 - 2) % 2 = 0 ∨ (k.1 - 2) % 2 = 1) with hm | hm
    · have hc := (cTo4 (cFromNat ((k.1 - 2) / 2))).isLt
      rw [show k = ⟨2 + 2 * (cTo4 (cFromNat ((k.1 - 2) / 2))).1, by omega⟩ from
        Fin.ext (by simp [cTo4_cFromNat (by omega : (k.1 - 2) / 2 < 4)]; omega)]
      exact congrFun (congrArg WithLp.ofLp (hz_e (cFromNat ((k.1 - 2) / 2)))) 0
    · have hc := (cTo4 (cFromNat ((k.1 - 2) / 2))).isLt
      rw [show k = ⟨3 + 2 * (cTo4 (cFromNat ((k.1 - 2) / 2))).1, by omega⟩ from
        Fin.ext (by simp [cTo4_cFromNat (by omega : (k.1 - 2) / 2 < 4)]; omega)]
      exact congrFun (congrArg WithLp.ofLp (hz_e (cFromNat ((k.1 - 2) / 2)))) 1
private lemma b1J_cd : ContDiff ℝ 2 b1J := by
  have heq : b1J = fun wp : Euc 10 × Euc 10 ↦ ∑ c : Fin 2 → Fin 2, (1 / 4 : ℝ) *
      (2 * (wp.1 ⟨2 + 2 * (cTo4 c).1, by omega⟩ ^ 2 + wp.1 ⟨3 + 2 * (cTo4 c).1, by omega⟩ ^ 2) +
        (2 * (wp.2 0 ^ 2 + wp.2 1 ^ 2) - 2 * witG0 (b1X wp.2) (b1D0 wp.2 c) ^ 2 +
          (wp.1 0 ^ 2 + (wp.1 1 + wp.2 1) ^ 2))) := funext fun wp ↦
    Finset.sum_congr rfl fun c _ ↦ by
      simp only [witTerm, witStage, witKf, norm_sq_euc2, PiLp.sub_apply, sub_neg_eq_add, sub_zero,
        b1Z1, b1X, b1U0, mk2_zero, mk2_one]
  rw [heq]; refine cd2_sum_univ fun c ↦ contDiff_const.mul <|
    ((contDiff_const.mul (((pEuc_fst_cd ⟨2 + 2 * (cTo4 c).1, by omega⟩).pow 2).add
      ((pEuc_fst_cd ⟨3 + 2 * (cTo4 c).1, by omega⟩).pow 2))).add <|
    ((contDiff_const.mul (((pEuc_snd_cd 0).pow 2).add ((pEuc_snd_cd 1).pow 2))).sub
      (contDiff_const.mul ((witG0_cd (pEuc_snd_cd 0)
        (pEuc_snd_cd ⟨2 + 2 * (cTo4 c).1, by omega⟩)).pow 2))).add
      (((pEuc_fst_cd 0).pow 2).add (((pEuc_fst_cd 1).add (pEuc_snd_cd 1)).pow 2)))
private lemma b1H_cd (i : Fin 8) : ContDiff ℝ 2 (b1H i) := by
  rcases (by omega : i.1 % 2 = 0 ∨ i.1 % 2 = 1) with hm | hm
  · rw [show b1H i = fun wp ↦ wp.1 ⟨2 + 2 * (cTo4 (cFromNat (i.1 / 2))).1, by omega⟩ -
        witG0 (b1X wp.2) (b1D0 wp.2 (cFromNat (i.1 / 2))) from funext fun wp ↦ by
      dsimp only [b1H]; rw [show (⟨i.1 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hm]
      simp [b1Z1, witDyn]]
    exact (pEuc_fst_cd _).sub (witG0_cd (pEuc_snd_cd 0) (pEuc_snd_cd _))
  · rw [show b1H i = fun wp ↦ wp.1 ⟨3 + 2 * (cTo4 (cFromNat (i.1 / 2))).1, by omega⟩ -
        (1 / 4 : ℝ) * (wp.2 1 + wp.1 1) from funext fun wp ↦ by
      dsimp only [b1H]; rw [show (⟨i.1 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hm]
      simp [b1Z1, b1X, b1U0, witDyn]]
    exact (pEuc_fst_cd _).sub (contDiff_const.mul ((pEuc_snd_cd 1).add (pEuc_fst_cd 1)))
private lemma b1G_cd (j : Fin 9) : ContDiff ℝ 2 (b1G j) := by
  rw [show b1G j = if j.1 = 0 then fun wp ↦ (wp.1 0 ^ 2 + wp.1 1 ^ 2) - 4
      else if j.1 < 5 then fun wp ↦ (wp.1 ⟨2 + 2 * (cTo4 (cFromNat (j.1 - 1))).1, by omega⟩ ^ 2 +
        wp.1 ⟨3 + 2 * (cTo4 (cFromNat (j.1 - 1))).1, by omega⟩ ^ 2) - 1
      else fun wp ↦ (wp.1 ⟨2 + 2 * (cTo4 (cFromNat (j.1 - 5))).1, by omega⟩ ^ 2 +
        wp.1 ⟨3 + 2 * (cTo4 (cFromNat (j.1 - 5))).1, by omega⟩ ^ 2) - 1 / 4 from funext fun wp ↦ by
    dsimp only [b1G]; split_ifs <;> simp [norm_sq_euc2, b1U0, b1Z1]]
  split_ifs <;> exact (((pEuc_fst_cd _).pow 2).add ((pEuc_fst_cd _).pow 2)).sub contDiff_const
private lemma b1_corr_common (P₀ : MultiStageMPCProblem (Fin 2 → Fin 2) (Fin 2) 2 2 2)
    (dArg : (Fin 2 → Fin 2) → ℕ → Euc 2)
    (hpl : ∀ c, P₀.plant c = witPlant) (hst : ∀ c, P₀.stageCost c = witStage)
    (htm : ∀ c, P₀.terminalCost c = witTerm) (hxf : ∀ c, P₀.terminalSet c = closedBall 0 (1 / 2))
    (hwt : P₀.tree.weight = witTree.weight) (hdp : P₀.tree.disturbanceParam = witDParam)
    (hd0 : ∀ c, P₀.tree.scenarioDisturbance c 0 = dArg c 0)
    (hdist : ∀ c i, i < 1 → P₀.tree.scenarioDisturbance c i ∈ range witDParam ∧
      P₀.tree.scenarioDisturbance c i ∈ closedBall (0 : Euc 2) 1)
    {x : Euc 2} (hx : x ∈ witPlant.stateSet) :
    let p := b1Encode x dArg
    let dec : ((Fin 2 → Fin 2) → ℕ → Euc 2) × ((Fin 2 → Fin 2) → ℕ → Euc 2) :=
      (fun c i ↦ if i = 0 then b1X p else b1Z1 (b1WStar p) c, fun _ _ ↦ b1U0 (b1WStar p))
    IsMultiStageFeasible (P₀.withHorizon 1) x dec.1 dec.2 ∧
      multiStageObjective (P₀.withHorizon 1) dec.1 dec.2 = b1J (b1WStar p, p) ∧
      (∀ z ν, IsMultiStageFeasible (P₀.withHorizon 1) x z ν →
        b1J (b1WStar p, p) ≤ multiStageObjective (P₀.withHorizon 1) z ν) ∧
      (∀ z ν, IsMultiStageOptimal (P₀.withHorizon 1) x z ν →
        ν (Classical.arbitrary _) 0 = b1U0 (b1WStar p)) := by
  intro p dec; have hpX : b1X p = x := b1X_encode x dArg
  have hpD : ∀ c, b1D0 p c = dArg c 0 := b1D0_encode x dArg
  let z' : (Fin 2 → Fin 2) → ℕ → Euc 2 :=
    fun c i ↦ if i = 0 then x else witDyn x (witKf x) (P₀.tree.scenarioDisturbance c 0)
  let ν' : (Fin 2 → Fin 2) → ℕ → Euc 2 := fun _ _ ↦ witKf x
  have hdec : dec = (z', ν') := Prod.ext
    (funext fun c ↦ funext fun i ↦ by simp only [dec, z', b1Z1_wStar, hpX, hpD, hd0 c])
    (funext fun _ ↦ funext fun _ ↦ by simp only [dec, ν', b1U0_wStar, hpX])
  have hx1 : ‖x‖ ≤ 1 := by simpa [witPlant, mem_closedBall, dist_zero_right] using hx
  have hJe : b1J (b1WStar p, p) = multiStageObjective (P₀.withHorizon 1) z' ν' := by
    rw [multiStageObjective_of_pos (by simp)]; dsimp only [b1J]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hw : P₀.tree.weight c = 1 / 4 := by simp [hwt, witTree]; norm_num
    simp only [b1U0_wStar, b1Z1_wStar, hpX, hpD, z', ν',
      MultiStageMPCProblem.withHorizon_horizon, MultiStageMPCProblem.withHorizon_tree,
      MultiStageMPCProblem.withHorizon_terminalCost, MultiStageMPCProblem.withHorizon_stageCost,
      hw, htm c, hst c, hd0 c, Finset.sum_range_one, Nat.sub_self, one_ne_zero, ↓reduceIte]
  have hdz : ∀ c, z' c 1 ∈ closedBall (0 : Euc 2) (1 / 2) := fun c ↦ by
    have hd1 : ‖P₀.tree.scenarioDisturbance c 0‖ ≤ 1 := by
      simpa [mem_closedBall, dist_zero_right] using (hdist c 0 zero_lt_one).2
    simpa [z', mem_closedBall, dist_zero_right] using
      (wit_step_contract hx1 hd1).trans (by linarith [norm_nonneg x])
  have hcore := wit_correspondence_helper P₀ 1 hpl hst htm hxf hwt hdp le_rfl hdist hx z' ν'
    (b1J (b1WStar p, p)) (fun _ ↦ rfl) (fun c i hi ↦ by rw [Nat.lt_one_iff.mp hi]; simp [z', ν'])
    (fun c i hi ↦ by rw [Nat.lt_one_iff.mp hi]; simp [z', ν']) (fun _ _ _ _ _ ↦ rfl)
    (fun c i hi ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · exact hx
      · exact closedBall_subset_closedBall (by norm_num) (hdz c))
    (fun _ _ _ ↦ wit_kf_mem_U hx1) hdz hJe
  rw [hdec]; refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, fun z ν ho ↦ ?_⟩
  exact (hcore.2.2.2 z ν ho).trans (by simp only [b1U0_wStar, hpX])
/-- Concrete `HorizonNLPBranch` for `witProb` at `N = 1` (`nw = 10, np = 10, ne = 8, ni = 9`). -/
noncomputable def witHorizonNLPBranch1 : HorizonNLPBranch witProb witPlant 0 1 where
  nw := 10; np := 10; ne := 8; ni := 9
  J := b1J; h := b1H; g := b1G; encode := b1Encode
  decode p w := (fun c i ↦ if i = 0 then b1X p else b1Z1 w c, fun _ _ ↦ b1U0 w)
  extractControl := b1U0; K := boxK 10
  wStar := b1WStar; lamStar := b1LamStar; muStar := fun _ _ ↦ 0
  Lpx := 1; Lpd := 2; Lu := 1
  Lpx_nonneg := zero_le_one
  Lpd_nonneg := by norm_num
  Lu_nonneg := zero_le_one
  encode_lip x₁ x₂ d₁ d₂ δ hδ hd := by
    have hsq : ‖b1Encode x₁ d₁ - b1Encode x₂ d₂‖ ^ 2 ≤ (1 * ‖x₁ - x₂‖ + 2 * δ) ^ 2 := by
      rw [norm_sq_euc_eq]
      have hs : ∑ k : Fin 10, (b1Encode x₁ d₁ - b1Encode x₂ d₂) k ^ 2 =
          ‖x₁ - x₂‖ ^ 2 + ∑ j : Fin 4, ‖d₁ (cFromNat j.1) 0 - d₂ (cFromNat j.1) 0‖ ^ 2 := by
        simp only [PiLp.sub_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, norm_sq_euc2,
          b1Encode, mkEuc_apply]; norm_num; ring
      have hd4 : ∀ j : Fin 4, ‖d₁ (cFromNat j.1) 0 - d₂ (cFromNat j.1) 0‖ ^ 2 ≤ δ ^ 2 := fun j ↦
        pow_le_pow_left₀ (norm_nonneg _) (hd (cFromNat j.1) 0 zero_lt_one) 2
      rw [hs, Fin.sum_univ_four]; nlinarith [hd4 0, hd4 1, hd4 2, hd4 3, norm_nonneg (x₁ - x₂), hδ]
    nlinarith [norm_nonneg (b1Encode x₁ d₁ - b1Encode x₂ d₂), norm_nonneg (x₁ - x₂), hδ]
  extractControl_lip w₁ w₂ := by
    have hsq : ‖b1U0 w₁ - b1U0 w₂‖ ^ 2 ≤ (1 * ‖w₁ - w₂‖) ^ 2 := by
      rw [norm_sq_euc2, one_mul, norm_sq_euc_eq]
      simp only [b1U0, PiLp.sub_apply, mk2_zero, mk2_one]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
      linarith [Finset.sum_nonneg fun (j : Fin 8) (_ : j ∈ Finset.univ) ↦
        sq_nonneg (w₁ j.succ.succ - w₂ j.succ.succ)]
    nlinarith [norm_nonneg (b1U0 w₁ - b1U0 w₂), norm_nonneg (w₁ - w₂)]
  isCompact_K := isCompact_boxK 10
  mem_K_ms x hx hfeas := mem_boxK_iff.mpr fun k ↦ by
    obtain ⟨z, ν, hf⟩ := hfeas; have p := (isMultiStageFeasible_iff _ _ _ _).mp hf
    dsimp only [b1Encode, mkEuc_apply]; split_ifs with h
    · exact boxK_le_one_of_norm hx ⟨k.1, h⟩
    · have hd := (p.2.2.2.2.2.2.1 (cFromNat ((k.1 - 2) / 2)) 0 (by simp)).2
      simp only [MultiStageMPCProblem.withHorizon_plant, witProb_plant, witPlant,
        MultiStageMPCProblem.withHorizon_tree] at hd
      exact boxK_le_one_of_norm hd ⟨(k.1 - 2) % 2, by omega⟩
  mem_K_nom x hx _ := mem_boxK_iff.mpr fun k ↦ by
    dsimp only [b1Encode, mkEuc_apply]; split_ifs with h
    · exact boxK_le_one_of_norm hx ⟨k.1, h⟩
    · simp
  wStar_continuousOn := by
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin 10 ↦ ℝ)).comp (continuous_pi fun k ↦ ?_))
      |>.continuousOn
    split_ifs with h
    · rcases (by omega : k.1 = 0 ∨ k.1 = 1) with hk | hk
      · rw [show (fun p : Euc 10 ↦ witKf (b1X p) ⟨k.1, h⟩) = fun _ ↦ 0 from funext fun p ↦ by
          rw [show (⟨k.1, h⟩ : Fin 2) = 0 from Fin.ext hk]; rfl]; exact continuous_const
      · rw [show (fun p : Euc 10 ↦ witKf (b1X p) ⟨k.1, h⟩) = fun p ↦ -p 1 from funext fun p ↦ by
          rw [show (⟨k.1, h⟩ : Fin 2) = 1 from Fin.ext hk]; rfl]; exact (pEuc 1).continuous.neg
    · rcases (by omega : (k.1 - 2) % 2 = 0 ∨ (k.1 - 2) % 2 = 1) with hm | hm
      · rw [show (fun p : Euc 10 ↦ witDyn (b1X p) (witKf (b1X p))
            (b1D0 p (cFromNat ((k.1 - 2) / 2))) ⟨(k.1 - 2) % 2, by omega⟩) =
            fun p ↦ witG0 (b1X p) (b1D0 p (cFromNat ((k.1 - 2) / 2))) from funext fun p ↦ by
          rw [show (⟨(k.1 - 2) % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hm]; simp [witDyn]]
        exact (witG0_cd (pEuc_cd 0) (pEuc_cd _)).continuous
      · rw [show (fun p : Euc 10 ↦ witDyn (b1X p) (witKf (b1X p))
            (b1D0 p (cFromNat ((k.1 - 2) / 2))) ⟨(k.1 - 2) % 2, by omega⟩) =
            fun _ ↦ 0 from funext fun p ↦ by
          rw [show (⟨(k.1 - 2) % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hm]; simp [witDyn, witKf]]
        exact continuous_const
  J_contDiff := b1J_cd; h_contDiff := b1H_cd; g_contDiff := b1G_cd
  kkt_on_K p hp := (isLeConKKTPoint_iff _ _ _ _ _ _ _).mpr ⟨(isLeConFeasible_iff _ _ _ _).mpr
    ⟨fun i ↦ by simp [b1H], fun j ↦ (b1_g_lt_zero hp j).le⟩, fun _ ↦ le_rfl, fun _ ↦ zero_mul _,
    leConKKT_stationarity_of_lag_deriv_zero b1J b1H b1G b1J_cd b1H_cd (b1WStar p) (b1LamStar p) p
      fun q ↦ by
        have hd := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul
          (‖b1U0 q‖ ^ 2 + (1 / 2 : ℝ) * ∑ c : Fin 2 → Fin 2, ‖b1Z1 q c‖ ^ 2)).const_add
          (2 * ‖b1X p‖ ^ 2)
        have hd' : HasDerivAt (fun x ↦ 2 * ‖b1X p‖ ^ 2 + (‖b1U0 q‖ ^ 2 +
            (1 / 2 : ℝ) * ∑ c : Fin 2 → Fin 2, ‖b1Z1 q c‖ ^ 2) * x ^ 2) 0 0 := by
          convert hd using 1; simp
        exact hd'.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
          (b1_lag_along p q t).trans (by ring))⟩
  licq_on_K p hp := (hasLeConLICQ_iff_forall_sum_eq_zero _ _ _ _).mpr fun dlam dmu hzero hsum ↦ by
    have hdmu : dmu = 0 := funext fun j ↦
      hzero j fun hm ↦ (b1_g_lt_zero hp j).ne ((mem_leConActiveSet_iff _ _ _ _).mp hm)
    simp only [hdmu, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hsum
    refine ⟨funext fun i ↦ ?_, hdmu⟩
    have hi_eval := congr_arg (fun L : StrongDual ℝ (Euc 10) ↦
      L (eUnit ⟨2 + i.1, by omega⟩)) hsum
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply] at hi_eval
    have hfd : ∀ i' : Fin 8, fderiv ℝ (fun y ↦ b1H i' (y, p)) (b1WStar p)
        (eUnit ⟨2 + i.1, by omega⟩) = if i' = i then 1 else 0 := fun i' ↦ by
      let c' := cFromNat (i'.1 / 2)
      have hct : (cTo4 c').1 = i'.1 / 2 := cTo4_cFromNat (show i'.1 / 2 < 4 by omega)
      let k' : Fin 10 := ⟨2 + 2 * (cTo4 c').1 + i'.1 % 2, by have := (cTo4 c').isLt; omega⟩
      have hk'_eq : k'.1 = 2 + i'.1 := by dsimp [k']; rw [hct]; omega
      have hheq : (fun y : Euc 10 ↦ b1H i' (y, p)) = fun y ↦ y k' -
          witDyn (b1X p) (b1U0 y) (b1D0 p c') ⟨i'.1 % 2, by omega⟩ := funext fun y ↦ by
        dsimp only [b1H, b1Z1, PiLp.sub_apply, c']
        rcases Nat.mod_two_eq_zero_or_one i'.1 with hm | hm
        · rw [show (⟨i'.1 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hm, show k' = ⟨2 + 2 *
            (cTo4 c').1, by have := (cTo4 c').isLt; omega⟩ from Fin.ext (by simp [k', hm])]; rfl
        · rw [show (⟨i'.1 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hm, show k' = ⟨3 + 2 *
            (cTo4 c').1, by have := (cTo4 c').isLt; omega⟩ from Fin.ext (by simp [k', hm]; omega)]
          rfl
      rw [hheq, fderiv_coord_sub_const_along k' (fun y ↦ witDyn (b1X p) (b1U0 y) (b1D0 p c')
        ⟨i'.1 % 2, by omega⟩) (b1WStar p) (eUnit ⟨2 + i.1, by omega⟩)
        (by rcases Nat.mod_two_eq_zero_or_one i'.1 with hm | hm
            · rw [show (⟨i'.1 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hm]
              simp only [witDyn, mk2_zero]; exact differentiableAt_const _
            · rw [show (⟨i'.1 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hm]
              simp only [witDyn, mk2_one, b1U0]
              exact ((pEuc 1).differentiableAt.const_add _).const_mul _)
        (fun t ↦ by simp [b1U0, eUnit,
          Fin.ne_of_val_ne (show (0 : Fin 10).1 ≠ (⟨2 + i.1, by omega⟩ : Fin 10).1 by
            simp; omega),
          Fin.ne_of_val_ne (show (1 : Fin 10).1 ≠ (⟨2 + i.1, by omega⟩ : Fin 10).1 by
            simp; omega)])]
      simp only [eUnit_apply, Fin.ext_iff, hk'_eq]; split_ifs with h1 h2 <;> simp_all
    simpa [hfd] using hi_eval
  sc_on_K p hp := (hasLeConStrictComplementarity_iff _ _ _ _).mpr fun j hj ↦
    absurd ((mem_leConActiveSet_iff _ _ _ _).mp hj) (b1_g_lt_zero hp j).ne
  ssosc_on_K p _ := (hasLeConSSOSC_iff _ _ _ _ _ _ _).mpr fun q _ hne ↦ by
    have hL2 : ContDiff ℝ 2 (fun y : Euc 10 ↦ leConLagrangian b1J b1H b1G y (b1LamStar p) 0 p) := by
      rw [show (fun y : Euc 10 ↦ leConLagrangian b1J b1H b1G y (b1LamStar p) 0 p) = fun y ↦
          b1J (y, p) + ∑ i, b1LamStar p i * b1H i (y, p) from funext fun y ↦ by
        simp [leConLagrangian_apply]]
      exact (b1J_cd.comp (contDiff_id.prodMk contDiff_const)).add (cd2_sum_univ fun i ↦
        contDiff_const.mul ((b1H_cd i).comp (contDiff_id.prodMk contDiff_const)))
    have hμ : (fun _ : Fin 9 ↦ (0 : ℝ)) = 0 := rfl
    rw [hμ, leConLagrangianSecondDeriv_apply,
      fderiv_fderiv_self_eq_deriv2 hL2 _ _ (b1_lag_along p q)]
    by_contra! hle; exact hne (b1_dw_zero_of_quad_zero (by linarith))
  ms_correspondence x hx _ := b1_corr_common witProb witProb.tree.scenarioDisturbance
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl witProb_disturbanceParam
    (fun _ ↦ rfl) (fun c i hi ↦ by
      rw [Nat.lt_one_iff.mp hi, witProb_scenarioDisturbance]
      exact ⟨⟨c 0, by simp⟩, by simpa [mem_closedBall, dist_zero_right] using wit_dParam_norm _⟩)
    hx
  nom_correspondence x hx _ := b1_corr_common (witProb.nominalEquivalent 0) (fun _ _ ↦ 0)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl witProb_disturbanceParam
    (fun _ ↦ by simp [MultiStageMPCProblem.nominalEquivalent_tree])
    (fun _ _ _ ↦ ⟨⟨0, by simp [witDParam]⟩, by simp⟩) hx
end Horizon1Branch
end Papers.arxiv_2305_19448
