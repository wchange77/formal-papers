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
public import Papers.arxiv_2305_19448.StabilityAssumptions
/-!
# Closed-Loop Foundations, Fully Branched Trees, and Recursive Feasibility
Formalization under standard Lean axioms of Sections 5.0 and 5.2 of Zawadi Mdoe, Dinesh
Krishnamoorthy, and Johannes Jäschke, *Stability Properties of the Adaptive Horizon Multi-Stage
MPC* (`arXiv:2305.19448v1`, `manuscript.tex`, lines 692–724,
787–834): closed-loop adaptive-horizon dynamics and Definitions 7–9 bridges, fully branched
scenario trees, Theorem 4 recursive feasibility (under `N_k - 1 ≤ N_next` and Algorithm 1), and
Assumption 7. Errata documented in `README.md#formalization-notes` and `Algorithm1Counterexample`.
-/
public section
open Filter Metric Set Dynamics Optimization ODE Matrix
open scoped Topology BigOperators Matrix InnerProductSpace
namespace Papers.arxiv_2305_19448
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
section ClosedLoopBridges
variable {C Q : Type*} {nx nu nd : ℕ}
/-- One-step adaptive-horizon multi-stage closed-loop transition $x^+ = f(x, \kappa_N(x), d)$. -/
noncomputable def adaptiveClosedLoopDynamics [Fintype C] [Nonempty C]
    (P : MultiStageMPCProblem C Q nx nu nd) (N : ℕ) (x : Euc nx) (d : Euc nd) : Euc nx :=
  (P.plant (Classical.arbitrary C)).dynamics x (adaptiveFeedback P N x) d
/-- Unfolding identity for `adaptiveClosedLoopDynamics`. -/
theorem adaptiveClosedLoopDynamics_def [Fintype C] [Nonempty C]
    (P : MultiStageMPCProblem C Q nx nu nd) (N : ℕ) (x : Euc nx) (d : Euc nd) :
    adaptiveClosedLoopDynamics P N x d = (P.plant (Classical.arbitrary C)).dynamics x
      (adaptiveFeedback P N x) d := by rfl
/-- Evaluation of `adaptiveClosedLoopDynamics` when all scenarios share `plant`. -/
theorem adaptiveClosedLoopDynamics_eq_plant [Fintype C] [Nonempty C]
    {P : MultiStageMPCProblem C Q nx nu nd} {plant : UncertainPlant nx nu nd}
    (hplant : ∀ c, P.plant c = plant) (N : ℕ) (x : Euc nx) (d : Euc nd) :
    adaptiveClosedLoopDynamics P N x d = plant.dynamics x (adaptiveFeedback P N x) d := by
  rw [adaptiveClosedLoopDynamics_def, hplant]
/-- Autonomous closed-loop dynamics induced by a state-dependent horizon selector `H_state`. -/
noncomputable def stateHorizonClosedLoop [Fintype C] [Nonempty C]
    (P : MultiStageMPCProblem C Q nx nu nd) (H_state : Euc nx → ℕ) (x : Euc nx) (d : Euc nd) :=
  adaptiveClosedLoopDynamics P (H_state x) x d
/-- Unfolding identity for `stateHorizonClosedLoop`. -/
theorem stateHorizonClosedLoop_def [Fintype C] [Nonempty C] (P : MultiStageMPCProblem C Q nx nu nd)
    (H_state : Euc nx → ℕ) (x : Euc nx) (d : Euc nd) :
    stateHorizonClosedLoop P H_state x d = adaptiveClosedLoopDynamics P (H_state x) x d := by rfl
@[simp, grind =] lemma stateHorizonClosedLoop_apply [Fintype C] [Nonempty C]
    (P : MultiStageMPCProblem C Q nx nu nd) (H_state : Euc nx → ℕ) (x : Euc nx) (d : Euc nd) :
    stateHorizonClosedLoop P H_state x d = adaptiveClosedLoopDynamics P (H_state x) x d := by rfl
section ClosedLoopRecursion
variable [Fintype C] [Nonempty C] (P : MultiStageMPCProblem C Q nx nu nd)
  (H : Euc nx → ℕ → Euc nx → ℕ) (x₀ : Euc nx) (N₀ : ℕ) (d_seq : ℕ → Euc nd)
/-- Joint state-and-horizon closed-loop recursion $(x_k, N_k)$ under `H`. -/
noncomputable def adaptiveClosedLoopStateHorizons : ℕ → Euc nx × ℕ
  | 0 => (x₀, N₀)
  | k + 1 => let cur := adaptiveClosedLoopStateHorizons k
    let xnext := adaptiveClosedLoopDynamics P cur.2 cur.1 (d_seq k); (xnext, H cur.1 cur.2 xnext)
/-- Closed-loop state trajectory $k \mapsto x_k$ under adaptive-horizon multi-stage MPC. -/
noncomputable def adaptiveClosedLoopTrajectory (k : ℕ) :=
  (adaptiveClosedLoopStateHorizons P H x₀ N₀ d_seq k).1
/-- Closed-loop prediction horizon sequence $k \mapsto N_k$ under `H`. -/
noncomputable def adaptiveClosedLoopHorizonSeq (k : ℕ) :=
  (adaptiveClosedLoopStateHorizons P H x₀ N₀ d_seq k).2
@[simp, grind =] lemma adaptiveClosedLoopTrajectory_zero :
    adaptiveClosedLoopTrajectory P H x₀ N₀ d_seq 0 = x₀ := by rfl
@[simp, grind =] lemma adaptiveClosedLoopHorizonSeq_zero :
    adaptiveClosedLoopHorizonSeq P H x₀ N₀ d_seq 0 = N₀ := by rfl
@[simp, grind =] lemma adaptiveClosedLoopTrajectory_succ (k : ℕ) :
    adaptiveClosedLoopTrajectory P H x₀ N₀ d_seq (k + 1) = adaptiveClosedLoopDynamics P
      (adaptiveClosedLoopHorizonSeq P H x₀ N₀ d_seq k)
      (adaptiveClosedLoopTrajectory P H x₀ N₀ d_seq k) (d_seq k) := by rfl
@[simp, grind =] lemma adaptiveClosedLoopHorizonSeq_succ (k : ℕ) :
    adaptiveClosedLoopHorizonSeq P H x₀ N₀ d_seq (k + 1) = H
      (adaptiveClosedLoopTrajectory P H x₀ N₀ d_seq k)
      (adaptiveClosedLoopHorizonSeq P H x₀ N₀ d_seq k)
      (adaptiveClosedLoopTrajectory P H x₀ N₀ d_seq (k + 1)) := by rfl
end ClosedLoopRecursion
/-- Exact bridge between `UncertainPlant.rollout` under feedback `κ` and `uncertainRollout`. -/
theorem UncertainPlant.rollout_feedback_eq_uncertainRollout (plant : UncertainPlant nx nu nd)
    (κ : Euc nx → Euc nu) (x₀ : Euc nx) (d : ℕ → Euc nd) :
    let x_cl := uncertainRollout (fun x w ↦ plant.dynamics x (κ x) w) x₀ d
    plant.rollout x₀ (fun k ↦ κ (x_cl k)) d = x_cl := by
  intro x_cl; funext k; induction k with | zero => simp [x_cl] | succ k ih => simp [x_cl, ih]
/-- State-dependent horizon specialization of `adaptiveClosedLoopTrajectory`. -/
theorem adaptiveClosedLoopTrajectory_eq_uncertainRollout [Fintype C] [Nonempty C]
    (P : MultiStageMPCProblem C Q nx nu nd) (H_state : Euc nx → ℕ) (x₀ : Euc nx)
    (d_seq : ℕ → Euc nd) :
    (∀ k, adaptiveClosedLoopHorizonSeq P (fun _ _ xn ↦ H_state xn) x₀ (H_state x₀) d_seq k =
      H_state (adaptiveClosedLoopTrajectory P (fun _ _ xn ↦ H_state xn) x₀ (H_state x₀) d_seq k))
      ∧ adaptiveClosedLoopTrajectory P (fun _ _ xn ↦ H_state xn) x₀ (H_state x₀) d_seq =
      uncertainRollout (stateHorizonClosedLoop P H_state) x₀ d_seq :=
  have hN := fun k ↦ by cases k <;> rfl
  ⟨hN, funext fun k ↦ by
    induction k with | zero => simp | succ k ih => simp [stateHorizonClosedLoop_apply, hN k, ih]⟩
/-- Definition 8 bridge: `Dynamics.IsRegionalISpS` specialized to `stateHorizonClosedLoop`. -/
theorem isRegionalISpS_stateHorizonClosedLoop_iff [Fintype C] [Nonempty C]
    (P : MultiStageMPCProblem C Q nx nu nd) (H_state : Euc nx → ℕ) (Γ : Set (Euc nx))
    (d₀ : Euc nd) (Ω : Set (Euc nd)) : IsRegionalISpS (stateHorizonClosedLoop P H_state) Γ d₀ Ω ↔
      0 ∈ Γ ∧ d₀ ∈ Ω ∧ IsRobustPositiveInvariantSet (stateHorizonClosedLoop P H_state) univ Ω Γ ∧
      ∃ (β : ℝ → ℕ → ℝ) (γ : ℝ → ℝ) (c : ℝ), IsDiscreteClassKL β ∧ IsClassK γ ∧ 0 ≤ c ∧
        ∀ x₀ ∈ Γ, ∀ d : ℕ → Euc nd, (∀ j, d j ∈ Ω) → ∀ k : ℕ,
          ‖uncertainRollout (stateHorizonClosedLoop P H_state) x₀ d k‖ ≤
            β ‖x₀‖ k + γ (disturbancePrefixSup d d₀ k) + c := isRegionalISpS_iff
/-- Definition 9 bridge: `Dynamics.IsISpSLyapunovFun` specialized to `stateHorizonClosedLoop`. -/
theorem isISpSLyapunovFun_stateHorizonClosedLoop_iff [Fintype C] [Nonempty C]
    (P : MultiStageMPCProblem C Q nx nu nd) (H_state : Euc nx → ℕ) (Γ Θ : Set (Euc nx))
    (d₀ : Euc nd) (Ω : Set (Euc nd)) (V : Euc nx → ℝ) :
    IsISpSLyapunovFun (stateHorizonClosedLoop P H_state) Γ Θ d₀ Ω V ↔
      d₀ ∈ Ω ∧ IsRobustPositiveInvariantSet (stateHorizonClosedLoop P H_state) univ Ω Γ ∧
      Θ ⊆ Γ ∧ IsCompact Θ ∧ (0 : Euc nx) ∈ interior Θ ∧
      ∃ (α₁ α₂ α₃ σ : ℝ → ℝ) (c₁ c₂ : ℝ),
        IsClassKInf α₁ ∧ IsClassKInf α₂ ∧ IsClassKInf α₃ ∧ IsClassK σ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
        (∀ x ∈ Γ, α₁ ‖x‖ ≤ V x) ∧ (∀ x ∈ Θ, V x ≤ α₂ ‖x‖ + c₁) ∧
        (∀ x ∈ Γ, ∀ d ∈ Ω, V (stateHorizonClosedLoop P H_state x d) - V x ≤
          -α₃ ‖x‖ + σ ‖d - d₀‖ + c₂) := isISpSLyapunovFun_iff
end ClosedLoopBridges
section RecursiveFeasibility
variable {C Q : Type*} {nx nu nd : ℕ}
/-- Structural full-branching shift property up to horizon `M`. -/
def HasFullBranchingUpTo (tree : ScenarioTree C Q nd) (M : ℕ) : Prop :=
  ∀ (r₀ : Q) (c : C), ∃ c_lift : C, tree.scenarioDisturbance c_lift 0 = tree.disturbanceParam r₀ ∧
    ∀ i, i + 1 < M → tree.scenarioDisturbance c_lift (i + 1) = tree.scenarioDisturbance c i
/-- Unfolding identity for `HasFullBranchingUpTo`. -/
theorem hasFullBranchingUpTo_def (tree : ScenarioTree C Q nd) (M : ℕ) :
    HasFullBranchingUpTo tree M = (∀ (r₀ : Q) (c : C), ∃ c' : C,
    tree.scenarioDisturbance c' 0 = tree.disturbanceParam r₀ ∧
    ∀ i, i + 1 < M → tree.scenarioDisturbance c' (i + 1) = tree.scenarioDisturbance c i) := by rfl
@[simp, grind =] lemma hasFullBranchingUpTo_iff {tree : ScenarioTree C Q nd} {M : ℕ} :
    HasFullBranchingUpTo tree M ↔ ∀ (r₀ : Q) (c : C), ∃ c' : C,
    tree.scenarioDisturbance c' 0 = tree.disturbanceParam r₀ ∧
    ∀ i, i + 1 < M → tree.scenarioDisturbance c' (i + 1) = tree.scenarioDisturbance c i := by rfl
section FullyBranchedConstruct
variable (ω_step : Q → ℝ) (dParam : Q → Euc nd) (M : ℕ) (r_def : Q)
/-- Canonical fully branched scenario tree on `(Fin M → Q)` at horizon `M`. -/
noncomputable def fullyBranchedScenarioTree : ScenarioTree (Fin M → Q) Q nd where
  weight c := ∏ i : Fin M, ω_step (c i); disturbanceParam := dParam; robustHorizon := M
  scenarioDisturbance c i := if h : i < M then dParam (c ⟨i, h⟩) else dParam r_def
  leafRealization c := if h : 0 < M then c ⟨M - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else r_def
@[simp, grind =] lemma fullyBranchedScenarioTree_weight (c : Fin M → Q) :
    (fullyBranchedScenarioTree ω_step dParam M r_def).weight c = ∏ i : Fin M, ω_step (c i) := by rfl
@[simp, grind =] lemma fullyBranchedScenarioTree_disturbanceParam :
    (fullyBranchedScenarioTree ω_step dParam M r_def).disturbanceParam = dParam := by rfl
@[simp, grind =] lemma fullyBranchedScenarioTree_robustHorizon :
    (fullyBranchedScenarioTree ω_step dParam M r_def).robustHorizon = M := by rfl
@[simp, grind =] lemma fullyBranchedScenarioTree_scenarioDisturbance (c : Fin M → Q) (i : ℕ) :
    (fullyBranchedScenarioTree ω_step dParam M r_def).scenarioDisturbance c i =
      if h : i < M then dParam (c ⟨i, h⟩) else dParam r_def := by rfl
/-- `fullyBranchedScenarioTree` has `IsFullyBranchedTree` at horizon `M`. -/
theorem isFullyBranchedTree_fullyBranchedScenarioTree : IsFullyBranchedTree
    (fullyBranchedScenarioTree ω_step dParam M r_def) M := isFullyBranchedTree_iff.mpr rfl
/-- `fullyBranchedScenarioTree` satisfies `HasFullBranchingUpTo` at horizon `M`. -/
theorem hasFullBranchingUpTo_fullyBranchedScenarioTree (hM : 0 < M) : HasFullBranchingUpTo
    (fullyBranchedScenarioTree ω_step dParam M r_def) M := hasFullBranchingUpTo_iff.mpr
  fun r₀ c ↦ ⟨fun j ↦ if (j : ℕ) = 0 then r₀ else c ⟨(j : ℕ) - 1, by omega⟩, by simp [hM],
    fun i hi ↦ by simp [hi, show i < M by omega]⟩
end FullyBranchedConstruct
section FullyBranchedTheorems
variable {P : MultiStageMPCProblem C Q nx nu nd} {plant : UncertainPlant nx nu nd}
  {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {ψ : Euc nx → Euc nd → ℝ} {d₀ : Euc nd}
  {Xf_r : Q → Set (Euc nx)} {Xf : Set (Euc nx)} {κ_f : Euc nx → Euc nu}
  {α_pψ α_qψ σ_qψ : ℝ → ℝ} {Nmin Nmax : ℕ}
/-- **Theorem 4**: recursive feasibility on a fully branched
scenario tree. -/
theorem recursiveFeasibility_fullyBranched {N_k N_next : ℕ} {x_k : Euc nx}
    {z : C → ℕ → Euc nx} {ν : C → ℕ → Euc nu} (hplant : ∀ c, P.plant c = plant)
    (hXf : ∀ c, P.terminalSet c = Xf) (hNmin : 0 < Nmin)
    (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf κ_f
      α_pψ α_qψ σ_qψ) (hbranch : HasFullBranchingUpTo P.tree Nmax)
    (hdist : ∀ c i, i < Nmax → P.tree.scenarioDisturbance c i ∈
      range P.tree.disturbanceParam ∧ P.tree.scenarioDisturbance c i ∈ plant.disturbanceSet)
    (hNk_hi : N_k ≤ Nmax) (hfeas : IsMultiStageFeasible (P.withHorizon N_k) x_k z ν)
    (hNnext : N_next ∈ admissibleHorizons Nmin Nmax)
    (hNT : ∃ N_T ≤ min (N_k - 1) N_next, ∀ c : C, z c (N_T + 1) ∈ Xf) (r₀ : Q) (c₀ : C) :
    N_next ∈ feasibleHorizons P Nmin Nmax
      (plant.dynamics x_k (ν c₀ 0) (P.tree.disturbanceParam r₀)) := by
  obtain ⟨N_T, hNT_le, hNT_Xf⟩ := hNT; classical
  have hNT1 := hNT_le.trans (min_le_left _ _); have hNT2 := hNT_le.trans (min_le_right _ _)
  have hNnext_bounds := (mem_admissibleHorizons_iff Nmin Nmax N_next).mp hNnext
  have hf := (isMultiStageFeasible_iff _ _ _ _).mp hfeas
  simp only [MultiStageMPCProblem.withHorizon_horizon] at hf
  choose clift hclift0 hclift_succ using (hasFullBranchingUpTo_iff.mp hbranch) r₀
  let x_next := plant.dynamics x_k (ν c₀ 0) (P.tree.disturbanceParam r₀)
  let tailX : C → ℕ → Euc nx := fun c ↦ Nat.rec (z (clift c) (N_T + 1)) fun j s ↦
    plant.dynamics s (κ_f s) (P.tree.scenarioDisturbance c (N_T + j))
  let z' : C → ℕ → Euc nx := fun c i ↦ if i ≤ N_T then z (clift c) (i + 1) else tailX c (i - N_T)
  let ν' : C → ℕ → Euc nu := fun c i ↦ if i < N_T then ν (clift c) (i + 1) else κ_f (z' c i)
  have hz'0 : ∀ c : C, z' c 0 = x_next := fun c ↦ by
    simp only [z', x_next, Nat.zero_le, ↓reduceIte, zero_add]
    rw [hf.2.1 (clift c) 0 hf.1, MultiStageMPCProblem.withHorizon_plant, hplant, hf.2.2.1 (clift c),
      hfeas.root_input_eq (clift c) c₀, MultiStageMPCProblem.withHorizon_tree, hclift0 c]
  have htail_Xf : ∀ c j, N_T + j ≤ Nmax → tailX c j ∈ Xf := fun c j ↦ by
    induction j with
    | zero => exact fun _ ↦ hNT_Xf (clift c)
    | succ j ih => intro hj; obtain ⟨r, hr⟩ := (hdist c (N_T + j) (by omega)).1
                   dsimp only [tailX]; rw [← hr]; exact ht.step_mem_terminal _ (ih (by omega)) r
  have hz'_tail : ∀ c i, N_T ≤ i → z' c i = tailX c (i - N_T) := fun c i hle ↦ by
    rcases eq_or_lt_of_le hle with rfl | hlt <;> simp [z', tailX, *]
  have hz'_Xf : ∀ c i, N_T ≤ i → i ≤ Nmax → z' c i ∈ Xf := fun c i hlo hhi ↦
    hz'_tail c i hlo ▸ htail_Xf c (i - N_T) (by omega)
  have hz'_dyn : ∀ c i, i < N_next → z' c (i + 1) = ((P.withHorizon N_next).plant c).dynamics
      (z' c i) (ν' c i) ((P.withHorizon N_next).tree.scenarioDisturbance c i) := fun c i hi ↦ by
    simp only [MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.withHorizon_tree,
      hplant c]; by_cases hi_lt : i < N_T
    · have hi1 : i + 1 ≤ N_T := hi_lt; simp only [z', ν', hi_lt, hi_lt.le, hi1, ↓reduceIte]
      rw [hf.2.1 (clift c) (i + 1) (by omega), MultiStageMPCProblem.withHorizon_plant, hplant,
        MultiStageMPCProblem.withHorizon_tree, hclift_succ c i (by omega)]
    · have hle : N_T ≤ i := Nat.le_of_not_lt hi_lt; simp only [ν', hi_lt, ↓reduceIte]
      rw [hz'_tail c (i + 1) (by omega), show i + 1 - N_T = (i - N_T) + 1 by omega,
        hz'_tail c i hle]; dsimp only [tailX]; rw [show N_T + (i - N_T) = i by omega]
  have hz'_X : ∀ c i, i ≤ N_next → z' c i ∈ ((P.withHorizon N_next).plant c).stateSet := fun c i h ↦
    by simp only [MultiStageMPCProblem.withHorizon_plant, hplant c]; dsimp only [z']; split_ifs
       · simpa [hplant (clift c)] using hf.2.2.2.2.1 (clift c) (i + 1) (by omega)
       · exact ht.terminal_subset_stateSet (htail_Xf c (i - N_T) (by omega))
  have hν'_U : ∀ c i, i < N_next → ν' c i ∈ ((P.withHorizon N_next).plant c).inputSet := fun c i h ↦
    by simp only [MultiStageMPCProblem.withHorizon_plant, hplant c]; dsimp only [ν']; split_ifs
       · simpa [hplant (clift c)] using hf.2.2.2.2.2.1 (clift c) (i + 1) (by omega)
       · exact ht.terminalFeedback_mem _ (hz'_Xf c i (by omega) (by omega))
  have hnac' : ∀ c c' i, i < N_next → z' c i = z' c' i → ν' c i = ν' c' i := fun c c' i _ hz ↦ by
    by_cases hlt : i < N_T
    · simp only [ν', hlt, hlt.le, z', ↓reduceIte] at hz ⊢
      exact hf.2.2.2.1 (clift c) (clift c') (i + 1) (by omega) hz
    · simp only [ν', hlt, ↓reduceIte, hz]
  exact (mem_feasibleHorizons_iff P Nmin Nmax x_next N_next).mpr ⟨hNnext, z', ν',
    (isMultiStageFeasible_iff (P.withHorizon N_next) x_next z' ν').mpr
      ⟨lt_of_lt_of_le hNmin hNnext_bounds.1, hz'_dyn, hz'0, hnac', hz'_X, hν'_U,
        fun c i hi ↦ by simpa [hplant c] using hdist c i (lt_of_lt_of_le hi hNnext_bounds.2),
        fun c ↦ by simpa [hXf c] using hz'_Xf c N_next hNT2 hNnext_bounds.2⟩⟩
/-- Unconditional recursive feasibility corollary of Theorem 4 when `N_k - 1 ≤ N_next`. -/
theorem recursiveFeasibility_fullyBranched_of_pred_le {N_k N_next : ℕ} {x_k : Euc nx}
    {z : C → ℕ → Euc nx} {ν : C → ℕ → Euc nu} (hplant : ∀ c, P.plant c = plant)
    (hXf : ∀ c, P.terminalSet c = Xf) (hNmin : 0 < Nmin)
    (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf κ_f
      α_pψ α_qψ σ_qψ) (hbranch : HasFullBranchingUpTo P.tree Nmax)
    (hdist : ∀ c i, i < Nmax → P.tree.scenarioDisturbance c i ∈
      range P.tree.disturbanceParam ∧ P.tree.scenarioDisturbance c i ∈ plant.disturbanceSet)
    (hNk_hi : N_k ≤ Nmax) (hfeas : IsMultiStageFeasible (P.withHorizon N_k) x_k z ν)
    (hNnext : N_next ∈ admissibleHorizons Nmin Nmax) (hpred : N_k - 1 ≤ N_next) (r₀ : Q) (c₀ : C) :
    N_next ∈ feasibleHorizons P Nmin Nmax
      (plant.dynamics x_k (ν c₀ 0) (P.tree.disturbanceParam r₀)) := by
  have hf := (isMultiStageFeasible_iff _ _ _ _).mp hfeas
  exact recursiveFeasibility_fullyBranched hplant hXf hNmin ht hbranch hdist hNk_hi hfeas hNnext
    ⟨N_k - 1, le_min le_rfl hpred, fun c ↦ by
      rw [show N_k - 1 + 1 = N_k from Nat.sub_add_cancel hf.1, ← hXf c]; exact hf.2.2.2.2.2.2.2 c⟩
    r₀ c₀
/-- **Assumption 7**: regional recursive feasibility on `Γ`. -/
structure RecursiveFeasibilityAssumption [Fintype C] [Nonempty C]
    (P : MultiStageMPCProblem C Q nx nu nd) (plant : UncertainPlant nx nu nd) (Nmin Nmax : ℕ)
    (H : Euc nx → ℕ → Euc nx → ℕ) (Γ : Set (Euc nx)) : Prop where
  domain_subset_stateSet : Γ ⊆ plant.stateSet
  zero_mem_domain : (0 : Euc nx) ∈ Γ
  init_feasible : ∀ x₀ ∈ Γ, Nmax ∈ feasibleHorizons P Nmin Nmax x₀
  step_domain : ∀ x_k ∈ Γ, ∀ N_k ∈ feasibleHorizons P Nmin Nmax x_k, ∀ r : Q,
    plant.dynamics x_k (adaptiveFeedback P N_k x_k) (P.tree.disturbanceParam r) ∈ Γ
  step_feasible : ∀ x_k ∈ Γ, ∀ N_k ∈ feasibleHorizons P Nmin Nmax x_k, ∀ r : Q,
    let x_next := plant.dynamics x_k (adaptiveFeedback P N_k x_k) (P.tree.disturbanceParam r)
    H x_k N_k x_next ∈ feasibleHorizons P Nmin Nmax x_next
/-- Multi-step closed-loop domain invariance and horizon feasibility under Assumption 7. -/
theorem RecursiveFeasibilityAssumption.trajectory_feasible [Fintype C] [Nonempty C]
    {H : Euc nx → ℕ → Euc nx → ℕ} {Γ : Set (Euc nx)} (hplant : ∀ c, P.plant c = plant)
    (hrf : RecursiveFeasibilityAssumption P plant Nmin Nmax H Γ) {x₀ : Euc nx} (hx₀ : x₀ ∈ Γ)
    (r_seq : ℕ → Q) (k : ℕ) : let d_seq := fun j ↦ P.tree.disturbanceParam (r_seq j)
    adaptiveClosedLoopTrajectory P H x₀ Nmax d_seq k ∈ Γ ∧ adaptiveClosedLoopHorizonSeq P H x₀ Nmax
      d_seq k ∈ feasibleHorizons P Nmin Nmax (adaptiveClosedLoopTrajectory P H x₀ Nmax d_seq k) :=
  by intro d_seq; induction k with
    | zero => exact ⟨hx₀, hrf.init_feasible x₀ hx₀⟩
    | succ k ih =>
      simp only [adaptiveClosedLoopTrajectory_succ, adaptiveClosedLoopHorizonSeq_succ,
        adaptiveClosedLoopDynamics_eq_plant hplant]
      exact ⟨hrf.step_domain _ ih.1 _ ih.2 (r_seq k), hrf.step_feasible _ ih.1 _ ih.2 (r_seq k)⟩
/-- Theorem 4 discharges Assumption 7 on the maximal `Nmax`-feasible set whenever the horizon
selector preserves `N_k - 1 ≤ H x_k N_k x_next`, deriving optimal attainment from `hb`. -/
theorem recursiveFeasibilityAssumption_of_fullyBranched_of_pred_le [Fintype C] [Nonempty C]
    {H : Euc nx → ℕ → Euc nx → ℕ}
    (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax)
    (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf κ_f
      α_pψ α_qψ σ_qψ) (hbranch : HasFullBranchingUpTo P.tree Nmax)
    (hdist : ∀ c i, i < Nmax → P.tree.scenarioDisturbance c i ∈
      range P.tree.disturbanceParam ∧ P.tree.scenarioDisturbance c i ∈ plant.disturbanceSet)
    (hH_adm : ∀ x_k N_k x_next, H x_k N_k x_next ∈ admissibleHorizons Nmin Nmax)
    (hH_pred : ∀ x_k ∈ plant.stateSet, ∀ N_k ∈ feasibleHorizons P Nmin Nmax x_k, ∀ r : Q,
      let x_next := plant.dynamics x_k (adaptiveFeedback P N_k x_k) (P.tree.disturbanceParam r)
      N_k - 1 ≤ H x_k N_k x_next) :
    RecursiveFeasibilityAssumption P plant Nmin Nmax H
      {x ∈ plant.stateSet | Nmax ∈ feasibleHorizons P Nmin Nmax x} := by
  have hNmax_adm := (mem_admissibleHorizons_iff Nmin Nmax Nmax).mpr ⟨hb.Nmin_le_Nmax, le_rfl⟩
  have h0Xf : (0 : Euc nx) ∈ Xf := interior_subset ht.zero_mem_interior_terminal
  have h0_feas : Nmax ∈ feasibleHorizons P Nmin Nmax 0 := by
    let z0 : C → ℕ → Euc nx := fun c ↦ Nat.rec 0 fun i s ↦
      plant.dynamics s (κ_f s) (P.tree.scenarioDisturbance c i)
    have hz0_Xf : ∀ c i, i ≤ Nmax → z0 c i ∈ Xf := fun c i ↦ by
      induction i with | zero => intro _; exact h0Xf | succ i ih =>
        intro hi; obtain ⟨r, hr⟩ := (hdist c i (by omega)).1
        dsimp only [z0]; rw [← hr]; exact ht.step_mem_terminal _ (ih (by omega)) r
    exact (mem_feasibleHorizons_iff P Nmin Nmax 0 Nmax).mpr ⟨hNmax_adm, z0,
      fun c i ↦ κ_f (z0 c i), (isMultiStageFeasible_iff _ _ _ _).mpr ⟨lt_of_lt_of_le hb.Nmin_pos
        hb.Nmin_le_Nmax, fun c i _ ↦ by simp [hb.plant_eq c, z0], fun _ ↦ rfl,
        fun _ _ _ _ hz ↦ congrArg κ_f hz,
        fun c i hi ↦ by simpa [hb.plant_eq c] using ht.terminal_subset_stateSet (hz0_Xf c i hi),
        fun c i hi ↦ by simpa [hb.plant_eq c] using ht.terminalFeedback_mem _ (hz0_Xf c i hi.le),
        fun c i hi ↦ by simpa [hb.plant_eq c] using hdist c i hi,
        fun c ↦ by simpa [hb.terminalSet_eq c] using hz0_Xf c Nmax le_rfl⟩⟩
  have hstep : ∀ x_k ∈ plant.stateSet, ∀ N_k ∈ feasibleHorizons P Nmin Nmax x_k, ∀ r : Q,
      let x_next := plant.dynamics x_k (adaptiveFeedback P N_k x_k) (P.tree.disturbanceParam r)
      (x_next ∈ plant.stateSet ∧ Nmax ∈ feasibleHorizons P Nmin Nmax x_next) ∧
        H x_k N_k x_next ∈ feasibleHorizons P Nmin Nmax x_next := fun x_k hx_k N_k hNk r ↦ by
    have hNk_p := (mem_feasibleHorizons_iff P Nmin Nmax x_k N_k).mp hNk
    let c₀ := Classical.arbitrary C
    obtain ⟨z, ν, hopt, hfb⟩ := adaptiveFeedback_spec
      ⟨_, _, (hb.kkt_branch N_k hNk_p.1).some.ms_optimal hx_k hNk_p.2⟩
    have hf := (isMultiStageOptimal_iff _ _ _ _).mp hopt |>.1
    have hhi := ((mem_admissibleHorizons_iff Nmin Nmax N_k).mp hNk_p.1).2
    have hfeas_Nmax := recursiveFeasibility_fullyBranched_of_pred_le hb.plant_eq hb.terminalSet_eq
      hb.Nmin_pos ht hbranch hdist hhi hf hNmax_adm (by omega) r c₀
    have hres := recursiveFeasibility_fullyBranched_of_pred_le hb.plant_eq hb.terminalSet_eq
      hb.Nmin_pos ht hbranch hdist hhi hf (hH_adm x_k N_k _)
      (hfb c₀ ▸ hH_pred x_k hx_k N_k hNk r) r c₀
    rw [hfb c₀] at hfeas_Nmax hres
    obtain ⟨z', _, hf'⟩ := ((mem_feasibleHorizons_iff P Nmin Nmax _ Nmax).mp hfeas_Nmax).2
    have hf'_p := (isMultiStageFeasible_iff _ _ _ _).mp hf'
    have hx_n := hf'_p.2.2.2.2.1 c₀ 0 (Nat.zero_le _)
    rw [MultiStageMPCProblem.withHorizon_plant, hb.plant_eq c₀, hf'_p.2.2.1 c₀] at hx_n
    exact ⟨⟨hx_n, hfeas_Nmax⟩, hres⟩
  exact ⟨fun _ hx ↦ hx.1, ⟨ht.terminal_subset_stateSet h0Xf, h0_feas⟩, fun _ hx ↦ hx.2,
    fun x hx N hN r ↦ (hstep x hx.1 N hN r).1, fun x hx N hN r ↦ (hstep x hx.1 N hN r).2⟩
/-- Algorithm 1 (`algorithm1HorizonUpdate`) discharges Assumption 7 on a fully branched tree
whenever `N_k - 1 ≤ algorithm1HorizonUpdate`. -/
theorem recursiveFeasibilityAssumption_of_algorithm1_of_pred_le [Fintype C] [Nonempty C]
    [Fintype Q] [Nonempty Q] {nw np : ℕ}
    (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax)
    (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf κ_f
      α_pψ α_qψ σ_qψ) (hbranch : HasFullBranchingUpTo P.tree Nmax)
    (hdist : ∀ c i, i < Nmax → P.tree.scenarioDisturbance c i ∈
      range P.tree.disturbanceParam ∧ P.tree.scenarioDisturbance c i ∈ plant.disturbanceSet)
    (w₀ : Euc nx → ℕ → Euc nw) (Dw : Euc nx → ℕ → Euc np →L[ℝ] Euc nw)
    (encode : Euc nx → ℕ → Euc nx → Euc np) (extract : Euc nx → ℕ → Euc nw → C → ℕ → Euc nx)
    (hH_pred : ∀ x_k ∈ plant.stateSet, ∀ N_k ∈ feasibleHorizons P Nmin Nmax x_k,
      N_k - 1 ≤ algorithm1HorizonUpdate plant P.tree.disturbanceParam P.tree.leafRealization
        (fun _ ↦ Xf) (w₀ x_k N_k) (Dw x_k N_k) (encode x_k N_k) (extract x_k N_k) N_k Nmin Nmax
        x_k (adaptiveFeedback P N_k x_k)) :
    RecursiveFeasibilityAssumption P plant Nmin Nmax
      (fun x N _ ↦ algorithm1HorizonUpdate plant P.tree.disturbanceParam P.tree.leafRealization
        (fun _ ↦ Xf) (w₀ x N) (Dw x N) (encode x N) (extract x N) N Nmin Nmax x
        (adaptiveFeedback P N x))
      {x ∈ plant.stateSet | Nmax ∈ feasibleHorizons P Nmin Nmax x} :=
  recursiveFeasibilityAssumption_of_fullyBranched_of_pred_le hb ht hbranch hdist
    (fun x N _ ↦ algorithm1HorizonUpdate_mem_admissibleHorizons plant P.tree.disturbanceParam
      P.tree.leafRealization (fun _ ↦ Xf) (w₀ x N) (Dw x N) (encode x N) (extract x N)
      hb.Nmin_le_Nmax x (adaptiveFeedback P N x))
    (fun x_k hx_k N_k hNk _ ↦ hH_pred x_k hx_k N_k hNk)
end FullyBranchedTheorems
end RecursiveFeasibility
end Papers.arxiv_2305_19448
