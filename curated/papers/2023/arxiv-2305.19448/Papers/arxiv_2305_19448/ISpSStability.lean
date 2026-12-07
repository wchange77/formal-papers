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
import Mathlib.Analysis.Convex.Hull
/-!
# Input-to-State Practical Stability of Adaptive-Horizon Multi-Stage MPC
Formalization under standard Lean axioms of Section 5.3 of Zawadi Mdoe, Dinesh Krishnamoorthy,
and Johannes Jäschke, *Stability Properties of the Adaptive Horizon Multi-Stage MPC*
(`arXiv:2305.19448v1`, `manuscript.tex`, lines 835–1024):
`nominalLQRState`, `nominalLQRCost`, Lemma 3 (`effect_of_linearization_on_costs`), Assumption 8,
Theorem 5 (`isps_stability_adaptive_horizon_multistage_mpc`, and
`isISpSLyapunovFun_and_isRegionalISpS_of_stateHorizonPolicy`); the joint 2D nonlinear witness lives
in `Papers.arxiv_2305_19448.StabilityWitness`. Source discrepancies documented in
`README.md#formalization-notes` and
`StabilityCounterexamples`.
-/
public section
open Filter Metric Set Dynamics Optimization ODE Matrix
open scoped Topology BigOperators Matrix InnerProductSpace
namespace Papers.arxiv_2305_19448
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

section SharedHelpers
variable {C Q : Type*} {nx nu nd : ℕ} {P : MultiStageMPCProblem C Q nx nu nd}
  {plant : UncertainPlant nx nu nd} {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {ψ : Euc nx → Euc nd → ℝ}
  {dParam : Q → Euc nd} {d₀ : Euc nd} {Xf_r : Q → Set (Euc nx)} {Xf : Set (Euc nx)}
  {κ_s κ_f : Euc nx → Euc nu} {α_p α_q σ_q α_pψ α_qψ σ_qψ : ℝ → ℝ} {r_nom : Q} {Nmin Nmax : ℕ}
private lemma nomLQR_mem_Xf (ht : TerminalConditionsAssumption plant ℓ ψ dParam d₀ Xf_r Xf κ_f
    α_pψ α_qψ σ_qψ) (hr : d₀ = dParam r_nom) {x : Euc nx} (hx : x ∈ Xf) (i : ℕ) :
    uncertainRollout (fun s (_ : Unit) ↦ plant.dynamics s (κ_f s) d₀) x (fun _ ↦ ()) i ∈ Xf := by
  induction i with | zero => simpa using hx | succ i ih =>
    rw [uncertainRollout_succ]; simpa [hr] using ht.step_mem_terminal _ ih r_nom
private lemma nomFeas_unpack {N : ℕ} {x : Euc nx} {z : ℕ → Euc nx} {ν : ℕ → Euc nu}
    (hf : IsNominalFeasible (standardNominalProblem plant ℓ ψ Xf N d₀) x z ν) :
    0 < N ∧ z 0 = x ∧ (∀ i < N, z (i + 1) = plant.dynamics (z i) (ν i) d₀) ∧
      (∀ i ≤ N, z i ∈ plant.stateSet) ∧ (∀ i < N, ν i ∈ plant.inputSet) ∧
      d₀ ∈ plant.disturbanceSet ∧ z N ∈ Xf := by
  simpa only [standardNominalProblem_plant, standardNominalProblem_terminalSet,
    standardNominalProblem_horizon, standardNominalProblem_nominalDisturbance] using
    (isNominalFeasible_iff _ _ _ _).mp hf
private lemma nomFeas_mk {N : ℕ} {x : Euc nx} {z : ℕ → Euc nx} {ν : ℕ → Euc nu}
    (h : 0 < N ∧ z 0 = x ∧ (∀ i < N, z (i + 1) = plant.dynamics (z i) (ν i) d₀) ∧
      (∀ i ≤ N, z i ∈ plant.stateSet) ∧ (∀ i < N, ν i ∈ plant.inputSet) ∧
      d₀ ∈ plant.disturbanceSet ∧ z N ∈ Xf) :
    IsNominalFeasible (standardNominalProblem plant ℓ ψ Xf N d₀) x z ν :=
  (isNominalFeasible_iff _ _ _ _).mpr (by simpa only [standardNominalProblem_plant,
    standardNominalProblem_terminalSet, standardNominalProblem_horizon,
    standardNominalProblem_nominalDisturbance] using h)
private lemma nomObj_eq {N : ℕ} {z : ℕ → Euc nx} {ν : ℕ → Euc nu} :
    nominalObjective (standardNominalProblem plant ℓ ψ Xf N d₀) z ν =
      ψ (z N) d₀ + ∑ i ∈ Finset.range N, ℓ (z i) (ν i) d₀ := by simp [nominalObjective_def]
private lemma bddBelow_zero_nom (hs : StageCostProperty plant ℓ dParam d₀ κ_s α_p α_q σ_q)
    (ht : TerminalConditionsAssumption plant ℓ ψ dParam d₀ Xf_r Xf κ_f α_pψ α_qψ σ_qψ)
    (hr : d₀ = dParam r_nom) (N : ℕ) (x : Euc nx) :
    let S := standardNominalProblem plant ℓ ψ Xf N d₀
    (∀ z ν, IsNominalFeasible S x z ν → 0 ≤ nominalObjective S z ν) ∧
      BddBelow {v : ℝ | ∃ z ν, IsNominalFeasible S x z ν ∧ nominalObjective S z ν = v} :=
  have hnn : ∀ z ν, IsNominalFeasible (standardNominalProblem plant ℓ ψ Xf N d₀) x z ν →
      0 ≤ nominalObjective (standardNominalProblem plant ℓ ψ Xf N d₀) z ν := fun z ν hf ↦ by
    have p := nomFeas_unpack hf; rw [nomObj_eq, hr]
    exact add_nonneg ((ht.isClassKInf_pψ.isClassK.nonneg (norm_nonneg _)).trans
      (ht.terminalCost_lower _ p.2.2.2.2.2.2 r_nom)) (Finset.sum_nonneg fun i hi ↦
      (hs.isClassKInf_p.isClassK.nonneg (norm_nonneg _)).trans (hs.stageCost_lower _ (p.2.2.2.1 i
        (Finset.mem_range.mp hi).le) _ (p.2.2.2.2.1 i (Finset.mem_range.mp hi)) r_nom))
  ⟨hnn, ⟨0, fun _ ⟨z, ν, hf, hv⟩ ↦ hv ▸ hnn z ν hf⟩⟩
private lemma adaptiveValue_nom_eq [Fintype C] [Nonempty C] (hb : BasicStabilityAssumptions P plant
    ℓ ψ Xf d₀ Nmin Nmax) (hr : d₀ = P.tree.disturbanceParam r_nom) (hs : StageCostProperty plant ℓ
    P.tree.disturbanceParam d₀ κ_s α_p α_q σ_q) (ht : TerminalConditionsAssumption plant ℓ ψ
    P.tree.disturbanceParam d₀ Xf_r Xf κ_f α_pψ α_qψ σ_qψ) (N : ℕ) (x : Euc nx) : adaptiveValue
    (P.nominalEquivalent d₀) N x = nominalValue (standardNominalProblem plant ℓ ψ Xf N d₀) x :=
  adaptiveValue_nominalEquivalent_eq_nominalValue P plant ℓ ψ Xf d₀ N x hb.plant_eq hb.stageCost_eq
    hb.terminalCost_eq hb.terminalSet_eq hb.weight_nonneg hb.weight_sum_eq_one hb.nominal_mem.1
    (bddBelow_zero_nom hs ht hr N x).2
private lemma msFeas_nom_of_nominal [Fintype C] [Nonempty C] (hb : BasicStabilityAssumptions P plant
    ℓ ψ Xf d₀ Nmin Nmax) {N : ℕ} {x : Euc nx} {z : ℕ → Euc nx} {ν : ℕ → Euc nu}
    (hf : IsNominalFeasible (standardNominalProblem plant ℓ ψ Xf N d₀) x z ν) :
    ∃ z' ν', IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x z' ν' :=
  let S := standardNominalProblem plant ℓ ψ Xf N d₀
  have hP : (P.nominalEquivalent d₀).withHorizon N = MultiStageMPCProblem.ofPlant S.plant
      S.stageCost S.terminalCost (fun _ ↦ S.terminalSet) (P.tree.withNominalDisturbance d₀)
      S.horizon := by
    ext c <;> simp [S, hb.plant_eq, hb.stageCost_eq, hb.terminalCost_eq, hb.terminalSet_eq]
  ⟨fun _ ↦ z, fun _ ↦ ν, hP ▸ (isMultiStageFeasible_ofPlant_const_iff S
    (P.tree.withNominalDisturbance d₀) (fun _ _ _ ↦ by simp [S])
    (by simpa [S] using hb.nominal_mem.1) _ _).mpr hf⟩
private lemma msFeas_nom_of_scenario [Fintype C] [Nonempty C]
    (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax) {N : ℕ} {x : Euc nx}
    (hN : N ≤ Nmax) {c_nom : C} (hc : ∀ i < Nmax, P.tree.scenarioDisturbance c_nom i = d₀)
    (hfeas : ∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν) :
    ∃ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x z ν := by
  obtain ⟨z, ν, hf⟩ := hfeas; have p := (isMultiStageFeasible_iff _ _ _ _).mp hf
  exact msFeas_nom_of_nominal hb (nomFeas_mk ⟨p.1, p.2.2.1 c_nom,
    (fun i hi ↦ by simpa [hb.plant_eq c_nom, hc i (by omega)] using p.2.1 c_nom i hi),
    (by simpa [hb.plant_eq c_nom] using p.2.2.2.2.1 c_nom),
    (by simpa [hb.plant_eq c_nom] using p.2.2.2.2.2.1 c_nom), hb.nominal_mem.2,
    (by simpa [hb.terminalSet_eq c_nom] using p.2.2.2.2.2.2.2 c_nom)⟩)
end SharedHelpers
section NominalLQRAndLemma3
variable {C Q : Type*} {nx nu nd : ℕ}
/-- Nominal closed-loop terminal rollout $z^0_{i+1} = f(z^0_i, \kappa_f(z^0_i), d^0)$ from `x`. -/
noncomputable def nominalLQRState (plant : UncertainPlant nx nu nd) (d₀ : Euc nd)
    (κ_f : Euc nx → Euc nu) (x : Euc nx) : ℕ → Euc nx :=
  uncertainRollout (fun s (_ : Unit) ↦ plant.dynamics s (κ_f s) d₀) x (fun _ ↦ ())
/-- Unfolding identity for `nominalLQRState`. -/
theorem nominalLQRState_def (plant : UncertainPlant nx nu nd) (d₀ : Euc nd)
    (κ_f : Euc nx → Euc nu) (x : Euc nx) : nominalLQRState plant d₀ κ_f x =
      uncertainRollout (fun s (_ : Unit) ↦ plant.dynamics s (κ_f s) d₀) x (fun _ ↦ ()) := by rfl
@[simp, grind =] lemma nominalLQRState_zero (plant : UncertainPlant nx nu nd) (d₀ : Euc nd)
    (κ_f : Euc nx → Euc nu) (x : Euc nx) : nominalLQRState plant d₀ κ_f x 0 = x := by
  rw [nominalLQRState_def, uncertainRollout_zero]
@[simp, grind =] lemma nominalLQRState_succ (plant : UncertainPlant nx nu nd) (d₀ : Euc nd)
    (κ_f : Euc nx → Euc nu) (x : Euc nx) (i : ℕ) : nominalLQRState plant d₀ κ_f x (i + 1) =
      plant.dynamics (nominalLQRState plant d₀ κ_f x i) (κ_f (nominalLQRState plant d₀ κ_f x i))
        d₀ := by rw [nominalLQRState_def, uncertainRollout_succ]
/-- Addition law `nominalLQRState ... x (m + j) = nominalLQRState ... (z⁰ m) j`. -/
theorem nominalLQRState_add (plant : UncertainPlant nx nu nd) (d₀ : Euc nd)
    (κ_f : Euc nx → Euc nu) (x : Euc nx) (m j : ℕ) : nominalLQRState plant d₀ κ_f x (m + j) =
      nominalLQRState plant d₀ κ_f (nominalLQRState plant d₀ κ_f x m) j := by
  induction j with | zero => simp | succ j ih =>
    rw [Nat.add_succ, nominalLQRState_succ, nominalLQRState_succ, ih]
/-- Equation (20) linearized-plus-residual step identity for `nominalLQRState` under `-K z`. -/
theorem nominalLQRState_succ_eq_closedLoop_split (plant : UncertainPlant nx nu nd) (d₀ : Euc nd)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (x : Euc nx) (i : ℕ) :
    nominalLQRState plant d₀ (terminalFeedbackLaw K) x (i + 1) =
      (closedLoopMatrix plant.dynamics d₀ K).toEuclideanLin
        (nominalLQRState plant d₀ (terminalFeedbackLaw K) x i) +
      nonlinearResidual plant.dynamics (nominalLQRState plant d₀ (terminalFeedbackLaw K) x i)
        (terminalFeedbackLaw K (nominalLQRState plant d₀ (terminalFeedbackLaw K) x i)) d₀ := by
  rw [nominalLQRState_succ]; exact closedLoop_split plant.dynamics d₀ K _
/-- Nominal LQR cost $V_N^{\mathrm{lqr}}(x, \mathbf{d}^0)$. -/
noncomputable def nominalLQRCost (plant : UncertainPlant nx nu nd)
    (ℓ : Euc nx → Euc nu → Euc nd → ℝ) (ψ : Euc nx → Euc nd → ℝ) (d₀ : Euc nd)
    (κ_f : Euc nx → Euc nu) (N : ℕ) (x : Euc nx) : ℝ :=
  let z₀ := nominalLQRState plant d₀ κ_f x
  ψ (z₀ N) d₀ + ∑ i ∈ Finset.range N, ℓ (z₀ i) (κ_f (z₀ i)) d₀
/-- Unfolding identity for `nominalLQRCost`. -/
theorem nominalLQRCost_def (plant : UncertainPlant nx nu nd) (ℓ : Euc nx → Euc nu → Euc nd → ℝ)
    (ψ : Euc nx → Euc nd → ℝ) (d₀ : Euc nd) (κ_f : Euc nx → Euc nu) (N : ℕ) (x : Euc nx) :
    nominalLQRCost plant ℓ ψ d₀ κ_f N x = ψ (nominalLQRState plant d₀ κ_f x N) d₀ +
      ∑ i ∈ Finset.range N, ℓ (nominalLQRState plant d₀ κ_f x i)
        (κ_f (nominalLQRState plant d₀ κ_f x i)) d₀ := by rfl
/-- Exact scenario-weighted representation of `nominalLQRCost` matching Equation (20). -/
theorem nominalLQRCost_eq_weighted_sum [Fintype C] (ω : C → ℝ) (hsum : ∑ c : C, ω c = 1)
    (plant : UncertainPlant nx nu nd) (ℓ : Euc nx → Euc nu → Euc nd → ℝ) (ψ : Euc nx → Euc nd → ℝ)
    (d₀ : Euc nd) (κ_f : Euc nx → Euc nu) (N : ℕ) (x : Euc nx) :
    nominalLQRCost plant ℓ ψ d₀ κ_f N x = ∑ c : C, ω c * (ψ (nominalLQRState plant d₀ κ_f x N) d₀ +
      ∑ i ∈ Finset.range N,
        ℓ (nominalLQRState plant d₀ κ_f x i) (κ_f (nominalLQRState plant d₀ κ_f x i)) d₀) := by
  rw [← Finset.sum_mul, hsum, one_mul, nominalLQRCost_def]
/-- Explicit $\alpha_{q,\psi}$-form of **Lemma 3**: inside
`Xf`, `nominalLQRCost` and nominal `adaptiveValue` lie between `0` and `ψ x d₀ ≤ α_qψ ‖x‖`. -/
theorem effect_of_linearization_on_costs_with_terminalBound [Fintype C]
    {P : MultiStageMPCProblem C Q nx nu nd} {plant : UncertainPlant nx nu nd}
    {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {ψ : Euc nx → Euc nd → ℝ} {Xf_r : Q → Set (Euc nx)}
    {Xf : Set (Euc nx)} {d₀ : Euc nd} {κ_s κ_f : Euc nx → Euc nu}
    {α_p α_q σ_q α_pψ α_qψ σ_qψ : ℝ → ℝ} {r_nom : Q}
    (hplant : ∀ c, P.plant c = plant) (hℓ : ∀ c, P.stageCost c = ℓ)
    (hψ : ∀ c, P.terminalCost c = ψ) (hXf : ∀ c, P.terminalSet c = Xf)
    (hw : ∀ c, 0 ≤ P.tree.weight c) (hsum : ∑ c : C, P.tree.weight c = 1)
    (hr_nom : d₀ = P.tree.disturbanceParam r_nom) (hd₀_set : d₀ ∈ plant.disturbanceSet)
    (hs : StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s α_p α_q σ_q)
    (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf κ_f
      α_pψ α_qψ σ_qψ) {x : Euc nx} (hx : x ∈ Xf) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ adaptiveValue (P.nominalEquivalent d₀) N x ∧
      adaptiveValue (P.nominalEquivalent d₀) N x ≤ nominalLQRCost plant ℓ ψ d₀ κ_f N x ∧
      nominalLQRCost plant ℓ ψ d₀ κ_f N x ≤ ψ x d₀ ∧
      |nominalLQRCost plant ℓ ψ d₀ κ_f N x - ψ x d₀| ≤ α_qψ ‖x‖ ∧
      |ψ x d₀ - adaptiveValue (P.nominalEquivalent d₀) N x| ≤ α_qψ ‖x‖ := by
  let S := standardNominalProblem plant ℓ ψ Xf N d₀; let z₀ := nominalLQRState plant d₀ κ_f x
  have hz := nomLQR_mem_Xf ht hr_nom hx
  have hf : IsNominalFeasible S x z₀ (fun i ↦ κ_f (z₀ i)) := nomFeas_mk ⟨hN,
    nominalLQRState_zero _ _ _ _, fun i _ ↦ nominalLQRState_succ _ _ _ _ i, fun i _ ↦
    ht.terminal_subset_stateSet (hz i), fun i _ ↦ ht.terminalFeedback_mem _ (hz i), hd₀_set, hz N⟩
  obtain ⟨hnn, hbdd⟩ := bddBelow_zero_nom hs ht hr_nom N x
  have heq := adaptiveValue_nominalEquivalent_eq_nominalValue P plant ℓ ψ Xf d₀ N x hplant hℓ hψ hXf
    hw hsum ⟨r_nom, hr_nom.symm⟩ hbdd
  have hlqr : ∀ m, nominalLQRCost plant ℓ ψ d₀ κ_f m x ≤ ψ x d₀ := fun m ↦ by
    induction m with | zero => simp [nominalLQRCost_def] | succ m ih =>
      rw [nominalLQRCost_def, Finset.sum_range_succ, nominalLQRState_succ]
      have hc := ht.clf_descent (z₀ m) (hz m) r_nom; rw [← hr_nom] at hc
      linarith [nominalLQRCost_def plant ℓ ψ d₀ κ_f m x]
  have hψ_ub : ψ x d₀ ≤ α_qψ ‖x‖ := by
    have h1 := ht.terminalCost_upper x hx r_nom
    rwa [← hr_nom, sub_self, norm_zero, ht.isClassK_σψ.map_zero, add_zero] at h1
  have hval_nn := heq ▸ le_nominalValue ⟨z₀, _, hf⟩ hnn
  have hval_le : adaptiveValue (P.nominalEquivalent d₀) N x ≤ nominalLQRCost plant ℓ ψ d₀ κ_f N x :=
    heq ▸ (nominalValue_le hf hbdd).trans_eq (by simp [S, nomObj_eq, nominalLQRCost_def, z₀])
  have hlqr_N := hlqr N; have h0 := hnn z₀ _ hf
  exact ⟨hval_nn, hval_le, hlqr_N,
    by rw [abs_of_nonpos (by linarith)]; linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩
/-- **Lemma 3**: existence of $\alpha_n, \alpha_v \in
\mathcal{K}_\infty$ bounding $|V_N^{\mathrm{lqr}}(x, \mathbf{d}^0) - \psi(x, d^0)|$ and
$|\psi(x, d^0) - V_N^{\mathrm{ahm}}(x, \mathbf{d}^0)|$ on `Xf` across all `N ≥ 1`. -/
theorem effect_of_linearization_on_costs [Fintype C]
    {P : MultiStageMPCProblem C Q nx nu nd} {plant : UncertainPlant nx nu nd}
    {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {ψ : Euc nx → Euc nd → ℝ} {Xf_r : Q → Set (Euc nx)}
    {Xf : Set (Euc nx)} {d₀ : Euc nd} {κ_s κ_f : Euc nx → Euc nu}
    {α_p α_q σ_q α_pψ α_qψ σ_qψ : ℝ → ℝ} {r_nom : Q}
    (hplant : ∀ c, P.plant c = plant) (hℓ : ∀ c, P.stageCost c = ℓ)
    (hψ : ∀ c, P.terminalCost c = ψ) (hXf : ∀ c, P.terminalSet c = Xf)
    (hw : ∀ c, 0 ≤ P.tree.weight c) (hsum : ∑ c : C, P.tree.weight c = 1)
    (hr_nom : d₀ = P.tree.disturbanceParam r_nom) (hd₀_set : d₀ ∈ plant.disturbanceSet)
    (hs : StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s α_p α_q σ_q)
    (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf κ_f
      α_pψ α_qψ σ_qψ) :
    ∃ α_n α_v : ℝ → ℝ, IsClassKInf α_n ∧ IsClassKInf α_v ∧ ∀ x ∈ Xf, ∀ N : ℕ, 1 ≤ N →
      0 ≤ adaptiveValue (P.nominalEquivalent d₀) N x ∧
      adaptiveValue (P.nominalEquivalent d₀) N x ≤ nominalLQRCost plant ℓ ψ d₀ κ_f N x ∧
      nominalLQRCost plant ℓ ψ d₀ κ_f N x ≤ ψ x d₀ ∧
      |nominalLQRCost plant ℓ ψ d₀ κ_f N x - ψ x d₀| ≤ α_n ‖x‖ ∧
      |ψ x d₀ - adaptiveValue (P.nominalEquivalent d₀) N x| ≤ α_v ‖x‖ :=
  ⟨α_qψ, α_qψ, ht.isClassKInf_qψ, ht.isClassKInf_qψ, fun _ hx _ hN ↦
    effect_of_linearization_on_costs_with_terminalBound hplant hℓ hψ hXf hw hsum hr_nom hd₀_set hs
      ht hx hN⟩
/-- Monotone nonincrease of `nominalLQRCost` in the horizon `N` on `Xf` from Assumption 6D. -/
theorem nominalLQRCost_antitone {plant : UncertainPlant nx nu nd}
    {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {ψ : Euc nx → Euc nd → ℝ} {dParam : Q → Euc nd}
    {Xf_r : Q → Set (Euc nx)} {Xf : Set (Euc nx)} {κ_f : Euc nx → Euc nu}
    {α_pψ α_qψ σ_qψ : ℝ → ℝ} {r_nom : Q} {d₀ : Euc nd}
    (ht : TerminalConditionsAssumption plant ℓ ψ dParam d₀ Xf_r Xf κ_f α_pψ α_qψ σ_qψ)
    (hr_nom : d₀ = dParam r_nom) {x : Euc nx} (hx : x ∈ Xf) {m n : ℕ} (hmn : m ≤ n) :
    nominalLQRCost plant ℓ ψ d₀ κ_f n x ≤ nominalLQRCost plant ℓ ψ d₀ κ_f m x := by
  have hstep : ∀ d : ℕ, nominalLQRCost plant ℓ ψ d₀ κ_f (m + d) x ≤
      nominalLQRCost plant ℓ ψ d₀ κ_f m x := fun d ↦ by
    induction d with | zero => simp | succ d ih =>
      have hc := ht.clf_descent (nominalLQRState plant d₀ κ_f x (m + d))
        (nomLQR_mem_Xf ht hr_nom hx (m + d)) r_nom
      rw [← hr_nom] at hc; rw [← Nat.add_assoc]
      have hmds := nominalLQRCost_def plant ℓ ψ d₀ κ_f (m + d + 1) x
      rw [Finset.sum_range_succ, nominalLQRState_succ] at hmds
      linarith [nominalLQRCost_def plant ℓ ψ d₀ κ_f (m + d) x]
  simpa only [Nat.add_sub_cancel' hmn] using hstep (n - m)
/-- Monotone nonincrease of `adaptiveValue (P.nominalEquivalent d₀)` in the horizon on `Xf`. -/
theorem adaptiveValue_nominalEquivalent_antitone [Fintype C] [Nonempty C]
    {P : MultiStageMPCProblem C Q nx nu nd} {plant : UncertainPlant nx nu nd}
    {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {ψ : Euc nx → Euc nd → ℝ} {Xf_r : Q → Set (Euc nx)}
    {Xf : Set (Euc nx)} {d₀ : Euc nd} {κ_s κ_f : Euc nx → Euc nu}
    {α_p α_q σ_q α_pψ α_qψ σ_qψ : ℝ → ℝ} {r_nom : Q} {Nmin Nmax : ℕ}
    (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax)
    (hr_nom : d₀ = P.tree.disturbanceParam r_nom)
    (hs : StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s α_p α_q σ_q)
    (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf κ_f
      α_pψ α_qψ σ_qψ) {x : Euc nx} (hx : x ∈ Xf) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    adaptiveValue (P.nominalEquivalent d₀) n x ≤ adaptiveValue (P.nominalEquivalent d₀) m x := by
  rw [adaptiveValue_nom_eq hb hr_nom hs ht n x, adaptiveValue_nom_eq hb hr_nom hs ht m x]
  let Sn := standardNominalProblem plant ℓ ψ Xf n d₀
  let Sm := standardNominalProblem plant ℓ ψ Xf m d₀; let z₀ := nominalLQRState plant d₀ κ_f x
  have hm₀ : IsNominalFeasible Sm x z₀ (fun i ↦ κ_f (z₀ i)) := nomFeas_mk
    ⟨hm, uncertainRollout_zero _ _ _, fun i _ ↦ nominalLQRState_succ _ _ _ _ i,
    fun i _ ↦ ht.terminal_subset_stateSet (nomLQR_mem_Xf ht hr_nom hx i),
    fun i _ ↦ ht.terminalFeedback_mem _ (nomLQR_mem_Xf ht hr_nom hx i),
    hb.nominal_mem.2, nomLQR_mem_Xf ht hr_nom hx m⟩
  refine le_nominalValue ⟨z₀, _, hm₀⟩ fun z ν hf ↦ ?_
  have p := nomFeas_unpack hf; let zl := nominalLQRState plant d₀ κ_f (z m)
  let z' := fun i ↦ if i ≤ m then z i else zl (i - m)
  let ν' := fun i ↦ if i < m then ν i else κ_f (z' i)
  have hzm : ∀ j, z' (m + j) = zl j := fun j ↦ by cases j with
    | zero => simp [z', zl]
    | succ j => simp [z', show ¬ (m + (j + 1) ≤ m) by omega, show m + (j + 1) - m = j + 1 by omega]
  have hf_n : IsNominalFeasible Sn x z' ν' := nomFeas_mk (by
    refine ⟨lt_of_lt_of_le hm hmn, by simp [z', p.2.1], fun i _ ↦ ?_, fun i _ ↦ ?_,
      fun i _ ↦ ?_, hb.nominal_mem.2, ?_⟩
    · by_cases hi : i < m
      · have hi1 : i + 1 ≤ m := hi; simp [z', ν', hi, hi.le, hi1, p.2.2.1 i hi]
      · have h1 := hzm (i - m + 1); have h2 := hzm (i - m)
        rw [show m + (i - m + 1) = i + 1 by omega] at h1
        rw [show m + (i - m) = i by omega] at h2
        simp only [ν', hi, ↓reduceIte]; rw [h1, h2]; exact nominalLQRState_succ _ _ _ _ _
    · dsimp only [z']; split_ifs; · exact p.2.2.2.1 i (by assumption)
      · exact ht.terminal_subset_stateSet (nomLQR_mem_Xf ht hr_nom p.2.2.2.2.2.2 _)
    · dsimp only [ν']; split_ifs; · exact p.2.2.2.2.1 i (by assumption)
      · dsimp only [z']; split_ifs
        · exact (show i = m by omega) ▸ ht.terminalFeedback_mem _ p.2.2.2.2.2.2
        · exact ht.terminalFeedback_mem _ (nomLQR_mem_Xf ht hr_nom p.2.2.2.2.2.2 _)
    · rw [show n = m + (n - m) by omega, hzm]; exact nomLQR_mem_Xf ht hr_nom p.2.2.2.2.2.2 _)
  have hns : nominalObjective Sn z' ν' = (∑ i ∈ Finset.range m, ℓ (z i) (ν i) d₀) +
      nominalLQRCost plant ℓ ψ d₀ κ_f (n - m) (z m) := by
    simp only [Sn, nomObj_eq, nominalLQRCost_def]
    conv_lhs => rw [show n = m + (n - m) by omega, Finset.sum_range_add]
    have h1 : ∑ i ∈ Finset.range m, ℓ (z' i) (ν' i) d₀ = ∑ i ∈ Finset.range m, ℓ (z i) (ν i) d₀ :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' := Finset.mem_range.mp hi; simp [z', ν', hi', hi'.le]
    have h2 : ∑ j ∈ Finset.range (n - m), ℓ (z' (m + j)) (ν' (m + j)) d₀ =
        ∑ j ∈ Finset.range (n - m), ℓ (zl j) (κ_f (zl j)) d₀ := Finset.sum_congr rfl fun j _ ↦ by
      simp [ν', show ¬ (m + j < m) by omega, hzm j]
    rw [h1, h2, hzm (n - m)]; ring
  have hant := nominalLQRCost_antitone ht hr_nom p.2.2.2.2.2.2 (Nat.zero_le (n - m))
  have h0 : nominalLQRCost plant ℓ ψ d₀ κ_f 0 (z m) = ψ (z m) d₀ := by simp [nominalLQRCost_def]
  exact (nominalValue_le hf_n (bddBelow_zero_nom hs ht hr_nom n x).2).trans (by
    rw [hns, show nominalObjective Sm z ν = ψ (z m) d₀ +
      ∑ i ∈ Finset.range m, ℓ (z i) (ν i) d₀ from nomObj_eq]; linarith)
end NominalLQRAndLemma3
section Assumption8AndNominalExtraction
variable {C Q : Type*} {nx nu nd : ℕ}
/-- **Assumption 8**: negligible terminal nonlinear
approximation error (21a)–(21b) along nominal optimal solutions under horizon updates `H`. -/
structure NominalNonlinearEffectsAssumption [Fintype C] [Nonempty C]
    (P : MultiStageMPCProblem C Q nx nu nd) (plant : UncertainPlant nx nu nd)
    (ℓ : Euc nx → Euc nu → Euc nd → ℝ) (ψ : Euc nx → Euc nd → ℝ) (Xf : Set (Euc nx))
    (d₀ : Euc nd) (Nmin Nmax : ℕ) (H : Euc nx → ℕ → Euc nx → ℕ) (Γ : Set (Euc nx))
    (α_p α_n α_v α_3 : ℝ → ℝ) : Prop where
  isClassKInf_3 : IsClassKInf α_3
  nondec_bound : ∀ x_k ∈ Γ, ∀ N_k ∈ feasibleHorizons P Nmin Nmax x_k, ∀ z₀ ν₀,
    IsNominalOptimal (standardNominalProblem plant ℓ ψ Xf N_k d₀) x_k z₀ ν₀ → ∀ r : Q,
      let x_next := plant.dynamics x_k (adaptiveFeedback P N_k x_k) (P.tree.disturbanceParam r)
      N_k ≤ H x_k N_k x_next → α_n ‖z₀ N_k‖ - α_p ‖x_k‖ ≤ -α_3 ‖x_k‖
  dec_bound : ∀ x_k ∈ Γ, ∀ N_k ∈ feasibleHorizons P Nmin Nmax x_k, ∀ z₀ ν₀,
    IsNominalOptimal (standardNominalProblem plant ℓ ψ Xf N_k d₀) x_k z₀ ν₀ → ∀ r : Q,
      let x_next := plant.dynamics x_k (adaptiveFeedback P N_k x_k) (P.tree.disturbanceParam r)
      H x_k N_k x_next < N_k →
        z₀ (H x_k N_k x_next + 1) ∈ Xf ∧ α_v ‖z₀ (H x_k N_k x_next + 1)‖ - α_p ‖x_k‖ ≤ -α_3 ‖x_k‖
/-- Any scenario tree with `HasFullBranchingUpTo tree M` contains a constant-nominal scenario. -/
theorem exists_nominalScenario_of_hasFullBranchingUpTo [Nonempty C]
    {tree : ScenarioTree C Q nd} {M : ℕ} (hbranch : HasFullBranchingUpTo tree M) (r_nom : Q) :
    ∃ c_nom : C, ∀ i < M, tree.scenarioDisturbance c_nom i = tree.disturbanceParam r_nom := by
  suffices ∀ m ≤ M, ∃ c_m : C, ∀ i < m,
      tree.scenarioDisturbance c_m i = tree.disturbanceParam r_nom from this M le_rfl
  intro m; induction m with
  | zero => exact fun _ ↦ ⟨Classical.arbitrary C, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm; obtain ⟨c_m, hc_m⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨c_lift, h0, hsucc⟩ := (hasFullBranchingUpTo_iff.mp hbranch) r_nom c_m
    exact ⟨c_lift, fun j hj ↦ by cases j with
      | zero => exact h0 | succ i => rw [hsucc i (by omega)]; exact hc_m i (by omega)⟩
end Assumption8AndNominalExtraction
section Theorem5Stability
variable {C Q : Type*} {nx nu nd : ℕ} {P : MultiStageMPCProblem C Q nx nu nd}
  {plant : UncertainPlant nx nu nd} {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {ψ : Euc nx → Euc nd → ℝ}
  {Xf_r : Q → Set (Euc nx)} {Xf : Set (Euc nx)} {d₀ : Euc nd} {κ_s κ_f : Euc nx → Euc nu}
  {α_p α_q σ_q α_pψ α_qψ σ_qψ α_3 : ℝ → ℝ} {r_nom : Q} {Nmin Nmax : ℕ}
  {H : Euc nx → ℕ → Euc nx → ℕ} {Γ : Set (Euc nx)}
/-- Theorem 5 lower bound (Equation (22)): $\alpha_p(\|x_k\|) \leq V_N^{\mathrm{ahm}}(x_k)$. -/
theorem adaptiveValue_lower_bound [Fintype C] [Nonempty C]
    (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax) (hs : StageCostProperty plant ℓ
    P.tree.disturbanceParam d₀ κ_s α_p α_q σ_q) (ht : TerminalConditionsAssumption plant ℓ ψ
    P.tree.disturbanceParam d₀ Xf_r Xf κ_f α_pψ α_qψ σ_qψ) {N : ℕ} {x_k : Euc nx}
    (hN : N ∈ feasibleHorizons P Nmin Nmax x_k) : α_p ‖x_k‖ ≤ adaptiveValue P N x_k := by
  obtain ⟨_, hfeas⟩ := (mem_feasibleHorizons_iff P Nmin Nmax x_k N).mp hN
  rw [adaptiveValue_def]; refine le_multiStageValue hfeas fun z ν hf ↦ ?_
  have p := (isMultiStageFeasible_iff _ _ _ _).mp hf; rw [multiStageObjective_of_pos p.1]
  have ht_c : ∀ c : C, α_p ‖x_k‖ ≤ (P.withHorizon N).terminalCost c (z c N)
      ((P.withHorizon N).tree.scenarioDisturbance c (N - 1)) + ∑ i ∈ Finset.range N,
      (P.withHorizon N).stageCost c (z c i) (ν c i)
        ((P.withHorizon N).tree.scenarioDisturbance c i) := fun c ↦ by
    obtain ⟨rN, hrN⟩ := (p.2.2.2.2.2.2.1 c (N - 1) (Nat.sub_lt p.1 zero_lt_one)).1
    have hψ : 0 ≤ ψ (z c N) (P.tree.scenarioDisturbance c (N - 1)) := hrN ▸
      (ht.isClassKInf_pψ.isClassK.nonneg (norm_nonneg _)).trans
        (ht.terminalCost_lower _ (hb.terminalSet_eq c ▸ p.2.2.2.2.2.2.2 c) rN)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp p.1)
    rw [Finset.sum_range_succ']; simp only [MultiStageMPCProblem.withHorizon_terminalCost,
      MultiStageMPCProblem.withHorizon_stageCost, MultiStageMPCProblem.withHorizon_tree,
      hb.terminalCost_eq c, hb.stageCost_eq c]
    obtain ⟨r₀, hr₀⟩ := (p.2.2.2.2.2.2.1 c 0 (Nat.succ_pos m)).1
    have h0 : α_p ‖x_k‖ ≤ ℓ (z c 0) (ν c 0) (P.tree.scenarioDisturbance c 0) := by
      rw [p.2.2.1 c, ← show P.tree.disturbanceParam r₀ = P.tree.scenarioDisturbance c 0 from hr₀]
      exact hs.stageCost_lower x_k (p.2.2.1 c ▸ hb.plant_eq c ▸ p.2.2.2.2.1 c 0 (Nat.zero_le _))
        _ (hb.plant_eq c ▸ p.2.2.2.2.2.1 c 0 (Nat.succ_pos m)) r₀
    have htl : 0 ≤ ∑ k ∈ Finset.range m, ℓ (z c (k + 1)) (ν c (k + 1))
        (P.tree.scenarioDisturbance c (k + 1)) := Finset.sum_nonneg fun k hk ↦ by
      have hk' := Nat.succ_lt_succ (Finset.mem_range.mp hk)
      obtain ⟨rk, hrk⟩ := (p.2.2.2.2.2.2.1 c (k + 1) hk').1
      rw [← show P.tree.disturbanceParam rk = P.tree.scenarioDisturbance c (k + 1) from hrk]
      exact (hs.isClassKInf_p.isClassK.nonneg (norm_nonneg _)).trans (hs.stageCost_lower _
        (hb.plant_eq c ▸ p.2.2.2.2.1 c (k + 1) hk'.le) _ (hb.plant_eq c ▸ p.2.2.2.2.2.1 c _ hk')
        rk)
    linarith
  calc α_p ‖x_k‖ = ∑ c : C, P.tree.weight c * α_p ‖x_k‖ := by
        rw [← Finset.sum_mul, hb.weight_sum_eq_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (ht_c c) (hb.weight_nonneg c)
/-- Theorem 5 terminal and global upper bounds (Equations (23a)–(23c)). -/
theorem adaptiveValue_terminal_upper_bound [Fintype C] [Nonempty C] [Fintype Q] [Nonempty Q]
    (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax) (hr_nom : d₀ =
    P.tree.disturbanceParam r_nom) (hs : StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s
    α_p α_q σ_q) (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf
    κ_f α_pψ α_qψ σ_qψ) :
    ∃ Lvd > (0 : ℝ), ∃ M_max ≥ (0 : ℝ), ∃ α₂_glob : ℝ → ℝ, IsClassKInf α₂_glob ∧
      (∀ x ∈ Xf, ∀ N ∈ feasibleHorizons P Nmin Nmax x,
        adaptiveValue P N x ≤ α_qψ ‖x‖ + Lvd * disturbanceDiameter P.tree.disturbanceParam) ∧
      (∀ x ∈ plant.stateSet, ∀ N ∈ feasibleHorizons P Nmin Nmax x,
        adaptiveValue P N x ≤
          min M_max (α₂_glob ‖x‖ + Lvd * disturbanceDiameter P.tree.disturbanceParam)) := by
  obtain ⟨_, _, Lvd, _, _, hLvd, _, _, _, _, hsens_vd⟩ :=
    sensitivity_lipschitz_of_basicStabilityAssumptions hb
  obtain ⟨M_max, hM_nn, _, _, hM_val⟩ := uniform_cost_bound_of_basicStabilityAssumptions hb
  have hc₁ : 0 ≤ Lvd * disturbanceDiameter P.tree.disturbanceParam :=
    mul_nonneg hLvd.le (disturbanceDiameter_nonneg _)
  have hXf : ∀ x ∈ Xf, ∀ N ∈ feasibleHorizons P Nmin Nmax x,
      adaptiveValue P N x ≤ α_qψ ‖x‖ + Lvd * disturbanceDiameter P.tree.disturbanceParam :=
    fun x hx N hN ↦ by
      obtain ⟨hNa, hfeas⟩ := (mem_feasibleHorizons_iff P Nmin Nmax x N).mp hN
      have hN1 := Nat.succ_le_of_lt
        (lt_of_lt_of_le hb.Nmin_pos ((mem_admissibleHorizons_iff Nmin Nmax N).mp hNa).1)
      have hdiff := le_of_abs_le (hsens_vd N hNa x (ht.terminal_subset_stateSet hx) hfeas
        (msFeas_nom_of_nominal hb (nomFeas_mk ⟨hN1, uncertainRollout_zero _ _ _,
          fun i _ ↦ uncertainRollout_succ _ _ _ i,
          fun i _ ↦ ht.terminal_subset_stateSet (nomLQR_mem_Xf ht hr_nom hx i),
          fun i _ ↦ ht.terminalFeedback_mem _ (nomLQR_mem_Xf ht hr_nom hx i),
          hb.nominal_mem.2, nomLQR_mem_Xf ht hr_nom hx N⟩)))
      have hl3 := effect_of_linearization_on_costs_with_terminalBound hb.plant_eq hb.stageCost_eq
        hb.terminalCost_eq hb.terminalSet_eq hb.weight_nonneg hb.weight_sum_eq_one hr_nom
        hb.nominal_mem.2 hs ht hx hN1
      have hψ : ψ x d₀ ≤ α_qψ ‖x‖ := by
        have h1 := ht.terminalCost_upper x hx r_nom
        rwa [← hr_nom, sub_self, norm_zero, ht.isClassK_σψ.map_zero, add_zero] at h1
      linarith [hl3.2.1, hl3.2.2.1]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp ht.zero_mem_interior_terminal)
  let sl := max M_max 1 / r
  have hsl : 0 < sl := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right M_max 1)) hr
  refine ⟨Lvd, hLvd, M_max, hM_nn, fun s ↦ α_qψ s + sl * s,
    ht.isClassKInf_qψ.add (ODE.isClassKInf_mul_left hsl), hXf, fun x hx N hN ↦ ?_⟩
  have hNhi := ((mem_admissibleHorizons_iff Nmin Nmax N).mp
    ((mem_feasibleHorizons_iff P Nmin Nmax x N).mp hN).1).2
  refine le_min (hM_val N hNhi x).2.2.1 ?_
  by_cases hxr : ‖x‖ < r
  · exact (hXf x (hball (by simpa [mem_ball, dist_zero_right] using hxr)) N hN).trans
      (by linarith [mul_nonneg hsl.le (norm_nonneg x)])
  · have h1 : max M_max 1 ≤ sl * ‖x‖ := (show max M_max 1 = sl * r by dsimp [sl]; field_simp
      [hr.ne']).trans_le (mul_le_mul_of_nonneg_left (not_lt.mp hxr) hsl.le)
    linarith [(hM_val N hNhi x).2.2.1, le_max_left M_max 1,
      ht.isClassKInf_qψ.isClassK.nonneg (norm_nonneg x), hc₁]
/-- Case 1 nominal descent (`N_next < N_k`, Equations (26a)–(26d)) for arbitrary `α_v`. -/
theorem adaptiveValue_nominal_descent_lt [Fintype C] [Nonempty C] {α_v : ℝ → ℝ}
    (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax) (hr_nom : d₀ =
    P.tree.disturbanceParam r_nom) (hs : StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s
    α_p α_q σ_q) (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf
    κ_f α_pψ α_qψ σ_qψ) (hα_v : IsClassKInf α_v)
    (hl3_v : ∀ x ∈ Xf, ∀ N ∈ admissibleHorizons Nmin Nmax,
      |ψ x d₀ - adaptiveValue (P.nominalEquivalent d₀) N x| ≤ α_v ‖x‖)
    {N_k N_next : ℕ} {x_k : Euc nx} {z₀ : ℕ → Euc nx} {ν₀ : ℕ → Euc nu}
    (hopt : IsNominalOptimal (standardNominalProblem plant ℓ ψ Xf N_k d₀) x_k z₀ ν₀)
    (hNk_le : N_k ≤ Nmax) (hNnext_pos : 0 < N_next) (hlt : N_next < N_k)
    (hXf_sub : z₀ (N_next + 1) ∈ Xf) :
    (z₀ 1 ∈ plant.stateSet ∧
      ∃ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N_next) (z₀ 1) z ν) ∧
    adaptiveValue (P.nominalEquivalent d₀) N_next (z₀ 1) -
      adaptiveValue (P.nominalEquivalent d₀) N_k x_k ≤ -α_p ‖x_k‖ + α_v ‖z₀ (N_next + 1)‖ := by
  obtain ⟨hf₀, hobj₀⟩ := (isNominalOptimal_iff _ _ _ _).mp hopt; have p := nomFeas_unpack hf₀
  let zh := fun i ↦ z₀ (i + 1); let νh := fun i ↦ ν₀ (i + 1)
  have hf_h : IsNominalFeasible (standardNominalProblem plant ℓ ψ Xf N_next d₀) (z₀ 1) zh νh :=
    nomFeas_mk ⟨hNnext_pos, rfl, fun i hi ↦ p.2.2.1 (i + 1) (by omega), fun i hi ↦ p.2.2.2.1 (i + 1)
      (by omega), fun i hi ↦ p.2.2.2.2.1 (i + 1) (by omega), hb.nominal_mem.2, hXf_sub⟩
  have hle_h := (adaptiveValue_nom_eq hb hr_nom hs ht N_next (z₀ 1)) ▸
    nominalValue_le hf_h (bddBelow_zero_nom hs ht hr_nom N_next (z₀ 1)).2
  have hst0 : α_p ‖x_k‖ ≤ ℓ x_k (ν₀ 0) d₀ := hr_nom ▸ hs.stageCost_lower x_k
    (p.2.1 ▸ p.2.2.2.1 0 (Nat.zero_le _)) (ν₀ 0) (p.2.2.2.2.1 0 (by omega)) r_nom
  refine ⟨⟨p.2.2.2.1 1 (by omega), msFeas_nom_of_nominal hb hf_h⟩, ?_⟩
  rw [adaptiveValue_nom_eq hb hr_nom hs ht N_k x_k, ← hobj₀]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt2
  · subst heq
    have hsum : nominalObjective (standardNominalProblem plant ℓ ψ Xf (N_next + 1) d₀) z₀ ν₀ =
        ℓ x_k (ν₀ 0) d₀ + nominalObjective (standardNominalProblem plant ℓ ψ Xf N_next d₀)
          zh νh := by simp only [nomObj_eq, zh, νh]; rw [Finset.sum_range_succ', p.2.1]; ring
    linarith [hα_v.isClassK.nonneg (norm_nonneg (z₀ (N_next + 1)))]
  · let M := N_k - (N_next + 1); have hMp : 1 ≤ M := by omega
    have hsp : N_k = N_next + 1 + M := by omega
    let zt := fun j ↦ z₀ (N_next + 1 + j); let νt := fun j ↦ ν₀ (N_next + 1 + j)
    have hft : IsNominalFeasible (standardNominalProblem plant ℓ ψ Xf M d₀) (z₀ (N_next + 1)) zt
        νt := nomFeas_mk ⟨hMp, by simp [zt],
      fun j hj ↦ by simpa [zt, νt, Nat.add_assoc] using p.2.2.1 (N_next + 1 + j) (by omega),
      fun j hj ↦ p.2.2.2.1 (N_next + 1 + j) (by omega),
      fun j hj ↦ p.2.2.2.2.1 (N_next + 1 + j) (by omega), hb.nominal_mem.2,
      by simpa [zt, ← hsp] using p.2.2.2.2.2.2⟩
    have htg := (adaptiveValue_nom_eq hb hr_nom hs ht M (z₀ (N_next + 1))) ▸
      nominalValue_le hft (bddBelow_zero_nom hs ht hr_nom M (z₀ (N_next + 1))).2
    have hant := adaptiveValue_nominalEquivalent_antitone hb hr_nom hs ht hXf_sub hMp
      (by omega : M ≤ Nmax)
    have hl3N := le_of_abs_le (hl3_v _ hXf_sub Nmax
      ((mem_admissibleHorizons_iff Nmin Nmax Nmax).mpr ⟨hb.Nmin_le_Nmax, le_rfl⟩))
    have hd : nominalObjective (standardNominalProblem plant ℓ ψ Xf N_k d₀) z₀ ν₀ =
        ℓ x_k (ν₀ 0) d₀ + ∑ i ∈ Finset.range N_next, ℓ (zh i) (νh i) d₀ +
          nominalObjective (standardNominalProblem plant ℓ ψ Xf M d₀) zt νt := by
      simp only [nomObj_eq, zh, νh, zt, νt]
      rw [hsp, Finset.sum_range_add, Finset.sum_range_succ', p.2.1, ← hsp]; ring
    have hh : nominalObjective (standardNominalProblem plant ℓ ψ Xf N_next d₀) zh νh =
        ψ (z₀ (N_next + 1)) d₀ + ∑ i ∈ Finset.range N_next, ℓ (zh i) (νh i) d₀ := by
      simp [nomObj_eq, zh]
    linarith
/-- Case 2 nominal descent (`N_k ≤ N_next`, Equations (30a)–(30e)) for arbitrary `α_n`. -/
theorem adaptiveValue_nominal_descent_ge [Fintype C] [Nonempty C] {α_n : ℝ → ℝ}
    (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax) (hr_nom : d₀ =
    P.tree.disturbanceParam r_nom) (hs : StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s
    α_p α_q σ_q) (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf
    κ_f α_pψ α_qψ σ_qψ) (hα_n : IsClassKInf α_n)
    (hl3_n : ∀ x ∈ Xf, ∀ N ∈ admissibleHorizons Nmin Nmax,
      |nominalLQRCost plant ℓ ψ d₀ κ_f N x - ψ x d₀| ≤ α_n ‖x‖)
    {N_k N_next : ℕ} {x_k : Euc nx} {z₀ : ℕ → Euc nx} {ν₀ : ℕ → Euc nu}
    (hopt : IsNominalOptimal (standardNominalProblem plant ℓ ψ Xf N_k d₀) x_k z₀ ν₀)
    (hge : N_k ≤ N_next) :
    (z₀ 1 ∈ plant.stateSet ∧
      ∃ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N_next) (z₀ 1) z ν) ∧
    adaptiveValue (P.nominalEquivalent d₀) N_next (z₀ 1) -
      adaptiveValue (P.nominalEquivalent d₀) N_k x_k ≤ -α_p ‖x_k‖ + α_n ‖z₀ N_k‖ := by
  obtain ⟨hf₀, hobj₀⟩ := (isNominalOptimal_iff _ _ _ _).mp hopt; have p := nomFeas_unpack hf₀
  have hNp := p.1; have hzXf := p.2.2.2.2.2.2; let zl := nominalLQRState plant d₀ κ_f (z₀ N_k)
  let zh := fun i ↦ if i < N_k then z₀ (i + 1) else zl (i + 1 - N_k)
  let νh := fun i ↦ if i + 1 < N_k then ν₀ (i + 1) else κ_f (zh i)
  have hzt : ∀ j, zh (N_k - 1 + j) = zl j := fun j ↦ by cases j with
    | zero => simp [zh, zl, Nat.sub_lt hNp zero_lt_one, Nat.sub_add_cancel hNp]
    | succ j => simp [zh, show ¬ (N_k - 1 + (j + 1) < N_k) by omega,
        show N_k - 1 + (j + 1) + 1 - N_k = j + 1 by omega]
  have hf_h : IsNominalFeasible (standardNominalProblem plant ℓ ψ Xf N_next d₀) (z₀ 1) zh νh := by
    refine nomFeas_mk ⟨lt_of_lt_of_le hNp hge, by simp [zh, hNp], fun i _ ↦ ?_, fun i _ ↦ ?_,
      fun i _ ↦ ?_, hb.nominal_mem.2, ?_⟩
    · by_cases hi : i + 1 < N_k
      · simp [zh, νh, show i < N_k by omega, hi, p.2.2.1 (i + 1) hi]
      · have hl := hzt (i - (N_k - 1) + 1); have hr := hzt (i - (N_k - 1))
        rw [show N_k - 1 + (i - (N_k - 1) + 1) = i + 1 by omega] at hl
        rw [show N_k - 1 + (i - (N_k - 1)) = i by omega] at hr
        simp only [νh, hi, ↓reduceIte]; rw [hl, hr]; exact nominalLQRState_succ _ _ _ _ _
    · dsimp only [zh]; split_ifs with h
      · exact p.2.2.2.1 (i + 1) h
      · exact ht.terminal_subset_stateSet (nomLQR_mem_Xf ht hr_nom hzXf _)
    · dsimp only [νh]; split_ifs with h; · exact p.2.2.2.2.1 (i + 1) h
      · dsimp only [zh]; split_ifs
        · exact (show i + 1 = N_k by omega) ▸ ht.terminalFeedback_mem _ hzXf
        · exact ht.terminalFeedback_mem _ (nomLQR_mem_Xf ht hr_nom hzXf _)
    · rw [show N_next = N_k - 1 + (N_next + 1 - N_k) by omega, hzt]
      exact nomLQR_mem_Xf ht hr_nom hzXf _
  have hle_h := (adaptiveValue_nom_eq hb hr_nom hs ht N_next (z₀ 1)) ▸
    nominalValue_le hf_h (bddBelow_zero_nom hs ht hr_nom N_next (z₀ 1)).2
  let M := N_next + 1 - N_k
  have hho : nominalObjective (standardNominalProblem plant ℓ ψ Xf N_next d₀) zh νh =
      (∑ i ∈ Finset.range (N_k - 1), ℓ (z₀ (i + 1)) (ν₀ (i + 1)) d₀) +
        nominalLQRCost plant ℓ ψ d₀ κ_f M (z₀ N_k) := by
    simp only [nomObj_eq, nominalLQRCost_def]
    conv_lhs => rw [show N_next = (N_k - 1) + M by omega, Finset.sum_range_add]
    have h1 : ∑ i ∈ Finset.range (N_k - 1), ℓ (zh i) (νh i) d₀ =
        ∑ i ∈ Finset.range (N_k - 1), ℓ (z₀ (i + 1)) (ν₀ (i + 1)) d₀ := Finset.sum_congr rfl
      fun i hi ↦ by have hi' := Finset.mem_range.mp hi; simp [zh, νh, (by omega : i < N_k),
        (by omega : i + 1 < N_k)]
    have h2 : ∑ j ∈ Finset.range M, ℓ (zh (N_k - 1 + j)) (νh (N_k - 1 + j)) d₀ =
        ∑ j ∈ Finset.range M, ℓ (zl j) (κ_f (zl j)) d₀ := Finset.sum_congr rfl fun j _ ↦ by
      simp [νh, show ¬ (N_k - 1 + j + 1 < N_k) by omega, hzt j]
    rw [h1, h2, hzt M]; ring
  have hko : nominalObjective (standardNominalProblem plant ℓ ψ Xf N_k d₀) z₀ ν₀ =
      ℓ x_k (ν₀ 0) d₀ + (∑ i ∈ Finset.range (N_k - 1), ℓ (z₀ (i + 1)) (ν₀ (i + 1)) d₀) +
        ψ (z₀ N_k) d₀ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hNp)
    simp only [nomObj_eq, hm, Finset.sum_range_succ', p.2.1, Nat.succ_sub_one]; ring
  have hM0 : nominalLQRCost plant ℓ ψ d₀ κ_f M (z₀ N_k) ≤ ψ (z₀ N_k) d₀ := by
    simpa [nominalLQRCost_def] using nominalLQRCost_antitone ht hr_nom hzXf (Nat.zero_le M)
  have hN0 : nominalLQRCost plant ℓ ψ d₀ κ_f Nmax (z₀ N_k) ≤ ψ (z₀ N_k) d₀ := by
    simpa [nominalLQRCost_def] using nominalLQRCost_antitone ht hr_nom hzXf (Nat.zero_le Nmax)
  have hN_l3 := (abs_le.mp (hl3_n _ hzXf Nmax
    ((mem_admissibleHorizons_iff Nmin Nmax Nmax).mpr ⟨hb.Nmin_le_Nmax, le_rfl⟩))).1
  have hαn := hα_n.isClassK.nonneg (norm_nonneg (z₀ N_k))
  have hst0 : α_p ‖x_k‖ ≤ ℓ x_k (ν₀ 0) d₀ := hr_nom ▸ hs.stageCost_lower x_k
    (p.2.1 ▸ p.2.2.2.1 0 (Nat.zero_le _)) (ν₀ 0) (p.2.2.2.2.1 0 hNp) r_nom
  refine ⟨⟨p.2.2.2.1 1 hNp, msFeas_nom_of_nominal hb hf_h⟩, ?_⟩
  rw [adaptiveValue_nom_eq hb hr_nom hs ht N_k x_k, ← hobj₀]
  linarith [hM0, hN0, hN_l3, hαn, hle_h, hho, hko, hst0]
private lemma robust_descent_core [Fintype C] [Nonempty C] [Fintype Q] [Nonempty Q]
    (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax) (hr_nom : d₀ =
    P.tree.disturbanceParam r_nom) (hs : StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s
    α_p α_q σ_q) (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf
    κ_f α_pψ α_qψ σ_qψ) (hrf : RecursiveFeasibilityAssumption P plant Nmin Nmax H Γ) {c_nom : C}
    (hc_nom : ∀ i < Nmax, P.tree.scenarioDisturbance c_nom i = d₀)
    (Cond : Euc nx → ℕ → Euc nx → Prop)
    (hsn : ∀ x_k ∈ Γ, ∀ N_k ∈ feasibleHorizons P Nmin Nmax x_k, ∀ z₀ ν₀,
      IsNominalOptimal (standardNominalProblem plant ℓ ψ Xf N_k d₀) x_k z₀ ν₀ → ∀ r : Q,
        let xn := plant.dynamics x_k (adaptiveFeedback P N_k x_k) (P.tree.disturbanceParam r)
        let Nn := H x_k N_k xn
        Cond x_k N_k xn → (z₀ 1 ∈ plant.stateSet ∧
            ∃ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon Nn) (z₀ 1) z ν) ∧
          adaptiveValue (P.nominalEquivalent d₀) Nn (z₀ 1) -
            adaptiveValue (P.nominalEquivalent d₀) N_k x_k ≤ -α_3 ‖x_k‖) :
    ∃ (Lf Ls Lvx Lvd : ℝ), 0 < Lf ∧ 0 < Ls ∧ 0 < Lvx ∧ 0 < Lvd ∧
      ∀ x_k ∈ Γ, ∀ N_k ∈ feasibleHorizons P Nmin Nmax x_k, ∀ r : Q,
        let xn := plant.dynamics x_k (adaptiveFeedback P N_k x_k) (P.tree.disturbanceParam r)
        Cond x_k N_k xn → adaptiveValue P (H x_k N_k xn) xn - adaptiveValue P N_k x_k ≤
          -α_3 ‖x_k‖ + Lvx * Lf * ‖P.tree.disturbanceParam r - d₀‖ +
            (2 * Lvd + Lvx * Lf * Ls) * disturbanceDiameter P.tree.disturbanceParam := by
  obtain ⟨Lf, _, _, hLf, _, _, hlip_f, _, _⟩ := hb.lipschitz_data
  obtain ⟨Ls, Lvx, Lvd, hLs, hLvx, hLvd, hatt_P, hatt_n, hss, hsvx, hsvd⟩ :=
    sensitivity_lipschitz_of_basicStabilityAssumptions hb
  refine ⟨Lf, Ls, Lvx, Lvd, hLf, hLs, hLvx, hLvd, fun x_k hx_k N_k hNk r hcond ↦ ?_⟩
  set xn := plant.dynamics x_k (adaptiveFeedback P N_k x_k) (P.tree.disturbanceParam r)
  set Nn := H x_k N_k xn; have hx_X := hrf.domain_subset_stateSet hx_k
  have hxn_X := hrf.domain_subset_stateSet (hrf.step_domain x_k hx_k N_k hNk r)
  obtain ⟨hNka, hfk⟩ := (mem_feasibleHorizons_iff P Nmin Nmax x_k N_k).mp hNk
  obtain ⟨hNna, hfn⟩ :=
    (mem_feasibleHorizons_iff P Nmin Nmax xn Nn).mp (hrf.step_feasible x_k hx_k N_k hNk r)
  have hnk :=
    msFeas_nom_of_scenario hb ((mem_admissibleHorizons_iff Nmin Nmax N_k).mp hNka).2 hc_nom hfk
  have hnn :=
    msFeas_nom_of_scenario hb ((mem_admissibleHorizons_iff Nmin Nmax Nn).mp hNna).2 hc_nom hfn
  obtain ⟨z₀, ν₀, hopt₀, _, hfb₀⟩ := exists_nominalOptimal_eq_adaptiveFeedback_of_nominalEquivalent
    P plant ℓ ψ Xf d₀ N_k x_k hb.plant_eq hb.stageCost_eq hb.terminalCost_eq hb.terminalSet_eq
    hb.weight_nonneg hb.weight_sum_eq_one hb.nominal_mem.1
    (bddBelow_zero_nom hs ht hr_nom N_k x_k).2 (hatt_n N_k hNka x_k hx_X hnk)
  obtain ⟨hz1, hnd⟩ := hsn x_k hx_k N_k hNk z₀ ν₀ hopt₀ r hcond
  have p := nomFeas_unpack ((isNominalOptimal_iff _ _ _ _).mp hopt₀).1
  have hz1_eq : z₀ 1 = plant.dynamics x_k (adaptiveFeedback (P.nominalEquivalent d₀) N_k x_k) d₀ :=
    by rw [p.2.2.1 0 p.1, p.2.1, hfb₀]
  have huk := hb.plant_eq (Classical.arbitrary C) ▸
    adaptiveFeedback_mem_inputSet (hatt_P N_k hNka x_k hx_X hfk) (Classical.arbitrary C)
  have hdiff : ‖xn - z₀ 1‖ ≤ Lf * (Ls * disturbanceDiameter P.tree.disturbanceParam +
      ‖P.tree.disturbanceParam r - d₀‖) := by
    have h1 := hlip_f x_k hx_X x_k hx_X _ huk _ (hfb₀ ▸ p.2.2.2.2.1 0 p.1) _
      (subset_convexHull ℝ _ ⟨r, rfl⟩) d₀ (subset_convexHull ℝ _ hb.nominal_mem.1)
    rw [sub_self, norm_zero, zero_add] at h1
    rw [hz1_eq]; linarith [h1, mul_le_mul_of_nonneg_left (hss N_k hNka x_k hx_X hfk hnk) hLf.le]
  linarith [mul_le_mul_of_nonneg_left hdiff hLvx.le, le_of_abs_le (hsvx Nn hNna xn hxn_X (z₀ 1)
    hz1.1 hnn hz1.2), le_of_abs_le (hsvd Nn hNna xn hxn_X hfn hnn),
    abs_le.mp (hsvd N_k hNka x_k hx_X hfk hnk)]
/-- Case 1 robust ISpS descent (`H x_k N_k x_next < N_k`, Equations (26e), (28a)–(28d)). -/
theorem adaptiveValue_robust_descent_lt [Fintype C] [Nonempty C] [Fintype Q] [Nonempty Q]
    {α_n α_v : ℝ → ℝ} (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax) (hr_nom : d₀ =
    P.tree.disturbanceParam r_nom) (hs : StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s
    α_p α_q σ_q) (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf
    κ_f α_pψ α_qψ σ_qψ) (hα_v : IsClassKInf α_v)
    (hl3_v : ∀ x ∈ Xf, ∀ N ∈ admissibleHorizons Nmin Nmax,
      |ψ x d₀ - adaptiveValue (P.nominalEquivalent d₀) N x| ≤ α_v ‖x‖)
    (hrf : RecursiveFeasibilityAssumption P plant Nmin Nmax H Γ)
    (hnl : NominalNonlinearEffectsAssumption P plant ℓ ψ Xf d₀ Nmin Nmax H Γ α_p α_n α_v α_3)
    {c_nom : C} (hc_nom : ∀ i < Nmax, P.tree.scenarioDisturbance c_nom i = d₀) :
    ∃ (Lf Ls Lvx Lvd : ℝ), 0 < Lf ∧ 0 < Ls ∧ 0 < Lvx ∧ 0 < Lvd ∧
      ∀ x_k ∈ Γ, ∀ N_k ∈ feasibleHorizons P Nmin Nmax x_k, ∀ r : Q,
        let x_next := plant.dynamics x_k (adaptiveFeedback P N_k x_k) (P.tree.disturbanceParam r)
        let N_next := H x_k N_k x_next
        N_next < N_k → adaptiveValue P N_next x_next - adaptiveValue P N_k x_k ≤
          -α_3 ‖x_k‖ + Lvx * Lf * ‖P.tree.disturbanceParam r - d₀‖ +
            (2 * Lvd + Lvx * Lf * Ls) * disturbanceDiameter P.tree.disturbanceParam :=
  robust_descent_core hb hr_nom hs ht hrf hc_nom (fun x_k N_k x_next ↦ H x_k N_k x_next < N_k)
    fun x_k hx_k N_k hNk z₀ ν₀ hopt₀ r hlt ↦
      have hdec := hnl.dec_bound x_k hx_k N_k hNk z₀ ν₀ hopt₀ r hlt
      have hNkb := ((mem_admissibleHorizons_iff Nmin Nmax N_k).mp
        ((mem_feasibleHorizons_iff P Nmin Nmax x_k N_k).mp hNk).1).2
      have hNnp := lt_of_lt_of_le hb.Nmin_pos ((mem_admissibleHorizons_iff Nmin Nmax _).mp
        ((mem_feasibleHorizons_iff P Nmin Nmax _ _).mp
          (hrf.step_feasible x_k hx_k N_k hNk r)).1).1
      have hnd := adaptiveValue_nominal_descent_lt hb hr_nom hs ht hα_v hl3_v hopt₀ hNkb hNnp
        hlt hdec.1
      ⟨hnd.1, by linarith [hnd.2, hdec.2]⟩
/-- Case 2 robust ISpS descent (`N_k ≤ H x_k N_k x_next`, Equations (30f), (31a)–(31d)). -/
theorem adaptiveValue_robust_descent_ge [Fintype C] [Nonempty C] [Fintype Q] [Nonempty Q]
    {α_n α_v : ℝ → ℝ} (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax) (hr_nom : d₀ =
    P.tree.disturbanceParam r_nom) (hs : StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s
    α_p α_q σ_q) (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf
    κ_f α_pψ α_qψ σ_qψ) (hα_n : IsClassKInf α_n)
    (hl3_n : ∀ x ∈ Xf, ∀ N ∈ admissibleHorizons Nmin Nmax,
      |nominalLQRCost plant ℓ ψ d₀ κ_f N x - ψ x d₀| ≤ α_n ‖x‖)
    (hrf : RecursiveFeasibilityAssumption P plant Nmin Nmax H Γ)
    (hnl : NominalNonlinearEffectsAssumption P plant ℓ ψ Xf d₀ Nmin Nmax H Γ α_p α_n α_v α_3)
    {c_nom : C} (hc_nom : ∀ i < Nmax, P.tree.scenarioDisturbance c_nom i = d₀) :
    ∃ (Lf Ls Lvx Lvd : ℝ), 0 < Lf ∧ 0 < Ls ∧ 0 < Lvx ∧ 0 < Lvd ∧
      ∀ x_k ∈ Γ, ∀ N_k ∈ feasibleHorizons P Nmin Nmax x_k, ∀ r : Q,
        let x_next := plant.dynamics x_k (adaptiveFeedback P N_k x_k) (P.tree.disturbanceParam r)
        let N_next := H x_k N_k x_next
        N_k ≤ N_next → adaptiveValue P N_next x_next - adaptiveValue P N_k x_k ≤
          -α_3 ‖x_k‖ + Lvx * Lf * ‖P.tree.disturbanceParam r - d₀‖ +
            (2 * Lvd + Lvx * Lf * Ls) * disturbanceDiameter P.tree.disturbanceParam :=
  robust_descent_core hb hr_nom hs ht hrf hc_nom (fun x_k N_k x_next ↦ N_k ≤ H x_k N_k x_next)
    fun x_k hx_k N_k hNk z₀ ν₀ hopt₀ r hge ↦
      let hnd := adaptiveValue_nominal_descent_ge hb hr_nom hs ht hα_n hl3_n hopt₀ hge
      ⟨hnd.1, by linarith [hnd.2, hnl.nondec_bound x_k hx_k N_k hNk z₀ ν₀ hopt₀ r hge]⟩
private lemma one_step_lyapunov_descent [Fintype C] [Nonempty C] [Fintype Q] [Nonempty Q]
    {α_n α_v : ℝ → ℝ} (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax) (hr_nom : d₀ =
    P.tree.disturbanceParam r_nom) (hs : StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s
    α_p α_q σ_q) (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf
    κ_f α_pψ α_qψ σ_qψ) (hα_n : IsClassKInf α_n) (hα_v : IsClassKInf α_v)
    (hl3_n : ∀ x ∈ Xf, ∀ N ∈ admissibleHorizons Nmin Nmax,
      |nominalLQRCost plant ℓ ψ d₀ κ_f N x - ψ x d₀| ≤ α_n ‖x‖)
    (hl3_v : ∀ x ∈ Xf, ∀ N ∈ admissibleHorizons Nmin Nmax,
      |ψ x d₀ - adaptiveValue (P.nominalEquivalent d₀) N x| ≤ α_v ‖x‖)
    (hrf : RecursiveFeasibilityAssumption P plant Nmin Nmax H Γ)
    (hnl : NominalNonlinearEffectsAssumption P plant ℓ ψ Xf d₀ Nmin Nmax H Γ α_p α_n α_v α_3)
    {c_nom : C} (hc_nom : ∀ i < Nmax, P.tree.scenarioDisturbance c_nom i = d₀) :
    ∃ (α₂_glob σ : ℝ → ℝ) (c₁ c₂ M_max : ℝ),
      IsClassKInf α₂_glob ∧ IsClassK σ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ M_max ∧
      (disturbanceDiameter P.tree.disturbanceParam = 0 → c₁ = 0 ∧ c₂ = 0) ∧
      (∀ x ∈ Γ, ∀ N ∈ feasibleHorizons P Nmin Nmax x,
        adaptiveValue P N x ≤ min M_max (α₂_glob ‖x‖ + c₁)) ∧
      (∀ x_k ∈ Γ, ∀ N_k ∈ feasibleHorizons P Nmin Nmax x_k, ∀ r : Q,
        let x_next := plant.dynamics x_k (adaptiveFeedback P N_k x_k) (P.tree.disturbanceParam r)
        adaptiveValue P (H x_k N_k x_next) x_next - adaptiveValue P N_k x_k ≤
          -α_3 ‖x_k‖ + σ ‖P.tree.disturbanceParam r - d₀‖ + c₂) := by
  obtain ⟨Lvd, _, M_max, hM_nn, α₂_glob, hα₂, _, hglob⟩ :=
    adaptiveValue_terminal_upper_bound hb hr_nom hs ht
  obtain ⟨Lf, Ls, Lvx, Lvd', hLf, hLs, hLvx, hLvd', hbd⟩ := robust_descent_core hb hr_nom hs ht hrf
    hc_nom (fun _ _ _ ↦ True) fun x_k hx_k N_k hNk z₀ ν₀ hopt₀ r _ ↦ by
      rcases lt_or_ge (H x_k N_k _) N_k with hlt | hge
      · have hdec := hnl.dec_bound x_k hx_k N_k hNk z₀ ν₀ hopt₀ r hlt
        have hNkb := ((mem_admissibleHorizons_iff Nmin Nmax N_k).mp
          ((mem_feasibleHorizons_iff P Nmin Nmax x_k N_k).mp hNk).1).2
        have hNnp := lt_of_lt_of_le hb.Nmin_pos ((mem_admissibleHorizons_iff Nmin Nmax _).mp
          ((mem_feasibleHorizons_iff P Nmin Nmax _ _).mp
            (hrf.step_feasible x_k hx_k N_k hNk r)).1).1
        have hnd := adaptiveValue_nominal_descent_lt hb hr_nom hs ht hα_v hl3_v hopt₀ hNkb hNnp
          hlt hdec.1
        exact ⟨hnd.1, by linarith [hnd.2, hdec.2]⟩
      · have hnd := adaptiveValue_nominal_descent_ge hb hr_nom hs ht hα_n hl3_n hopt₀ hge
        exact ⟨hnd.1, by linarith [hnd.2, hnl.nondec_bound x_k hx_k N_k hNk z₀ ν₀ hopt₀ r hge]⟩
  let Δd := disturbanceDiameter P.tree.disturbanceParam
  have hΔd := disturbanceDiameter_nonneg P.tree.disturbanceParam
  refine ⟨α₂_glob, fun s ↦ Lvx * Lf * s, Lvd * Δd, (2 * Lvd' + Lvx * Lf * Ls) * Δd, M_max,
    hα₂, ODE.isClassK_mul_left (mul_pos hLvx hLf), mul_nonneg (by positivity) hΔd,
    mul_nonneg (by positivity) hΔd, hM_nn, fun h0 ↦ ⟨by simp [Δd, h0], by simp [Δd, h0]⟩,
    fun x hx N hN ↦ hglob x (hrf.domain_subset_stateSet hx) N hN,
    fun x_k hx_k N_k hNk r ↦ hbd x_k hx_k N_k hNk r trivial⟩
/-- **Theorem 5** (`manuscript.tex:862–1023`): under Standing Assumptions 4–8, Lemma 3, and a
constant-nominal scenario `c_nom` (supporting any $N_R \le N_k$), $k \mapsto V_{N_k}^{\mathrm{ahm}}
(x_k)$ is an indexed ISpS Lyapunov function along every trajectory from `Γ`, giving uniform ISpS
(`c = 0` when `disturbanceDiameter = 0`). -/
theorem isps_stability_adaptive_horizon_multistage_mpc [Fintype C] [Nonempty C] [Fintype Q]
    [Nonempty Q] {α_n α_v : ℝ → ℝ} (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax)
    (hr_nom : d₀ = P.tree.disturbanceParam r_nom)
    (hc_nom : ∃ c_nom : C, ∀ i < Nmax, P.tree.scenarioDisturbance c_nom i = d₀)
    (hs : StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s α_p α_q σ_q)
    (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf κ_f
      α_pψ α_qψ σ_qψ) (hα_n : IsClassKInf α_n) (hα_v : IsClassKInf α_v)
    (hl3_n : ∀ x ∈ Xf, ∀ N ∈ admissibleHorizons Nmin Nmax,
      |nominalLQRCost plant ℓ ψ d₀ κ_f N x - ψ x d₀| ≤ α_n ‖x‖)
    (hl3_v : ∀ x ∈ Xf, ∀ N ∈ admissibleHorizons Nmin Nmax,
      |ψ x d₀ - adaptiveValue (P.nominalEquivalent d₀) N x| ≤ α_v ‖x‖)
    (hrf : RecursiveFeasibilityAssumption P plant Nmin Nmax H Γ)
    (hnl : NominalNonlinearEffectsAssumption P plant ℓ ψ Xf d₀ Nmin Nmax H Γ α_p α_n α_v α_3) :
    ∃ (α₂_glob σ : ℝ → ℝ) (c₁ c₂ M_max : ℝ) (β : ℝ → ℕ → ℝ) (γ : ℝ → ℝ) (c : ℝ),
      IsClassKInf α₂_glob ∧ IsClassK σ ∧ IsDiscreteClassKL β ∧ IsClassK γ ∧
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c ∧ (disturbanceDiameter P.tree.disturbanceParam = 0 → c = 0) ∧
      ∀ x₀ ∈ Γ, ∀ r_seq : ℕ → Q,
        let d_seq := fun j ↦ P.tree.disturbanceParam (r_seq j)
        let x_seq := adaptiveClosedLoopTrajectory P H x₀ Nmax d_seq
        let N_seq := adaptiveClosedLoopHorizonSeq P H x₀ Nmax d_seq
        HasIndexedISpSLyapunovAlong x_seq d_seq d₀ (fun k ↦ adaptiveValue P (N_seq k) (x_seq k))
          α_p α₂_glob α_3 σ c₁ c₂ M_max ∧
        ∀ k : ℕ, ‖x_seq k‖ ≤ β ‖x₀‖ k + γ (disturbancePrefixSup d_seq d₀ k) + c := by
  obtain ⟨c_nom, hc_nom⟩ := hc_nom
  obtain ⟨α₂_glob, σ, c₁, c₂, M_max, hα₂, hσ, hc₁, hc₂, _, hc0d, hup, hdesc⟩ :=
    one_step_lyapunov_descent hb hr_nom hs ht hα_n hα_v hl3_n hl3_v hrf hnl hc_nom
  obtain ⟨β, γ, c, hβ, hγ, hc, hc0, hbd⟩ := exists_uniform_isps_bound_of_indexedLyapunov
    (E := Euc nx) (D := Euc nd) (d₀ := d₀) hs.isClassKInf_p hα₂ hnl.isClassKInf_3 hσ hc₁ hc₂
  refine ⟨α₂_glob, σ, c₁, c₂, M_max, β, γ, c, hα₂, hσ, hβ, hγ, hc₁, hc₂, hc,
    fun hd0 ↦ hc0 (hc0d hd0).1 (hc0d hd0).2, fun x₀ hx₀ r_seq ↦ ?_⟩
  let d_seq := fun j ↦ P.tree.disturbanceParam (r_seq j)
  let x_seq := adaptiveClosedLoopTrajectory P H x₀ Nmax d_seq
  let N_seq := adaptiveClosedLoopHorizonSeq P H x₀ Nmax d_seq
  have htr := fun k ↦ hrf.trajectory_feasible hb.plant_eq hx₀ r_seq k
  have hlyap : HasIndexedISpSLyapunovAlong x_seq d_seq d₀
      (fun k ↦ adaptiveValue P (N_seq k) (x_seq k)) α_p α₂_glob α_3 σ c₁ c₂ M_max := by
    refine hasIndexedISpSLyapunovAlong_iff.mpr ⟨hs.isClassKInf_p, hα₂, hnl.isClassKInf_3, hσ,
      hc₁, hc₂, fun k ↦ adaptiveValue_lower_bound hb hs ht (htr k).2,
      fun k ↦ hup _ (htr k).1 _ (htr k).2, fun k ↦ ?_⟩
    simpa only [x_seq, N_seq, adaptiveClosedLoopTrajectory_succ, adaptiveClosedLoopHorizonSeq_succ,
      adaptiveClosedLoopDynamics_eq_plant hb.plant_eq] using hdesc _ (htr k).1 _ (htr k).2
        (r_seq k)
  refine ⟨hlyap, fun k ↦ ?_⟩
  simpa only [x_seq, adaptiveClosedLoopTrajectory_zero] using
    hbd x_seq d_seq (fun k ↦ adaptiveValue P (N_seq k) (x_seq k)) M_max hlyap k
/-- Autonomous state-horizon specialization of Theorem 5: `x ↦ adaptiveValue P (H_state x) x`
satisfies `Dynamics.IsISpSLyapunovFun` and `stateHorizonClosedLoop` satisfies `IsRegionalISpS`. -/
theorem isISpSLyapunovFun_and_isRegionalISpS_of_stateHorizonPolicy [Fintype C] [Nonempty C]
    [Finite Q] [Nonempty Q] {H_state : Euc nx → ℕ} {α_n α_v : ℝ → ℝ}
    (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax)
    (hr_nom : d₀ = P.tree.disturbanceParam r_nom)
    (hc_nom : ∃ c_nom : C, ∀ i < Nmax, P.tree.scenarioDisturbance c_nom i = d₀)
    (hs : StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s α_p α_q σ_q)
    (ht : TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ Xf_r Xf κ_f
      α_pψ α_qψ σ_qψ) (hα_n : IsClassKInf α_n) (hα_v : IsClassKInf α_v)
    (hl3_n : ∀ x ∈ Xf, ∀ N ∈ admissibleHorizons Nmin Nmax,
      |nominalLQRCost plant ℓ ψ d₀ κ_f N x - ψ x d₀| ≤ α_n ‖x‖)
    (hl3_v : ∀ x ∈ Xf, ∀ N ∈ admissibleHorizons Nmin Nmax,
      |ψ x d₀ - adaptiveValue (P.nominalEquivalent d₀) N x| ≤ α_v ‖x‖)
    (hrf : RecursiveFeasibilityAssumption P plant Nmin Nmax (fun _ _ xn ↦ H_state xn) Γ)
    (hnl : NominalNonlinearEffectsAssumption P plant ℓ ψ Xf d₀ Nmin Nmax (fun _ _ xn ↦ H_state xn)
      Γ α_p α_n α_v α_3)
    (hXf_Γ : Xf ⊆ Γ) (hH_feas : ∀ x ∈ Γ, H_state x ∈ feasibleHorizons P Nmin Nmax x) :
    IsISpSLyapunovFun (stateHorizonClosedLoop P H_state) Γ Xf d₀ (range P.tree.disturbanceParam)
      (fun x ↦ adaptiveValue P (H_state x) x) ∧
    IsRegionalISpS (stateHorizonClosedLoop P H_state) Γ d₀ (range P.tree.disturbanceParam) := by
  let _ := Fintype.ofFinite Q; obtain ⟨c_nom, hc_nom⟩ := hc_nom
  obtain ⟨α₂_glob, σ, c₁, c₂, M_max, hα₂, hσ, hc₁, hc₂, _, _, hup, hdesc⟩ :=
    one_step_lyapunov_descent hb hr_nom hs ht hα_n hα_v hl3_n hl3_v hrf hnl hc_nom
  have hV : IsISpSLyapunovFun (stateHorizonClosedLoop P H_state) Γ Xf d₀
      (range P.tree.disturbanceParam) (fun x ↦ adaptiveValue P (H_state x) x) :=
    isISpSLyapunovFun_iff.mpr ⟨hb.nominal_mem.1, isRobustPositiveInvariantSet_iff.mpr
        ⟨subset_univ _, fun x hx _ ⟨r, hr⟩ ↦ by
          rw [← hr, stateHorizonClosedLoop_apply, adaptiveClosedLoopDynamics_eq_plant hb.plant_eq]
          exact hrf.step_domain x hx (H_state x) (hH_feas x hx) r⟩,
      hXf_Γ, ht.isCompact_terminal, ht.zero_mem_interior_terminal, α_p, α₂_glob, α_3, σ, c₁, c₂,
      hs.isClassKInf_p, hα₂, hnl.isClassKInf_3, hσ, hc₁, hc₂,
      fun x hx ↦ adaptiveValue_lower_bound hb hs ht (hH_feas x hx),
      fun x hx ↦ (hup x (hXf_Γ hx) _ (hH_feas x (hXf_Γ hx))).trans (min_le_right _ _),
      fun x hx _ ⟨r, hr⟩ ↦ by
        rw [← hr, stateHorizonClosedLoop_apply, adaptiveClosedLoopDynamics_eq_plant hb.plant_eq]
        exact hdesc x hx (H_state x) (hH_feas x hx) r⟩
  exact ⟨hV, hV.isRegionalISpS_of_bddAbove ⟨M_max, fun _ ⟨x, hx, hy⟩ ↦
    hy ▸ (hup x hx _ (hH_feas x hx)).trans (min_le_left _ _)⟩⟩
end Theorem5Stability
end Papers.arxiv_2305_19448
