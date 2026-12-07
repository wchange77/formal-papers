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
public import PaperLib.Optimization.Control.DiscreteISpS.Lyapunov
public import Papers.arxiv_2305_19448.CommonTerminal
public import Papers.arxiv_2305_19448.HorizonUpdate
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
/-!
# Nominal Equivalence, Disturbance Diameter, and Standing Stability Assumptions
Formalization under standard Lean axioms of Section 5.1 of Zawadi Mdoe, Dinesh Krishnamoorthy,
and Johannes Jäschke, *Stability Properties of the Adaptive Horizon Multi-Stage MPC*
(`arXiv:2305.19448v1`, `manuscript.tex`, lines 725–786):
Equation (18) nominal collapse, disturbance diameter, KKT-branch sensitivity derivation
(`HorizonNLPBranch`, `sensitivity_lipschitz_of_basicStabilityAssumptions`), and Standing Assumptions
4–6 with common-terminal bridges. Errata documented in `README.md#formalization-notes` and
`AssumptionCounterexamples`.
-/
public section
open Filter Metric Set Dynamics Optimization ODE Matrix
open scoped Topology BigOperators Matrix InnerProductSpace
namespace Papers.arxiv_2305_19448
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
section NominalAndDiameter
variable {C Q : Type*} {nx nu nd : ℕ}
/-- Standard nominal MPC problem associated to `(plant, ℓ, ψ, Xf, N, d₀)`. -/
def standardNominalProblem (plant : UncertainPlant nx nu nd) (ℓ : Euc nx → Euc nu → Euc nd → ℝ)
    (ψ : Euc nx → Euc nd → ℝ) (Xf : Set (Euc nx)) (N : ℕ) (d₀ : Euc nd) :
    StandardMPCProblem nx nu nd := ⟨plant, ℓ, ψ, Xf, N, d₀⟩
@[simp, grind =] lemma standardNominalProblem_plant (pl : UncertainPlant nx nu nd) (ℓ ψ Xf N d₀) :
    (standardNominalProblem pl ℓ ψ Xf N d₀).plant = pl := by rfl
@[simp, grind =] lemma standardNominalProblem_stageCost (pl : UncertainPlant nx nu nd)
    (ℓ ψ Xf N d₀) : (standardNominalProblem pl ℓ ψ Xf N d₀).stageCost = ℓ := by rfl
@[simp, grind =] lemma standardNominalProblem_terminalCost (pl : UncertainPlant nx nu nd)
    (ℓ ψ Xf N d₀) : (standardNominalProblem pl ℓ ψ Xf N d₀).terminalCost = ψ := by rfl
@[simp, grind =] lemma standardNominalProblem_terminalSet (pl : UncertainPlant nx nu nd)
    (ℓ ψ Xf N d₀) : (standardNominalProblem pl ℓ ψ Xf N d₀).terminalSet = Xf := by rfl
@[simp, grind =] lemma standardNominalProblem_horizon (pl : UncertainPlant nx nu nd) (ℓ ψ Xf N d₀) :
    (standardNominalProblem pl ℓ ψ Xf N d₀).horizon = N := by rfl
@[simp, grind =] lemma standardNominalProblem_nominalDisturbance (pl : UncertainPlant nx nu nd)
    (ℓ ψ Xf N d₀) : (standardNominalProblem pl ℓ ψ Xf N d₀).nominalDisturbance = d₀ := by rfl
section NominalCollapse
variable [Fintype C] (P : MultiStageMPCProblem C Q nx nu nd) (plant : UncertainPlant nx nu nd)
  (ℓ : Euc nx → Euc nu → Euc nd → ℝ) (ψ : Euc nx → Euc nd → ℝ) (Xf : Set (Euc nx))
  (d₀ : Euc nd) (N : ℕ) (x₀ : Euc nx)
/-- Equation (18) nominal collapse: `adaptiveValue (P.nominalEquivalent d₀) N x₀ = nominalValue`. -/
theorem adaptiveValue_nominalEquivalent_eq_nominalValue (hplant : ∀ c, P.plant c = plant)
    (hℓ : ∀ c, P.stageCost c = ℓ) (hψ : ∀ c, P.terminalCost c = ψ)
    (hXf : ∀ c, P.terminalSet c = Xf) (hw : ∀ c, 0 ≤ P.tree.weight c)
    (hsum : ∑ c : C, P.tree.weight c = 1) (hd₀ : d₀ ∈ range P.tree.disturbanceParam)
    (hbdd : BddBelow {v : ℝ | ∃ z ν, IsNominalFeasible (standardNominalProblem plant ℓ ψ Xf N d₀)
      x₀ z ν ∧ nominalObjective (standardNominalProblem plant ℓ ψ Xf N d₀) z ν = v}) :
    adaptiveValue (P.nominalEquivalent d₀) N x₀ =
      nominalValue (standardNominalProblem plant ℓ ψ Xf N d₀) x₀ := by
  let S := standardNominalProblem plant ℓ ψ Xf N d₀
  have hC : Nonempty C := by by_contra hne; rw [not_nonempty_iff] at hne; simp at hsum
  let P_nom := MultiStageMPCProblem.ofPlant S.plant S.stageCost S.terminalCost
    (fun _ ↦ S.terminalSet) (P.tree.withNominalDisturbance d₀) S.horizon
  have hP_eq : (P.nominalEquivalent d₀).withHorizon N = P_nom := by
    ext c <;> simp [P_nom, S, hplant, hℓ, hψ, hXf]
  rw [adaptiveValue_def, hP_eq]; by_cases hne : ∃ z ν, IsNominalFeasible S x₀ z ν
  · exact multiStageValue_ofPlant_eq_nominalValue S (P.tree.withNominalDisturbance d₀) x₀
      hw hsum (fun _ _ _ ↦ rfl) hd₀ hne hbdd
  · have hne_ms : ¬ ∃ z ν, IsMultiStageFeasible P_nom x₀ z ν := fun ⟨z, ν, hf⟩ ↦ by
      rw [isMultiStageFeasible_iff] at hf; let c₀ := Classical.arbitrary C
      exact hne ⟨z c₀, ν c₀, (isNominalFeasible_iff _ _ _ _).mpr ⟨hf.1, hf.2.2.1 c₀,
        fun i hi ↦ hf.2.1 c₀ i hi, hf.2.2.2.2.1 c₀, hf.2.2.2.2.2.1 c₀,
        (hf.2.2.2.2.2.2.1 c₀ 0 hf.1).2, hf.2.2.2.2.2.2.2 c₀⟩⟩
    rw [multiStageValue_def, nominalValue_def,
      show {v : ℝ | ∃ z ν, IsMultiStageFeasible P_nom x₀ z ν ∧ multiStageObjective P_nom z ν = v} =
        ∅ from eq_empty_iff_forall_notMem.mpr fun _ ⟨z, ν, hf, _⟩ ↦ hne_ms ⟨z, ν, hf⟩,
      show {v : ℝ | ∃ z ν, IsNominalFeasible S x₀ z ν ∧ nominalObjective S z ν = v} = ∅ from
        eq_empty_iff_forall_notMem.mpr fun _ ⟨z, ν, hf, _⟩ ↦ hne ⟨z, ν, hf⟩]
/-- Coherent extraction of a nominal optimal `(z⁰, ν⁰)` matching `adaptiveFeedback`. -/
theorem exists_nominalOptimal_eq_adaptiveFeedback_of_nominalEquivalent [Nonempty C]
    (hplant : ∀ c, P.plant c = plant) (hℓ : ∀ c, P.stageCost c = ℓ) (hψ : ∀ c, P.terminalCost c = ψ)
    (hXf : ∀ c, P.terminalSet c = Xf) (hw : ∀ c, 0 ≤ P.tree.weight c)
    (hsum : ∑ c : C, P.tree.weight c = 1) (hd₀ : d₀ ∈ range P.tree.disturbanceParam)
    (hbdd : BddBelow {v : ℝ | ∃ z ν, IsNominalFeasible (standardNominalProblem plant ℓ ψ Xf N d₀)
      x₀ z ν ∧ nominalObjective (standardNominalProblem plant ℓ ψ Xf N d₀) z ν = v})
    (hopt : ∃ z ν, IsMultiStageOptimal ((P.nominalEquivalent d₀).withHorizon N) x₀ z ν) :
    let S := standardNominalProblem plant ℓ ψ Xf N d₀
    ∃ z₀ ν₀, IsNominalOptimal S x₀ z₀ ν₀ ∧
      IsMultiStageOptimal ((P.nominalEquivalent d₀).withHorizon N) x₀ (fun _ ↦ z₀) (fun _ ↦ ν₀) ∧
      ν₀ 0 = adaptiveFeedback (P.nominalEquivalent d₀) N x₀ := by
  intro S; obtain ⟨zStar, νStar, hStar, hfb⟩ := adaptiveFeedback_spec hopt
  obtain ⟨hfStar, hStar_obj⟩ := (isMultiStageOptimal_iff _ _ _ _).mp hStar
  have hf_p := (isMultiStageFeasible_iff _ _ _ _).mp hfStar
  have hsingle : ∀ c : C, IsNominalFeasible S x₀ (zStar c) (νStar c) := fun c ↦
    (isNominalFeasible_iff _ _ _ _).mpr ⟨by simpa [S] using hf_p.1, hf_p.2.2.1 c,
      fun i hi ↦ by simpa [S, hplant c] using hf_p.2.1 c i (by simpa [S] using hi),
      fun i hi ↦ by simpa [S, hplant c] using hf_p.2.2.2.2.1 c i (by simpa [S] using hi),
      fun i hi ↦ by simpa [S, hplant c] using hf_p.2.2.2.2.2.1 c i (by simpa [S] using hi),
      by simpa [S, hplant c] using (hf_p.2.2.2.2.2.2.1 c 0 hf_p.1).2,
      by simpa [S, hXf c] using hf_p.2.2.2.2.2.2.2 c⟩
  have hval_eq := adaptiveValue_nominalEquivalent_eq_nominalValue P plant ℓ ψ Xf d₀ N x₀ hplant hℓ
    hψ hXf hw hsum hd₀ hbdd
  have hobj_sum : multiStageObjective ((P.nominalEquivalent d₀).withHorizon N) zStar νStar =
      ∑ c : C, P.tree.weight c * nominalObjective S (zStar c) (νStar c) :=
    (multiStageObjective_of_pos hf_p.1).trans
      (Finset.sum_congr rfl fun c _ ↦ by simp [S, nominalObjective_def, hℓ c, hψ c])
  have hdiff_zero : ∑ c : C, P.tree.weight c *
      (nominalObjective S (zStar c) (νStar c) - nominalValue S x₀) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    linarith [hStar_obj, adaptiveValue_def (P.nominalEquivalent d₀) N x₀, hval_eq, hobj_sum]
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun c (_ : c ∈ Finset.univ) ↦
    mul_nonneg (hw c) (sub_nonneg.mpr (nominalValue_le (hsingle c) hbdd))).mp hdiff_zero
  obtain ⟨c₀, hc₀_pos⟩ : ∃ c₀ : C, 0 < P.tree.weight c₀ := by
    by_contra! hall; linarith [Finset.sum_nonpos fun c (_ : c ∈ Finset.univ) ↦ hall c]
  have hc₀_obj := sub_eq_zero.mp ((mul_eq_zero.mp (hall_zero c₀ (Finset.mem_univ c₀))).resolve_left
    hc₀_pos.ne')
  have hP_eq : (P.nominalEquivalent d₀).withHorizon N = MultiStageMPCProblem.ofPlant S.plant
      S.stageCost S.terminalCost (fun _ ↦ S.terminalSet) (P.tree.withNominalDisturbance d₀)
      S.horizon := by ext c <;> simp [S, hplant, hℓ, hψ, hXf]
  refine ⟨zStar c₀, νStar c₀, (isNominalOptimal_iff _ _ _ _).mpr ⟨hsingle c₀, hc₀_obj⟩,
    (isMultiStageOptimal_iff _ _ _ _).mpr ⟨hP_eq ▸ (isMultiStageFeasible_ofPlant_const_iff S
      (P.tree.withNominalDisturbance d₀) (fun _ _ _ ↦ rfl) hd₀ _ _).mpr (hsingle c₀), ?_⟩, hfb c₀⟩
  rw [hP_eq, multiStageObjective_ofPlant_const_eq S (P.tree.withNominalDisturbance d₀)
    ((isNominalFeasible_iff _ _ _ _).mp (hsingle c₀)).1 hsum (fun _ _ _ ↦ rfl), hc₀_obj, ← hval_eq,
    adaptiveValue_def, hP_eq]
end NominalCollapse
section Diameter
variable [Fintype Q] [Nonempty Q] (dParam : Q → Euc nd)
/-- Disturbance diameter $|\Delta \mathbf{d}| = \max_{r_1, r_2 \in Q} \|d^{r_1} - d^{r_2}\|$. -/
noncomputable def disturbanceDiameter : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Q × Q ↦ ‖dParam p.1 - dParam p.2‖
/-- Unfolding identity for `disturbanceDiameter`. -/
theorem disturbanceDiameter_def : disturbanceDiameter dParam =
    Finset.univ.sup' Finset.univ_nonempty (fun p : Q × Q ↦ ‖dParam p.1 - dParam p.2‖) := by rfl
/-- `disturbanceDiameter` is nonnegative. -/
theorem disturbanceDiameter_nonneg : 0 ≤ disturbanceDiameter dParam := (norm_nonneg _).trans
  (Finset.le_sup' (fun p : Q × Q ↦ ‖dParam p.1 - dParam p.2‖)
    (Finset.mem_univ (Classical.arbitrary Q, Classical.arbitrary Q)))
/-- Pairwise realization difference bound `‖dParam r₁ - dParam r₂‖ ≤ disturbanceDiameter dParam`. -/
theorem norm_sub_le_disturbanceDiameter (r₁ r₂ : Q) : ‖dParam r₁ - dParam r₂‖ ≤
    disturbanceDiameter dParam :=
  Finset.le_sup' (fun p : Q × Q ↦ ‖dParam p.1 - dParam p.2‖) (Finset.mem_univ (r₁, r₂))
/-- Upper-bound characterization of `disturbanceDiameter`. -/
theorem disturbanceDiameter_le_iff {M : ℝ} (hM : 0 ≤ M) :
    disturbanceDiameter dParam ≤ M ↔ ∀ r₁ r₂ : Q, ‖dParam r₁ - dParam r₂‖ ≤ M := by
  let _ := hM; rw [disturbanceDiameter_def, Finset.sup'_le_iff]
  exact ⟨fun h r₁ r₂ ↦ h (r₁, r₂) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩
/-- `disturbanceDiameter dParam = 0` iff all parameter realizations `dParam r` coincide. -/
theorem disturbanceDiameter_eq_zero_iff : disturbanceDiameter dParam = 0 ↔
    ∀ r₁ r₂ : Q, dParam r₁ = dParam r₂ := ⟨fun h0 r₁ r₂ ↦ sub_eq_zero.mp (norm_le_zero_iff.mp
      ((norm_sub_le_disturbanceDiameter dParam r₁ r₂).trans_eq h0)), fun hall ↦ le_antisymm
    ((disturbanceDiameter_le_iff dParam le_rfl).mpr fun r₁ r₂ ↦ by simp [hall r₁ r₂])
    (disturbanceDiameter_nonneg dParam)⟩
/-- Convex-hull diameter bound `‖d₁ - d₂‖ ≤ disturbanceDiameter dParam`. -/
theorem norm_sub_le_disturbanceDiameter_of_mem_convexHull {d₁ d₂ : Euc nd} (hd₁ : d₁ ∈ convexHull ℝ
    (range dParam)) (hd₂ : d₂ ∈ convexHull ℝ (range dParam)) : ‖d₁ - d₂‖ ≤
    disturbanceDiameter dParam := by
  have h1 : ∀ r₂ : Q, d₁ ∈ closedBall (dParam r₂) (disturbanceDiameter dParam) := fun r₂ ↦
    convexHull_min (fun x hx ↦ by rcases hx with ⟨r₁, rfl⟩; rw [mem_closedBall, dist_eq_norm]; exact
      norm_sub_le_disturbanceDiameter dParam r₁ r₂) (convex_closedBall _ _) hd₁
  have h2 : d₂ ∈ closedBall d₁ (disturbanceDiameter dParam) :=
    convexHull_min (fun x hx ↦ by rcases hx with ⟨r₂, rfl⟩; exact mem_closedBall_comm.mp (h1 r₂))
      (convex_closedBall _ _) hd₂
  rwa [mem_closedBall, dist_comm, dist_eq_norm] at h2
end Diameter
end NominalAndDiameter
section StabilityAssumptions
variable {C Q : Type*} {nx nu nd : ℕ}
/-- Parametric NLP representation of `\eqref{eq:AHscenarioNLPformulation}` at horizon `N` admitting
a continuous primal-dual KKT branch `(wStar, lamStar, muStar)` on compact `K` satisfying $C^2$,
LICQ, strict complementarity, and SSOSC. -/
structure HorizonNLPBranch [Fintype C] [Nonempty C]
    (P : MultiStageMPCProblem C Q nx nu nd) (plant : UncertainPlant nx nu nd)
    (d₀ : Euc nd) (N : ℕ) where
  /-- Dimension of the stacked NLP decision vector `w`. -/
  nw : ℕ
  /-- Dimension of the parameter vector `p` encoding initial state and scenario disturbances. -/
  np : ℕ
  /-- Number of equality constraints `h_i(w, p) = 0`. -/
  ne : ℕ
  /-- Number of inequality constraints `g_j(w, p) ≤ 0`. -/
  ni : ℕ
  /-- Parametric NLP objective `J(w, p)`. -/
  J : Euc nw × Euc np → ℝ
  /-- Parametric equality constraint family `h(w, p) = 0`. -/
  h : Fin ne → Euc nw × Euc np → ℝ
  /-- Parametric inequality constraint family `g(w, p) ≤ 0`. -/
  g : Fin ni → Euc nw × Euc np → ℝ
  /-- Parameter encoder mapping `(x₀, d)` into `Euc np`. -/
  encode : Euc nx → (C → ℕ → Euc nd) → Euc np
  /-- Trajectory decoder extracting scenario states and inputs from `(p, w)`. -/
  decode : Euc np → Euc nw → (C → ℕ → Euc nx) × (C → ℕ → Euc nu)
  /-- First-step control extractor mapping `w` to the initial applied input in `Euc nu`. -/
  extractControl : Euc nw → Euc nu
  /-- Compact parameter domain covering both multi-stage and nominal-equivalent instances. -/
  K : Set (Euc np)
  /-- Continuous primal solution branch `w*(p)` over `K`. -/
  wStar : Euc np → Euc nw
  /-- Equality Lagrange multiplier branch `λ*(p)` over `K`. -/
  lamStar : Euc np → Fin ne → ℝ
  /-- Inequality Lagrange multiplier branch `μ*(p)` over `K`. -/
  muStar : Euc np → Fin ni → ℝ
  /-- Lipschitz constant of `encode` with respect to initial state `x₀`. -/
  Lpx : ℝ
  /-- Lipschitz constant of `encode` with respect to horizon disturbance trajectories. -/
  Lpd : ℝ
  /-- Lipschitz constant of `extractControl`. -/
  Lu : ℝ
  Lpx_nonneg : 0 ≤ Lpx
  Lpd_nonneg : 0 ≤ Lpd
  Lu_nonneg : 0 ≤ Lu
  encode_lip : ∀ x₁ x₂ d₁ d₂ δ, 0 ≤ δ → (∀ c, ∀ i < N, ‖d₁ c i - d₂ c i‖ ≤ δ) →
    ‖encode x₁ d₁ - encode x₂ d₂‖ ≤ Lpx * ‖x₁ - x₂‖ + Lpd * δ
  extractControl_lip : ∀ w₁ w₂, ‖extractControl w₁ - extractControl w₂‖ ≤ Lu * ‖w₁ - w₂‖
  isCompact_K : IsCompact K
  mem_K_ms : ∀ x ∈ plant.stateSet, (∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν) →
    encode x P.tree.scenarioDisturbance ∈ K
  mem_K_nom : ∀ x ∈ plant.stateSet,
    (∃ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x z ν) →
    encode x (fun _ _ ↦ d₀) ∈ K
  wStar_continuousOn : ContinuousOn wStar K
  J_contDiff : ContDiff ℝ 2 J
  h_contDiff : ∀ i, ContDiff ℝ 2 (h i)
  g_contDiff : ∀ j, ContDiff ℝ 2 (g j)
  kkt_on_K : ∀ p ∈ K, IsLeConKKTPoint J h g (wStar p) (lamStar p) (muStar p) p
  licq_on_K : ∀ p ∈ K, HasLeConLICQ h g (wStar p) p
  sc_on_K : ∀ p ∈ K, HasLeConStrictComplementarity g (wStar p) (muStar p) p
  ssosc_on_K : ∀ p ∈ K, HasLeConSSOSC J h g (wStar p) (lamStar p) (muStar p) p
  ms_correspondence : ∀ x ∈ plant.stateSet,
    (∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν) →
    let p := encode x P.tree.scenarioDisturbance; let dec := decode p (wStar p)
    IsMultiStageFeasible (P.withHorizon N) x dec.1 dec.2 ∧
      multiStageObjective (P.withHorizon N) dec.1 dec.2 = J (wStar p, p) ∧
      (∀ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν →
        J (wStar p, p) ≤ multiStageObjective (P.withHorizon N) z ν) ∧
      (∀ z ν, IsMultiStageOptimal (P.withHorizon N) x z ν →
        ν (Classical.arbitrary C) 0 = extractControl (wStar p))
  nom_correspondence : ∀ x ∈ plant.stateSet,
    (∃ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x z ν) →
    let p := encode x (fun _ _ ↦ d₀); let dec := decode p (wStar p)
    IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x dec.1 dec.2 ∧
      multiStageObjective ((P.nominalEquivalent d₀).withHorizon N) dec.1 dec.2 = J (wStar p, p) ∧
      (∀ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x z ν →
        J (wStar p, p) ≤ multiStageObjective ((P.nominalEquivalent d₀).withHorizon N) z ν) ∧
      (∀ z ν, IsMultiStageOptimal ((P.nominalEquivalent d₀).withHorizon N) x z ν →
        ν (Classical.arbitrary C) 0 = extractControl (wStar p))
section BranchLemmas
variable [Fintype C] [Nonempty C] {P : MultiStageMPCProblem C Q nx nu nd}
  {plant : UncertainPlant nx nu nd} {d₀ : Euc nd} {N : ℕ} (b : HorizonNLPBranch P plant d₀ N)
/-- Multi-stage optimal attainment from `HorizonNLPBranch`. -/
theorem HorizonNLPBranch.ms_optimal {x : Euc nx} (hx : x ∈ plant.stateSet)
    (hf : ∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν) :
    let p := b.encode x P.tree.scenarioDisturbance
    IsMultiStageOptimal (P.withHorizon N) x (b.decode p (b.wStar p)).1
      (b.decode p (b.wStar p)).2 := by
  have hc := b.ms_correspondence x hx hf
  exact isMultiStageOptimal_of_le hc.1 fun z ν hfz ↦ hc.2.1.symm ▸ hc.2.2.1 z ν hfz
/-- Nominal-equivalent optimal attainment from `HorizonNLPBranch`. -/
theorem HorizonNLPBranch.nom_optimal {x : Euc nx} (hx : x ∈ plant.stateSet)
    (hf : ∃ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x z ν) :
    let p := b.encode x (fun _ _ ↦ d₀)
    IsMultiStageOptimal ((P.nominalEquivalent d₀).withHorizon N) x (b.decode p (b.wStar p)).1
      (b.decode p (b.wStar p)).2 := by
  have hc := b.nom_correspondence x hx hf
  exact isMultiStageOptimal_of_le hc.1 fun z ν hfz ↦ hc.2.1.symm ▸ hc.2.2.1 z ν hfz
/-- Exact value identity `adaptiveValue P N x = b.J (b.wStar p, p)` from `HorizonNLPBranch`. -/
theorem HorizonNLPBranch.adaptiveValue_ms_eq {x : Euc nx} (hx : x ∈ plant.stateSet)
    (hf : ∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν) :
    let p := b.encode x P.tree.scenarioDisturbance; adaptiveValue P N x = b.J (b.wStar p, p) := by
  have hc := b.ms_correspondence x hx hf
  exact (adaptiveValue_def P N x).trans
    (((isMultiStageOptimal_iff _ _ _ _).mp (b.ms_optimal hx hf)).2.symm.trans hc.2.1)
/-- Exact nominal value identity from `HorizonNLPBranch`. -/
theorem HorizonNLPBranch.adaptiveValue_nom_eq {x : Euc nx} (hx : x ∈ plant.stateSet)
    (hf : ∃ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x z ν) :
    let p := b.encode x (fun _ _ ↦ d₀)
    adaptiveValue (P.nominalEquivalent d₀) N x = b.J (b.wStar p, p) := by
  have hc := b.nom_correspondence x hx hf
  exact (adaptiveValue_def (P.nominalEquivalent d₀) N x).trans
    (((isMultiStageOptimal_iff _ _ _ _).mp (b.nom_optimal hx hf)).2.symm.trans hc.2.1)
/-- Exact feedback identity `adaptiveFeedback P N x = b.extractControl (b.wStar p)`. -/
theorem HorizonNLPBranch.adaptiveFeedback_ms_eq {x : Euc nx} (hx : x ∈ plant.stateSet)
    (hf : ∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν) :
    let p := b.encode x P.tree.scenarioDisturbance
    adaptiveFeedback P N x = b.extractControl (b.wStar p) := by
  obtain ⟨z, ν, hopt, hfb⟩ := adaptiveFeedback_spec ⟨_, _, b.ms_optimal hx hf⟩
  exact (hfb (Classical.arbitrary C)).symm.trans ((b.ms_correspondence x hx hf).2.2.2 z ν hopt)
/-- Exact nominal feedback identity via `HorizonNLPBranch`. -/
theorem HorizonNLPBranch.adaptiveFeedback_nom_eq {x : Euc nx} (hx : x ∈ plant.stateSet)
    (hf : ∃ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x z ν) :
    let p := b.encode x (fun _ _ ↦ d₀)
    adaptiveFeedback (P.nominalEquivalent d₀) N x = b.extractControl (b.wStar p) := by
  obtain ⟨z, ν, hopt, hfb⟩ := adaptiveFeedback_spec ⟨_, _, b.nom_optimal hx hf⟩
  exact (hfb (Classical.arbitrary C)).symm.trans ((b.nom_correspondence x hx hf).2.2.2 z ν hopt)
/-- Fixed-horizon global Lipschitz feedback and value bounds from Theorem 3. -/
theorem HorizonNLPBranch.sensitivity_at_horizon [Fintype Q] [Nonempty Q]
    (b : HorizonNLPBranch P plant d₀ N) (hd₀ : d₀ ∈ range P.tree.disturbanceParam) :
    let P_nom := P.nominalEquivalent d₀; let Δd := disturbanceDiameter P.tree.disturbanceParam
    ∃ Ls Lvx Lvd : ℝ, 0 < Ls ∧ 0 < Lvx ∧ 0 < Lvd ∧
      (∀ x ∈ plant.stateSet, (∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν) →
        (∃ z ν, IsMultiStageFeasible (P_nom.withHorizon N) x z ν) →
        ‖adaptiveFeedback P N x - adaptiveFeedback P_nom N x‖ ≤ Ls * Δd) ∧
      (∀ x₁ ∈ plant.stateSet, ∀ x₂ ∈ plant.stateSet,
        (∃ z ν, IsMultiStageFeasible (P_nom.withHorizon N) x₁ z ν) →
        (∃ z ν, IsMultiStageFeasible (P_nom.withHorizon N) x₂ z ν) →
        |adaptiveValue P_nom N x₁ - adaptiveValue P_nom N x₂| ≤ Lvx * ‖x₁ - x₂‖) ∧
      (∀ x ∈ plant.stateSet, (∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν) →
        (∃ z ν, IsMultiStageFeasible (P_nom.withHorizon N) x z ν) →
        |adaptiveValue P N x - adaptiveValue P_nom N x| ≤ Lvd * Δd) := by
  obtain ⟨Ls0, hLs0, Lv0, hLv0, hLip⟩ := lipschitz_solution_and_value_of_kkt_branch_compact b.J b.h
    b.g b.isCompact_K b.wStar_continuousOn b.J_contDiff b.h_contDiff b.g_contDiff b.kkt_on_K
    b.licq_on_K b.sc_on_K b.ssosc_on_K
  let Ls := max 1 (b.Lu * Ls0 * b.Lpd); let Lvx := max 1 (Lv0 * b.Lpx)
  let Lvd := max 1 (Lv0 * b.Lpd); have hΔd := disturbanceDiameter_nonneg P.tree.disturbanceParam
  have hdn : ∀ x z ν, IsMultiStageFeasible (P.withHorizon N) x z ν →
      ∀ c, ∀ i < N, ‖P.tree.scenarioDisturbance c i - d₀‖ ≤
        disturbanceDiameter P.tree.disturbanceParam := fun _ _ _ hf c i hi ↦ by
    obtain ⟨r₁, hr₁⟩ := ((isMultiStageFeasible_iff _ _ _ _).mp hf).2.2.2.2.2.2.1 c i hi |>.1
    simp only [MultiStageMPCProblem.withHorizon_tree] at hr₁
    obtain ⟨r₀, hr₀⟩ := hd₀; rw [← hr₁, ← hr₀]
    exact norm_sub_le_disturbanceDiameter P.tree.disturbanceParam r₁ r₀
  refine ⟨Ls, Lvx, Lvd, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x hx hf_ms hf_nom ↦ ?_, fun x₁ hx₁ x₂ hx₂ hf₁ hf₂ ↦ ?_, fun x hx hf_ms hf_nom ↦ ?_⟩
  · obtain ⟨z, ν, hf⟩ := hf_ms
    have hK₁ := b.mem_K_ms x hx ⟨z, ν, hf⟩; have hK₂ := b.mem_K_nom x hx hf_nom
    have hp := b.encode_lip x x P.tree.scenarioDisturbance (fun _ _ ↦ d₀) _ hΔd (hdn x z ν hf)
    simp only [sub_self, norm_zero, mul_zero, zero_add] at hp
    rw [b.adaptiveFeedback_ms_eq hx ⟨z, ν, hf⟩, b.adaptiveFeedback_nom_eq hx hf_nom]
    calc ‖b.extractControl (b.wStar _) - b.extractControl (b.wStar _)‖
        ≤ b.Lu * ‖b.wStar _ - b.wStar _‖ := b.extractControl_lip _ _
      _ ≤ b.Lu * (Ls0 * ‖b.encode x P.tree.scenarioDisturbance - b.encode x (fun _ _ ↦ d₀)‖) :=
          mul_le_mul_of_nonneg_left (hLip _ hK₁ _ hK₂).1 b.Lu_nonneg
      _ ≤ b.Lu * (Ls0 * (b.Lpd * disturbanceDiameter P.tree.disturbanceParam)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hLs0.le) b.Lu_nonneg
      _ ≤ Ls * disturbanceDiameter P.tree.disturbanceParam := by
          rw [← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hΔd
  · have hp := b.encode_lip x₁ x₂ (fun _ _ ↦ d₀) (fun _ _ ↦ d₀) 0 le_rfl (fun _ _ _ ↦ by simp)
    rw [mul_zero, add_zero] at hp
    rw [b.adaptiveValue_nom_eq hx₁ hf₁, b.adaptiveValue_nom_eq hx₂ hf₂]
    exact (hLip _ (b.mem_K_nom x₁ hx₁ hf₁) _ (b.mem_K_nom x₂ hx₂ hf₂)).2.trans
      ((mul_le_mul_of_nonneg_left hp hLv0.le).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  · obtain ⟨z, ν, hf⟩ := hf_ms
    have hp := b.encode_lip x x P.tree.scenarioDisturbance (fun _ _ ↦ d₀) _ hΔd (hdn x z ν hf)
    simp only [sub_self, norm_zero, mul_zero, zero_add] at hp
    rw [b.adaptiveValue_ms_eq hx ⟨z, ν, hf⟩, b.adaptiveValue_nom_eq hx hf_nom]
    exact (hLip _ (b.mem_K_ms x hx ⟨z, ν, hf⟩) _ (b.mem_K_nom x hx hf_nom)).2.trans
      ((mul_le_mul_of_nonneg_left hp hLv0.le).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hΔd))
end BranchLemmas
/-- **Assumption 4**: Lipschitz, compactness, scenario
weights, and regular KKT branch assumptions (`HorizonNLPBranch`) across `admissibleHorizons`. -/
structure BasicStabilityAssumptions [Fintype C] [Nonempty C]
    (P : MultiStageMPCProblem C Q nx nu nd) (plant : UncertainPlant nx nu nd)
    (ℓ : Euc nx → Euc nu → Euc nd → ℝ) (ψ : Euc nx → Euc nd → ℝ) (Xf : Set (Euc nx))
    (d₀ : Euc nd) (Nmin Nmax : ℕ) : Prop where
  plant_eq : ∀ c : C, P.plant c = plant
  stageCost_eq : ∀ c : C, P.stageCost c = ℓ
  terminalCost_eq : ∀ c : C, P.terminalCost c = ψ
  terminalSet_eq : ∀ c : C, P.terminalSet c = Xf
  Nmin_pos : 0 < Nmin
  Nmin_le_Nmax : Nmin ≤ Nmax
  lipschitz_data : let Ω_ch := convexHull ℝ (range P.tree.disturbanceParam)
    ∃ (Lf Lℓ Lψ : ℝ), 0 < Lf ∧ 0 < Lℓ ∧ 0 < Lψ ∧
      (∀ x₁ ∈ plant.stateSet, ∀ x₂ ∈ plant.stateSet, ∀ u₁ ∈ plant.inputSet, ∀ u₂ ∈ plant.inputSet,
        ∀ d₁ ∈ Ω_ch, ∀ d₂ ∈ Ω_ch, ‖plant.dynamics x₁ u₁ d₁ - plant.dynamics x₂ u₂ d₂‖ ≤
          Lf * (‖x₁ - x₂‖ + ‖u₁ - u₂‖ + ‖d₁ - d₂‖)) ∧
      (∀ x₁ ∈ plant.stateSet, ∀ x₂ ∈ plant.stateSet, ∀ u₁ ∈ plant.inputSet, ∀ u₂ ∈ plant.inputSet,
        ∀ d₁ ∈ Ω_ch, ∀ d₂ ∈ Ω_ch, |ℓ x₁ u₁ d₁ - ℓ x₂ u₂ d₂| ≤
          Lℓ * (‖x₁ - x₂‖ + ‖u₁ - u₂‖ + ‖d₁ - d₂‖)) ∧
      (∀ x₁ ∈ plant.stateSet, ∀ x₂ ∈ plant.stateSet, ∀ d₁ ∈ Ω_ch, ∀ d₂ ∈ Ω_ch,
        |ψ x₁ d₁ - ψ x₂ d₂| ≤ Lψ * (‖x₁ - x₂‖ + ‖d₁ - d₂‖))
  isCompact_stateSet : IsCompact plant.stateSet
  zero_mem_interior_stateSet : (0 : Euc nx) ∈ interior plant.stateSet
  isCompact_inputSet : IsCompact plant.inputSet
  zero_mem_interior_inputSet : (0 : Euc nu) ∈ interior plant.inputSet
  weight_nonneg : ∀ c : C, 0 ≤ P.tree.weight c
  weight_sum_eq_one : ∑ c : C, P.tree.weight c = 1
  nominal_mem : d₀ ∈ range P.tree.disturbanceParam ∧ d₀ ∈ plant.disturbanceSet
  kkt_branch : ∀ N ∈ admissibleHorizons Nmin Nmax, Nonempty (HorizonNLPBranch P plant d₀ N)
/-- Uniform optimal attainment and global Lipschitz sensitivity bounds across
`admissibleHorizons Nmin Nmax`, derived from `BasicStabilityAssumptions` via Theorem 3. -/
theorem sensitivity_lipschitz_of_basicStabilityAssumptions [Fintype C] [Nonempty C] [Fintype Q]
    [Nonempty Q] {P : MultiStageMPCProblem C Q nx nu nd} {plant : UncertainPlant nx nu nd}
    {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {ψ : Euc nx → Euc nd → ℝ} {Xf : Set (Euc nx)}
    {d₀ : Euc nd} {Nmin Nmax : ℕ} (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax) :
    let P_nom := P.nominalEquivalent d₀; let Δd := disturbanceDiameter P.tree.disturbanceParam
    ∃ (Ls Lvx Lvd : ℝ), 0 < Ls ∧ 0 < Lvx ∧ 0 < Lvd ∧
      (∀ N ∈ admissibleHorizons Nmin Nmax, ∀ x ∈ plant.stateSet,
        (∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν) →
          ∃ z ν, IsMultiStageOptimal (P.withHorizon N) x z ν) ∧
      (∀ N ∈ admissibleHorizons Nmin Nmax, ∀ x ∈ plant.stateSet,
        (∃ z ν, IsMultiStageFeasible (P_nom.withHorizon N) x z ν) →
          ∃ z ν, IsMultiStageOptimal (P_nom.withHorizon N) x z ν) ∧
      (∀ N ∈ admissibleHorizons Nmin Nmax, ∀ x ∈ plant.stateSet,
        (∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν) →
        (∃ z ν, IsMultiStageFeasible (P_nom.withHorizon N) x z ν) →
          ‖adaptiveFeedback P N x - adaptiveFeedback P_nom N x‖ ≤ Ls * Δd) ∧
      (∀ N ∈ admissibleHorizons Nmin Nmax, ∀ x₁ ∈ plant.stateSet, ∀ x₂ ∈ plant.stateSet,
        (∃ z ν, IsMultiStageFeasible (P_nom.withHorizon N) x₁ z ν) →
        (∃ z ν, IsMultiStageFeasible (P_nom.withHorizon N) x₂ z ν) →
          |adaptiveValue P_nom N x₁ - adaptiveValue P_nom N x₂| ≤ Lvx * ‖x₁ - x₂‖) ∧
      (∀ N ∈ admissibleHorizons Nmin Nmax, ∀ x ∈ plant.stateSet,
        (∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν) →
        (∃ z ν, IsMultiStageFeasible (P_nom.withHorizon N) x z ν) →
          |adaptiveValue P N x - adaptiveValue P_nom N x| ≤ Lvd * Δd) := by
  classical
  let sIcc := Finset.Icc Nmin Nmax
  have hsIcc : sIcc.Nonempty := ⟨Nmin, Finset.mem_Icc.mpr ⟨le_rfl, hb.Nmin_le_Nmax⟩⟩
  have hN : ∀ N ∈ sIcc, ∃ t : ℝ × ℝ × ℝ, 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      (∀ x ∈ plant.stateSet, (∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν) →
        (∃ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x z ν) →
        ‖adaptiveFeedback P N x - adaptiveFeedback (P.nominalEquivalent d₀) N x‖ ≤
          t.1 * disturbanceDiameter P.tree.disturbanceParam) ∧
      (∀ x₁ ∈ plant.stateSet, ∀ x₂ ∈ plant.stateSet,
        (∃ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x₁ z ν) →
        (∃ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x₂ z ν) →
        |adaptiveValue (P.nominalEquivalent d₀) N x₁ -
          adaptiveValue (P.nominalEquivalent d₀) N x₂| ≤ t.2.1 * ‖x₁ - x₂‖) ∧
      (∀ x ∈ plant.stateSet, (∃ z ν, IsMultiStageFeasible (P.withHorizon N) x z ν) →
        (∃ z ν, IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x z ν) →
        |adaptiveValue P N x - adaptiveValue (P.nominalEquivalent d₀) N x| ≤
          t.2.2 * disturbanceDiameter P.tree.disturbanceParam) := fun N hN ↦ by
    obtain ⟨Ls, Lvx, Lvd, h1, h2, h3, h4, h5, h6⟩ :=
      (hb.kkt_branch N ((mem_admissibleHorizons_iff Nmin Nmax N).mpr (Finset.mem_Icc.mp hN))).some
        |>.sensitivity_at_horizon hb.nominal_mem.1
    exact ⟨(Ls, Lvx, Lvd), h1, h2, h3, h4, h5, h6⟩
  let LsN : ℕ → ℝ := fun N ↦ if h : N ∈ sIcc then (hN N h).choose.1 else 1
  let LvxN : ℕ → ℝ := fun N ↦ if h : N ∈ sIcc then (hN N h).choose.2.1 else 1
  let LvdN : ℕ → ℝ := fun N ↦ if h : N ∈ sIcc then (hN N h).choose.2.2 else 1
  let Ls := sIcc.sup' hsIcc LsN; let Lvx := sIcc.sup' hsIcc LvxN; let Lvd := sIcc.sup' hsIcc LvdN
  have hLs_pos : 0 < Ls := by
    have hmem : Nmin ∈ sIcc := Finset.mem_Icc.mpr ⟨le_rfl, hb.Nmin_le_Nmax⟩
    have h0 : 0 < LsN Nmin := by
      simp only [LsN, hmem, ↓reduceDIte]; exact (hN Nmin hmem).choose_spec.1
    exact lt_of_lt_of_le h0 (Finset.le_sup' LsN hmem)
  have hLvx_pos : 0 < Lvx := by
    have hmem : Nmin ∈ sIcc := Finset.mem_Icc.mpr ⟨le_rfl, hb.Nmin_le_Nmax⟩
    have h0 : 0 < LvxN Nmin := by
      simp only [LvxN, hmem, ↓reduceDIte]; exact (hN Nmin hmem).choose_spec.2.1
    exact lt_of_lt_of_le h0 (Finset.le_sup' LvxN hmem)
  have hLvd_pos : 0 < Lvd := by
    have hmem : Nmin ∈ sIcc := Finset.mem_Icc.mpr ⟨le_rfl, hb.Nmin_le_Nmax⟩
    have h0 : 0 < LvdN Nmin := by
      simp only [LvdN, hmem, ↓reduceDIte]; exact (hN Nmin hmem).choose_spec.2.2.1
    exact lt_of_lt_of_le h0 (Finset.le_sup' LvdN hmem)
  have hΔd := disturbanceDiameter_nonneg P.tree.disturbanceParam
  refine ⟨Ls, Lvx, Lvd, hLs_pos, hLvx_pos, hLvd_pos,
    fun N hNa x hx hf ↦ ⟨_, _, (hb.kkt_branch N hNa).some.ms_optimal hx hf⟩,
    fun N hNa x hx hf ↦ ⟨_, _, (hb.kkt_branch N hNa).some.nom_optimal hx hf⟩,
    fun N hNa x hx hf₁ hf₂ ↦ ?_, fun N hNa x₁ hx₁ x₂ hx₂ hf₁ hf₂ ↦ ?_,
    fun N hNa x hx hf₁ hf₂ ↦ ?_⟩
  · have hmem : N ∈ sIcc := Finset.mem_Icc.mpr ((mem_admissibleHorizons_iff Nmin Nmax N).mp hNa)
    have hs := (hN N hmem).choose_spec.2.2.2.1 x hx hf₁ hf₂
    have hle : LsN N ≤ Ls := Finset.le_sup' LsN hmem
    simp only [LsN, hmem, ↓reduceDIte] at hle
    exact hs.trans (mul_le_mul_of_nonneg_right hle hΔd)
  · have hmem : N ∈ sIcc := Finset.mem_Icc.mpr ((mem_admissibleHorizons_iff Nmin Nmax N).mp hNa)
    have hs := (hN N hmem).choose_spec.2.2.2.2.1 x₁ hx₁ x₂ hx₂ hf₁ hf₂
    have hle : LvxN N ≤ Lvx := Finset.le_sup' LvxN hmem
    simp only [LvxN, hmem, ↓reduceDIte] at hle
    exact hs.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  · have hmem : N ∈ sIcc := Finset.mem_Icc.mpr ((mem_admissibleHorizons_iff Nmin Nmax N).mp hNa)
    have hs := (hN N hmem).choose_spec.2.2.2.2.2 x hx hf₁ hf₂
    have hle : LvdN N ≤ Lvd := Finset.le_sup' LvdN hmem
    simp only [LvdN, hmem, ↓reduceDIte] at hle
    exact hs.trans (mul_le_mul_of_nonneg_right hle hΔd)
/-- Uniform objective and value boundedness from `BasicStabilityAssumptions` across `N ≤ Nmax`. -/
theorem uniform_cost_bound_of_basicStabilityAssumptions [Fintype C] [Nonempty C] [Finite Q]
    [Nonempty Q] {P : MultiStageMPCProblem C Q nx nu nd} {plant : UncertainPlant nx nu nd}
    {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {ψ : Euc nx → Euc nd → ℝ} {Xf : Set (Euc nx)}
    {d₀ : Euc nd} {Nmin Nmax : ℕ} (hb : BasicStabilityAssumptions P plant ℓ ψ Xf d₀ Nmin Nmax) :
    ∃ M_max : ℝ, 0 ≤ M_max ∧
      (∀ N ≤ Nmax, ∀ x₀ z ν, IsMultiStageFeasible (P.withHorizon N) x₀ z ν →
        |multiStageObjective (P.withHorizon N) z ν| ≤ M_max) ∧
      (∀ N ≤ Nmax, ∀ x₀ z ν,
        IsMultiStageFeasible ((P.nominalEquivalent d₀).withHorizon N) x₀ z ν →
        |multiStageObjective ((P.nominalEquivalent d₀).withHorizon N) z ν| ≤ M_max) ∧
      (∀ N ≤ Nmax, ∀ x₀,
        BddBelow {v : ℝ | ∃ z ν, IsMultiStageFeasible (P.withHorizon N) x₀ z ν ∧
          multiStageObjective (P.withHorizon N) z ν = v} ∧
        BddBelow {v : ℝ | ∃ z ν, IsNominalFeasible (standardNominalProblem plant ℓ ψ Xf N d₀)
          x₀ z ν ∧ nominalObjective (standardNominalProblem plant ℓ ψ Xf N d₀) z ν = v} ∧
        adaptiveValue P N x₀ ≤ M_max ∧ adaptiveValue (P.nominalEquivalent d₀) N x₀ ≤ M_max) := by
  let _ := Fintype.ofFinite Q
  obtain ⟨_, Lℓ, Lψ, _, hLℓ, hLψ, _, hlip_ℓ, hlip_ψ⟩ := hb.lipschitz_data
  have h0X := interior_subset hb.zero_mem_interior_stateSet
  have h0U := interior_subset hb.zero_mem_interior_inputSet
  have hd₀_ch := subset_convexHull ℝ _ hb.nominal_mem.1
  obtain ⟨Rx₀, hRx₀⟩ := hb.isCompact_stateSet.isBounded.subset_closedBall 0
  obtain ⟨Ru₀, hRu₀⟩ := hb.isCompact_inputSet.isBounded.subset_closedBall 0
  let Rx := max Rx₀ 0; let Ru := max Ru₀ 0; let Rd := disturbanceDiameter P.tree.disturbanceParam
  have hRx : ∀ x ∈ plant.stateSet, ‖x‖ ≤ Rx := fun x hx ↦
    (by simpa [mem_closedBall, dist_zero_right] using hRx₀ hx : ‖x‖ ≤ Rx₀).trans (le_max_left _ _)
  have hRu : ∀ u ∈ plant.inputSet, ‖u‖ ≤ Ru := fun u hu ↦
    (by simpa [mem_closedBall, dist_zero_right] using hRu₀ hu : ‖u‖ ≤ Ru₀).trans (le_max_left _ _)
  let Bℓ := |ℓ 0 0 d₀| + Lℓ * (Rx + Ru + Rd); let Bψ := |ψ 0 d₀| + Lψ * (Rx + Rd)
  let M_max := Bψ + (Nmax : ℝ) * Bℓ; have hRd := disturbanceDiameter_nonneg P.tree.disturbanceParam
  have hBℓ_nn : 0 ≤ Bℓ := by positivity [le_max_right Rx₀ 0, le_max_right Ru₀ 0]
  have hM_nn : 0 ≤ M_max := by positivity [le_max_right Rx₀ 0]
  have hpt_ℓ : ∀ x ∈ plant.stateSet, ∀ u ∈ plant.inputSet, ∀ d ∈ range P.tree.disturbanceParam,
      |ℓ x u d| ≤ Bℓ := fun x hx u hu d hd ↦ by
    have hd_ch := subset_convexHull ℝ _ hd; have h2 : ‖x - 0‖ + ‖u - 0‖ + ‖d - d₀‖ ≤ Rx + Ru + Rd :=
      by simp only [sub_zero]; linarith [hRx x hx, hRu u hu,
        norm_sub_le_disturbanceDiameter_of_mem_convexHull P.tree.disturbanceParam hd_ch hd₀_ch]
    linarith [hlip_ℓ x hx 0 h0X u hu 0 h0U d hd_ch d₀ hd₀_ch, mul_le_mul_of_nonneg_left h2 hLℓ.le,
      show |ℓ x u d| ≤ |ℓ 0 0 d₀| + |ℓ x u d - ℓ 0 0 d₀| by
        simpa using abs_add_le (ℓ 0 0 d₀) (ℓ x u d - ℓ 0 0 d₀)]
  have hpt_ψ : ∀ x ∈ plant.stateSet, ∀ d ∈ range P.tree.disturbanceParam, |ψ x d| ≤ Bψ :=
    fun x hx d hd ↦ by
      have hd_ch := subset_convexHull ℝ _ hd; have h2 : ‖x - 0‖ + ‖d - d₀‖ ≤ Rx + Rd := by
        simp only [sub_zero]; linarith [hRx x hx,
          norm_sub_le_disturbanceDiameter_of_mem_convexHull P.tree.disturbanceParam hd_ch hd₀_ch]
      linarith [hlip_ψ x hx 0 h0X d hd_ch d₀ hd₀_ch, mul_le_mul_of_nonneg_left h2 hLψ.le,
        show |ψ x d| ≤ |ψ 0 d₀| + |ψ x d - ψ 0 d₀| by
          simpa using abs_add_le (ψ 0 d₀) (ψ x d - ψ 0 d₀)]
  have hgen : ∀ (Qp : MultiStageMPCProblem C Q nx nu nd), (∀ c, Qp.plant c = plant) →
      (∀ c, Qp.stageCost c = ℓ) → (∀ c, Qp.terminalCost c = ψ) → Qp.tree.weight = P.tree.weight →
      Qp.tree.disturbanceParam = P.tree.disturbanceParam → Qp.horizon ≤ Nmax →
      ∀ x₀ z ν, IsMultiStageFeasible Qp x₀ z ν → |multiStageObjective Qp z ν| ≤ M_max := by
    intro Qp hpl hst htm hwt hdp hN x₀ z ν hf; rw [isMultiStageFeasible_iff] at hf
    rw [multiStageObjective_of_pos hf.1]; refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun c ↦ P.tree.weight c * M_max) fun c _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, hb.weight_sum_eq_one, one_mul]))
    rw [abs_mul, hwt, abs_of_nonneg (hb.weight_nonneg c), htm c]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
      (hpt_ψ _ (hpl c ▸ hf.2.2.2.2.1 c Qp.horizon le_rfl) _
        (hdp ▸ (hf.2.2.2.2.2.2.1 c (Qp.horizon - 1) (Nat.sub_lt hf.1 Nat.zero_lt_one)).1)) ?_))
      (hb.weight_nonneg c)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ Bℓ) fun i hi ↦
      ?_).trans (by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hBℓ_nn))
    have hi' := Finset.mem_range.mp hi; rw [hst c]
    exact hpt_ℓ _ (hpl c ▸ hf.2.2.2.2.1 c i hi'.le) _ (hpl c ▸ hf.2.2.2.2.2.1 c i hi') _
      (hdp ▸ (hf.2.2.2.2.2.2.1 c i hi').1)
  have hP_bd := fun N (hN : N ≤ Nmax) ↦
    hgen (P.withHorizon N) hb.plant_eq hb.stageCost_eq hb.terminalCost_eq rfl rfl hN
  have hNom_bd := fun N (hN : N ≤ Nmax) ↦ hgen ((P.nominalEquivalent d₀).withHorizon N)
    hb.plant_eq hb.stageCost_eq hb.terminalCost_eq rfl rfl hN
  refine ⟨M_max, hM_nn, hP_bd, hNom_bd, fun N hN x₀ ↦ ?_⟩
  let S := standardNominalProblem plant ℓ ψ Xf N d₀
  have hP_eq : (P.nominalEquivalent d₀).withHorizon N = MultiStageMPCProblem.ofPlant S.plant
      S.stageCost S.terminalCost (fun _ ↦ S.terminalSet) (P.tree.withNominalDisturbance d₀)
      S.horizon := by
    ext c <;> simp [S, hb.plant_eq, hb.stageCost_eq, hb.terminalCost_eq, hb.terminalSet_eq]
  have hbdd2 : BddBelow {v : ℝ | ∃ z ν, IsNominalFeasible S x₀ z ν ∧ nominalObjective S z ν = v} :=
    ⟨-M_max, fun _ ⟨z, ν, hf, hv⟩ ↦ by
      subst hv; have hms := (isMultiStageFeasible_ofPlant_const_iff S
        (P.tree.withNominalDisturbance d₀) (fun _ _ _ ↦ rfl) hb.nominal_mem.1 z ν).mpr hf
      have heq := multiStageObjective_ofPlant_const_eq S (P.tree.withNominalDisturbance d₀)
        ((isNominalFeasible_iff _ _ _ _).mp hf).1 hb.weight_sum_eq_one (fun _ _ _ ↦ rfl) z ν
      rw [← hP_eq] at hms heq; exact heq ▸ neg_le_of_abs_le (hNom_bd N hN x₀ _ _ hms)⟩
  have hval_le : ∀ (Qp : MultiStageMPCProblem C Q nx nu nd),
      (∀ z ν, IsMultiStageFeasible Qp x₀ z ν → |multiStageObjective Qp z ν| ≤ M_max) →
      multiStageValue Qp x₀ ≤ M_max := fun Qp hbd ↦ by
    by_cases hne : ∃ z ν, IsMultiStageFeasible Qp x₀ z ν
    · obtain ⟨z, ν, hf⟩ := hne; exact (multiStageValue_le hf ⟨-M_max, fun _ ⟨z', ν', hf', hv'⟩ ↦
        hv' ▸ neg_le_of_abs_le (hbd z' ν' hf')⟩).trans (le_of_abs_le (hbd z ν hf))
    · rw [multiStageValue_def, show {v : ℝ | ∃ z ν, IsMultiStageFeasible Qp x₀ z ν ∧
          multiStageObjective Qp z ν = v} = ∅ from eq_empty_iff_forall_notMem.mpr fun _ hv ↦ by
        rcases hv with ⟨z, ν, hf, _⟩; exact hne ⟨z, ν, hf⟩, Real.sInf_empty]; exact hM_nn
  exact ⟨⟨-M_max, fun _ ⟨z, ν, hf, hv⟩ ↦ hv ▸ neg_le_of_abs_le (hP_bd N hN x₀ z ν hf)⟩, hbdd2,
    adaptiveValue_def P N x₀ ▸ hval_le _ (hP_bd N hN x₀),
    adaptiveValue_def (P.nominalEquivalent d₀) N x₀ ▸ hval_le _ (hNom_bd N hN x₀)⟩
/-- **Assumption 5**: stage-cost lower and upper bounds (with
lower bound repaired to `∀ u ∈ plant.inputSet`). -/
structure StageCostProperty (plant : UncertainPlant nx nu nd) (ℓ : Euc nx → Euc nu → Euc nd → ℝ)
    (dParam : Q → Euc nd) (d₀ : Euc nd) (κ : Euc nx → Euc nu) (α_p α_q σ_q : ℝ → ℝ) : Prop where
  isClassKInf_p : IsClassKInf α_p
  isClassKInf_q : IsClassKInf α_q
  isClassK_σ : IsClassK σ_q
  feedback_mem_inputSet : ∀ x ∈ plant.stateSet, κ x ∈ plant.inputSet
  stageCost_lower : ∀ x ∈ plant.stateSet, ∀ u ∈ plant.inputSet, ∀ r : Q, α_p ‖x‖ ≤ ℓ x u (dParam r)
  stageCost_upper : ∀ x ∈ plant.stateSet, ∀ r : Q,
    ℓ x (κ x) (dParam r) ≤ α_q ‖x‖ + σ_q ‖dParam r - d₀‖
/-- **Assumption 6**: common terminal region, topology,
terminal-cost comparison bounds, and local control Lyapunov decrease across `Q`. -/
structure TerminalConditionsAssumption (plant : UncertainPlant nx nu nd)
    (ℓ : Euc nx → Euc nu → Euc nd → ℝ) (ψ : Euc nx → Euc nd → ℝ) (dParam : Q → Euc nd)
    (d₀ : Euc nd) (Xf_r : Q → Set (Euc nx)) (Xf : Set (Euc nx)) (κ_f : Euc nx → Euc nu)
    (α_pψ α_qψ σ_qψ : ℝ → ℝ) : Prop where
  eq_iInter : Xf = ⋂ r : Q, Xf_r r
  terminalFeedback_mem : ∀ x ∈ Xf, κ_f x ∈ plant.inputSet
  step_mem_terminal : ∀ x ∈ Xf, ∀ r : Q, plant.dynamics x (κ_f x) (dParam r) ∈ Xf
  terminal_subset_stateSet : Xf ⊆ plant.stateSet
  isCompact_terminal : IsCompact Xf
  zero_mem_interior_terminal : (0 : Euc nx) ∈ interior Xf
  isClassKInf_pψ : IsClassKInf α_pψ
  isClassKInf_qψ : IsClassKInf α_qψ
  isClassK_σψ : IsClassK σ_qψ
  terminalCost_lower : ∀ x ∈ Xf, ∀ r : Q, α_pψ ‖x‖ ≤ ψ x (dParam r)
  terminalCost_upper : ∀ x ∈ Xf, ∀ r : Q, ψ x (dParam r) ≤ α_qψ ‖x‖ + σ_qψ ‖dParam r - d₀‖
  clf_descent : ∀ x ∈ Xf, ∀ r : Q,
    ψ (plant.dynamics x (κ_f x) (dParam r)) (dParam r) - ψ x (dParam r) ≤ -ℓ x (κ_f x) (dParam r)
/-- Assumption 6A implies `Dynamics.IsRobustControlInvariantSet` on `Set.range dParam`. -/
theorem TerminalConditionsAssumption.isRobustControlInvariantSet {plant : UncertainPlant nx nu nd}
    {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {ψ : Euc nx → Euc nd → ℝ} {dParam : Q → Euc nd}
    {d₀ : Euc nd} {Xf_r : Q → Set (Euc nx)} {Xf : Set (Euc nx)} {κ_f : Euc nx → Euc nu}
    {α_pψ α_qψ σ_qψ : ℝ → ℝ}
    (ht : TerminalConditionsAssumption plant ℓ ψ dParam d₀ Xf_r Xf κ_f α_pψ α_qψ σ_qψ) :
    IsRobustControlInvariantSet plant.dynamics plant.stateSet plant.inputSet (range dParam) Xf :=
  isRobustControlInvariantSet_iff.mpr ⟨ht.terminal_subset_stateSet, fun x hx ↦
    ⟨κ_f x, ht.terminalFeedback_mem x hx, fun _ ⟨r, hr⟩ ↦ hr ▸ ht.step_mem_terminal x hx r⟩⟩
/-- Bridge from Section 4.2.2 (`CommonTerminal.lean`) to Assumption 6 on the common ball. -/
theorem terminalConditionsAssumption_of_commonTerminalBall [Fintype Q] [Nonempty Q] [NeZero nx]
    {plant : UncertainPlant nx nu nd} {ℓ : Euc nx → Euc nu → Euc nd → ℝ} {dParam : Q → Euc nd}
    (d₀ : Euc nd) {K : Matrix (Fin nu) (Fin nx) ℝ} {W : Matrix (Fin nx) (Fin nx) ℝ} (hW : W.PosDef)
    {ω σBar M q : Q → ℝ} {lamMinW lamMaxW εLQ : ℝ} (hω_nn : ∀ r, 0 ≤ ω r) (hω_pos : 0 < ∑ r, ω r)
    (hσ0 : ∀ r, 0 ≤ σBar r) (hσ1 : ∀ r, σBar r < 1) (hε0 : 0 < εLQ) (helam : εLQ < lamMinW)
    (hlam : lamMinW ≤ lamMaxW) (hM : ∀ r, 0 < M r) (hq : ∀ r, 1 < q r)
    (hAK : ∀ r v, ‖(closedLoopMatrix plant.dynamics (dParam r) K).toEuclideanLin v‖ ≤ σBar r * ‖v‖)
    (hres : ∀ r, ∀ z ∈ closedBall 0 (terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r)),
      ‖nonlinearResidual plant.dynamics z (terminalFeedbackLaw K z) (dParam r)‖ ≤ M r * ‖z‖ ^ q r)
    (hX : closedBall 0 (commonTerminalRadius fun r ↦ terminalRadius (σBar r) lamMinW lamMaxW εLQ
      (M r) (q r)) ⊆ plant.stateSet)
    (hU : ∀ x ∈ closedBall 0 (commonTerminalRadius fun r ↦ terminalRadius (σBar r) lamMinW lamMaxW
      εLQ (M r) (q r)), terminalFeedbackLaw K x ∈ plant.inputSet)
    (hclf : ∀ x ∈ closedBall 0 (commonTerminalRadius fun r ↦ terminalRadius (σBar r) lamMinW lamMaxW
        εLQ (M r) (q r)), ∀ r : Q, weightedTerminalCost ω
          (fun s ↦ steinSeries (closedLoopMatrix plant.dynamics (dParam s) K) W)
          (plant.dynamics x (terminalFeedbackLaw K x) (dParam r)) - weightedTerminalCost ω
          (fun s ↦ steinSeries (closedLoopMatrix plant.dynamics (dParam s) K) W) x ≤
        -ℓ x (terminalFeedbackLaw K x) (dParam r)) :
    let cf := fun r ↦ terminalRadius (σBar r) lamMinW lamMaxW εLQ (M r) (q r)
    let P_mat := fun r ↦ steinSeries (closedLoopMatrix plant.dynamics (dParam r) K) W
    ∃ α_pψ α_qψ : ℝ → ℝ, TerminalConditionsAssumption plant ℓ
      (fun x _ ↦ weightedTerminalCost ω P_mat x) dParam d₀ (fun r ↦ closedBall 0 (cf r))
      (closedBall 0 (commonTerminalRadius cf)) (terminalFeedbackLaw K) α_pψ α_qψ (fun r ↦ r) := by
  intro cf P_mat; have hstab : ∀ r : Q, (closedLoopMatrix plant.dynamics (dParam r) K).IsSchurStable
      := fun r ↦ isSchurStable_of_opNorm_lt_one
    ((ContinuousLinearMap.opNorm_le_bound _ (hσ0 r) (hAK r)).trans_lt (hσ1 r))
  have hcf_pos := commonTerminalRadius_pos fun r ↦
    terminalRadius_pos (hσ0 r) (hσ1 r) hε0 helam hlam (hM r) (hq r)
  have hpd := posDef_sum_smul_steinSeries hstab hW hω_nn hω_pos
  obtain ⟨c_lo, c_hi, hlo, hle, hsand⟩ := weightedTerminalCost_sandwich hpd.1
  have hrpi := isRobustPositiveInvariantSet_commonTerminalBall (f := plant.dynamics)
    hσ0 hσ1 hε0 helam hlam hM hq hAK hres hX
  exact ⟨fun s ↦ c_lo * s ^ 2, fun s ↦ c_hi * s ^ 2, ⟨closedBall_commonTerminalRadius_eq_iInter cf,
    hU, fun x hx r ↦ (isRobustPositiveInvariantSet_iff.mp hrpi).2 x hx _ ⟨r, rfl⟩, hX,
    isCompact_closedBall_commonTerminalRadius cf,
    zero_mem_interior_closedBall_commonTerminalRadius hcf_pos,
    (ODE.isClassKInf_pow two_ne_zero).const_mul hlo,
    (ODE.isClassKInf_pow two_ne_zero).const_mul (lt_of_lt_of_le hlo hle), ODE.isClassK_id,
    fun x _ _ ↦ (hsand x).1,
    fun x _ r ↦ (hsand x).2.trans (le_add_of_nonneg_right (norm_nonneg (dParam r - d₀))), hclf⟩⟩
end StabilityAssumptions
end Papers.arxiv_2305_19448
